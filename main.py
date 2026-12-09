"""2-SAT batch solver: one implication graph per formula, one SCC pass.

Reads /input/<id>.in, writes /output/<id>.out with one line per formula:
SAT when some assignment satisfies every clause, UNSAT otherwise.

The graph has 2N vertices: vertex 2(v-1) is "v is true", 2(v-1)+1 is "v is
false", and the negation of a vertex is that vertex xor 1. Clause (a or b)
adds the implications not-a -> b and not-b -> a. The formula is satisfiable
exactly when no strongly connected component holds a vertex and its negation,
so one iterative SCC pass decides it. No recursion, no allocation in the
hot loops.
"""
try:
    from posix import listdir
except ImportError:  # pragma: no cover - every CPython on Linux has posix
    from os import listdir


def feasible(v, head, to, nx, roots):
    """False when some strongly connected component holds a vertex and its negation.

    An iterative SCC walk (Pearce's one-array variant of Tarjan) over the
    implication graph, with the walk's own stack in three flat lists.
    """
    pre = [0] * v
    r = [0] * v
    seen = [0] * (v >> 1)
    stack = []
    sv = []
    se = []
    counter = 0
    sid = 0
    inf = v + 1
    for root in (roots if roots is not None else range(v)):
        if pre[root]:
            continue
        counter += 1
        pre[root] = r[root] = counter
        stack.append(root)
        x = root
        e = head[root]
        while True:
            if e >= 0:
                nxt = nx[e]
                w = to[e]
                pw = pre[w]
                if pw == 0:
                    counter += 1
                    pre[w] = r[w] = counter
                    stack.append(w)
                    sv.append(x)
                    se.append(nxt)
                    x = w
                    e = head[w]
                    continue
                if pw < r[x]:
                    r[x] = pw
                e = nxt
                continue
            rx = r[x]
            if rx == pre[x]:
                # x roots a component: x and its negation together mean UNSAT.
                sid += 1
                while 1:
                    w = stack.pop()
                    pre[w] = inf
                    b = w >> 1
                    if seen[b] == sid:
                        return False
                    seen[b] = sid
                    if w == x:
                        break
                r[x] = inf
                rx = inf
            if not sv:
                break
            x = sv.pop()
            e = se.pop()
            if rx < r[x]:
                r[x] = rx
    return True


def decide(data):
    """The batch's answers, one per formula, in the input's order."""
    vals = list(map(int, data.split()))
    total = vals[0]
    p = 1
    out = []
    for _ in range(total):
        n = vals[p]
        m = vals[p + 1]
        p += 2
        v = n + n
        head = [-1] * v
        cap = m + m
        to = [0] * cap
        nx = [0] * cap
        end = p + cap
        e = 0
        if cap < v:
            # Sparse: remembering which vertices carry an edge saves walking
            # the many that carry none.
            roots = []
            while p < end:
                a = vals[p]
                b = vals[p + 1]
                p += 2
                la = -a - a - 1 if a < 0 else a + a - 2
                lb = -b - b - 1 if b < 0 else b + b - 2
                x = la ^ 1
                y = lb ^ 1
                to[e] = lb
                nx[e] = head[x]
                if head[x] < 0:
                    roots.append(x)
                head[x] = e
                e += 1
                to[e] = la
                nx[e] = head[y]
                if head[y] < 0:
                    roots.append(y)
                head[y] = e
                e += 1
        else:
            roots = None
            while p < end:
                a = vals[p]
                b = vals[p + 1]
                p += 2
                la = -a - a - 1 if a < 0 else a + a - 2
                lb = -b - b - 1 if b < 0 else b + b - 2
                x = la ^ 1
                y = lb ^ 1
                to[e] = lb
                nx[e] = head[x]
                head[x] = e
                e += 1
                to[e] = la
                nx[e] = head[y]
                head[y] = e
                e += 1
        out.append(b"SAT" if feasible(v, head, to, nx, roots) else b"UNSAT")
    return b"\n".join(out) + b"\n"


def main():
    try:
        names = listdir("/input")
        src = "/input/"
        dst = "/output/"
    except OSError:
        names = listdir("in")
        src = "in/"
        dst = "out/"
    name = names[0]
    for candidate in names:
        if candidate.endswith(".in"):
            name = candidate
            break
    f = open(src + name, "rb")
    data = f.read()
    f.close()
    result = decide(data)
    f = open(dst + name[:-3] + ".out", "wb")
    f.write(result)
    f.close()


if __name__ == "__main__":
    main()
