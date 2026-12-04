"""Authenticate the public arrays and assemble den(Q) W^T Q W with integer arithmetic."""
import gzip
import hashlib
import json
import math
from zipfile import ZipFile

MEMBER = "legacy/public-export/evidence/global-wall-certificate-"
Q_GZ = "116f8e63a0c1686f9be732f10ba45317e011030a7fc27cb5a700f77ec9a16725"
Q_JSON = "c6badfeb788871465aad04dbcea99e2f91ee6bac4e9e8a9f094550ed5a49f0b7"
W_JSON = "7c39bc0cecc7682c301f54f16be3339f05523ca5e24eff9af25a48525b5fdcd1"


def require_hash(hexdigest, expected):
    if hexdigest != expected:
        raise ValueError("wrong evidence SHA-256")


def read_q(stream):
    # This authenticated format stores entries as the final member, flat JSON
    # arrays of six integers. Split at that format's array boundaries by the MB.
    digest = hashlib.sha256()
    first = stream.read(1 << 20)
    digest.update(first)
    head, marker, tail = first.partition(b'"entries":[')
    if not marker:
        raise ValueError("missing entries array")
    meta = json.loads(head + b'"entries":[]}')
    if (meta["field"], meta["basis"], meta["n"]) != ("Q(sqrt2,sqrt3)", ["1","sqrt2","sqrt3","sqrt6"], 441):
        raise ValueError("wrong field or dimension")
    den = int(meta["denominator"])
    if den <= 0:
        raise ValueError("nonpositive denominator")
    entries = []
    maximum = 0
    def append(token):
        nonlocal maximum
        r, c, *cs = json.loads(token)
        if len(cs) != 4 or not 0 <= r <= c < 441 or not any(cs):
            raise ValueError("invalid Q entry")
        entries.append((r, c, tuple(cs)))
        maximum = max(maximum, *(abs(x) for x in cs))
    while True:
        pieces = tail.split(b'],')
        for piece in pieces[:-1]:
            append(piece + b']')
        tail = pieces[-1]
        chunk = stream.read(1 << 20)
        if not chunk:
            break
        digest.update(chunk)
        tail += chunk
    require_hash(digest.hexdigest(), Q_JSON)
    if not tail.endswith(b']]}'):
        raise ValueError("bad terminal entry")
    append(tail[:-2])
    return den, entries, maximum


def load_inputs(archive):
    with ZipFile(archive) as source:
        witness = source.read(MEMBER + "psd-witness.json")
        require_hash(hashlib.sha256(witness).hexdigest(), W_JSON)
        w = json.loads(witness)["W"]["entries"]
        if len(w) != 441 or any(len(r) != 370 or any(type(x) is not int for x in r) for r in w):
            raise ValueError("wrong W shape or entries")
        qname = MEMBER + "Q-exact.json.gz"
        with source.open(qname) as raw:
            require_hash(hashlib.file_digest(raw, "sha256").hexdigest(), Q_GZ)
        with source.open(qname) as raw, gzip.GzipFile(fileobj=raw) as q:
            den, entries, max_q = read_q(q)
    return den, entries, max_q, w


def assemble(archive):
    den, entries, max_q, w = load_inputs(archive)
    n, size = len(w), len(w[0])
    dense_cols = list(zip(*w))
    wcols = [[(r, v) for r, v in enumerate(col) if v] for col in dense_cols]
    wbound = max(sum(abs(v) for _, v in col) for col in wcols)
    # Each component of W^T (den Q) W is bounded by max_q * max_j ||W[:,j]||_1^2.
    width = (max_q * wbound**2).bit_length() + 1
    half, mask = 1 << (width-1), (1 << width)-1
    rows = [{} for _ in range(n)]
    for r, c, cs in entries:
        if c in rows[r]:
            raise ValueError("duplicate Q entry")
        packed = sum(v << (k * width) for k, v in enumerate(cs))
        rows[r][c] = rows[c][r] = packed
    nnz = len(entries)
    del entries
    rows = [list(row.items()) for row in rows]
    upper = []
    for j, wj in enumerate(dense_cols):
        temp = [sum(p * wj[b] for b, p in qrow if wj[b]) for qrow in rows]
        col = []
        for wi in wcols[:j+1]:
            x = sum(temp[b] * v for b, v in wi)
            cs = []
            for _ in range(3):
                component = ((x + half) & mask) - half
                cs.append(component)
                x = (x - component) >> width
            if abs(x) >= half:
                raise ArithmeticError("packing bound exceeded")
            col.append(tuple(cs + [x]))
        upper.append(col)
    return den, upper, {"dimension":size, "Q_nnz_upper":nnz, "Q_max_component_bits":max_q.bit_length(),
                        "Q_den_bits":den.bit_length(), "W_max_column_l1":wbound, "packing_bits":width,
                        "W_nnz":sum(map(len,wcols))}


def analyze(s):
    n = len(s)
    edges = [set() for _ in range(n)]
    for j, col in enumerate(s):
        for i, x in enumerate(col[:j]):
            if any(x):
                edges[i].add(j)
                edges[j].add(i)
    blocks, seen = [], set()
    for i in range(n):
        if i in seen:
            continue
        block, todo = {i}, [i]
        while todo:
            for j in edges[todo.pop()]:
                if j not in block:
                    todo.append(j)
                    block.add(j)
        seen |= block
        blocks.append(len(block))
    content = 0
    for col in s:
        for x in col:
            content = math.gcd(content, *x)
    return {"S_nnz_upper":sum(any(x) for col in s for x in col),
            "S_component_bits_max":max(abs(t).bit_length() for col in s for x in col for t in x),
            "S_common_content_bits":content.bit_length(), "S_connected_block_sizes":sorted(blocks,reverse=True)}
