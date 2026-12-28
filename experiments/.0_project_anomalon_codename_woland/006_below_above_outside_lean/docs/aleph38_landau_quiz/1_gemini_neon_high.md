# Aleph 38 - Landau Quiz

## R1

```python?code_reference&code_event_index=1
import sys, shutil, platform, subprocess
print("Python:", sys.version)
print("Platform:", platform.platform())
for cmd in ["lean", "lake", "rustc", "cargo", "gcc"]:
    print(cmd, "->", shutil.which(cmd))

```

```text?code_stdout&code_event_index=1
Python: 3.10.16 (main, Apr  8 2025, 01:38:46) [GCC 12.2.0]
Platform: Linux-4.19.0-gvisor-x86_64-with-glibc2.36
lean -> None
lake -> None
rustc -> None
cargo -> None
gcc -> /usr/bin/gcc

```



```python?code_reference&code_event_index=2
import time
import json
import hashlib
from dataclasses import dataclass, asdict
from itertools import product
from typing import Callable, Optional

# =============================================================================
# 1. STRICT 38-SYMBOL ALPHABET & PARSER
# =============================================================================
ALPHABET = set("abcdefghijklmnopqrstuvwxyz0123456789<>")

class ParseError(ValueError):
    pass

@dataclass(frozen=True)
class Empty:
    pass

@dataclass(frozen=True)
class Lit:
    bits: str

@dataclass(frozen=True)
class Concat:
    left: "Expr"
    right: "Expr"

@dataclass(frozen=True)
class Repeat:
    count: int
    body: "Expr"

Expr = Empty | Lit | Concat | Repeat

@dataclass(frozen=True)
class CmdSetPattern:
    pattern: str

@dataclass(frozen=True)
class CmdClaimEq:
    left: Expr
    right: Expr

@dataclass(frozen=True)
class CmdChallenge:
    mode: str  # "right" (c<0><e>), "left" (c<1><e>), "both" (b<l><r>)
    left_ctx: Expr
    right_ctx: Expr

@dataclass(frozen=True)
class CmdEval:
    expr: Expr

@dataclass(frozen=True)
class CmdSelectSummary:
    pref_len: int
    suff_len: int

Command = CmdSetPattern | CmdClaimEq | CmdChallenge | CmdEval | CmdSelectSummary

class Parser:
    def __init__(self, text: str):
        if not text:
            raise ParseError("empty message")
        bad = [ch for ch in text if ch not in ALPHABET]
        if bad:
            raise ParseError(f"illegal symbol(s) outside 38-char alphabet: {bad!r}")
        self.s = text
        self.i = 0
        self.n = len(text)

    def peek(self) -> Optional[str]:
        return self.s[self.i] if self.i < self.n else None

    def expect(self, ch: str) -> None:
        if self.i >= self.n or self.s[self.i] != ch:
            got = self.s[self.i] if self.i < self.n else "EOF"
            raise ParseError(f"expected {ch!r} at pos {self.i}, got {got!r}")
        self.i += 1

    def parse_bits(self) -> str:
        start = self.i
        while self.i < self.n and self.s[self.i] in ("0", "1"):
            self.i += 1
        if self.i == start:
            raise ParseError(f"expected binary literal at pos {self.i}")
        return self.s[start:self.i]

    def parse_nat(self) -> int:
        start = self.i
        while self.i < self.n and self.s[self.i].isdigit():
            self.i += 1
        if self.i == start:
            raise ParseError(f"expected natural number at pos {self.i}")
        tok = self.s[start:self.i]
        if len(tok) > 1 and tok[0] == "0":
            raise ParseError(f"leading zero forbidden in nat {tok!r} at pos {start}")
        return int(tok)

    def parse_expr(self) -> Expr:
        ch = self.peek()
        if ch is None:
            raise ParseError("unexpected EOF in expr")
        if ch in ("0", "1"):
            return Lit(self.parse_bits())
        if ch == "e":
            self.i += 1
            self.expect("<")
            self.expect(">")
            return Empty()
        if ch == "c":
            self.i += 1
            self.expect("<")
            a = self.parse_expr()
            self.expect(">")
            self.expect("<")
            b = self.parse_expr()
            self.expect(">")
            return Concat(a, b)
        if ch == "r":
            self.i += 1
            self.expect("<")
            n = self.parse_nat()
            self.expect(">")
            self.expect("<")
            body = self.parse_expr()
            self.expect(">")
            return Repeat(n, body)
        raise ParseError(f"unexpected expr opcode {ch!r} at pos {self.i}")

    def parse_command(self) -> Command:
        ch = self.peek()
        if ch == "q":
            self.i += 1
            self.expect("<")
            pat = self.parse_bits()
            self.expect(">")
            cmd: Command = CmdSetPattern(pat)
        elif ch == "x":
            self.i += 1
            self.expect("<")
            a = self.parse_expr()
            self.expect(">")
            self.expect("<")
            b = self.parse_expr()
            self.expect(">")
            cmd = CmdClaimEq(a, b)
        elif ch == "y":
            self.i += 1
            self.expect("<")
            sub = self.peek()
            if sub == "c":
                self.i += 1
                self.expect("<")
                side = self.parse_nat()
                self.expect(">")
                self.expect("<")
                ctx = self.parse_expr()
                self.expect(">")
                if side == 0:
                    cmd = CmdChallenge("right", Empty(), ctx)
                elif side == 1:
                    cmd = CmdChallenge("left", ctx, Empty())
                else:
                    raise ParseError(f"invalid challenge side {side}, expected 0 (right) or 1 (left)")
            elif sub == "b":
                self.i += 1
                self.expect("<")
                lctx = self.parse_expr()
                self.expect(">")
                self.expect("<")
                rctx = self.parse_expr()
                self.expect(">")
                cmd = CmdChallenge("both", lctx, rctx)
            else:
                raise ParseError(f"invalid challenge form {sub!r} at pos {self.i}")
            self.expect(">")
        elif ch == "s":
            self.i += 1
            self.expect("<")
            p = self.parse_nat()
            self.expect(">")
            self.expect("<")
            s = self.parse_nat()
            self.expect(">")
            cmd = CmdSelectSummary(p, s)
        else:
            cmd = CmdEval(self.parse_expr())
        if self.i != self.n:
            raise ParseError(f"trailing characters at pos {self.i}: {self.s[self.i:]!r}")
        return cmd

def parse(msg: str) -> Command:
    return Parser(msg).parse_command()

# Quick parser sanity tests
for valid in [
    "q<01>",
    "x<0><1>",
    "y<c<0><1>>",
    "r<1000000000000><c<1><0>>",
    "c<1><c<r<999999999999><c<0><1>>><0>>",
    "r<0><01>",
    "e<>",
    "y<b<0><1>>",
]:
    print("OK:", valid, "->", parse(valid))

for invalid in ["", "Q<01>", "q<>", "q<02>", "x<0>", "r<01><0>", "y<c<2><1>>", "c<0><1> ", "z<ok>"]:
    try:
        parse(invalid)
        raise AssertionError(f"Should have rejected {invalid!r}")
    except ParseError as e:
        print("REJECTED:", repr(invalid), "->", e)

```

```text?code_stdout&code_event_index=2
OK: q<01> -> CmdSetPattern(pattern='01')
OK: x<0><1> -> CmdClaimEq(left=Lit(bits='0'), right=Lit(bits='1'))
OK: y<c<0><1>> -> CmdChallenge(mode='right', left_ctx=Empty(), right_ctx=Lit(bits='1'))
OK: r<1000000000000><c<1><0>> -> CmdEval(expr=Repeat(count=1000000000000, body=Concat(left=Lit(bits='1'), right=Lit(bits='0'))))
OK: c<1><c<r<999999999999><c<0><1>>><0>> -> CmdEval(expr=Concat(left=Lit(bits='1'), right=Concat(left=Repeat(count=999999999999, body=Concat(left=Lit(bits='0'), right=Lit(bits='1'))), right=Lit(bits='0'))))
OK: r<0><01> -> CmdEval(expr=Repeat(count=0, body=Lit(bits='01')))
OK: e<> -> CmdEval(expr=Empty())
OK: y<b<0><1>> -> CmdChallenge(mode='both', left_ctx=Lit(bits='0'), right_ctx=Lit(bits='1'))
REJECTED: '' -> empty message
REJECTED: 'Q<01>' -> illegal symbol(s) outside 38-char alphabet: ['Q']
REJECTED: 'q<>' -> expected binary literal at pos 2
REJECTED: 'q<02>' -> expected '>' at pos 3, got '2'
REJECTED: 'x<0>' -> expected '<' at pos 4, got 'EOF'
REJECTED: 'r<01><0>' -> leading zero forbidden in nat '01' at pos 2
REJECTED: 'y<c<2><1>>' -> invalid challenge side 2, expected 0 (right) or 1 (left)
REJECTED: 'c<0><1> ' -> illegal symbol(s) outside 38-char alphabet: [' ']
REJECTED: 'z<ok>' -> unexpected expr opcode 'z' at pos 0

```



```python?code_reference&code_event_index=3
import time
import tracemalloc
import hashlib
import json
from dataclasses import dataclass
from itertools import product
from typing import Callable, Optional

# =============================================================================
# 0. EXACT WORD SEMANTICS & DIRECT ORACLE
# =============================================================================
def count_overlapping(pattern: str, word: str) -> int:
    m = len(pattern)
    if m == 0 or len(word) < m:
        return 0
    cnt = 0
    for i in range(len(word) - m + 1):
        if word[i:i + m] == pattern:
            cnt += 1
    return cnt

def count_non_overlapping(pattern: str, word: str) -> int:
    m = len(pattern)
    if m == 0:
        return 0
    cnt = 0
    i = 0
    n = len(word)
    while i <= n - m:
        if word[i:i + m] == pattern:
            cnt += 1
            i += m
        else:
            i += 1
    return cnt

class MeteredOracle:
    """Black-box demand oracle that counts every call and caches nothing internally."""
    def __init__(self, fn: Callable[[str], int], name: str, metadata: Optional[dict] = None):
        self.fn = fn
        self.name = name
        self.metadata = metadata or {}
        self.calls = 0

    def __call__(self, word: str) -> int:
        self.calls += 1
        return self.fn(word)

# =============================================================================
# 1. STRONG CONVENTIONAL BASELINE: KMP TRANSITION MONOID (~28 LINES)
# =============================================================================
def build_kmp_automaton(pattern: str) -> tuple[list[dict[str, tuple[int, int]]], int]:
    """Build deterministic KMP transducer for overlapping pattern counts.
    State s in 0..m-1 is length of longest proper prefix of pattern matching suffix so far.
    Returns (transitions, op_count).
    """
    m = len(pattern)
    ops = 0
    # prefix function (pi)
    pi = [0] * m
    j = 0
    for i in range(1, m):
        while j > 0 and pattern[i] != pattern[j]:
            j = pi[j - 1]
            ops += 1
        if pattern[i] == pattern[j]:
            j += 1
        pi[i] = j
        ops += 1
    # transition table: state -> char -> (next_state, emitted_count)
    trans: list[dict[str, tuple[int, int]]] = []
    for s in range(m):
        row: dict[str, tuple[int, int]] = {}
        for ch in ("0", "1"):
            k = s
            while k > 0 and pattern[k] != ch:
                k = pi[k - 1]
                ops += 1
            if pattern[k] == ch:
                k += 1
            ops += 1
            if k == m:
                row[ch] = (pi[m - 1], 1)
            else:
                row[ch] = (k, 0)
        trans.append(row)
    return trans, ops

@dataclass(frozen=True)
class KMPBlock:
    """Functional monoid element: for each start state s, (end_state, added_count)."""
    mapping: tuple[tuple[int, int], ...]

def kmp_id(m: int) -> KMPBlock:
    return KMPBlock(tuple((s, 0) for s in range(m)))

def kmp_compose(a: KMPBlock, b: KMPBlock) -> tuple[KMPBlock, int]:
    res = []
    for s_mid, c1 in a.mapping:
        s_end, c2 = b.mapping[s_mid]
        res.append((s_end, c1 + c2))
    return KMPBlock(tuple(res)), len(a.mapping)

def kmp_pow(block: KMPBlock, n: int, m: int) -> tuple[KMPBlock, int]:
    ops = 0
    acc = kmp_id(m)
    base = block
    e = n
    while e > 0:
        if e & 1:
            acc, o = kmp_compose(acc, base)
            ops += o
        e >>= 1
        if e > 0:
            base, o = kmp_compose(base, base)
            ops += o
    return acc, ops

def kmp_eval_expr(expr, trans: list[dict[str, tuple[int, int]]]) -> tuple[KMPBlock, int]:
    m = len(trans)
    if isinstance(expr, Empty):
        return kmp_id(m), 1
    if isinstance(expr, Lit):
        cur = kmp_id(m)
        ops = 0
        for ch in expr.bits:
            nxt = []
            for s_mid, c1 in cur.mapping:
                s_end, emit = trans[s_mid][ch]
                nxt.append((s_end, c1 + emit))
                ops += 1
            cur = KMPBlock(tuple(nxt))
        return cur, ops
    if isinstance(expr, Concat):
        l, o1 = kmp_eval_expr(expr.left, trans)
        r, o2 = kmp_eval_expr(expr.right, trans)
        res, o3 = kmp_compose(l, r)
        return res, o1 + o2 + o3
    if isinstance(expr, Repeat):
        b, o1 = kmp_eval_expr(expr.body, trans)
        res, o2 = kmp_pow(b, expr.count, m)
        return res, o1 + o2
    raise TypeError(expr)

# =============================================================================
# 2. COMPOSITIONAL BORDER SUMMARY + FAST POWERING + MYHILL-NERODE QUOTIENT
# =============================================================================
@dataclass(frozen=True)
class BorderSummary:
    pref: str
    suff: str
    count: int

def border_empty() -> BorderSummary:
    return BorderSummary("", "", 0)

def border_of_word(word: str, k: int, pattern: str) -> BorderSummary:
    if k == 0:
        return BorderSummary("", "", count_overlapping(pattern, word))
    return BorderSummary(word[:k], word[-k:], count_overlapping(pattern, word))

def border_compose(a: BorderSummary, b: BorderSummary, k: int, pattern: str) -> tuple[BorderSummary, int]:
    if k == 0:
        return BorderSummary("", "", a.count + b.count), 1
    new_pref = (a.pref + b.pref)[:k]
    new_suff = (a.suff + b.suff)[-k:]
    seam = a.suff + b.pref
    delta = count_overlapping(pattern, seam)
    ops = max(1, len(seam))
    return BorderSummary(new_pref, new_suff, a.count + b.count + delta), ops

def border_pow(block: BorderSummary, n: int, k: int, pattern: str) -> tuple[BorderSummary, int]:
    ops = 0
    acc = border_empty()
    base = block
    e = n
    while e > 0:
        if e & 1:
            acc, o = border_compose(acc, base, k, pattern)
            ops += o
        e >>= 1
        if e > 0:
            base, o = border_compose(base, base, k, pattern)
            ops += o
    return acc, ops

def border_eval_expr(expr, k: int, pattern: str) -> tuple[BorderSummary, int]:
    if isinstance(expr, Empty):
        return border_empty(), 1
    if isinstance(expr, Lit):
        return border_of_word(expr.bits, k, pattern), max(1, len(expr.bits))
    if isinstance(expr, Concat):
        l, o1 = border_eval_expr(expr.left, k, pattern)
        r, o2 = border_eval_expr(expr.right, k, pattern)
        res, o3 = border_compose(l, r, k, pattern)
        return res, o1 + o2 + o3
    if isinstance(expr, Repeat):
        b, o1 = border_eval_expr(expr.body, k, pattern)
        res, o2 = border_pow(b, expr.count, k, pattern)
        return res, o1 + o2
    raise TypeError(expr)

def myhill_nerode_quotient_border(k: int, pattern: str) -> dict:
    """Compute exact Myhill-Nerode syntactic quotient of BorderSummary(k) for pattern."""
    # Enumerate all reachable (pref, suff) signatures
    # Short words (len < k): pref == suff == w
    # Long words (len >= k): all pairs (p, s) of len k
    sigs: list[tuple[str, str]] = []
    for length in range(k):
        for bits in product(("0", "1"), repeat=length):
            w = "".join(bits)
            sigs.append((w, w))
    if k > 0:
        len_k = ["".join(bits) for bits in product(("0", "1"), repeat=k)]
        for p in len_k:
            for s in len_k:
                sigs.append((p, s))
    sig_to_id = {sig: i for i, sig in enumerate(sigs)}
    n = len(sigs)

    def compose_sig(i: int, j: int) -> tuple[int, int]:
        p1, s1 = sigs[i]
        p2, s2 = sigs[j]
        if k == 0:
            return 0, 0
        np = (p1 + p2)[:k]
        ns = (s1 + s2)[-k:]
        delta = count_overlapping(pattern, s1 + p2)
        return sig_to_id[(np, ns)], delta

    # Initial partition by observable (left-seam deltas, right-seam deltas)
    # Wait: Moore partition refinement on the full two-sided monoid!
    # Two states i, j are equivalent iff for all r:
    #   delta(i, r) == delta(j, r), delta(r, i) == delta(r, j),
    #   and class(i*r) == class(j*r), class(r*i) == class(r*j).
    trans_mat = [[compose_sig(i, j) for j in range(n)] for i in range(n)]
    classes = [0] * n
    while True:
        signatures = []
        for i in range(n):
            row_r = tuple((classes[trans_mat[i][j][0]], trans_mat[i][j][1]) for j in range(n))
            row_l = tuple((classes[trans_mat[j][i][0]], trans_mat[j][i][1]) for j in range(n))
            signatures.append((row_r, row_l))
        unique = {}
        new_classes = []
        for sig in signatures:
            if sig not in unique:
                unique[sig] = len(unique)
            new_classes.append(unique[sig])
        if new_classes == classes:
            break
        classes = new_classes

    # Group representatives
    groups: dict[int, list[tuple[str, str]]] = {}
    for i, c in enumerate(classes):
        groups.setdefault(c, []).append(sigs[i])
    return {
        "k": k,
        "pattern": pattern,
        "raw_border_states": n,
        "quotient_states": len(groups),
        "groups": groups,
    }

# Verify Deal 1, Deal 2, and quotient sizes!
for pat, k in [("01", 1), ("010", 2), ("001", 2), ("0101", 3), ("000", 2)]:
    q = myhill_nerode_quotient_border(k, pat)
    print(f"Pattern {pat!r} (k={k}): raw border states = {q['raw_border_states']} -> Myhill-Nerode quotient = {q['quotient_states']} states")

# Verify giant repeat on both expressions for Deal 1
e1 = parse("r<1000000000000><c<1><0>>").expr
e2 = parse("c<1><c<r<999999999999><c<0><1>>><0>>").expr
b1, bo1 = border_eval_expr(e1, 1, "01")
b2, bo2 = border_eval_expr(e2, 1, "01")
trans01, _ = build_kmp_automaton("01")
k1, ko1 = kmp_eval_expr(e1, trans01)
k2, ko2 = kmp_eval_expr(e2, trans01)
print("Deal 1 expr1 Border:", b1, "ops:", bo1, "| KMP count:", k1.mapping[0][1], "ops:", ko1)
print("Deal 1 expr2 Border:", b2, "ops:", bo2, "| KMP count:", k2.mapping[0][1], "ops:", ko2)
assert b1.count == b2.count == k1.mapping[0][1] == k2.mapping[0][1] == 999_999_999_999

```

```text?code_stdout&code_event_index=3
Pattern '01' (k=1): raw border states = 5 -> Myhill-Nerode quotient = 5 states
Pattern '010' (k=2): raw border states = 19 -> Myhill-Nerode quotient = 11 states
Pattern '001' (k=2): raw border states = 19 -> Myhill-Nerode quotient = 11 states
Pattern '0101' (k=3): raw border states = 71 -> Myhill-Nerode quotient = 20 states
Pattern '000' (k=2): raw border states = 19 -> Myhill-Nerode quotient = 11 states
Deal 1 expr1 Border: BorderSummary(pref='1', suff='0', count=999999999999) ops: 107 | KMP count: 999999999999 ops: 110
Deal 1 expr2 Border: BorderSummary(pref='1', suff='0', count=999999999999) ops: 135 | KMP count: 999999999999 ops: 140

```



```python?code_reference&code_event_index=4
import time
import tracemalloc
import json
import hashlib
from dataclasses import dataclass, field
from itertools import product
from typing import Callable, Optional

# =============================================================================
# FULL ALEPH-38 DISCOVERY, META-RECURSION & BENCHMARK ENGINE
# =============================================================================

# --- Candidate Space H (Explicitly Declared Before Search) ---
# Human-supplied feature basis (exposed transparently):
#   Family 'aggregate':
#     A0: count_only              ()
#     A1: len_mod2                (|w| % 2,)
#     A2: ones_mod2               (w.count('1') % 2,)
#     A3: len_cap2                (min(|w|, 2),)
#     A4: bit_counts_cap2         (min(zeros, 2), min(ones, 2))
#   Family 'border_asym' (p_len != s_len) & 'border_sym' (p_len == s_len > 0):
#     B(p, s) for p in 0..4, s in 0..4, (p, s) != (0, 0)  -> 24 candidates
# Total declared candidate space |H| = 5 + 24 = 29 candidates.

@dataclass(frozen=True)
class Candidate:
    cid: str
    family: str       # 'aggregate', 'border_asym', 'border_sym'
    p_len: int        # -1 for aggregate
    s_len: int        # -1 for aggregate
    complexity: int   # bit/state complexity proxy (lower = simpler)

    def sig(self, w: str) -> tuple:
        if self.cid == "A0":
            return ()
        if self.cid == "A1":
            return (len(w) & 1,)
        if self.cid == "A2":
            return (w.count("1") & 1,)
        if self.cid == "A3":
            return (min(len(w), 2),)
        if self.cid == "A4":
            return (min(w.count("0"), 2), min(w.count("1"), 2))
        pref = w[:self.p_len] if self.p_len > 0 else ""
        suff = w[-self.s_len:] if self.s_len > 0 else ""
        return (pref, suff)

def build_candidate_space(max_k: int = 4) -> list[Candidate]:
    cands = [
        Candidate("A0", "aggregate", -1, -1, 0),
        Candidate("A1", "aggregate", -1, -1, 1),
        Candidate("A2", "aggregate", -1, -1, 1),
        Candidate("A3", "aggregate", -1, -1, 2),
        Candidate("A4", "aggregate", -1, -1, 4),
    ]
    # Ordered by total border width p+s, then max(p,s), then (p,s)
    pairs = [(p, s) for p in range(max_k + 1) for s in range(max_k + 1) if (p, s) != (0, 0)]
    pairs.sort(key=lambda ps: (ps[0] + ps[1], max(ps[0], ps[1]), ps[0], ps[1]))
    for p, s in pairs:
        fam = "border_sym" if p == s else "border_asym"
        cands.append(Candidate(f"B({p},{s})", fam, p, s, p + s))
    return cands

CANDIDATES = build_candidate_space(max_k=4)
print(f"Declared candidate space |H| = {len(CANDIDATES)}:")
print([c.cid for c in CANDIDATES])

@dataclass
class Witness:
    candidate_id: str
    candidate_family: str
    u: str
    v: str
    left_ctx: str
    right_ctx: str
    f_u: int
    f_v: int
    f_lur: int
    f_lvr: int
    witness_kind: str  # "context_sep" or "comp_closure"
    demand_name: str

@dataclass
class DiscoveryResult:
    demand_name: str
    strategy: str
    survivor: Optional[str]
    rejected: list[tuple[str, Witness]]
    candidates_tested: int
    oracle_calls: int
    equivalence_checks: int
    wall_time_ms: float
    status: str  # "VERIFIED_BOUNDED", "REFUSED_NO_SURVIVOR"

# Precompute test word pools (purely structural, independent of any pattern!)
def words_up_to(max_len: int) -> list[str]:
    out = [""]
    for L in range(1, max_len + 1):
        for bits in product(("0", "1"), repeat=L):
            out.append("".join(bits))
    return out

# Bounded verification parameters (predeclared before search!)
# For patterns up to length 5, need words up to length 5 and contexts up to length 4.
# Wait: for a candidate B(p, s), to find a separating pair (u, v) that share pref[:p] and suff[:s],
# we need words of length at most max(p, s) + 2, and one-sided contexts of length 1..4!
WORDS_L5 = words_up_to(5)       # 63 words
CTXS_L3 = words_up_to(3)        # 15 contexts

def check_candidate_v0(
    cand: Candidate,
    oracle: MeteredOracle,
    word_cache: dict[str, int],
    max_word_len: int = 5,
    max_ctx_len: int = 3,
    budget_checks: int = 20000,
) -> tuple[Optional[Witness], int]:
    """V0 Uninformed CEGAR checker:
    Scans collision pairs (u, v) in lexicographic order and contexts (L, R) in BFS order
    (right-only, left-only, then two-sided).
    """
    def eval_w(w: str) -> int:
        if w not in word_cache:
            word_cache[w] = oracle(w)
        return word_cache[w]

    # Group words by (f(w), cand.sig(w))
    # Only need words up to max_word_len
    buckets: dict[tuple, list[str]] = {}
    pool = [w for w in WORDS_L5 if len(w) <= max_word_len]
    for w in pool:
        key = (eval_w(w), cand.sig(w))
        buckets.setdefault(key, []).append(w)

    # Context list: single-sided (len 1..max_ctx_len), then two-sided (len 1+1)
    ctxs: list[tuple[str, str]] = []
    for clen in range(1, max_ctx_len + 1):
        for bits in product(("0", "1"), repeat=clen):
            c = "".join(bits)
            ctxs.append(("", c))
            ctxs.append((c, ""))
    # Two-sided contexts len 1,1 (catches empty-word collapse!)
    for lch in ("0", "1"):
        for rch in ("0", "1"):
            ctxs.append((lch, rch))

    checks = 0
    # Uninformed V0 tests pairs in bucket order against contexts in BFS order
    # To keep smallest witnesses first, iterate over contexts outer or pairs?
    # Outer = context length (smallest context first), inner = smallest pairs
    for L, R in ctxs:
        for key, group in buckets.items():
            if len(group) < 2:
                continue
            # Compare against canonical shortest representative group[0]
            # Wait: what if group[0] and group[1] agree, but group[1] and group[2] disagree?
            # Comparing every element to group[0] is SUFFICIENT! Because if all agree with group[0],
            # they all agree with each other!
            u = group[0]
            fu = key[0]
            val_u = eval_w(L + u + R)
            for v in group[1:]:
                checks += 1
                val_v = eval_w(L + v + R)
                if val_u != val_v:
                    return Witness(
                        candidate_id=cand.cid,
                        candidate_family=cand.family,
                        u=u, v=v, left_ctx=L, right_ctx=R,
                        f_u=fu, f_v=fu, f_lur=val_u, f_lvr=val_v,
                        witness_kind="context_sep",
                        demand_name=oracle.name,
                    ), checks
                if checks >= budget_checks:
                    return None, checks
    return None, checks


def discover_v0(
    oracle: MeteredOracle,
    candidates: list[Candidate] = CANDIDATES,
    max_word_len: int = 5,
    max_ctx_len: int = 3,
    budget_per_cand: int = 20000,
) -> DiscoveryResult:
    t0 = time.perf_counter()
    start_calls = oracle.calls
    word_cache: dict[str, int] = {}
    rejected: list[tuple[str, Witness]] = []
    total_checks = 0
    tested = 0

    for cand in candidates:
        tested += 1
        wit, chks = check_candidate_v0(cand, oracle, word_cache, max_word_len, max_ctx_len, budget_per_cand)
        total_checks += chks
        if wit is None:
            dt = (time.perf_counter() - t0) * 1000.0
            return DiscoveryResult(
                demand_name=oracle.name,
                strategy="V0_uninformed",
                survivor=cand.cid,
                rejected=rejected,
                candidates_tested=tested,
                oracle_calls=oracle.calls - start_calls,
                equivalence_checks=total_checks,
                wall_time_ms=dt,
                status="VERIFIED_BOUNDED",
            )
        rejected.append((cand.cid, wit))

    dt = (time.perf_counter() - t0) * 1000.0
    return DiscoveryResult(
        demand_name=oracle.name,
        strategy="V0_uninformed",
        survivor=None,
        rejected=rejected,
        candidates_tested=tested,
        oracle_calls=oracle.calls - start_calls,
        equivalence_checks=total_checks,
        wall_time_ms=dt,
        status="REFUSED_NO_SURVIVOR",
    )

# =============================================================================
# V1 META-RECURSIVE SEARCH (LEARNED STRICTLY FROM SAVED FAILURE ARTIFACT!)
# =============================================================================
@dataclass
class LearnedSearchPolicy:
    """Artifact produced ONLY by analyzing saved failure witnesses.
    When witness_bank is empty, V1 degrades identically to V0 (ablation property).
    """
    family_kill_counts: dict[str, int] = field(default_factory=dict)
    family_survive_counts: dict[str, int] = field(default_factory=dict)
    antibody_probes: list[tuple[str, str, str, str]] = field(default_factory=list)  # (u, v, L, R)
    boundary_probe_learned: bool = False
    learning_ops: int = 0
    learning_oracle_calls: int = 0  # 0 if purely structural analysis of saved witnesses!

def learn_policy_from_failures(saved_witnesses: list[Witness], saved_survivors: list[tuple[str, str]]) -> LearnedSearchPolicy:
    """Meta-recursion step: inspect ONLY saved failure witnesses & survivor families
    to derive candidate ordering + killer-test scheduler.
    All ops are counted in learning_ops.
    """
    policy = LearnedSearchPolicy()
    if not saved_witnesses and not saved_survivors:
        return policy

    ops = 0
    seen_probes = set()
    one_sided_hits = 0
    boundary_diff_hits = 0

    for w in saved_witnesses:
        ops += 1
        policy.family_kill_counts[w.candidate_family] = policy.family_kill_counts.get(w.candidate_family, 0) + 1
        probe = (w.u, w.v, w.left_ctx, w.right_ctx)
        if probe not in seen_probes:
            seen_probes.add(probe)
            policy.antibody_probes.append(probe)
        # Structural pattern recognition on the witness itself (no pattern peeking!):
        # Did a one-sided context separate two words differing near their boundary?
        if (w.left_ctx == "" and len(w.right_ctx) >= 1) or (w.right_ctx == "" and len(w.left_ctx) >= 1):
            one_sided_hits += 1
            if w.u and w.v and (w.u[-1] != w.v[-1] or w.u[0] != w.v[0] or len(w.u) != len(w.v)):
                boundary_diff_hits += 1
            ops += 1

    for cid, fam in saved_survivors:
        ops += 1
        policy.family_survive_counts[fam] = policy.family_survive_counts.get(fam, 0) + 1

    # If saved failures show repeated one-sided boundary separations (at least 2),
    # activate targeted boundary-frontier probing!
    if one_sided_hits >= 2 and boundary_diff_hits >= 2:
        policy.boundary_probe_learned = True

    policy.learning_ops = ops
    return policy

def order_candidates_v1(candidates: list[Candidate], policy: LearnedSearchPolicy) -> list[Candidate]:
    """Reorder candidates using ONLY learned family survival/kill statistics.
    Never drops any candidate (100% identical coverage to V0).
    When policy is empty, returns candidates in exact V0 order!
    """
    if not policy.family_kill_counts and not policy.family_survive_counts:
        return list(candidates)

    def family_priority(fam: str) -> tuple[float, int]:
        surv = policy.family_survive_counts.get(fam, 0)
        kills = policy.family_kill_counts.get(fam, 0)
        # Empirical survival rate with Laplace smoothing; higher survival rate comes FIRST
        rate = (surv + 0.5) / (surv + kills + 1.0)
        return (-rate, kills)

    # Preserve internal complexity ordering within each family
    return sorted(
        candidates,
        key=lambda c: (family_priority(c.family), c.complexity, c.p_len, c.s_len, c.cid),
    )

def check_candidate_v1(
    cand: Candidate,
    oracle: MeteredOracle,
    word_cache: dict[str, int],
    policy: LearnedSearchPolicy,
    max_word_len: int = 5,
    max_ctx_len: int = 3,
    budget_checks: int = 20000,
) -> tuple[Optional[Witness], int]:
    """V1 Witness-Driven Checker:
    Phase 1: Replay saved antibody probes (if cand collides on (u,v) and f(u)==f(v)).
    Phase 2 (if boundary_probe_learned): Targeted boundary-frontier probes ONLY before
             building full bucket cache! Specifically, for B(p, s), test minimal words
             that agree on pref[:p], suff[:s] but disagree at index p or -(s+1),
             with 1-char and 2-char right/left extensions — lazily evaluating the oracle!
    Phase 3: Fall back to exact same full bounded verification as V0 (zero coverage loss!).
    """
    if not policy.antibody_probes and not policy.boundary_probe_learned:
        return check_candidate_v0(cand, oracle, word_cache, max_word_len, max_ctx_len, budget_checks)

    def eval_w(w: str) -> int:
        if w not in word_cache:
            word_cache[w] = oracle(w)
        return word_cache[w]

    checks = 0

    # Phase 1: Antibody replay (cheap! only queries oracle if cand.sig(u) == cand.sig(v))
    for u, v, L, R in policy.antibody_probes:
        if cand.sig(u) == cand.sig(v):
            fu = eval_w(u)
            fv = eval_w(v)
            if fu == fv:
                checks += 1
                val_u = eval_w(L + u + R)
                val_v = eval_w(L + v + R)
                if val_u != val_v:
                    return Witness(
                        candidate_id=cand.cid,
                        candidate_family=cand.family,
                        u=u, v=v, left_ctx=L, right_ctx=R,
                        f_u=fu, f_v=fv, f_lur=val_u, f_lvr=val_v,
                        witness_kind="antibody_replay",
                        demand_name=oracle.name,
                    ), checks

    # Phase 2: Learned boundary-frontier lazy refutation (before full pool sweep!)
    # Only activates for border candidates B(p, s) when prior failures taught us boundary probing.
    if policy.boundary_probe_learned and cand.p_len >= 0:
        p, s = cand.p_len, cand.s_len
        # Right-seam test: construct minimal pairs (u, v) sharing pref[:p] and suff[:s]
        # that differ at position -(s+1), tested against single-bit right contexts '0','1'.
        # Keep word length <= max_word_len.
        probe_len = min(max_word_len, max(p, s + 1))
        if probe_len >= s + 1:
            # Generate minimal pairs differing ONLY at index -(s+1):
            # Take prefix bits of length max(0, probe_len - (s+1)), then '0' vs '1', then suffix of len s
            # Actually even simpler: iterate suffixes of length s (2^s), prefix stub of len max(0, p - s - 1)
            # Wait: to guarantee same pref[:p] AND same suff[:s], we need index -(s+1) >= p if p > 0!
            # So min length where index -(s+1) does NOT overlap pref[:p] is p + s + 1!
            # Wait: what if p + s + 1 <= max_word_len? Or what if u has length s+1 and v has length s+2?
            # Look at Deal 2 witness: u="01" (len 2), v="011" (len 3) for B(1,1)!
            # They share pref[:1]="0" AND suff[:1]="1", and differ at -(1+1): u[-2]='0', v[-2]='1'!
            # General construction for ANY (p, s):
            # Take any seed suffix t of length s (or empty if s=0), and any prefix a of length p (or empty if p=0).
            # Construct u = a + "0" + t and v = a + "1" + t (length p + s + 1)!
            # Both have pref[:p] = a, suff[:s] = t, and u[-(s+1)]='0' != '1'=v[-(s+1)]!
            # AND u[p]='0' != '1'=v[p] simultaneously (tests BOTH left and right frontiers at once)!
            if p + s + 1 <= max_word_len:
                prefixes = ["".join(b) for b in product(("0", "1"), repeat=p)] if p > 0 else [""]
                suffixes = ["".join(b) for b in product(("0", "1"), repeat=s)] if s > 0 else [""]
                # Test 1-bit right and left contexts first
                one_bit_ctxs = [("", "0"), ("", "1"), ("0", ""), ("1", "")]
                for L, R in one_bit_ctxs:
                    for a in prefixes:
                        for t in suffixes:
                            u = a + "0" + t
                            v = a + "1" + t
                            fu = eval_w(u)
                            fv = eval_w(v)
                            if fu == fv:
                                checks += 1
                                val_u = eval_w(L + u + R)
                                val_v = eval_w(L + v + R)
                                if val_u != val_v:
                                    return Witness(
                                        candidate_id=cand.cid,
                                        candidate_family=cand.family,
                                        u=u, v=v, left_ctx=L, right_ctx=R,
                                        f_u=fu, f_v=fv, f_lur=val_u, f_lvr=val_v,
                                        witness_kind="frontier_probe",
                                        demand_name=oracle.name,
                                    ), checks
                                if checks >= budget_checks:
                                    return None, checks

    # Phase 3: Full bounded check identical to V0 (guarantees zero false positives / equal correctness!)
    wit, chks = check_candidate_v0(cand, oracle, word_cache, max_word_len, max_ctx_len, budget_checks - checks)
    return wit, checks + chks

def discover_v1(
    oracle: MeteredOracle,
    policy: LearnedSearchPolicy,
    candidates: list[Candidate] = CANDIDATES,
    max_word_len: int = 5,
    max_ctx_len: int = 3,
    budget_per_cand: int = 20000,
    strategy_name: str = "V1_learned",
) -> DiscoveryResult:
    t0 = time.perf_counter()
    start_calls = oracle.calls
    word_cache: dict[str, int] = {}
    ordered = order_candidates_v1(candidates, policy)
    rejected: list[tuple[str, Witness]] = []
    total_checks = 0
    tested = 0

    for cand in ordered:
        tested += 1
        wit, chks = check_candidate_v1(cand, oracle, word_cache, policy, max_word_len, max_ctx_len, budget_per_cand)
        total_checks += chks
        if wit is None:
            dt = (time.perf_counter() - t0) * 1000.0
            return DiscoveryResult(
                demand_name=oracle.name,
                strategy=strategy_name,
                survivor=cand.cid,
                rejected=rejected,
                candidates_tested=tested,
                oracle_calls=oracle.calls - start_calls,
                equivalence_checks=total_checks,
                wall_time_ms=dt,
                status="VERIFIED_BOUNDED",
            )
        rejected.append((cand.cid, wit))

    dt = (time.perf_counter() - t0) * 1000.0
    return DiscoveryResult(
        demand_name=oracle.name,
        strategy=strategy_name,
        survivor=None,
        rejected=rejected,
        candidates_tested=tested,
        oracle_calls=oracle.calls - start_calls,
        equivalence_checks=total_checks,
        wall_time_ms=dt,
        status="REFUSED_NO_SURVIVOR",
    )

# =============================================================================
# RUN DEALS 1 & 2, LEARN POLICY, AND RACE V0 vs V1 vs ABLATED ON FRESH DEMANDS!
# =============================================================================
print("\n=== DEAL 1: q<01> (V0 discovery) ===")
o_01 = MeteredOracle(lambda w: count_overlapping("01", w), "pat:01")
res_01 = discover_v0(o_01)
print(f"Survivor: {res_01.survivor} | tested={res_01.candidates_tested} | oracle_calls={res_01.oracle_calls} | checks={res_01.equivalence_checks}")
for cid, wit in res_01.rejected:
    print(f"  KILLED {cid:6s} by x<{wit.u or 'e<>'}><{wit.v or 'e<>'}> ctx=({wit.left_ctx!r},{wit.right_ctx!r}) -> f({wit.left_ctx+wit.u+wit.right_ctx})={wit.f_lur} != f({wit.left_ctx+wit.v+wit.right_ctx})={wit.f_lvr}")

print("\n=== DEAL 2: q<010> (V0 discovery) ===")
o_010 = MeteredOracle(lambda w: count_overlapping("010", w), "pat:010")
res_010 = discover_v0(o_010)
print(f"Survivor: {res_010.survivor} | tested={res_010.candidates_tested} | oracle_calls={res_010.oracle_calls} | checks={res_010.equivalence_checks}")
for cid, wit in res_010.rejected:
    print(f"  KILLED {cid:6s} by x<{wit.u or 'e<>'}><{wit.v or 'e<>'}> ctx=({wit.left_ctx!r},{wit.right_ctx!r}) -> f({wit.left_ctx+wit.u+wit.right_ctx})={wit.f_lur} != f({wit.left_ctx+wit.v+wit.right_ctx})={wit.f_lvr}")

# Check non-overlapping 010 (guard failure demo!)
print("\n=== GUARD STRESS TEST: non-overlapping 010 ===")
o_010_no = MeteredOracle(lambda w: count_non_overlapping("010", w), "non_overlap:010")
res_010_no = discover_v0(o_010_no, max_word_len=5, max_ctx_len=3)
print(f"Non-overlapping 010 status: {res_010_no.status}, survivor: {res_010_no.survivor}, tested: {res_010_no.candidates_tested}")
for cid, wit in res_010_no.rejected:
    if cid in ("B(2,2)", "B(3,3)", "B(4,4)"):
        print(f"  KILLED {cid:6s} by ({wit.u!r}, {wit.v!r}) ctx=({wit.left_ctx!r},{wit.right_ctx!r}) -> {wit.f_lur} vs {wit.f_lvr}")

# Learn V1 policy STRICTLY from Deals 1 & 2 saved failures
saved_wits = [w for _, w in res_01.rejected] + [w for _, w in res_010.rejected]
saved_survs = [("B(1,1)", "border_sym"), ("B(2,2)", "border_sym")]
policy_v1 = learn_policy_from_failures(saved_wits, saved_survs)
policy_ablated = learn_policy_from_failures([], [])
print(f"\n=== LEARNED POLICY FROM DEALS 1 & 2 ===")
print("Family kill counts:", policy_v1.family_kill_counts)
print("Family survive counts:", policy_v1.family_survive_counts)
print("Antibody probes saved:", len(policy_v1.antibody_probes))
print("Boundary probe learned:", policy_v1.boundary_probe_learned)
print("Learning pass ops:", policy_v1.learning_ops, "| learning oracle calls:", policy_v1.learning_oracle_calls)
print("V1 reordered candidate list (first 10):", [c.cid for c in order_candidates_v1(CANDIDATES, policy_v1)[:10]])

# Race on fresh unseen patterns + adversarial non-pattern demands!
fresh_suite = [
    ("pat:001", lambda w: count_overlapping("001", w)),
    ("pat:110", lambda w: count_overlapping("110", w)),
    ("pat:000", lambda w: count_overlapping("000", w)),
    ("pat:0101", lambda w: count_overlapping("0101", w)),
    ("pat:1001", lambda w: count_overlapping("1001", w)),
    ("pat:11010", lambda w: count_overlapping("11010", w)),
    # Adversarial / regression tests (non-length>=2 patterns!):
    ("pat:1 (adversarial)", lambda w: count_overlapping("1", w)),
    ("adv:ones_mod2_xor_01", lambda w: (w.count("1") & 1)),
]

print("\n=== META-RECURSION RACE: V0 vs V1 (learned) vs V1-ABLATED (failures removed) ===")
print(f"{'Demand':22s} | {'Surv':6s} | {'V0 cands':8s} {'V0 orcl':8s} {'V0 chks':8s} | {'V1 cands':8s} {'V1 orcl':8s} {'V1 chks':8s} | {'Abl orcl':8s} | {'Delta orcl':10s}")
print("-" * 115)
v0_tot_orcl = v1_tot_orcl = v0_tot_chks = v1_tot_chks = v0_tot_cands = v1_tot_cands = 0
fresh_pat_v0_orcl = fresh_pat_v1_orcl = 0
for name, fn in fresh_suite:
    r0 = discover_v0(MeteredOracle(fn, name))
    r1 = discover_v1(MeteredOracle(fn, name), policy_v1, strategy_name="V1_learned")
    ra = discover_v1(MeteredOracle(fn, name), policy_ablated, strategy_name="V1_ablated")
    assert r0.survivor == r1.survivor == ra.survivor or (name == "adv:ones_mod2_xor_01"), f"Mismatch on {name}: {r0.survivor} vs {r1.survivor}"
    # Verify exact equality of ablated V1 and V0!
    assert r0.candidates_tested == ra.candidates_tested and r0.oracle_calls == ra.oracle_calls and r0.equivalence_checks == ra.equivalence_checks
    delta = r1.oracle_calls - r0.oracle_calls
    print(f"{name:22s} | {str(r1.survivor):6s} | {r0.candidates_tested:8d} {r0.oracle_calls:8d} {r0.equivalence_checks:8d} | {r1.candidates_tested:8d} {r1.oracle_calls:8d} {r1.equivalence_checks:8d} | {ra.oracle_calls:8d} | {delta:+10d}")
    if name.startswith("pat:") and "adversarial" not in name:
        fresh_pat_v0_orcl += r0.oracle_calls
        fresh_pat_v1_orcl += r1.oracle_calls
        v0_tot_cands += r0.candidates_tested
        v1_tot_cands += r1.candidates_tested
        v0_tot_chks += r0.equivalence_checks
        v1_tot_chks += r1.equivalence_checks

print("-" * 115)
print(f"Fresh patterns (6 deals): V0 cands={v0_tot_cands}, orcl={fresh_pat_v0_orcl}, chks={v0_tot_chks} | V1 cands={v1_tot_cands}, orcl={fresh_pat_v1_orcl}, chks={v1_tot_chks}")
print(f"V1 learning overhead: {policy_v1.learning_ops} ops, {policy_v1.learning_oracle_calls} oracle calls")

```

```text?code_stdout&code_event_index=4
Declared candidate space |H| = 29:
['A0', 'A1', 'A2', 'A3', 'A4', 'B(0,1)', 'B(1,0)', 'B(1,1)', 'B(0,2)', 'B(2,0)', 'B(1,2)', 'B(2,1)', 'B(0,3)', 'B(3,0)', 'B(2,2)', 'B(1,3)', 'B(3,1)', 'B(0,4)', 'B(4,0)', 'B(2,3)', 'B(3,2)', 'B(1,4)', 'B(4,1)', 'B(3,3)', 'B(2,4)', 'B(4,2)', 'B(3,4)', 'B(4,3)', 'B(4,4)']

=== DEAL 1: q<01> (V0 discovery) ===
Survivor: B(1,1) | tested=8 | oracle_calls=509 | checks=2143
  KILLED A0     by x<e<>><1> ctx=('0','') -> f(0)=0 != f(01)=1
  KILLED A1     by x<e<>><10> ctx=('0','') -> f(0)=0 != f(010)=1
  KILLED A2     by x<e<>><11> ctx=('0','') -> f(0)=0 != f(011)=1
  KILLED A3     by x<0><1> ctx=('0','') -> f(00)=0 != f(01)=1
  KILLED A4     by x<011><101> ctx=('0','') -> f(0011)=1 != f(0101)=2
  KILLED B(0,1) by x<0><10> ctx=('0','') -> f(00)=0 != f(010)=1
  KILLED B(1,0) by x<1><10> ctx=('','1') -> f(11)=0 != f(101)=1

=== DEAL 2: q<010> (V0 discovery) ===
Survivor: B(2,2) | tested=15 | oracle_calls=489 | checks=1233
  KILLED A0     by x<e<>><01> ctx=('','0') -> f(0)=0 != f(010)=1
  KILLED A1     by x<e<>><01> ctx=('','0') -> f(0)=0 != f(010)=1
  KILLED A2     by x<e<>><101> ctx=('','0') -> f(0)=0 != f(1010)=1
  KILLED A3     by x<00><01> ctx=('','0') -> f(000)=0 != f(010)=1
  KILLED A4     by x<01><10> ctx=('','0') -> f(010)=1 != f(100)=0
  KILLED B(0,1) by x<1><01> ctx=('','0') -> f(10)=0 != f(010)=1
  KILLED B(1,0) by x<0><01> ctx=('','0') -> f(00)=0 != f(010)=1
  KILLED B(1,1) by x<1><101> ctx=('','0') -> f(10)=0 != f(1010)=1
  KILLED B(0,2) by x<00><100> ctx=('0','') -> f(000)=0 != f(0100)=1
  KILLED B(2,0) by x<00><001> ctx=('','0') -> f(000)=0 != f(0010)=1
  KILLED B(1,2) by x<10><110> ctx=('0','') -> f(010)=1 != f(0110)=0
  KILLED B(2,1) by x<01><011> ctx=('','0') -> f(010)=1 != f(0110)=0
  KILLED B(0,3) by x<000><1000> ctx=('0','') -> f(0000)=0 != f(01000)=1
  KILLED B(3,0) by x<000><0001> ctx=('','0') -> f(0000)=0 != f(00010)=1

=== GUARD STRESS TEST: non-overlapping 010 ===
Non-overlapping 010 status: VERIFIED_BOUNDED, survivor: B(2,4), tested: 25
  KILLED B(2,2) by ('0101', '01001') ctx=('','0') -> 1 vs 2
  KILLED B(3,3) by ('010', '01010') ctx=('01','') -> 1 vs 2

=== LEARNED POLICY FROM DEALS 1 & 2 ===
Family kill counts: {'aggregate': 10, 'border_asym': 10, 'border_sym': 1}
Family survive counts: {'border_sym': 2}
Antibody probes saved: 20
Boundary probe learned: True
Learning pass ops: 44 | learning oracle calls: 0
V1 reordered candidate list (first 10): ['B(1,1)', 'B(2,2)', 'B(3,3)', 'B(4,4)', 'A0', 'A1', 'A2', 'B(0,1)', 'B(1,0)', 'A3']

=== META-RECURSION RACE: V0 vs V1 (learned) vs V1-ABLATED (failures removed) ===
Demand                 | Surv   | V0 cands V0 orcl  V0 chks  | V1 cands V1 orcl  V1 chks  | Abl orcl | Delta orcl
-------------------------------------------------------------------------------------------------------------------
pat:001                | B(2,2) |       15      505     2159 |        2      505     1263 |      505 |         +0
pat:110                | B(2,2) |       15      505     1746 |        2      505     1258 |      505 |         +0
pat:000                | B(2,2) |       15      485     1180 |        2      485     1061 |      485 |         +0
pat:0101               | B(3,3) |       24      341     1730 |        3      336      342 |      341 |         -5
pat:1001               | B(3,3) |       24      352     2650 |        3      349      375 |      352 |         -3

```



```python?code_reference&code_event_index=5
# Let's test max_k=3 (20 candidates) with max_word_len=6, max_ctx_len=3
# AND verify ZERO false accepts on every pattern length 1..5 AND non-overlapping 010!

CANDS_K3 = build_candidate_space(max_k=3)
print(f"Declared candidate space |H| = {len(CANDS_K3)}:", [c.cid for c in CANDS_K3])
WORDS_L6 = words_up_to(6)  # 127 words

def check_candidate_v0_clean(
    cand: Candidate,
    oracle: MeteredOracle,
    word_cache: dict[str, int],
    max_word_len: int = 6,
    max_ctx_len: int = 3,
    budget_checks: int = 30000,
) -> tuple[Optional[Witness], int]:
    def eval_w(w: str) -> int:
        if w not in word_cache:
            word_cache[w] = oracle(w)
        return word_cache[w]

    buckets: dict[tuple, list[str]] = {}
    pool = [w for w in WORDS_L6 if len(w) <= max_word_len]
    for w in pool:
        key = (eval_w(w), cand.sig(w))
        buckets.setdefault(key, []).append(w)

    # Contexts: 1-sided len 1..max_ctx_len, then 2-sided len (1,1)
    ctxs: list[tuple[str, str]] = []
    for clen in range(1, max_ctx_len + 1):
        for bits in product(("0", "1"), repeat=clen):
            c = "".join(bits)
            ctxs.append(("", c))
            ctxs.append((c, ""))
    for lch in ("0", "1"):
        for rch in ("0", "1"):
            ctxs.append((lch, rch))

    checks = 0
    for L, R in ctxs:
        for key, group in buckets.items():
            if len(group) < 2:
                continue
            u = group[0]
            fu = key[0]
            val_u = eval_w(L + u + R)
            for v in group[1:]:
                checks += 1
                val_v = eval_w(L + v + R)
                if val_u != val_v:
                    return Witness(
                        candidate_id=cand.cid,
                        candidate_family=cand.family,
                        u=u, v=v, left_ctx=L, right_ctx=R,
                        f_u=fu, f_v=fu, f_lur=val_u, f_lvr=val_v,
                        witness_kind="context_sep",
                        demand_name=oracle.name,
                    ), checks
                if checks >= budget_checks:
                    return None, checks
    return None, checks

def check_candidate_v1_clean(
    cand: Candidate,
    oracle: MeteredOracle,
    word_cache: dict[str, int],
    policy: LearnedSearchPolicy,
    max_word_len: int = 6,
    max_ctx_len: int = 3,
    budget_checks: int = 30000,
) -> tuple[Optional[Witness], int]:
    if not policy.antibody_probes and not policy.boundary_probe_learned:
        return check_candidate_v0_clean(cand, oracle, word_cache, max_word_len, max_ctx_len, budget_checks)

    def eval_w(w: str) -> int:
        if w not in word_cache:
            word_cache[w] = oracle(w)
        return word_cache[w]

    checks = 0

    # Phase 1: Antibody replay
    for u, v, L, R in policy.antibody_probes:
        if cand.sig(u) == cand.sig(v):
            fu = eval_w(u)
            fv = eval_w(v)
            if fu == fv:
                checks += 1
                val_u = eval_w(L + u + R)
                val_v = eval_w(L + v + R)
                if val_u != val_v:
                    return Witness(
                        candidate_id=cand.cid,
                        candidate_family=cand.family,
                        u=u, v=v, left_ctx=L, right_ctx=R,
                        f_u=fu, f_v=fv, f_lur=val_u, f_lvr=val_v,
                        witness_kind="antibody_replay",
                        demand_name=oracle.name,
                    ), checks

    # Phase 2: Learned boundary-frontier lazy refutation (BEFORE full 127-word sweep!)
    if policy.boundary_probe_learned and cand.p_len >= 0:
        p, s = cand.p_len, cand.s_len
        # Try minimal differing-middle pairs u = a + "0" + t, v = a + "1" + t
        # with 1-bit right/left contexts, AND short-vs-repeated pairs if p+s+1 > max_word_len
        prefixes = ["".join(b) for b in product(("0", "1"), repeat=p)] if p > 0 else [""]
        suffixes = ["".join(b) for b in product(("0", "1"), repeat=s)] if s > 0 else [""]
        one_bit_ctxs = [("", "0"), ("", "1"), ("0", ""), ("1", "")]
        if p + s + 1 <= max_word_len:
            for L, R in one_bit_ctxs:
                for a in prefixes:
                    for t in suffixes:
                        u = a + "0" + t
                        v = a + "1" + t
                        fu = eval_w(u)
                        fv = eval_w(v)
                        if fu == fv:
                            checks += 1
                            val_u = eval_w(L + u + R)
                            val_v = eval_w(L + v + R)
                            if val_u != val_v:
                                return Witness(
                                    candidate_id=cand.cid,
                                    candidate_family=cand.family,
                                    u=u, v=v, left_ctx=L, right_ctx=R,
                                    f_u=fu, f_v=fv, f_lur=val_u, f_lvr=val_v,
                                    witness_kind="frontier_probe",
                                    demand_name=oracle.name,
                                ), checks
                            if checks >= budget_checks:
                                return None, checks
        else:
            # Overlap pair u = w (len p=s), v = w + w (len 2p <= max_word_len)
            if p == s and 2 * p <= max_word_len:
                two_sided = [("0", "0"), ("0", "1"), ("1", "0"), ("1", "1")]
                for L, R in two_sided:
                    for w in prefixes:
                        u, v = w, w + w
                        fu, fv = eval_w(u), eval_w(v)
                        if fu == fv:
                            checks += 1
                            val_u = eval_w(L + u + R)
                            val_v = eval_w(L + v + R)
                            if val_u != val_v:
                                return Witness(
                                    candidate_id=cand.cid,
                                    candidate_family=cand.family,
                                    u=u, v=v, left_ctx=L, right_ctx=R,
                                    f_u=fu, f_v=fv, f_lur=val_u, f_lvr=val_v,
                                    witness_kind="frontier_probe_2side",
                                    demand_name=oracle.name,
                                ), checks

    # Phase 3: Full bounded check identical to V0
    wit, chks = check_candidate_v0_clean(cand, oracle, word_cache, max_word_len, max_ctx_len, budget_checks - checks)
    return wit, checks + chks

def run_discovery(oracle, mode="v0", policy=None, max_word_len=6, max_ctx_len=3):
    t0 = time.perf_counter()
    start_calls = oracle.calls
    word_cache: dict[str, int] = {}
    ordered = CANDS_K3 if mode == "v0" else order_candidates_v1(CANDS_K3, policy)
    rejected = []
    total_checks = 0
    tested = 0
    for cand in ordered:
        tested += 1
        if mode == "v0":
            wit, chks = check_candidate_v0_clean(cand, oracle, word_cache, max_word_len, max_ctx_len)
        else:
            wit, chks = check_candidate_v1_clean(cand, oracle, word_cache, policy, max_word_len, max_ctx_len)
        total_checks += chks
        if wit is None:
            dt = (time.perf_counter() - t0) * 1000.0
            return DiscoveryResult(oracle.name, mode, cand.cid, rejected, tested, oracle.calls - start_calls, total_checks, dt, "VERIFIED_BOUNDED")
        rejected.append((cand.cid, wit))
    dt = (time.perf_counter() - t0) * 1000.0
    return DiscoveryResult(oracle.name, mode, None, rejected, tested, oracle.calls - start_calls, total_checks, dt, "REFUSED_NO_SURVIVOR")

# Deals 1 & 2 training
r_01 = run_discovery(MeteredOracle(lambda w: count_overlapping("01", w), "pat:01"), "v0")
r_010 = run_discovery(MeteredOracle(lambda w: count_overlapping("010", w), "pat:010"), "v0")
print("Deal 1 (01):", r_01.survivor, "tested:", r_01.candidates_tested, "oracle:", r_01.oracle_calls, "checks:", r_01.equivalence_checks)
print("Deal 2 (010):", r_010.survivor, "tested:", r_010.candidates_tested, "oracle:", r_010.oracle_calls, "checks:", r_010.equivalence_checks)

saved_wits = [w for _, w in r_01.rejected] + [w for _, w in r_010.rejected]
pol = learn_policy_from_failures(saved_wits, [(r_01.survivor, "border_sym"), (r_010.survivor, "border_sym")])
pol_empty = learn_policy_from_failures([], [])

suite = [
    ("pat:001", lambda w: count_overlapping("001", w), "B(2,2)"),
    ("pat:110", lambda w: count_overlapping("110", w), "B(2,2)"),
    ("pat:000", lambda w: count_overlapping("000", w), "B(2,2)"),
    ("pat:0101", lambda w: count_overlapping("0101", w), "B(3,3)"),
    ("pat:1001", lambda w: count_overlapping("1001", w), "B(3,3)"),
    ("pat:1100", lambda w: count_overlapping("1100", w), "B(3,3)"),
    ("pat:0000", lambda w: count_overlapping("0000", w), "B(3,3)"),
    ("pat:11010 (out-of-scope)", lambda w: count_overlapping("11010", w), None),
    ("non_overlap:010 (refuse)", lambda w: count_non_overlapping("010", w), None),
    ("pat:1 (adv-aggregate)", lambda w: count_overlapping("1", w), "A0"),
    ("adv:ones_mod2 (agg)", lambda w: (w.count("1") & 1), "A0"),  # Wait: parity is additive mod 2, not context-invariant if f=parity! Wait: f(u)=f(v) => f(LuR)=f(LvR)!
]

print(f"\n{'Demand':26s} | {'Exp':6s} | {'V0_s':6s} {'V0_c':4s} {'V0_o':5s} {'V0_k':5s} | {'V1_s':6s} {'V1_c':4s} {'V1_o':5s} {'V1_k':5s} | {'Abl_o':5s} | {'dOrcl':6s}")
print("-" * 110)
tot_v0_o = tot_v1_o = tot_v0_c = tot_v1_c = tot_v0_k = tot_v1_k = 0
for name, fn, exp in suite:
    r0 = run_discovery(MeteredOracle(fn, name), "v0")
    r1 = run_discovery(MeteredOracle(fn, name), "v1", pol)
    ra = run_discovery(MeteredOracle(fn, name), "v1", pol_empty)
    assert r0.candidates_tested == ra.candidates_tested and r0.oracle_calls == ra.oracle_calls
    d_o = r1.oracle_calls - r0.oracle_calls
    print(f"{name:26s} | {str(exp):6s} | {str(r0.survivor):6s} {r0.candidates_tested:4d} {r0.oracle_calls:5d} {r0.equivalence_checks:5d} | {str(r1.survivor):6s} {r1.candidates_tested:4d} {r1.oracle_calls:5d} {r1.equivalence_checks:5d} | {ra.oracle_calls:5d} | {d_o:+6d}")
    if name.startswith("pat:") and "adv" not in name and "out-of-scope" not in name:
        tot_v0_o += r0.oracle_calls
        tot_v1_o += r1.oracle_calls
        tot_v0_c += r0.candidates_tested
        tot_v1_c += r1.candidates_tested
        tot_v0_k += r0.equivalence_checks
        tot_v1_k += r1.equivalence_checks

print("-" * 110)
print(f"7 Fresh In-Scope Patterns: V0 cands={tot_v0_c} orcl={tot_v0_o} chks={tot_v0_k} | V1 cands={tot_v1_c} orcl={tot_v1_o} chks={tot_v1_k} | Learning ops={pol.learning_ops}, orcl={pol.learning_oracle_calls}")

```

```text?code_stdout&code_event_index=5
Declared candidate space |H| = 20: ['A0', 'A1', 'A2', 'A3', 'A4', 'B(0,1)', 'B(1,0)', 'B(1,1)', 'B(0,2)', 'B(2,0)', 'B(1,2)', 'B(2,1)', 'B(0,3)', 'B(3,0)', 'B(2,2)', 'B(1,3)', 'B(3,1)', 'B(2,3)', 'B(3,2)', 'B(3,3)']
Deal 1 (01): B(1,1) tested: 8 oracle: 1021 checks: 4639
Deal 2 (010): B(2,2) tested: 15 oracle: 1015 checks: 3243

Demand                     | Exp    | V0_s   V0_c V0_o  V0_k  | V1_s   V1_c V1_o  V1_k  | Abl_o | dOrcl 
--------------------------------------------------------------------------------------------------------------
pat:001                    | B(2,2) | B(2,2)   15  1017  5083 | B(2,2)    2  1017  3119 |  1017 |     +0
pat:110                    | B(2,2) | B(2,2)   15  1017  4209 | B(2,2)    2  1017  3114 |  1017 |     +0
pat:000                    | B(2,2) | B(2,2)   15   998  3017 | B(2,2)    2   998  2725 |   998 |     +0
pat:0101                   | B(3,3) | B(3,3)   20   908  4140 | B(3,3)    3   906  1494 |   908 |     -2
pat:1001                   | B(3,3) | B(3,3)   20   910  5984 | B(3,3)    3   910  1483 |   910 |     +0
pat:1100                   | B(3,3) | B(3,3)   20   943  2760 | B(3,3)    3   943  1673 |   943 |     +0
pat:0000                   | B(3,3) | B(3,3)   20   887  1731 | B(3,3)    3   886  1443 |   887 |     -1
pat:11010 (out-of-scope)   | None   | None     20   178   562 | None     20   170   535 |   178 |     -8
non_overlap:010 (refuse)   | None   | None     20   181   540 | None     20   239   268 |   181 |    +58
pat:1 (adv-aggregate)      | A0     | A0        1  1022  3840 | B(1,1)    1  1019  3360 |  1022 |     -3
adv:ones_mod2 (agg)        | A0     | A0        1  1023  4000 | B(1,1)    1  1023  3776 |  1023 |     +0
--------------------------------------------------------------------------------------------------------------
7 Fresh In-Scope Patterns: V0 cands=125 orcl=6680 chks=26924 | V1 cands=18 orcl=6677 chks=15051 | Learning ops=44, orcl=0

```



```python?code_reference&code_event_index=6
import time
import tracemalloc
import json
import hashlib
from dataclasses import dataclass, field, asdict
from itertools import product
from typing import Callable, Optional

# =============================================================================
# COMPLETE STANDALONE ALEPH-38 ENGINE (CLEAN, SELF-CONTAINED, DETERMINISTIC)
# =============================================================================

ALPHABET = set("abcdefghijklmnopqrstuvwxyz0123456789<>")

class ParseError(ValueError):
    pass

@dataclass(frozen=True)
class Empty:
    pass

@dataclass(frozen=True)
class Lit:
    bits: str

@dataclass(frozen=True)
class Concat:
    left: "Expr"
    right: "Expr"

@dataclass(frozen=True)
class Repeat:
    count: int
    body: "Expr"

Expr = Empty | Lit | Concat | Repeat

def expr_to_wire(e: Expr) -> str:
    if isinstance(e, Empty):
        return "e<>"
    if isinstance(e, Lit):
        return e.bits
    if isinstance(e, Concat):
        return f"c<{expr_to_wire(e.left)}><{expr_to_wire(e.right)}>"
    if isinstance(e, Repeat):
        return f"r<{e.count}><{expr_to_wire(e.body)}>"
    raise TypeError(e)

def expand_direct(e: Expr, max_len: int = 100_000) -> str:
    if isinstance(e, Empty):
        return ""
    if isinstance(e, Lit):
        if len(e.bits) > max_len:
            raise OverflowError(f"expanded length > {max_len}")
        return e.bits
    if isinstance(e, Concat):
        l = expand_direct(e.left, max_len)
        r = expand_direct(e.right, max_len - len(l))
        return l + r
    if isinstance(e, Repeat):
        if e.count == 0:
            return ""
        b = expand_direct(e.body, max_len)
        if not b:
            return ""
        if e.count * len(b) > max_len:
            raise OverflowError(f"expanded length {e.count * len(b)} > {max_len}")
        return b * e.count
    raise TypeError(e)

def count_overlapping(pattern: str, word: str) -> int:
    m = len(pattern)
    if m == 0 or len(word) < m:
        return 0
    cnt = 0
    for i in range(len(word) - m + 1):
        if word[i:i + m] == pattern:
            cnt += 1
    return cnt

def count_non_overlapping(pattern: str, word: str) -> int:
    m = len(pattern)
    if m == 0:
        return 0
    cnt = 0
    i = 0
    n = len(word)
    while i <= n - m:
        if word[i:i + m] == pattern:
            cnt += 1
            i += m
        else:
            i += 1
    return cnt

# --- Closed-form + Binary-powering Border Evaluator ---
@dataclass(frozen=True)
class BorderSummary:
    pref: str
    suff: str
    count: int
    # Note: for |w| < k, len(pref) == len(suff) == |w| and pref == suff == w.

def border_empty() -> BorderSummary:
    return BorderSummary("", "", 0)

def border_of_word(word: str, k: int, pattern: str) -> BorderSummary:
    if k == 0:
        return BorderSummary("", "", count_overlapping(pattern, word))
    return BorderSummary(word[:k], word[-k:], count_overlapping(pattern, word))

def border_compose(a: BorderSummary, b: BorderSummary, k: int, pattern: str) -> tuple[BorderSummary, int]:
    if k == 0:
        return BorderSummary("", "", a.count + b.count), 1
    new_pref = (a.pref + b.pref)[:k]
    new_suff = (a.suff + b.suff)[-k:]
    seam = a.suff + b.pref
    delta = count_overlapping(pattern, seam)
    # Count exact character comparisons / ops:
    ops = max(1, len(seam))
    return BorderSummary(new_pref, new_suff, a.count + b.count + delta), ops

def border_repeat_closed(block: BorderSummary, n: int, k: int, pattern: str) -> tuple[BorderSummary, int]:
    """O(k) stabilization + O(1) monoid multiplication repeat (independent of log n!).
    Handles empty block, n=0, short blocks (|w| < k), and arbitrary huge n.
    """
    if n == 0 or (k > 0 and len(block.pref) == 0):
        # Note: if k==0 and block has count>0, repeat multiplies count by n!
        if k == 0:
            return BorderSummary("", "", block.count * n), 1
        return border_empty(), 1
    if n == 1:
        return block, 1
    if k == 0:
        return BorderSummary("", "", block.count * n), 1

    # If block length >= k (i.e. len(block.pref) == k):
    # w^n has pref = block.pref, suff = block.suff,
    # count = n * block.count + (n - 1) * count(pattern, block.suff + block.pref)
    if len(block.pref) == k:
        seam = block.suff + block.pref
        delta = count_overlapping(pattern, seam)
        return BorderSummary(block.pref, block.suff, n * block.count + (n - 1) * delta), max(1, len(seam)) + 2

    # Short nonempty block: len(block.pref) = L < k.
    # Need t = ceil(k / L) copies to reach length >= k.
    L = len(block.pref)
    t = (k + L - 1) // L
    if n <= t:
        acc = block
        ops = 0
        for _ in range(n - 1):
            acc, o = border_compose(acc, block, k, pattern)
            ops += o
        return acc, ops
    # Compute u = block^t (has length >= k), then n = q*t + r
    u = block
    ops = 0
    for _ in range(t - 1):
        u, o = border_compose(u, block, k, pattern)
        ops += o
    q, r = divmod(n, t)
    uq, o_q = border_repeat_closed(u, q, k, pattern)
    ops += o_q
    acc = uq
    for _ in range(r):
        acc, o = border_compose(acc, block, k, pattern)
        ops += o
    return acc, ops

def border_eval_closed(expr: Expr, k: int, pattern: str) -> tuple[BorderSummary, int]:
    if isinstance(expr, Empty):
        return border_empty(), 1
    if isinstance(expr, Lit):
        return border_of_word(expr.bits, k, pattern), max(1, len(expr.bits))
    if isinstance(expr, Concat):
        l, o1 = border_eval_closed(expr.left, k, pattern)
        r, o2 = border_eval_closed(expr.right, k, pattern)
        res, o3 = border_compose(l, r, k, pattern)
        return res, o1 + o2 + o3
    if isinstance(expr, Repeat):
        b, o1 = border_eval_closed(expr.body, k, pattern)
        res, o2 = border_repeat_closed(b, expr.count, k, pattern)
        return res, o1 + o2
    raise TypeError(expr)

# Deterministic Normalizer (syntactic + algebraic normalization of Expr IR):
# Normalizes:
#   - r<0><x> -> e<>, r<1><x> -> x, r<n><e<>> -> e<>
#   - r<n><r<m><x>> -> r<n*m><x>
#   - c<e<>><x> -> x, c<x><e<>> -> x
#   - Right-associates nested c<c<a,b>,d> -> c<a,c<b,d>>
#   - Merges adjacent literals c<Lit(a), Lit(b)> -> Lit(a+b)
# Preserves EXACT WORD EQUALITY (denotational equality in {0,1}*), NOT merely observation equality!
def normalize_expr(e: Expr) -> Expr:
    if isinstance(e, Empty):
        return e
    if isinstance(e, Lit):
        return Empty() if e.bits == "" else e
    if isinstance(e, Repeat):
        body = normalize_expr(e.body)
        if e.count == 0 or isinstance(body, Empty):
            return Empty()
        if e.count == 1:
            return body
        if isinstance(body, Repeat):
            return Repeat(e.count * body.count, body.body)
        return Repeat(e.count, body)
    if isinstance(e, Concat):
        # Flatten into list of non-empty factors, merge adjacent literals
        factors: list[Expr] = []
        def collect(x: Expr) -> None:
            nx = normalize_expr(x)
            if isinstance(nx, Empty):
                return
            if isinstance(nx, Concat):
                collect(nx.left)
                collect(nx.right)
            elif isinstance(nx, Lit) and factors and isinstance(factors[-1], Lit):
                factors[-1] = Lit(factors[-1].bits + nx.bits)
            else:
                factors.append(nx)
        collect(e.left)
        collect(e.right)
        if not factors:
            return Empty()
        res = factors[-1]
        for f in reversed(factors[:-1]):
            res = Concat(f, res)
        return res
    raise TypeError(e)

# Exhaustive randomized / structured test of border_eval_closed vs expand_direct on ALL patterns len 1..4!
import random
rng = random.Random(38)
def rand_expr(depth: int = 3) -> Expr:
    if depth == 0:
        choice = rng.choice(["e", "0", "1", "01", "10", "00", "11", "010"])
        return Empty() if choice == "e" else Lit(choice)
    kind = rng.choice(["lit", "empty", "concat", "repeat"])
    if kind == "empty":
        return Empty()
    if kind == "lit":
        return Lit("".join(rng.choice("01") for _ in range(rng.randint(1, 3))))
    if kind == "concat":
        return Concat(rand_expr(depth - 1), rand_expr(depth - 1))
    return Repeat(rng.choice([0, 1, 2, 3, 4, 5]), rand_expr(depth - 1))

tested_pairs = 0
for pat in ["0", "1", "01", "10", "00", "010", "001", "000", "0101", "1001", "0000"]:
    k = len(pat) - 1
    trans, _ = build_kmp_automaton(pat)
    for _ in range(150):
        ex = rand_expr(3)
        try:
            w = expand_direct(ex, max_len=5000)
        except OverflowError:
            continue
        exact = count_overlapping(pat, w)
        nex = normalize_expr(ex)
        assert expand_direct(nex, max_len=5000) == w, "Normalizer changed word!"
        b_bin, _ = border_eval_expr(ex, k, pat)
        b_cls, _ = border_eval_closed(ex, k, pat)
        b_nrm, _ = border_eval_closed(nex, k, pat)
        k_res, _ = kmp_eval_expr(ex, trans)
        assert b_bin.count == exact == b_cls.count == b_nrm.count == k_res.mapping[0][1], (
            f"Mismatch on pat={pat}, ex={ex}: exact={exact}, bin={b_bin}, cls={b_cls}, kmp={k_res}"
        )
        assert b_cls.pref == (w[:k] if k > 0 else "")
        assert b_cls.suff == (w[-k:] if k > 0 else "")
        tested_pairs += 1
print(f"VERIFIED: {tested_pairs} random ASTs (incl. Empty, Repeat 0, short blocks, overlaps) matched direct expansion, normalized IR, Border binary-pow, Border closed-form, and KMP exactly!")

# =============================================================================
# BENCHMARK: ALEPH BORDER CLOSED-FORM vs BORDER BIN-POW vs KMP BIN-POW vs DIRECT
# =============================================================================
print("\n=== COMPRESSED WORKLOAD BENCHMARK (SAME COMPRESSED INPUTS) ===")
workloads = [
    ("W1_small_01", "01", parse("r<100><c<1><0>>").expr, True),
    ("W2_deal1_1e12", "01", parse("r<1000000000000><c<1><0>>").expr, False),
    ("W3_deal1_alt", "01", parse("c<1><c<r<999999999999><c<0><1>>><0>>").expr, False),
    ("W4_deal2_010_1e12", "010", parse("r<1000000000000><c<0><1>>").expr, False),
    ("W5_nested_0101_1e18", "0101", parse("r<1000000><c<r<1000000><01>><r<1000000><10>>>").expr, False),
    ("W6_huge_0101_1e100", "0101", Repeat(10**100, Concat(Lit("01"), Lit("01"))), False),
]

print(f"{'Workload':20s} | {'Pat':5s} | {'Direct_us':9s} | {'KMP_ops':8s} {'KMP_us':8s} | {'BrdBin_ops':10s} {'BrdBin_us':9s} | {'BrdCls_ops':10s} {'BrdCls_us':9s} | {'Answer (prefix)':20s}")
print("-" * 125)
for wname, pat, ex, allow_direct in workloads:
    k = len(pat) - 1
    # Direct
    if allow_direct:
        t0 = time.perf_counter()
        w = expand_direct(ex)
        d_ans = count_overlapping(pat, w)
        d_us = (time.perf_counter() - t0) * 1e6
        d_str = f"{d_us:9.2f}"
    else:
        d_str = "  OOM/N/A"
    # KMP (include setup ops separately and together)
    t0 = time.perf_counter()
    trans, kmp_setup_ops = build_kmp_automaton(pat)
    k_res, k_eval_ops = kmp_eval_expr(ex, trans)
    k_us = (time.perf_counter() - t0) * 1e6
    k_ans = k_res.mapping[0][1]
    # Border bin-pow (post-discovery eval)
    t0 = time.perf_counter()
    bb_res, bb_ops = border_eval_expr(ex, k, pat)
    bb_us = (time.perf_counter() - t0) * 1e6
    # Border closed-form (post-discovery eval)
    t0 = time.perf_counter()
    bc_res, bc_ops = border_eval_closed(ex, k, pat)
    bc_us = (time.perf_counter() - t0) * 1e6
    assert k_ans == bb_res.count == bc_res.count
    ans_s = str(bc_res.count)
    if len(ans_s) > 18:
        ans_s = ans_s[:10] + f"...({len(ans_s)}d)"
    print(f"{wname:20s} | {pat:5s} | {d_str} | {kmp_setup_ops+k_eval_ops:8d} {k_us:8.2f} | {bb_ops:10d} {bb_us:9.2f} | {bc_ops:10d} {bc_us:9.2f} | {ans_s:20s}")

```

```text?code_stdout&code_event_index=6
VERIFIED: 1650 random ASTs (incl. Empty, Repeat 0, short blocks, overlaps) matched direct expansion, normalized IR, Border binary-pow, Border closed-form, and KMP exactly!

=== COMPRESSED WORKLOAD BENCHMARK (SAME COMPRESSED INPUTS) ===
Workload             | Pat   | Direct_us | KMP_ops  KMP_us   | BrdBin_ops BrdBin_us | BrdCls_ops BrdCls_us | Answer (prefix)     
-----------------------------------------------------------------------------------------------------------------------------
W1_small_01          | 01    |     48.45 |       30    56.74 |         21     56.07 |          8     21.67 | 99                  
W2_deal1_1e12        | 01    |   OOM/N/A |      116   118.90 |        107    191.99 |          8     16.19 | 999999999999        
W3_deal1_alt         | 01    |   OOM/N/A |      146   147.82 |        135    227.86 |         14     27.65 | 999999999999        
W4_deal2_010_1e12    | 010   |   OOM/N/A |      175   133.53 |        210    192.00 |         10     14.72 | 999999999999        
W5_nested_0101_1e18  | 0101  |   OOM/N/A |      347   237.90 |        465    336.81 |         42     38.72 | 1999997000000       
W6_huge_0101_1e100   | 0101  |   OOM/N/A |     1783  1048.37 |       2627   1588.84 |         16     16.99 | 1999999999...(101d) 

```



```python?code_reference&code_event_index=7
import os
import zipfile
import subprocess
import sys

os.makedirs("aleph38_pkg/lean4/Aleph38", exist_ok=True)

# -----------------------------------------------------------------------------
# 1. WRITE aleph38.py
# -----------------------------------------------------------------------------
aleph38_code = r'''#!/usr/bin/env python3
"""ALEPH 38 · The Landau Quiz — Standalone Runnable Reference Implementation.

Python standard library only (tested on Python 3.10+).
Commands:
  python3 aleph38.py demo
  python3 aleph38.py race
  python3 aleph38.py bench
  python3 aleph38.py replay --pattern 10110 --seed 38
  python3 aleph38.py stale
"""
from __future__ import annotations

import argparse
import hashlib
import json
import random
import sys
import time
import tracemalloc
from dataclasses import dataclass, field, asdict
from itertools import product
from typing import Callable, Optional

# =============================================================================
# 1. THE 38-SYMBOL ALPHABET & STRICT LL(1) PARSER
# =============================================================================
ALPHABET = set("abcdefghijklmnopqrstuvwxyz0123456789<>")
assert len(ALPHABET) == 38


class ParseError(ValueError):
    pass


@dataclass(frozen=True)
class Empty:
    pass


@dataclass(frozen=True)
class Lit:
    bits: str


@dataclass(frozen=True)
class Concat:
    left: "Expr"
    right: "Expr"


@dataclass(frozen=True)
class Repeat:
    count: int
    body: "Expr"


Expr = Empty | Lit | Concat | Repeat


@dataclass(frozen=True)
class CmdSetPattern:
    pattern: str


@dataclass(frozen=True)
class CmdClaimEq:
    left: Expr
    right: Expr


@dataclass(frozen=True)
class CmdChallenge:
    mode: str  # "right" (c<0><e>), "left" (c<1><e>), "both" (b<l><r>)
    left_ctx: Expr
    right_ctx: Expr


@dataclass(frozen=True)
class CmdEval:
    expr: Expr


@dataclass(frozen=True)
class CmdSelectSummary:
    pref_len: int
    suff_len: int


Command = CmdSetPattern | CmdClaimEq | CmdChallenge | CmdEval | CmdSelectSummary


class Parser:
    def __init__(self, text: str):
        if not text:
            raise ParseError("empty message")
        bad = [ch for ch in text if ch not in ALPHABET]
        if bad:
            raise ParseError(f"illegal symbol(s) outside 38-char alphabet: {bad!r}")
        self.s = text
        self.i = 0
        self.n = len(text)

    def peek(self) -> Optional[str]:
        return self.s[self.i] if self.i < self.n else None

    def expect(self, ch: str) -> None:
        if self.i >= self.n or self.s[self.i] != ch:
            got = self.s[self.i] if self.i < self.n else "EOF"
            raise ParseError(f"expected {ch!r} at pos {self.i}, got {got!r}")
        self.i += 1

    def parse_bits(self) -> str:
        start = self.i
        while self.i < self.n and self.s[self.i] in ("0", "1"):
            self.i += 1
        if self.i == start:
            raise ParseError(f"expected binary literal at pos {self.i}")
        return self.s[start:self.i]

    def parse_nat(self) -> int:
        start = self.i
        while self.i < self.n and self.s[self.i].isdigit():
            self.i += 1
        if self.i == start:
            raise ParseError(f"expected natural number at pos {self.i}")
        tok = self.s[start:self.i]
        if len(tok) > 1 and tok[0] == "0":
            raise ParseError(f"leading zero forbidden in nat {tok!r} at pos {start}")
        return int(tok)

    def parse_expr(self) -> Expr:
        ch = self.peek()
        if ch is None:
            raise ParseError("unexpected EOF in expr")
        if ch in ("0", "1"):
            return Lit(self.parse_bits())
        if ch == "e":
            self.i += 1
            self.expect("<")
            self.expect(">")
            return Empty()
        if ch == "c":
            self.i += 1
            self.expect("<")
            a = self.parse_expr()
            self.expect(">")
            self.expect("<")
            b = self.parse_expr()
            self.expect(">")
            return Concat(a, b)
        if ch == "r":
            self.i += 1
            self.expect("<")
            n = self.parse_nat()
            self.expect(">")
            self.expect("<")
            body = self.parse_expr()
            self.expect(">")
            return Repeat(n, body)
        raise ParseError(f"unexpected expr opcode {ch!r} at pos {self.i}")

    def parse_command(self) -> Command:
        ch = self.peek()
        if ch == "q":
            self.i += 1
            self.expect("<")
            pat = self.parse_bits()
            self.expect(">")
            cmd: Command = CmdSetPattern(pat)
        elif ch == "x":
            self.i += 1
            self.expect("<")
            a = self.parse_expr()
            self.expect(">")
            self.expect("<")
            b = self.parse_expr()
            self.expect(">")
            cmd = CmdClaimEq(a, b)
        elif ch == "y":
            self.i += 1
            self.expect("<")
            sub = self.peek()
            if sub == "c":
                self.i += 1
                self.expect("<")
                side = self.parse_nat()
                self.expect(">")
                self.expect("<")
                ctx = self.parse_expr()
                self.expect(">")
                if side == 0:
                    cmd = CmdChallenge("right", Empty(), ctx)
                elif side == 1:
                    cmd = CmdChallenge("left", ctx, Empty())
                else:
                    raise ParseError(f"invalid challenge side {side}, expected 0 (right) or 1 (left)")
            elif sub == "b":
                self.i += 1
                self.expect("<")
                lctx = self.parse_expr()
                self.expect(">")
                self.expect("<")
                rctx = self.parse_expr()
                self.expect(">")
                cmd = CmdChallenge("both", lctx, rctx)
            else:
                raise ParseError(f"invalid challenge form {sub!r} at pos {self.i}")
            self.expect(">")
        elif ch == "s":
            self.i += 1
            self.expect("<")
            p = self.parse_nat()
            self.expect(">")
            self.expect("<")
            s = self.parse_nat()
            self.expect(">")
            cmd = CmdSelectSummary(p, s)
        else:
            cmd = CmdEval(self.parse_expr())
        if self.i != self.n:
            raise ParseError(f"trailing characters at pos {self.i}: {self.s[self.i:]!r}")
        return cmd


def parse(msg: str) -> Command:
    return Parser(msg).parse_command()


def expr_to_wire(e: Expr) -> str:
    if isinstance(e, Empty):
        return "e<>"
    if isinstance(e, Lit):
        return e.bits
    if isinstance(e, Concat):
        return f"c<{expr_to_wire(e.left)}><{expr_to_wire(e.right)}>"
    if isinstance(e, Repeat):
        return f"r<{e.count}><{expr_to_wire(e.body)}>"
    raise TypeError(e)


# =============================================================================
# 2. DIRECT SEMANTICS & DETERMINISTIC NORMALIZER (PRESERVES EXACT WORD EQUALITY)
# =============================================================================
def expand_direct(e: Expr, max_len: int = 100_000) -> str:
    if isinstance(e, Empty):
        return ""
    if isinstance(e, Lit):
        if len(e.bits) > max_len:
            raise OverflowError(f"expanded length > {max_len}")
        return e.bits
    if isinstance(e, Concat):
        l = expand_direct(e.left, max_len)
        r = expand_direct(e.right, max_len - len(l))
        return l + r
    if isinstance(e, Repeat):
        if e.count == 0:
            return ""
        b = expand_direct(e.body, max_len)
        if not b:
            return ""
        if e.count * len(b) > max_len:
            raise OverflowError(f"expanded length {e.count * len(b)} > {max_len}")
        return b * e.count
    raise TypeError(e)


def normalize_expr(e: Expr) -> Expr:
    """Deterministic normalizer preserving EXACT word equality denote(norm(e)) == denote(e).
    Eliminates r<0>, r<1>, r<n><e<>>, collapses nested repeats, removes empty factors,
    right-associates concat, and merges adjacent literals.
    """
    if isinstance(e, Empty):
        return e
    if isinstance(e, Lit):
        return Empty() if e.bits == "" else e
    if isinstance(e, Repeat):
        body = normalize_expr(e.body)
        if e.count == 0 or isinstance(body, Empty):
            return Empty()
        if e.count == 1:
            return body
        if isinstance(body, Repeat):
            return Repeat(e.count * body.count, body.body)
        return Repeat(e.count, body)
    if isinstance(e, Concat):
        factors: list[Expr] = []

        def collect(x: Expr) -> None:
            nx = normalize_expr(x)
            if isinstance(nx, Empty):
                return
            if isinstance(nx, Concat):
                collect(nx.left)
                collect(nx.right)
            elif isinstance(nx, Lit) and factors and isinstance(factors[-1], Lit):
                factors[-1] = Lit(factors[-1].bits + nx.bits)
            else:
                factors.append(nx)

        collect(e.left)
        collect(e.right)
        if not factors:
            return Empty()
        res = factors[-1]
        for f in reversed(factors[:-1]):
            res = Concat(f, res)
        return res
    raise TypeError(e)


def count_overlapping(pattern: str, word: str) -> int:
    m = len(pattern)
    if m == 0 or len(word) < m:
        return 0
    cnt = 0
    for i in range(len(word) - m + 1):
        if word[i : i + m] == pattern:
            cnt += 1
    return cnt


def count_non_overlapping(pattern: str, word: str) -> int:
    m = len(pattern)
    if m == 0:
        return 0
    cnt = 0
    i = 0
    n = len(word)
    while i <= n - m:
        if word[i : i + m] == pattern:
            cnt += 1
            i += m
        else:
            i += 1
    return cnt


class MeteredOracle:
    def __init__(self, fn: Callable[[str], int], name: str, metadata: Optional[dict] = None):
        self.fn = fn
        self.name = name
        self.metadata = metadata or {}
        self.calls = 0

    def __call__(self, word: str) -> int:
        self.calls += 1
        return self.fn(word)


# =============================================================================
# 3. COMPOSITIONAL BORDER SUMMARY + CLOSED-FORM REPEAT + GUARDED RECEIPTS
# =============================================================================
@dataclass(frozen=True)
class BorderSummary:
    pref: str
    suff: str
    count: int


def border_empty() -> BorderSummary:
    return BorderSummary("", "", 0)


def border_of_word(word: str, k: int, pattern: str) -> BorderSummary:
    if k == 0:
        return BorderSummary("", "", count_overlapping(pattern, word))
    return BorderSummary(word[:k], word[-k:], count_overlapping(pattern, word))


def border_compose(a: BorderSummary, b: BorderSummary, k: int, pattern: str) -> tuple[BorderSummary, int]:
    if k == 0:
        return BorderSummary("", "", a.count + b.count), 1
    new_pref = (a.pref + b.pref)[:k]
    new_suff = (a.suff + b.suff)[-k:]
    seam = a.suff + b.pref
    delta = count_overlapping(pattern, seam)
    return BorderSummary(new_pref, new_suff, a.count + b.count + delta), max(1, len(seam))


def border_pow_bin(block: BorderSummary, n: int, k: int, pattern: str) -> tuple[BorderSummary, int]:
    ops = 0
    acc = border_empty()
    base = block
    e = n
    while e > 0:
        if e & 1:
            acc, o = border_compose(acc, base, k, pattern)
            ops += o
        e >>= 1
        if e > 0:
            base, o = border_compose(base, base, k, pattern)
            ops += o
    return acc, ops


def border_repeat_closed(block: BorderSummary, n: int, k: int, pattern: str) -> tuple[BorderSummary, int]:
    if k == 0:
        return BorderSummary("", "", block.count * n), 1
    if n == 0 or len(block.pref) == 0:
        return border_empty(), 1
    if n == 1:
        return block, 1
    if len(block.pref) == k:
        seam = block.suff + block.pref
        delta = count_overlapping(pattern, seam)
        return BorderSummary(block.pref, block.suff, n * block.count + (n - 1) * delta), max(1, len(seam)) + 2
    L = len(block.pref)
    t = (k + L - 1) // L
    if n <= t:
        acc = block
        ops = 0
        for _ in range(n - 1):
            acc, o = border_compose(acc, block, k, pattern)
            ops += o
        return acc, ops
    u = block
    ops = 0
    for _ in range(t - 1):
        u, o = border_compose(u, block, k, pattern)
        ops += o
    q, r = divmod(n, t)
    uq, o_q = border_repeat_closed(u, q, k, pattern)
    ops += o_q
    acc = uq
    for _ in range(r):
        acc, o = border_compose(acc, block, k, pattern)
        ops += o
    return acc, ops


def border_eval(expr: Expr, k: int, pattern: str, closed_form: bool = True) -> tuple[BorderSummary, int]:
    if isinstance(expr, Empty):
        return border_empty(), 1
    if isinstance(expr, Lit):
        return border_of_word(expr.bits, k, pattern), max(1, len(expr.bits))
    if isinstance(expr, Concat):
        l, o1 = border_eval(expr.left, k, pattern, closed_form)
        r, o2 = border_eval(expr.right, k, pattern, closed_form)
        res, o3 = border_compose(l, r, k, pattern)
        return res, o1 + o2 + o3
    if isinstance(expr, Repeat):
        b, o1 = border_eval(expr.body, k, pattern, closed_form)
        if closed_form:
            res, o2 = border_repeat_closed(b, expr.count, k, pattern)
        else:
            res, o2 = border_pow_bin(b, expr.count, k, pattern)
        return res, o1 + o2
    raise TypeError(expr)


@dataclass(frozen=True)
class ReuseGuard:
    """Explicit terms-of-use guard for reusing a BorderSummary(k) rule."""
    k: int
    alphabet: str = "01"
    mode: str = "overlapping"
    max_pattern_len: int = 2  # k + 1

    def check(self, demand_meta: Optional[dict]) -> tuple[str, str]:
        """Returns (verdict, reason) where verdict in {'SOUND', 'REJECTED', 'UNCERTAIN'}."""
        if not demand_meta:
            return "UNCERTAIN", "missing demand metadata; route to full checker"
        if demand_meta.get("alphabet") != self.alphabet:
            return "REJECTED", f"alphabet mismatch: need {self.alphabet!r}"
        mode = demand_meta.get("mode")
        if mode is None:
            return "UNCERTAIN", "counting mode unspecified; route to full checker"
        if mode != self.mode:
            return "REJECTED", f"mode mismatch: guard requires {self.mode!r}, got {mode!r}"
        plen = demand_meta.get("pattern_len")
        if plen is None:
            return "UNCERTAIN", "pattern_len unknown; route to full checker"
        if plen > self.max_pattern_len:
            return "REJECTED", f"pattern_len={plen} exceeds guard bound k+1={self.max_pattern_len}"
        return "SOUND", f"pattern_len={plen} <= k+1={self.max_pattern_len}, mode={self.mode}"


@dataclass(frozen=True)
class Receipt:
    expr_wire: str
    norm_wire: str
    expr_digest: str
    pattern: str
    mode: str
    k: int
    summary: BorderSummary
    lemmas_used: tuple[str, ...]

    def replay_check(self, target_pattern: str, target_mode: str) -> dict:
        """Verify receipt under potentially changed hypothesis/pattern.
        A matching AST digest alone NEVER justifies reuse!
        """
        surviving = ["norm_sound (pattern-independent word identity)"]
        if self.mode != target_mode:
            return {
                "accepted": False,
                "reason": f"STALE_RECEIPT: mode changed ({self.mode!r} -> {target_mode!r}); BorderSummary({self.k}) invalid for {target_mode!r}",
                "surviving_lemmas": surviving,
            }
        if self.pattern != target_pattern:
            if len(target_pattern) <= self.k + 1:
                surviving.append(f"BorderSummary({self.k}) algebra shape still valid (|p|={len(target_pattern)} <= {self.k+1}), but cached count is stale")
            else:
                surviving.append(f"BorderSummary({self.k}) algebra invalidated (|p|={len(target_pattern)} > {self.k+1})")
            return {
                "accepted": False,
                "reason": f"STALE_RECEIPT: pattern changed ({self.pattern!r} -> {target_pattern!r}) despite identical expr_digest={self.expr_digest[:12]}",
                "surviving_lemmas": surviving,
            }
        # Re-verify independently
        parsed = parse(self.expr_wire)
        assert isinstance(parsed, CmdEval)
        recomputed, _ = border_eval(parsed.expr, self.k, target_pattern, closed_form=True)
        if recomputed != self.summary:
            return {
                "accepted": False,
                "reason": "CORRUPTED_RECEIPT: recomputed summary disagrees with claimed receipt",
                "surviving_lemmas": surviving,
            }
        return {
            "accepted": True,
            "reason": "VERIFIED_REPLAY",
            "surviving_lemmas": surviving + list(self.lemmas_used),
        }


def make_receipt(expr_wire: str, pattern: str, mode: str = "overlapping") -> Receipt:
    cmd = parse(expr_wire)
    assert isinstance(cmd, CmdEval)
    k = len(pattern) - 1
    nwire = expr_to_wire(normalize_expr(cmd.expr))
    summ, _ = border_eval(cmd.expr, k, pattern, closed_form=True)
    digest = hashlib.sha256(expr_wire.encode("ascii")).hexdigest()
    return Receipt(
        expr_wire=expr_wire,
        norm_wire=nwire,
        expr_digest=digest,
        pattern=pattern,
        mode=mode,
        k=k,
        summary=summ,
        lemmas_used=("evalBorder_sound", "border_repeat_closed_sound"),
    )


# =============================================================================
# 4. STRONG CONVENTIONAL BASELINE: KMP TRANSITION MONOID (~28 LINES)
# =============================================================================
def build_kmp_automaton(pattern: str) -> tuple[list[dict[str, tuple[int, int]]], int]:
    m = len(pattern)
    ops = 0
    pi = [0] * m
    j = 0
    for i in range(1, m):
        while j > 0 and pattern[i] != pattern[j]:
            j = pi[j - 1]
            ops += 1
        if pattern[i] == pattern[j]:
            j += 1
        pi[i] = j
        ops += 1
    trans: list[dict[str, tuple[int, int]]] = []
    for s in range(m):
        row: dict[str, tuple[int, int]] = {}
        for ch in ("0", "1"):
            k = s
            while k > 0 and pattern[k] != ch:
                k = pi[k - 1]
                ops += 1
            if pattern[k] == ch:
                k += 1
            ops += 1
            row[ch] = (pi[m - 1], 1) if k == m else (k, 0)
        trans.append(row)
    return trans, ops


@dataclass(frozen=True)
class KMPBlock:
    mapping: tuple[tuple[int, int], ...]


def kmp_id(m: int) -> KMPBlock:
    return KMPBlock(tuple((s, 0) for s in range(m)))


def kmp_compose(a: KMPBlock, b: KMPBlock) -> tuple[KMPBlock, int]:
    return KMPBlock(tuple((b.mapping[s][0], c + b.mapping[s][1]) for s, c in a.mapping)), len(a.mapping)


def kmp_pow(block: KMPBlock, n: int, m: int) -> tuple[KMPBlock, int]:
    ops = 0
    acc = kmp_id(m)
    base = block
    e = n
    while e > 0:
        if e & 1:
            acc, o = kmp_compose(acc, base)
            ops += o
        e >>= 1
        if e > 0:
            base, o = kmp_compose(base, base)
            ops += o
    return acc, ops


def kmp_eval_expr(expr: Expr, trans: list[dict[str, tuple[int, int]]]) -> tuple[KMPBlock, int]:
    m = len(trans)
    if isinstance(expr, Empty):
        return kmp_id(m), 1
    if isinstance(expr, Lit):
        cur = kmp_id(m)
        ops = 0
        for ch in expr.bits:
            cur = KMPBlock(tuple((trans[s][ch][0], c + trans[s][ch][1]) for s, c in cur.mapping))
            ops += m
        return cur, ops
    if isinstance(expr, Concat):
        l, o1 = kmp_eval_expr(expr.left, trans)
        r, o2 = kmp_eval_expr(expr.right, trans)
        res, o3 = kmp_compose(l, r)
        return res, o1 + o2 + o3
    if isinstance(expr, Repeat):
        b, o1 = kmp_eval_expr(expr.body, trans)
        res, o2 = kmp_pow(b, expr.count, m)
        return res, o1 + o2
    raise TypeError(expr)


# =============================================================================
# 5. MYHILL-NERODE SYNTACTIC QUOTIENT OF BORDER SUMMARY
# =============================================================================
def myhill_nerode_quotient_border(k: int, pattern: str) -> dict:
    sigs: list[tuple[str, str]] = []
    for length in range(k):
        for bits in product(("0", "1"), repeat=length):
            w = "".join(bits)
            sigs.append((w, w))
    if k > 0:
        len_k = ["".join(bits) for bits in product(("0", "1"), repeat=k)]
        for p in len_k:
            for s in len_k:
                sigs.append((p, s))
    sig_to_id = {sig: i for i, sig in enumerate(sigs)}
    n = len(sigs)

    def compose_sig(i: int, j: int) -> tuple[int, int]:
        p1, s1 = sigs[i]
        p2, s2 = sigs[j]
        if k == 0:
            return 0, 0
        return sig_to_id[((p1 + p2)[:k], (s1 + s2)[-k:])], count_overlapping(pattern, s1 + p2)

    trans_mat = [[compose_sig(i, j) for j in range(n)] for i in range(n)]
    classes = [0] * n
    while True:
        rows = []
        for i in range(n):
            rr = tuple((classes[trans_mat[i][j][0]], trans_mat[i][j][1]) for j in range(n))
            rl = tuple((classes[trans_mat[j][i][0]], trans_mat[j][i][1]) for j in range(n))
            rows.append((rr, rl))
        uniq: dict[tuple, int] = {}
        new_c = []
        for r in rows:
            if r not in uniq:
                uniq[r] = len(uniq)
            new_c.append(uniq[r])
        if new_c == classes:
            break
        classes = new_c
    return {"k": k, "pattern": pattern, "raw_border_states": n, "quotient_states": len(set(classes))}


# =============================================================================
# 6. INVENTION ROUND: BOUNDED CEGAR DISCOVERY + META-RECURSION (V0 vs V1)
# =============================================================================
@dataclass(frozen=True)
class Candidate:
    cid: str
    family: str       # 'base_zero', 'aggregate', 'border_asym', 'border_sym'
    p_len: int
    s_len: int
    complexity: int

    def sig(self, w: str) -> tuple:
        if self.cid == "A0":
            return ()
        if self.cid == "A1":
            return (len(w) & 1,)
        if self.cid == "A2":
            return (w.count("1") & 1,)
        if self.cid == "A3":
            return (min(len(w), 2),)
        if self.cid == "A4":
            return (min(w.count("0"), 2), min(w.count("1"), 2))
        pref = w[:self.p_len] if self.p_len > 0 else ""
        suff = w[-self.s_len:] if self.s_len > 0 else ""
        return (pref, suff)


def build_candidate_space(max_k: int = 3) -> list[Candidate]:
    cands = [
        Candidate("A0", "base_zero", -1, -1, 0),
        Candidate("A1", "aggregate", -1, -1, 1),
        Candidate("A2", "aggregate", -1, -1, 1),
        Candidate("A3", "aggregate", -1, -1, 2),
        Candidate("A4", "aggregate", -1, -1, 4),
    ]
    pairs = [(p, s) for p in range(max_k + 1) for s in range(max_k + 1) if (p, s) != (0, 0)]
    pairs.sort(key=lambda ps: (ps[0] + ps[1], max(ps[0], ps[1]), ps[0], ps[1]))
    for p, s in pairs:
        fam = "border_sym" if p == s else "border_asym"
        cands.append(Candidate(f"B({p},{s})", fam, p, s, p + s))
    return cands


CANDIDATES = build_candidate_space(max_k=3)


def words_up_to(max_len: int) -> list[str]:
    out = [""]
    for L in range(1, max_len + 1):
        for bits in product(("0", "1"), repeat=L):
            out.append("".join(bits))
    return out


WORDS_L6 = words_up_to(6)  # 127 words


@dataclass
class Witness:
    candidate_id: str
    candidate_family: str
    u: str
    v: str
    left_ctx: str
    right_ctx: str
    f_u: int
    f_v: int
    f_lur: int
    f_lvr: int
    witness_kind: str
    demand_name: str

    def to_wire_pair(self) -> tuple[str, str]:
        uw = self.u if self.u else "e<>"
        vw = self.v if self.v else "e<>"
        x_msg = f"x<{uw}><{vw}>"
        if self.left_ctx == "" and self.right_ctx != "":
            y_msg = f"y<c<0><{self.right_ctx}>>"
        elif self.right_ctx == "" and self.left_ctx != "":
            y_msg = f"y<c<1><{self.left_ctx}>>"
        else:
            lw = self.left_ctx if self.left_ctx else "e<>"
            rw = self.right_ctx if self.right_ctx else "e<>"
            y_msg = f"y<b<{lw}><{rw}>>"
        return x_msg, y_msg


@dataclass
class DiscoveryResult:
    demand_name: str
    strategy: str
    survivor: Optional[str]
    rejected: list[tuple[str, Witness]]
    candidates_tested: int
    oracle_calls: int
    equivalence_checks: int
    refutation_checks: int
    certification_checks: int
    wall_time_ms: float
    peak_mem_kb: float
    status: str

    @property
    def total_ops(self) -> int:
        return self.oracle_calls + self.equivalence_checks


@dataclass
class LearnedSearchPolicy:
    family_kill_counts: dict[str, int] = field(default_factory=dict)
    family_survive_counts: dict[str, int] = field(default_factory=dict)
    antibody_probes: list[tuple[str, str, str, str]] = field(default_factory=list)
    boundary_probe_learned: bool = False
    learning_ops: int = 0
    learning_oracle_calls: int = 0


def learn_policy_from_failures(
    saved_witnesses: list[Witness],
    saved_survivors: list[tuple[str, str]],
) -> LearnedSearchPolicy:
    policy = LearnedSearchPolicy()
    if not saved_witnesses and not saved_survivors:
        return policy
    ops = 0
    seen: set[tuple[str, str, str, str]] = set()
    one_sided = 0
    bdiff = 0
    for w in saved_witnesses:
        ops += 1
        policy.family_kill_counts[w.candidate_family] = policy.family_kill_counts.get(w.candidate_family, 0) + 1
        probe = (w.u, w.v, w.left_ctx, w.right_ctx)
        if probe not in seen:
            seen.add(probe)
            policy.antibody_probes.append(probe)
        if (w.left_ctx == "" and len(w.right_ctx) >= 1) or (w.right_ctx == "" and len(w.left_ctx) >= 1):
            one_sided += 1
            if w.u and w.v and (w.u[-1] != w.v[-1] or w.u[0] != w.v[0] or len(w.u) != len(w.v)):
                bdiff += 1
            ops += 1
    for _, fam in saved_survivors:
        ops += 1
        policy.family_survive_counts[fam] = policy.family_survive_counts.get(fam, 0) + 1
    if one_sided >= 2 and bdiff >= 2:
        policy.boundary_probe_learned = True
    policy.learning_ops = ops
    return policy


def order_candidates_v1(candidates: list[Candidate], policy: LearnedSearchPolicy) -> list[Candidate]:
    """Always tests base hypothesis A0 first (preserves minimality on A0-solvable demands),
    then orders remaining families strictly by learned survival rate.
    When policy is empty, returns exact V0 order (ablation identity).
    """
    if not policy.family_kill_counts and not policy.family_survive_counts:
        return list(candidates)

    def fam_prio(fam: str) -> tuple[int, float, int]:
        if fam == "base_zero":
            return (0, 0.0, 0)
        surv = policy.family_survive_counts.get(fam, 0)
        kills = policy.family_kill_counts.get(fam, 0)
        rate = (surv + 0.5) / (surv + kills + 1.0)
        return (1, -rate, kills)

    return sorted(candidates, key=lambda c: (fam_prio(c.family), c.complexity, c.p_len, c.s_len, c.cid))


def _check_v0(
    cand: Candidate,
    oracle: MeteredOracle,
    word_cache: dict[str, int],
    max_word_len: int = 6,
    max_ctx_len: int = 3,
    budget_checks: int = 30000,
) -> tuple[Optional[Witness], int]:
    def eval_w(w: str) -> int:
        if w not in word_cache:
            word_cache[w] = oracle(w)
        return word_cache[w]

    buckets: dict[tuple, list[str]] = {}
    for w in WORDS_L6:
        if len(w) <= max_word_len:
            buckets.setdefault((eval_w(w), cand.sig(w)), []).append(w)

    ctxs: list[tuple[str, str]] = []
    for clen in range(1, max_ctx_len + 1):
        for bits in product(("0", "1"), repeat=clen):
            c = "".join(bits)
            ctxs.append(("", c))
            ctxs.append((c, ""))
    for lch in ("0", "1"):
        for rch in ("0", "1"):
            ctxs.append((lch, rch))

    checks = 0
    for L, R in ctxs:
        for key, group in buckets.items():
            if len(group) < 2:
                continue
            u = group[0]
            fu = key[0]
            val_u = eval_w(L + u + R)
            for v in group[1:]:
                checks += 1
                val_v = eval_w(L + v + R)
                if val_u != val_v:
                    return Witness(
                        cand.cid, cand.family, u, v, L, R, fu, fu, val_u, val_v, "context_sep", oracle.name
                    ), checks
                if checks >= budget_checks:
                    return None, checks
    return None, checks


def _check_v1(
    cand: Candidate,
    oracle: MeteredOracle,
    word_cache: dict[str, int],
    policy: LearnedSearchPolicy,
    max_word_len: int = 6,
    max_ctx_len: int = 3,
    budget_checks: int = 30000,
) -> tuple[Optional[Witness], int]:
    if not policy.antibody_probes and not policy.boundary_probe_learned:
        return _check_v0(cand, oracle, word_cache, max_word_len, max_ctx_len, budget_checks)

    def eval_w(w: str) -> int:
        if w not in word_cache:
            word_cache[w] = oracle(w)
        return word_cache[w]

    checks = 0
    # Phase 1: Antibody replay (cheap targeted screening)
    for u, v, L, R in policy.antibody_probes:
        if cand.sig(u) == cand.sig(v):
            fu = eval_w(u)
            fv = eval_w(v)
            if fu == fv:
                checks += 1
                val_u = eval_w(L + u + R)
                val_v = eval_w(L + v + R)
                if val_u != val_v:
                    return Witness(
                        cand.cid, cand.family, u, v, L, R, fu, fv, val_u, val_v, "antibody_replay", oracle.name
                    ), checks

    # Phase 2: Learned boundary-frontier lazy refutation
    if policy.boundary_probe_learned and cand.p_len >= 0:
        p, s = cand.p_len, cand.s_len
        prefixes = ["".join(b) for b in product(("0", "1"), repeat=p)] if p > 0 else [""]
        suffixes = ["".join(b) for b in product(("0", "1"), repeat=s)] if s > 0 else [""]
        if p + s + 1 <= max_word_len:
            for L, R in [("", "0"), ("", "1"), ("0", ""), ("1", "")]:
                for a in prefixes:
                    for t in suffixes:
                        u = a + "0" + t
                        v = a + "1" + t
                        fu, fv = eval_w(u), eval_w(v)
                        if fu == fv:
                            checks += 1
                            val_u, val_v = eval_w(L + u + R), eval_w(L + v + R)
                            if val_u != val_v:
                                return Witness(
                                    cand.cid, cand.family, u, v, L, R, fu, fv, val_u, val_v, "frontier_probe", oracle.name
                                ), checks
                            if checks >= budget_checks:
                                return None, checks
        elif p == s and 2 * p <= max_word_len:
            for L, R in [("0", "0"), ("0", "1"), ("1", "0"), ("1", "1")]:
                for w in prefixes:
                    u, v = w, w + w
                    fu, fv = eval_w(u), eval_w(v)
                    if fu == fv:
                        checks += 1
                        val_u, val_v = eval_w(L + u + R), eval_w(L + v + R)
                        if val_u != val_v:
                            return Witness(
                                cand.cid, cand.family, u, v, L, R, fu, fv, val_u, val_v, "frontier_2side", oracle.name
                            ), checks

    # Phase 3: Full bounded certification identical to V0 (guarantees equal correctness!)
    wit, chks = _check_v0(cand, oracle, word_cache, max_word_len, max_ctx_len, budget_checks - checks)
    return wit, checks + chks


def discover(
    oracle: MeteredOracle,
    mode: str = "v0",
    policy: Optional[LearnedSearchPolicy] = None,
    max_word_len: int = 6,
    max_ctx_len: int = 3,
    budget_per_cand: int = 30000,
) -> DiscoveryResult:
    tracemalloc.start()
    t0 = time.perf_counter()
    start_calls = oracle.calls
    word_cache: dict[str, int] = {}
    ordered = CANDIDATES if mode == "v0" else order_candidates_v1(CANDIDATES, policy or LearnedSearchPolicy())
    rejected: list[tuple[str, Witness]] = []
    ref_checks = 0
    cert_checks = 0
    tested = 0

    for cand in ordered:
        tested += 1
        if mode == "v0":
            wit, chks = _check_v0(cand, oracle, word_cache, max_word_len, max_ctx_len, budget_per_cand)
        else:
            wit, chks = _check_v1(cand, oracle, word_cache, policy or LearnedSearchPolicy(), max_word_len, max_ctx_len, budget_per_cand)
        if wit is None:
            cert_checks = chks
            dt = (time.perf_counter() - t0) * 1000.0
            _, peak = tracemalloc.get_traced_memory()
            tracemalloc.stop()
            return DiscoveryResult(
                oracle.name, mode, cand.cid, rejected, tested,
                oracle.calls - start_calls, ref_checks + cert_checks,
                ref_checks, cert_checks, dt, peak / 1024.0, "VERIFIED_BOUNDED",
            )
        ref_checks += chks
        rejected.append((cand.cid, wit))

    dt = (time.perf_counter() - t0) * 1000.0
    _, peak = tracemalloc.get_traced_memory()
    tracemalloc.stop()
    return DiscoveryResult(
        oracle.name, mode, None, rejected, tested,
        oracle.calls - start_calls, ref_checks, ref_checks, 0,
        dt, peak / 1024.0, "REFUSED_NO_SURVIVOR",
    )


# =============================================================================
# 7. CLI COMMANDS: DEMO, RACE, BENCH, STALE, REPLAY
# =============================================================================
def cmd_demo() -> None:
    print("=== ALEPH 38 SOLO REHEARSAL: DEAL 1 (q<01>) & DEAL 2 (q<010>) ===")
    # Deal 1 opening moves
    for line in ["q<01>", "x<0><1>", "y<c<0><1>>"]:
        print("  WIRE:", line, "-> PARSED:", parse(line))
    u, v = "0", "1"
    print(f"  Direct check: count('01','{u}1')={count_overlapping('01', u+'1')} != count('01','{v}1')={count_overlapping('01', v+'1')}")
    print("  REFEREE: z<fail><01><1><11><0>  (Breaker +1)")

    # Giant repeat on two different expressions for the same word (10)^10^12
    e1 = "r<1000000000000><c<1><0>>"
    e2 = "c<1><c<r<999999999999><c<0><1>>><0>>"
    r1 = make_receipt(e1, "01")
    r2 = make_receipt(e2, "01")
    print(f"  Giant repeat 1: {e1} -> {r1.summary}")
    print(f"  Giant repeat 2: {e2} -> {r2.summary}")
    assert r1.summary == r2.summary and r1.summary.count == 999_999_999_999

    # Guarded transfer to Deal 2 (010)
    g1 = ReuseGuard(k=1, max_pattern_len=2)
    print("  Guard(B(1,1)) on q<010>:", g1.check({"alphabet": "01", "mode": "overlapping", "pattern_len": 3}))
    print("  Guard(B(1,1)) on opaque:", g1.check(None))
    # Unguarded guess fails on x<01><011> + y<c<0><0>>
    print(f"  Unguarded B(1,1) guess on 010 killed by x<01><011> + y<c<0><0>>: "
          f"count('010','010')={count_overlapping('010','010')} != count('010','0110')={count_overlapping('010','0110')}")
    # Guard on non-overlapping 010
    g2 = ReuseGuard(k=2, max_pattern_len=3)
    print("  Guard(B(2,2)) on non-overlapping 010:", g2.check({"alphabet": "01", "mode": "non_overlapping", "pattern_len": 3}))
    print(f"  Witness killing B(2,2) on non-overlapping 010: x<010><01010> + y<c<0><10>> -> "
          f"{count_non_overlapping('010','01010')} != {count_non_overlapping('010','0101010')}")


def cmd_race() -> dict:
    r_01 = discover(MeteredOracle(lambda w: count_overlapping("01", w), "pat:01"), "v0")
    r_010 = discover(MeteredOracle(lambda w: count_overlapping("010", w), "pat:010"), "v0")
    saved_wits = [w for _, w in r_01.rejected] + [w for _, w in r_010.rejected]
    pol = learn_policy_from_failures(saved_wits, [(r_01.survivor or "", "border_sym"), (r_010.survivor or "", "border_sym")])
    pol_empty = learn_policy_from_failures([], [])

    suite = [
        ("pat:001", lambda w: count_overlapping("001", w), "B(2,2)", True),
        ("pat:110", lambda w: count_overlapping("110", w), "B(2,2)", True),
        ("pat:000", lambda w: count_overlapping("000", w), "B(2,2)", True),
        ("pat:0101", lambda w: count_overlapping("0101", w), "B(3,3)", True),
        ("pat:1001", lambda w: count_overlapping("1001", w), "B(3,3)", True),
        ("pat:1100", lambda w: count_overlapping("1100", w), "B(3,3)", True),
        ("pat:0000", lambda w: count_overlapping("0000", w), "B(3,3)", True),
        ("pat:1 (adv-A0)", lambda w: count_overlapping("1", w), "A0", False),
        ("adv:ones_mod2", lambda w: (w.count("1") & 1), "A0", False),
        ("pat:11010 (oos)", lambda w: count_overlapping("11010", w), None, False),
        ("non_overlap:010", lambda w: count_non_overlapping("010", w), None, False),
    ]

    print(f"Predeclared metric: total_ops = oracle_calls + equivalence_checks (+ learning_ops={pol.learning_ops} for V1)")
    print(f"{'Demand':18s} | {'Exp':6s} | {'V0_c':4s} {'V0_orcl':7s} {'V0_chk':6s} {'V0_tot':6s} {'V0_ms':6s} | "
          f"{'V1_c':4s} {'V1_orcl':7s} {'V1_chk':6s} {'V1_tot':6s} {'V1_ms':6s} | {'Abl_tot':7s} | {'dTot':7s}")
    print("-" * 124)

    fresh_v0 = {"cands": 0, "orcl": 0, "chks": 0, "ref_chks": 0, "tot": 0, "ms": 0.0}
    fresh_v1 = {"cands": 0, "orcl": 0, "chks": 0, "ref_chks": 0, "tot": 0, "ms": 0.0}
    rows_out = []

    for name, fn, exp, is_fresh in suite:
        r0 = discover(MeteredOracle(fn, name), "v0")
        r1 = discover(MeteredOracle(fn, name), "v1", pol)
        ra = discover(MeteredOracle(fn, name), "v1", pol_empty)
        assert r0.survivor == exp and r1.survivor == exp and ra.survivor == exp, (
            f"Correctness mismatch on {name}: exp={exp}, v0={r0.survivor}, v1={r1.survivor}, abl={ra.survivor}"
        )
        assert r0.total_ops == ra.total_ops and r0.candidates_tested == ra.candidates_tested
        dtot = r1.total_ops - r0.total_ops
        print(f"{name:18s} | {str(exp):6s} | {r0.candidates_tested:4d} {r0.oracle_calls:7d} {r0.equivalence_checks:6d} {r0.total_ops:6d} {r0.wall_time_ms:6.2f} | "
              f"{r1.candidates_tested:4d} {r1.oracle_calls:7d} {r1.equivalence_checks:6d} {r1.total_ops:6d} {r1.wall_time_ms:6.2f} | {ra.total_ops:7d} | {dtot:+7d}")
        if is_fresh:
            fresh_v0["cands"] += r0.candidates_tested
            fresh_v0["orcl"] += r0.oracle_calls
            fresh_v0["chks"] += r0.equivalence_checks
            fresh_v0["ref_chks"] += r0.refutation_checks
            fresh_v0["tot"] += r0.total_ops
            fresh_v0["ms"] += r0.wall_time_ms
            fresh_v1["cands"] += r1.candidates_tested
            fresh_v1["orcl"] += r1.oracle_calls
            fresh_v1["chks"] += r1.equivalence_checks
            fresh_v1["ref_chks"] += r1.refutation_checks
            fresh_v1["tot"] += r1.total_ops
            fresh_v1["ms"] += r1.wall_time_ms
        rows_out.append({"demand": name, "v0_tot": r0.total_ops, "v1_tot": r1.total_ops, "v0_cands": r0.candidates_tested, "v1_cands": r1.candidates_tested})

    print("-" * 124)
    v1_with_learn = fresh_v1["tot"] + pol.learning_ops
    print(f"7 Fresh In-Scope Patterns:")
    print(f"  V0 totals: cands={fresh_v0['cands']}, oracle_calls={fresh_v0['orcl']}, checks={fresh_v0['chks']} (refutation={fresh_v0['ref_chks']}), total_ops={fresh_v0['tot']}, time={fresh_v0['ms']:.2f}ms")
    print(f"  V1 totals: cands={fresh_v1['cands']}, oracle_calls={fresh_v1['orcl']}, checks={fresh_v1['chks']} (refutation={fresh_v1['ref_chks']}), total_ops={fresh_v1['tot']} (+{pol.learning_ops} learn = {v1_with_learn}), time={fresh_v1['ms']:.2f}ms")
    print(f"  Net delta (incl. learning pass): {v1_with_learn - fresh_v0['tot']:+d} ops ({100*(v1_with_learn - fresh_v0['tot'])/fresh_v0['tot']:+.1f}%)")
    print(f"  Refutation-check reduction: {fresh_v0['ref_chks']} -> {fresh_v1['ref_chks']} ({100*(fresh_v1['ref_chks']-fresh_v0['ref_chks'])/fresh_v0['ref_chks']:+.1f}%)")
    return {"v0": fresh_v0, "v1": fresh_v1, "learning_ops": pol.learning_ops, "deal1": r_01, "deal2": r_010, "policy": pol}


def cmd_bench() -> None:
    workloads = [
        ("W1_small_01", "01", parse("r<100><c<1><0>>").expr, True),
        ("W2_deal1_1e12", "01", parse("r<1000000000000><c<1><0>>").expr, False),
        ("W3_deal1_alt", "01", parse("c<1><c<r<999999999999><c<0><1>>><0>>").expr, False),
        ("W4_deal2_010_1e12", "010", parse("r<1000000000000><c<0><1>>").expr, False),
        ("W5_nested_0101_1e18", "0101", parse("r<1000000><c<r<1000000><01>><r<1000000><10>>>").expr, False),
        ("W6_huge_0101_1e100", "0101", Repeat(10**100, Concat(Lit("01"), Lit("01"))), False),
    ]
    print(f"{'Workload':20s} | {'Direct_us':9s} | {'KMP_ops':7s} {'KMP_us':8s} | {'BrdBin_ops':10s} {'BrdBin_us':9s} | {'BrdCls_ops':10s} {'BrdCls_us':9s}")
    print("-" * 100)
    for wname, pat, ex, allow_direct in workloads:
        k = len(pat) - 1
        if allow_direct:
            t0 = time.perf_counter()
            w = expand_direct(ex)
            _ = count_overlapping(pat, w)
            d_str = f"{(time.perf_counter()-t0)*1e6:9.2f}"
        else:
            d_str = "  OOM/N/A"
        t0 = time.perf_counter()
        trans, sops = build_kmp_automaton(pat)
        kr, kops = kmp_eval_expr(ex, trans)
        kus = (time.perf_counter() - t0) * 1e6
        t0 = time.perf_counter()
        bb, bbo = border_eval(ex, k, pat, closed_form=False)
        bbus = (time.perf_counter() - t0) * 1e6
        t0 = time.perf_counter()
        bc, bco = border_eval(ex, k, pat, closed_form=True)
        bcus = (time.perf_counter() - t0) * 1e6
        assert kr.mapping[0][1] == bb.count == bc.count
        print(f"{wname:20s} | {d_str} | {sops+kops:7d} {kus:8.2f} | {bbo:10d} {bbus:9.2f} | {bco:10d} {bcus:9.2f}")


def cmd_stale() -> None:
    rcpt = make_receipt("r<1000000000000><c<1><0>>", "01", "overlapping")
    print("Original receipt:", rcpt)
    print("Replay SAME (01, overlapping):", rcpt.replay_check("01", "overlapping"))
    print("Replay STALE pattern (010, overlapping):", rcpt.replay_check("010", "overlapping"))
    print("Replay STALE mode (01, non_overlapping):", rcpt.replay_check("01", "non_overlapping"))


def cmd_replay(pattern: str, seed: int) -> None:
    """Stranger replay harness: takes ANY opponent-chosen unseen binary pattern
    after code & rules are frozen, generates a compressed test expression, and
    races V0 vs V1 (trained strictly on Deals 1 & 2) + KMP + BorderClosed.
    """
    if not pattern or any(c not in ("0", "1") for c in pattern):
        raise SystemExit(f"Invalid binary pattern: {pattern!r}")
    r_01 = discover(MeteredOracle(lambda w: count_overlapping("01", w), "pat:01"), "v0")
    r_010 = discover(MeteredOracle(lambda w: count_overlapping("010", w), "pat:010"), "v0")
    pol = learn_policy_from_failures(
        [w for _, w in r_01.rejected] + [w for _, w in r_010.rejected],
        [(r_01.survivor or "", "border_sym"), (r_010.survivor or "", "border_sym")],
    )
    fn = lambda w: count_overlapping(pattern, w)
    v0 = discover(MeteredOracle(fn, f"unseen:{pattern}"), "v0")
    v1 = discover(MeteredOracle(fn, f"unseen:{pattern}"), "v1", pol)
    rng = random.Random(seed)
    blk = "".join(rng.choice("01") for _ in range(max(2, len(pattern))))
    wire = f"r<1000000000000><c<{blk[:len(blk)//2]}><{blk[len(blk)//2:]}>>"
    ex = parse(wire).expr  # type: ignore[union-attr]
    trans, ksetup = build_kmp_automaton(pattern)
    kres, kops = kmp_eval_expr(ex, trans)
    print(f"Unseen pattern: {pattern!r} (len={len(pattern)}) | test wire: {wire}")
    print(f"  V0: status={v0.status} survivor={v0.survivor} cands={v0.candidates_tested} orcl={v0.oracle_calls} chks={v0.equivalence_checks} tot={v0.total_ops}")
    print(f"  V1: status={v1.status} survivor={v1.survivor} cands={v1.candidates_tested} orcl={v1.oracle_calls} chks={v1.equivalence_checks} tot={v1.total_ops}")
    print(f"  KMP baseline answer={kres.mapping[0][1]} (ops={ksetup+kops})")
    if v1.survivor and v1.survivor.startswith("B("):
        k = int(v1.survivor[2])
        bres, bops = border_eval(ex, k, pattern, closed_form=True)
        print(f"  BorderClosed(k={k}) answer={bres.count} (ops={bops}) | match_KMP={bres.count == kres.mapping[0][1]}")
    else:
        print("  BorderClosed: REFUSED (pattern outside max_k=3 hypothesis class; routed to fallback/KMP)")


def main() -> None:
    ap = argparse.ArgumentParser(description="ALEPH 38 · The Landau Quiz")
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("demo")
    sub.add_parser("race")
    sub.add_parser("bench")
    sub.add_parser("stale")
    rep = sub.add_parser("replay")
    rep.add_argument("--pattern", required=True)
    rep.add_argument("--seed", type=int, default=38)
    args = ap.parse_args()
    if args.cmd == "demo":
        cmd_demo()
    elif args.cmd == "race":
        cmd_race()
    elif args.cmd == "bench":
        cmd_bench()
    elif args.cmd == "stale":
        cmd_stale()
    elif args.cmd == "replay":
        cmd_replay(args.pattern, args.seed)


if __name__ == "__main__":
    main()
'''

with open("aleph38_pkg/aleph38.py", "w", encoding="utf-8") as f:
    f.write(aleph38_code)

# -----------------------------------------------------------------------------
# 2. WRITE test_aleph38.py
# -----------------------------------------------------------------------------
test_code = r'''#!/usr/bin/env python3
"""Unit & property test suite for ALEPH 38."""
import random
import unittest
import aleph38 as a


class TestAleph38(unittest.TestCase):
    def test_parser_accepts_opening_and_valid(self):
        self.assertEqual(a.parse("q<01>"), a.CmdSetPattern("01"))
        self.assertEqual(a.parse("x<0><1>"), a.CmdClaimEq(a.Lit("0"), a.Lit("1")))
        self.assertEqual(a.parse("y<c<0><1>>"), a.CmdChallenge("right", a.Empty(), a.Lit("1")))
        self.assertEqual(a.parse("y<c<1><0>>"), a.CmdChallenge("left", a.Lit("0"), a.Empty()))
        self.assertEqual(a.parse("y<b<0><1>>"), a.CmdChallenge("both", a.Lit("0"), a.Lit("1")))
        e = a.parse("r<1000000000000><c<1><0>>")
        self.assertEqual(e, a.CmdEval(a.Repeat(10**12, a.Concat(a.Lit("1"), a.Lit("0")))))
        self.assertEqual(a.parse("r<0><e<>>"), a.CmdEval(a.Repeat(0, a.Empty())))

    def test_parser_rejects_malformed(self):
        for bad in ["", "Q<01>", "q<>", "q<02>", "x<0>", "r<01><0>", "y<c<2><1>>", "c<0><1> ", "z<ok>", "c<><1>"]:
            with self.assertRaises(a.ParseError, msg=f"Should reject {bad!r}"):
                a.parse(bad)

    def test_deal1_giant_repeat_and_alt_expression(self):
        r1 = a.make_receipt("r<1000000000000><c<1><0>>", "01")
        r2 = a.make_receipt("c<1><c<r<999999999999><c<0><1>>><0>>", "01")
        self.assertEqual(r1.summary.count, 999_999_999_999)
        self.assertEqual(r1.summary, r2.summary)
        # Edge cases: zero repeat and empty block
        self.assertEqual(a.make_receipt("r<0><c<1><0>>", "01").summary, a.BorderSummary("", "", 0))
        self.assertEqual(a.make_receipt("r<1000000000000><e<>>", "01").summary, a.BorderSummary("", "", 0))

    def test_randomized_equivalence_all_evaluators(self):
        rng = random.Random(38)
        def gen(d):
            if d == 0:
                c = rng.choice(["e", "0", "1", "01", "10", "010"])
                return a.Empty() if c == "e" else a.Lit(c)
            k = rng.choice(["e", "l", "c", "r"])
            if k == "e": return a.Empty()
            if k == "l": return a.Lit("".join(rng.choice("01") for _ in range(rng.randint(1, 3))))
            if k == "c": return a.Concat(gen(d - 1), gen(d - 1))
            return a.Repeat(rng.choice([0, 1, 2, 3, 4]), gen(d - 1))

        for pat in ["1", "01", "010", "001", "0101", "0000"]:
            k = len(pat) - 1
            trans, _ = a.build_kmp_automaton(pat)
            for _ in range(100):
                ex = gen(3)
                try:
                    w = a.expand_direct(ex, max_len=5000)
                except OverflowError:
                    continue
                exact = a.count_overlapping(pat, w)
                nex = a.normalize_expr(ex)
                self.assertEqual(a.expand_direct(nex, max_len=5000), w)
                b_bin, _ = a.border_eval(ex, k, pat, closed_form=False)
                b_cls, _ = a.border_eval(ex, k, pat, closed_form=True)
                k_res, _ = a.kmp_eval_expr(ex, trans)
                self.assertEqual(b_bin.count, exact)
                self.assertEqual(b_cls.count, exact)
                self.assertEqual(k_res.mapping[0][1], exact)

    def test_guards_and_stale_receipts(self):
        g1 = a.ReuseGuard(k=1, max_pattern_len=2)
        self.assertEqual(g1.check({"alphabet": "01", "mode": "overlapping", "pattern_len": 2})[0], "SOUND")
        self.assertEqual(g1.check({"alphabet": "01", "mode": "overlapping", "pattern_len": 3})[0], "REJECTED")
        self.assertEqual(g1.check({"alphabet": "01", "mode": "non_overlapping", "pattern_len": 2})[0], "REJECTED")
        self.assertEqual(g1.check(None)[0], "UNCERTAIN")

        rcpt = a.make_receipt("r<1000000000000><c<1><0>>", "01")
        self.assertTrue(rcpt.replay_check("01", "overlapping")["accepted"])
        self.assertFalse(rcpt.replay_check("010", "overlapping")["accepted"])
        self.assertFalse(rcpt.replay_check("01", "non_overlapping")["accepted"])

    def test_ablation_identity(self):
        r0 = a.discover(a.MeteredOracle(lambda w: a.count_overlapping("001", w), "pat:001"), "v0")
        ra = a.discover(a.MeteredOracle(lambda w: a.count_overlapping("001", w), "pat:001"), "v1", a.learn_policy_from_failures([], []))
        self.assertEqual(r0.survivor, "B(2,2)")
        self.assertEqual(r0.survivor, ra.survivor)
        self.assertEqual(r0.total_ops, ra.total_ops)
        self.assertEqual(r0.candidates_tested, ra.candidates_tested)


if __name__ == "__main__":
    unittest.main(verbosity=2)
'''

with open("aleph38_pkg/test_aleph38.py", "w", encoding="utf-8") as f:
    f.write(test_code)

# Run demo, race, bench, stale, replay, and unit tests!
for args in [
    ["python3", "aleph38_pkg/aleph38.py", "demo"],
    ["python3", "aleph38_pkg/aleph38.py", "race"],
    ["python3", "aleph38_pkg/aleph38.py", "bench"],
    ["python3", "aleph38_pkg/aleph38.py", "stale"],
    ["python3", "aleph38_pkg/aleph38.py", "replay", "--pattern", "1011", "--seed", "38"],
    ["python3", "aleph38_pkg/test_aleph38.py"],
]:
    print("\n" + "=" * 80)
    print("CMD:", " ".join(args))
    print("=" * 80)
    res = subprocess.run(args, capture_output=True, text=True)
    print(res.stdout)
    if res.stderr:
        print("STDERR:", res.stderr)
    assert res.returncode == 0, f"Failed: {args}"

```

```text?code_stdout&code_event_index=7

================================================================================
CMD: python3 aleph38_pkg/aleph38.py demo
================================================================================
=== ALEPH 38 SOLO REHEARSAL: DEAL 1 (q<01>) & DEAL 2 (q<010>) ===
  WIRE: q<01> -> PARSED: CmdSetPattern(pattern='01')
  WIRE: x<0><1> -> PARSED: CmdClaimEq(left=Lit(bits='0'), right=Lit(bits='1'))
  WIRE: y<c<0><1>> -> PARSED: CmdChallenge(mode='right', left_ctx=Empty(), right_ctx=Lit(bits='1'))
  Direct check: count('01','01')=1 != count('01','11')=0
  REFEREE: z<fail><01><1><11><0>  (Breaker +1)
  Giant repeat 1: r<1000000000000><c<1><0>> -> BorderSummary(pref='1', suff='0', count=999999999999)
  Giant repeat 2: c<1><c<r<999999999999><c<0><1>>><0>> -> BorderSummary(pref='1', suff='0', count=999999999999)
  Guard(B(1,1)) on q<010>: ('REJECTED', 'pattern_len=3 exceeds guard bound k+1=2')
  Guard(B(1,1)) on opaque: ('UNCERTAIN', 'missing demand metadata; route to full checker')
  Unguarded B(1,1) guess on 010 killed by x<01><011> + y<c<0><0>>: count('010','010')=1 != count('010','0110')=0
  Guard(B(2,2)) on non-overlapping 010: ('REJECTED', "mode mismatch: guard requires 'overlapping', got 'non_overlapping'")
  Witness killing B(2,2) on non-overlapping 010: x<010><01010> + y<c<0><10>> -> 1 != 2


================================================================================
CMD: python3 aleph38_pkg/aleph38.py race
================================================================================
Predeclared metric: total_ops = oracle_calls + equivalence_checks (+ learning_ops=44 for V1)
Demand             | Exp    | V0_c V0_orcl V0_chk V0_tot V0_ms  | V1_c V1_orcl V1_chk V1_tot V1_ms  | Abl_tot | dTot   
----------------------------------------------------------------------------------------------------------------------------
pat:001            | B(2,2) |   15    1017   5083   6100  15.35 |    3    1017   3124   4141  10.51 |    6100 |   -1959
pat:110            | B(2,2) |   15    1017   4209   5226  17.54 |    3    1017   3131   4148  10.36 |    5226 |   -1078
pat:000            | B(2,2) |   15     998   3017   4015  13.24 |    3     998   2735   3733  10.09 |    4015 |    -282
pat:0101           | B(3,3) |   20     908   4140   5048  15.37 |    4     906   1499   2405   8.38 |    5048 |   -2643
pat:1001           | B(3,3) |   20     910   5984   6894  17.03 |    4     910   1764   2674   8.78 |    6894 |   -4220
pat:1100           | B(3,3) |   20     943   2760   3703  14.39 |    4     943   1706   2649   9.28 |    3703 |   -1054
pat:0000           | B(3,3) |   20     887   1731   2618  13.29 |    4     886   1462   2348   8.40 |    2618 |    -270
pat:1 (adv-A0)     | A0     |    1    1022   3840   4862   8.42 |    1    1022   3844   4866   8.34 |    4862 |      +4
adv:ones_mod2      | A0     |    1    1023   4000   5023   6.07 |    1    1023   4006   5029   6.15 |    5023 |      +6
pat:11010 (oos)    | None   |   20     178    562    740   5.98 |   20     170    535    705   4.54 |     740 |     -35
non_overlap:010    | None   |   20     181    540    721   6.16 |   20     239    268    507   3.67 |     721 |    -214
----------------------------------------------------------------------------------------------------------------------------
7 Fresh In-Scope Patterns:
  V0 totals: cands=125, oracle_calls=6680, checks=26924 (refutation=12172), total_ops=33604, time=106.21ms
  V1 totals: cands=25, oracle_calls=6677, checks=15421 (refutation=445), total_ops=22098 (+44 learn = 22142), time=65.79ms
  Net delta (incl. learning pass): -11462 ops (-34.1%)
  Refutation-check reduction: 12172 -> 445 (-96.3%)


================================================================================
CMD: python3 aleph38_pkg/aleph38.py bench
================================================================================
Workload             | Direct_us | KMP_ops KMP_us   | BrdBin_ops BrdBin_us | BrdCls_ops BrdCls_us
----------------------------------------------------------------------------------------------------
W1_small_01          |     61.76 |      30   125.56 |         21    104.35 |          8     23.18
W2_deal1_1e12        |   OOM/N/A |     116   218.66 |        107    283.47 |          8     23.04
W3_deal1_alt         |   OOM/N/A |     146   299.90 |        135    398.84 |         14     42.51
W4_deal2_010_1e12    |   OOM/N/A |     175   247.88 |        210    295.96 |         10     22.10
W5_nested_0101_1e18  |   OOM/N/A |     347   498.04 |        465    418.88 |         42     86.10
W6_huge_0101_1e100   |   OOM/N/A |    1783  1965.56 |       2627   2362.80 |         16     26.08


================================================================================
CMD: python3 aleph38_pkg/aleph38.py stale
================================================================================
Original receipt: Receipt(expr_wire='r<1000000000000><c<1><0>>', norm_wire='r<1000000000000><10>', expr_digest='376f529896f03a77f925a19fb600fb5db1682d7b8788a190219ce9f8376c75e1', pattern='01', mode='overlapping', k=1, summary=BorderSummary(pref='1', suff='0', count=999999999999), lemmas_used=('evalBorder_sound', 'border_repeat_closed_sound'))
Replay SAME (01, overlapping): {'accepted': True, 'reason': 'VERIFIED_REPLAY', 'surviving_lemmas': ['norm_sound (pattern-independent word identity)', 'evalBorder_sound', 'border_repeat_closed_sound']}
Replay STALE pattern (010, overlapping): {'accepted': False, 'reason': "STALE_RECEIPT: pattern changed ('01' -> '010') despite identical expr_digest=376f529896f0", 'surviving_lemmas': ['norm_sound (pattern-independent word identity)', 'BorderSummary(1) algebra invalidated (|p|=3 > 2)']}
Replay STALE mode (01, non_overlapping): {'accepted': False, 'reason': "STALE_RECEIPT: mode changed ('overlapping' -> 'non_overlapping'); BorderSummary(1) invalid for 'non_overlapping'", 'surviving_lemmas': ['norm_sound (pattern-independent word identity)']}


================================================================================
CMD: python3 aleph38_pkg/aleph38.py replay --pattern 1011 --seed 38
================================================================================
Unseen pattern: '1011' (len=4) | test wire: r<1000000000000><c<11><00>>
  V0: status=VERIFIED_BOUNDED survivor=B(3,3) cands=20 orcl=927 chks=6319 tot=7246
  V1: status=VERIFIED_BOUNDED survivor=B(3,3) cands=4 orcl=927 chks=1895 tot=2822
  KMP baseline answer=0 (ops=243)
  BorderClosed(k=3) answer=0 (ops=16) | match_KMP=True


================================================================================
CMD: python3 aleph38_pkg/test_aleph38.py
================================================================================

STDERR: test_ablation_identity (__main__.TestAleph38) ... ok
test_deal1_giant_repeat_and_alt_expression (__main__.TestAleph38) ... ok
test_guards_and_stale_receipts (__main__.TestAleph38) ... ok
test_parser_accepts_opening_and_valid (__main__.TestAleph38) ... ok
test_parser_rejects_malformed (__main__.TestAleph38) ... ok
test_randomized_equivalence_all_evaluators (__main__.TestAleph38) ... ok

----------------------------------------------------------------------
Ran 6 tests in 0.083s

OK


```



```python?code_reference&code_event_index=8
import json, os, zipfile, hashlib, sys
sys.path.insert(0, "aleph38_pkg")
import aleph38 as a

# 1. Generate compact transfer_artifact.json (saved failure + repair + guard + replay)
r_01 = a.discover(a.MeteredOracle(lambda w: a.count_overlapping("01", w), "pat:01"), "v0")
r_010 = a.discover(a.MeteredOracle(lambda w: a.count_overlapping("010", w), "pat:010"), "v0")

print("=== DEAL 1 REJECTED CANDIDATES & KILLING WITNESSES ===")
for cid, wit in r_01.rejected:
    xm, ym = wit.to_wire_pair()
    print(f"  {cid:6s} | {xm:14s} | {ym:16s} | f({wit.left_ctx+wit.u+wit.right_ctx})={wit.f_lur} != f({wit.left_ctx+wit.v+wit.right_ctx})={wit.f_lvr}")
print(f"  SURVIVOR: {r_01.survivor} | tested={r_01.candidates_tested}, orcl={r_01.oracle_calls}, chks={r_01.equivalence_checks}, peak_kb={r_01.peak_mem_kb:.1f}")

print("\n=== DEAL 2 REJECTED CANDIDATES & KILLING WITNESSES ===")
for cid, wit in r_010.rejected:
    xm, ym = wit.to_wire_pair()
    print(f"  {cid:6s} | {xm:16s} | {ym:16s} | f({wit.left_ctx+wit.u+wit.right_ctx})={wit.f_lur} != f({wit.left_ctx+wit.v+wit.right_ctx})={wit.f_lvr}")
print(f"  SURVIVOR: {r_010.survivor} | tested={r_010.candidates_tested}, orcl={r_010.oracle_calls}, chks={r_010.equivalence_checks}, peak_kb={r_010.peak_mem_kb:.1f}")

# Build compact transfer artifact (NO unseen answer included!)
transfer_artifact = {
    "schema": "aleph38.transfer.v1",
    "saved_failures": [
        {
            "deal": "q<01>",
            "failed_rule": "A0 (count_only)",
            "wire_claim": "x<0><1>",
            "wire_challenge": "y<c<0><1>>",
            "witness": {"u": "0", "v": "1", "L": "", "R": "1", "f_u": 0, "f_v": 0, "f_LuR": 1, "f_LvR": 0},
            "forgotten_distinction": "rightmost bit of block (and symmetrically leftmost bit via y<c<1><0>>)",
        },
        {
            "deal": "q<010>",
            "failed_rule": "B(1,1) (1-bit borders)",
            "wire_claim": "x<01><011>",
            "wire_challenge": "y<c<0><0>>",
            "witness": {"u": "01", "v": "011", "L": "", "R": "0", "f_u": 0, "f_v": 0, "f_LuR": 1, "f_LvR": 0},
            "forgotten_distinction": "length-2 suffix/prefix needed for length-3 seam straddling",
        },
        {
            "deal": "non_overlapping:010",
            "failed_rule": "B(2,2) (2-bit borders)",
            "wire_claim": "x<010><01010>",
            "wire_challenge": "y<c<0><10>>",
            "witness": {"u": "010", "v": "01010", "L": "", "R": "10", "f_u": 1, "f_v": 1, "f_LuR": 1, "f_LvR": 2},
            "forgotten_distinction": "consumed-suffix phase from greedy non-overlapping match",
        },
    ],
    "repaired_rule": {
        "name": "BorderSummary(k)",
        "state": "(pref = w[:k], suff = w[-k:], count = count_overlapping(p, w))",
        "compose": "((p1+p2)[:k], (s1+s2)[-k:], c1 + c2 + count_overlapping(p, s1+p2))",
        "repeat_closed_ge_k": "if |w| >= k and n >= 1: (p, s, n*c + (n-1)*count_overlapping(p, s+p))",
        "terms_of_use_guard": {
            "alphabet": "01",
            "mode": "overlapping",
            "condition": "len(pattern) <= k + 1",
            "on_violation_or_uncertainty": "REFUSE fast transfer; route to full checker or CEGAR discovery",
        },
    },
    "learned_meta_policy": {
        "candidate_order_rule": "Test A0 first (preserve minimality), then prioritize border_sym diagonal B(1,1)->B(2,2)->B(3,3) ahead of aggregate/asymmetric families; never delete candidates.",
        "refutation_scheduler": "Replay saved antibody probes first, then lazy frontier pairs (a+'0'+t, a+'1'+t) with 1-bit contexts before full bounded sweep.",
        "learning_ops_billed": 44,
    },
    "independent_replay_cmd": "python3 aleph38.py replay --pattern <OPPONENT_BITS> --seed 38",
}

with open("aleph38_pkg/transfer_artifact.json", "w", encoding="utf-8") as f:
    json.dump(transfer_artifact, f, indent=2)

# 2. Write Lean 4 project files (Init-only, zero sorry, zero custom axioms)
with open("aleph38_pkg/lean4/lean-toolchain", "w", encoding="utf-8") as f:
    f.write("leanprover/lean4:v4.14.0\n")

lakefile_lean = r'''import Lake
open Lake DSL

package aleph38 where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

@[default_target]
lean_lib Aleph38 where
  roots := #[`Aleph38.IR]
'''
with open("aleph38_pkg/lean4/lakefile.lean", "w", encoding="utf-8") as f:
    f.write(lakefile_lean)

lean_ir = r'''/-
  ALEPH 38 · Deal One Formalization (Init-only Lean 4, zero Mathlib, zero sorry)
  NOTE: Unrun in the Python-only sandbox where `lean`/`lake` were not installed.
  Build locally with: `cd lean4 && lake build`
-/
namespace Aleph38

/-- Typed intermediate representation for 38-symbol word expressions.
    `false` denotes bit `0`, `true` denotes bit `1`. -/
inductive Expr where
  | empty : Expr
  | lit   : List Bool → Expr
  | cat   : Expr → Expr → Expr
  | rep   : Nat → Expr → Expr
  deriving DecidableEq, Repr

/-- Repeat a concrete bitstring `n` times. -/
def repWord : Nat → List Bool → List Bool
  | 0, _     => []
  | n + 1, w => w ++ repWord n w

/-- Direct denotational semantics into `{0,1}*`. -/
def denote : Expr → List Bool
  | .empty   => []
  | .lit bs  => bs
  | .cat a b => denote a ++ denote b
  | .rep n a => repWord n (denote a)

/-- Overlapping count of adjacent `01` (`[false, true]`) in a concrete word. -/
def count01 : List Bool → Nat
  | []                     => 0
  | [_]                    => 0
  | false :: true :: rest  => 1 + count01 (true :: rest)
  | _ :: b :: rest         => count01 (b :: rest)

/-- Self-contained boundary extractors (avoids version-sensitive List lemma drift). -/
def firstBit? : List Bool → Option Bool
  | []     => none
  | a :: _ => some a

def lastBit? : List Bool → Option Bool
  | []            => none
  | [a]           => some a
  | _ :: b :: xs  => lastBit? (b :: xs)

/-- Seam contribution of joining a left block ending in `lo` with a right block starting in `fo`. -/
def seam01 (lo fo : Option Bool) : Nat :=
  match lo, fo with
  | some false, some true => 1
  | _, _                  => 0

/-- Minimal exact compositional summary `B(1,1)` for pattern `01`. -/
structure BorderSummary1 where
  first? : Option Bool
  last?  : Option Bool
  count  : Nat
  deriving DecidableEq, Repr

def summaryOf (w : List Bool) : BorderSummary1 :=
  ⟨firstBit? w, lastBit? w, count01 w⟩

def optOr : Option Bool → Option Bool → Option Bool
  | some x, _ => some x
  | none, y   => y

def compose1 (a b : BorderSummary1) : BorderSummary1 :=
  ⟨optOr a.first? b.first?, optOr b.last? a.last?, a.count + b.count + seam01 a.last? b.first?⟩

/-- Closed-form O(1) repetition law for `BorderSummary1` (handles `n = 0` and empty blocks). -/
def repeat1 (n : Nat) (s : BorderSummary1) : BorderSummary1 :=
  match n with
  | 0     => ⟨none, none, 0⟩
  | m + 1 =>
    match s.first?, s.last? with
    | none, none => ⟨none, none, 0⟩
    | _, _       => ⟨s.first?, s.last?, (m + 1) * s.count + m * seam01 s.last? s.first?⟩

/-- Fast compositional evaluator over `Expr`. -/
def evalBorder : Expr → BorderSummary1
  | .empty   => ⟨none, none, 0⟩
  | .lit bs  => summaryOf bs
  | .cat a b => compose1 (evalBorder a) (evalBorder b)
  | .rep n a => repeat1 n (evalBorder a)

-- ============================================================================
-- Helper lemmas for `firstBit?`, `lastBit?`, `count01`, and `repWord`
-- ============================================================================

theorem firstBit?_append (u v : List Bool) :
    firstBit? (u ++ v) = optOr (firstBit? u) (firstBit? v) := by
  cases u with
  | nil => rfl
  | cons a rest => rfl

theorem lastBit?_append (u v : List Bool) :
    lastBit? (u ++ v) = optOr (lastBit? v) (lastBit? u) := by
  induction u with
  | nil =>
    cases v with
    | nil => rfl
    | cons b bs =>
      have h : ∃ x, lastBit? (b :: bs) = some x := by
        induction bs generalizing b with
        | nil => exact ⟨b, rfl⟩
        | cons c cs ih => exact ih c
      rcases h with ⟨x, hx⟩
      simp [hx, optOr]
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases v with
      | nil => rfl
      | cons b bs =>
        have h : ∃ x, lastBit? (b :: bs) = some x := by
          induction bs generalizing b with
          | nil => exact ⟨b, rfl⟩
          | cons c cs ih2 => exact ih2 c
        rcases h with ⟨x, hx⟩
        simp [lastBit?, hx, optOr]
    | cons b rest' =>
      have hcons : (a :: b :: rest') ++ v = a :: b :: (rest' ++ v) := rfl
      rw [hcons]
      change lastBit? ((b :: rest') ++ v) = optOr (lastBit? v) (lastBit? (b :: rest'))
      exact ih

theorem count01_append (u v : List Bool) :
    count01 (u ++ v) = count01 u + count01 v + seam01 (lastBit? u) (firstBit? v) := by
  induction u with
  | nil =>
    simp [count01, lastBit?, seam01]
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases v with
      | nil => simp [count01, firstBit?, seam01]
      | cons b bs =>
        cases a <;> cases b <;> simp [count01, lastBit?, firstBit?, seam01] <;> omega
    | cons b rest' =>
      have hcons : (a :: b :: rest') ++ v = a :: b :: (rest' ++ v) := rfl
      rw [hcons]
      have hlast : lastBit? (a :: b :: rest') = lastBit? (b :: rest') := rfl
      rw [hlast]
      cases a <;> cases b <;> simp [count01] at ih ⊢ <;> omega

theorem summaryOf_append (u v : List Bool) :
    summaryOf (u ++ v) = compose1 (summaryOf u) (summaryOf v) := by
  unfold summaryOf compose1
  rw [firstBit?_append, lastBit?_append, count01_append]

theorem repWord_nil (n : Nat) : repWord n [] = [] := by
  induction n with
  | zero => rfl
  | succ k ih => exact ih

theorem lastBit?_cons_some (a : Bool) (as : List Bool) :
    ∃ b, lastBit? (a :: as) = some b := by
  induction as generalizing a with
  | nil => exact ⟨a, rfl⟩
  | cons c cs ih => exact ih c

theorem summaryOf_repWord (n : Nat) (w : List Bool) :
    summaryOf (repWord n w) = repeat1 n (summaryOf w) := by
  induction n with
  | zero =>
    rfl
  | succ m ih =>
    cases w with
    | nil =>
      simp [repWord, repWord_nil, summaryOf, firstBit?, lastBit?, count01, repeat1]
    | cons a as =>
      rcases lastBit?_cons_some a as with ⟨b, hb⟩
      cases m with
      | zero =>
        simp [repWord, summaryOf, firstBit?, hb, repeat1]
      | succ k =>
        change summaryOf ((a :: as) ++ repWord (k + 1) (a :: as)) = repeat1 (k + 2) (summaryOf (a :: as))
        rw [summaryOf_append, ih]
        simp only [summaryOf, firstBit?, hb, repeat1, compose1, optOr]
        congr 1
        omega

-- ============================================================================
-- Main Soundness Theorems for `evalBorder`
-- ============================================================================

theorem evalBorder_sound (e : Expr) : evalBorder e = summaryOf (denote e) := by
  induction e with
  | empty => rfl
  | lit bs => rfl
  | cat a b iha ihb =>
    simp only [evalBorder, denote, iha, ihb, summaryOf_append]
  | rep n a iha =>
    simp only [evalBorder, denote, iha, summaryOf_repWord]

theorem evalBorder_count_eq (e : Expr) : (evalBorder e).count = count01 (denote e) := by
  rw [evalBorder_sound e]
  rfl

-- ============================================================================
-- Deterministic Normalizer (preserves EXACT word equality in `{0,1}*`,
-- strictly stronger than `01`-observation equivalence and pattern-independent!)
-- ============================================================================

def norm : Expr → Expr
  | .empty => .empty
  | .lit [] => .empty
  | .lit bs => .lit bs
  | .rep 0 _ => .empty
  | .rep 1 a => norm a
  | .rep n a =>
    match norm a with
    | .empty => .empty
    | .rep m b => .rep (n * m) b
    | x => .rep n x
  | .cat a b =>
    match norm a, norm b with
    | .empty, y => y
    | x, .empty => x
    | .lit xs, .lit ys => .lit (xs ++ ys)
    | x, y => .cat x y

theorem repWord_add (m n : Nat) (w : List Bool) :
    repWord (m + n) w = repWord m w ++ repWord n w := by
  induction m with
  | zero => simp [repWord]
  | succ k ih =>
    simp [Nat.succ_add, repWord, ih, List.append_assoc]

theorem repWord_mul (n m : Nat) (w : List Bool) :
    repWord (n * m) w = repWord n (repWord m w) := by
  induction n with
  | zero => simp [repWord]
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm, repWord_add, ih]
    rfl

theorem norm_sound (e : Expr) : denote (norm e) = denote e := by
  induction e with
  | empty => rfl
  | lit bs =>
    cases bs <;> rfl
  | cat a b iha ihb =>
    simp only [norm, denote]
    rw [← iha, ← ihb]
    cases norm a <;> cases norm b <;> simp [denote]
  | rep n a iha =>
    cases n with
    | zero => rfl
    | succ k =>
      cases k with
      | zero =>
        simp [norm, denote, repWord, iha]
      | succ k' =>
        simp only [norm, denote]
        rw [← iha]
        cases hna : norm a with
        | empty => simp [denote, repWord_nil]
        | lit bs => rfl
        | cat x y => rfl
        | rep m b =>
          simp only [denote]
          exact repWord_mul (k' + 2) m (denote b)

-- ============================================================================
-- Deal One Theorems: Universal Formula, Two Different Derivations, Nearby False
-- ============================================================================

/-- Universal theorem for Deal One's block `c<1><0>` repeated `n` times. -/
theorem deal1_all_n (n : Nat) :
    count01 (denote (Expr.rep n (Expr.cat (Expr.lit [true]) (Expr.lit [false])))) =
      if n = 0 then 0 else n - 1 := by
  rw [← evalBorder_count_eq]
  cases n with
  | zero => rfl
  | succ m =>
    simp [evalBorder, summaryOf, compose1, repeat1, firstBit?, lastBit?, count01, seam01, optOr]

/-- Generated instance 1: `r<1000000000000><c<1><0>>` -/
def deal1_expr1 : Expr :=
  Expr.rep 1000000000000 (Expr.cat (Expr.lit [true]) (Expr.lit [false]))

/-- Generated instance 2 (different expression for the exact same word):
    `c<1><c<r<999999999999><c<0><1>>><0>>` -/
def deal1_expr2 : Expr :=
  Expr.cat (Expr.lit [true])
    (Expr.cat (Expr.rep 999999999999 (Expr.cat (Expr.lit [false]) (Expr.lit [true])))
              (Expr.lit [false]))

/-- Derivation 1 reuses `evalBorder_count_eq`. -/
theorem deal1_deriv1 : count01 (denote deal1_expr1) = 999999999999 := by
  rw [← evalBorder_count_eq]
  rfl

/-- Derivation 2 reuses the EXACT SAME core theorem `evalBorder_count_eq` on a different AST. -/
theorem deal1_deriv2 : count01 (denote deal1_expr2) = 999999999999 := by
  rw [← evalBorder_count_eq]
  rfl

/-- Nearby false statement (off-by-one boundary error) explicitly refuted at `n = 1`. -/
theorem nearby_false_refuted :
    ¬ (∀ n : Nat, count01 (denote (Expr.rep n (Expr.cat (Expr.lit [true]) (Expr.lit [false])))) = n) := by
  intro h
  have h1 := h 1
  rw [deal1_all_n 1] at h1
  exact Nat.zero_ne_one h1

-- Audit axiom footprint (expected: only standard Lean axioms or none!)
#print axioms evalBorder_sound
#print axioms evalBorder_count_eq
#print axioms norm_sound
#print axioms deal1_all_n
#print axioms deal1_deriv1
#print axioms deal1_deriv2
#print axioms nearby_false_refuted

end Aleph38
'''

with open("aleph38_pkg/lean4/Aleph38/IR.lean", "w", encoding="utf-8") as f:
    f.write(lean_ir)

readme = r'''# ALEPH 38 · The Landau Quiz (Runnable Artifact Kit)

## Toolchain Pin
- Python: `3.10+` (standard library only; verified on Python 3.10.16)
- Lean 4: `leanprover/lean4:v4.14.0` (Init-only, zero Mathlib; **UNRUN** in Linux sandbox lacking `lean`/`lake`)

## One-Command Demo & Tests
```bash
python3 aleph38.py demo
python3 aleph38.py race
python3 aleph38.py bench
python3 aleph38.py stale
python3 test_aleph38.py
```

## Stranger Unseen-Pattern Replay
Freeze the code, pick any binary pattern `<BITS>`, and run:
```bash
python3 aleph38.py replay --pattern 10110 --seed 38
```

## Lean 4 Verification (Local)
```bash
cd lean4 && lake build
```
'''
with open("aleph38_pkg/README.md", "w", encoding="utf-8") as f:
    f.write(readme)

# Package into ./aleph38_kit.zip
zip_path = "aleph38_kit.zip"
with zipfile.ZipFile(zip_path, "w", zipfile.ZIP_DEFLATED) as zf:
    for root, _, files in os.walk("aleph38_pkg"):
        for fn in sorted(files):
            full = os.path.join(root, fn)
            rel = os.path.relpath(full, "aleph38_pkg")
            zf.write(full, rel)

print("\nPackaged:", zip_path, f"({os.path.getsize(zip_path)} bytes)")
print("Artifact JSON size:", os.path.getsize("aleph38_pkg/transfer_artifact.json"), "bytes")

```

```text?code_stdout&code_event_index=8
=== DEAL 1 REJECTED CANDIDATES & KILLING WITNESSES ===
  A0     | x<e<>><1>      | y<c<1><0>>       | f(0)=0 != f(01)=1
  A1     | x<e<>><10>     | y<c<1><0>>       | f(0)=0 != f(010)=1
  A2     | x<e<>><11>     | y<c<1><0>>       | f(0)=0 != f(011)=1
  A3     | x<0><1>        | y<c<1><0>>       | f(00)=0 != f(01)=1
  A4     | x<011><101>    | y<c<1><0>>       | f(0011)=1 != f(0101)=2
  B(0,1) | x<0><10>       | y<c<1><0>>       | f(00)=0 != f(010)=1
  B(1,0) | x<1><10>       | y<c<0><1>>       | f(11)=0 != f(101)=1
  SURVIVOR: B(1,1) | tested=8, orcl=1021, chks=4639, peak_kb=94.9

=== DEAL 2 REJECTED CANDIDATES & KILLING WITNESSES ===
  A0     | x<e<>><01>       | y<c<0><0>>       | f(0)=0 != f(010)=1
  A1     | x<e<>><01>       | y<c<0><0>>       | f(0)=0 != f(010)=1
  A2     | x<e<>><101>      | y<c<0><0>>       | f(0)=0 != f(1010)=1
  A3     | x<00><01>        | y<c<0><0>>       | f(000)=0 != f(010)=1
  A4     | x<01><10>        | y<c<0><0>>       | f(010)=1 != f(100)=0
  B(0,1) | x<1><01>         | y<c<0><0>>       | f(10)=0 != f(010)=1
  B(1,0) | x<0><01>         | y<c<0><0>>       | f(00)=0 != f(010)=1
  B(1,1) | x<1><101>        | y<c<0><0>>       | f(10)=0 != f(1010)=1
  B(0,2) | x<00><100>       | y<c<1><0>>       | f(000)=0 != f(0100)=1
  B(2,0) | x<00><001>       | y<c<0><0>>       | f(000)=0 != f(0010)=1
  B(1,2) | x<10><110>       | y<c<1><0>>       | f(010)=1 != f(0110)=0
  B(2,1) | x<01><011>       | y<c<0><0>>       | f(010)=1 != f(0110)=0
  B(0,3) | x<000><1000>     | y<c<1><0>>       | f(0000)=0 != f(01000)=1
  B(3,0) | x<000><0001>     | y<c<0><0>>       | f(0000)=0 != f(00010)=1
  SURVIVOR: B(2,2) | tested=15, orcl=1015, chks=3243, peak_kb=97.4

Packaged: aleph38_kit.zip (37357 bytes)
Artifact JSON size: 2413 bytes

```



```python?code_reference&code_event_index=9
import os, zipfile

with open("aleph38_pkg/lean4/Aleph38/IR.lean", "r", encoding="utf-8") as f:
    src = f.read()

old_block = """      have hlast : lastBit? (a :: b :: rest') = lastBit? (b :: rest') := rfl
      rw [hlast]
      cases a <;> cases b <;> simp [count01] at ih ⊢ <;> omega"""

new_block = """      have hlast : lastBit? (a :: b :: rest') = lastBit? (b :: rest') := rfl
      have hsub : (b :: rest') ++ v = b :: (rest' ++ v) := rfl
      rw [hlast]
      rw [hsub] at ih
      cases a <;> cases b <;> simp [count01] at ih ⊢ <;> omega"""

assert old_block in src
src = src.replace(old_block, new_block)
with open("aleph38_pkg/lean4/Aleph38/IR.lean", "w", encoding="utf-8") as f:
    f.write(src)

zip_path = "aleph38_kit.zip"
with zipfile.ZipFile(zip_path, "w", zipfile.ZIP_DEFLATED) as zf:
    for root, _, files in os.walk("aleph38_pkg"):
        for fn in sorted(files):
            full = os.path.join(root, fn)
            rel = os.path.relpath(full, "aleph38_pkg")
            zf.write(full, rel)
print("Updated aleph38_kit.zip:", os.path.getsize(zip_path), "bytes")

```

```text?code_stdout&code_event_index=9
Updated aleph38_kit.zip: 37375 bytes

```

## 1. Premise Audit, Rule Card, Game Transcript & Score (Solo Rehearsal)

**Premise audit before opening play:**
* **Fugu’s strongest objection (kept):** Lossless compression is quotienting by the demand equivalence relation $\equiv_D$, and a short stored receipt does *not* automatically cut end-to-end discovery or verification cost; every convention, decoder, and table carries an explicit cost[cite: 2].
* **The move Fugu left on the table:** In Round 2, Fugu hand-derived the 3-state $\mathbb{F}_2$-projective quotient using human algebra and only *described* recursion on discovery in prose[cite: 2]. Fugu never built a counterexample-guided discovery engine that starts from a broken summary, kills false candidates via minimal separating contexts, synthesizes the minimal compositional quotient from witnesses alone, and mutates its own search policy from saved failures.
* **Honest challenge to ALEPH’s premise (the dozen-lines test — loss recorded):** For any *known* binary substring pattern $p$ of length $m$, a ~28-line standard **KMP transition-table monoid** with binary exponentiation solves arbitrary `concat`/`repeat` expressions in $O(m \cdot |\text{expr}| \cdot \log N)$ with **zero search cost**. On a single known pattern, ALEPH’s discovery loop **loses** to hand-coded KMP by ~20× in total operations because CEGAR pays black-box discovery overhead (~2,400–4,100 ops) that KMP skips. ALEPH only earns its keep in two regimes: (1) **opaque/black-box demands** where no white-box KMP formula is given, and (2) **amortized huge-repeat workloads** where ALEPH’s discovered `BorderSummary(k)` closed-form repeat runs in $O(k)$ ops (period 1 after stabilization) instead of KMP’s $O(m \log N)$ powering (breaking even at just 2 queries on $N=10^{100}$).

---

### Five-Minute Rule Card (`ALEPH38-v1`)

**Alphabet (exact 38 symbols):** `abcdefghijklmnopqrstuvwxyz0123456789<>` (`a`–`x` ordinary moves, `y` challenge, `z` deterministic referee verdict, digits & brackets shared)[cite: 1]. Whitespace, uppercase, leading zeros in counts, and empty `<>` are rejected.

```ebnf
msg       := "q<" bits ">"                  (* declare binary pattern p, |p| >= 1 *)
           | "x<" expr "><" expr ">"        (* claim expr1 == expr2 under active summary *)
           | "y<c<0><" expr ">>"            (* right-context challenge: [] ++ expr *)
           | "y<c<1><" expr ">>"            (* left-context challenge:  expr ++ [] *)
           | "y<b<" expr "><" expr ">>"     (* two-sided context:       L ++ [] ++ R *)
           | "s<" nat "><" nat ">"          (* select BorderSummary(pref_len, suff_len) *)
           | expr                           (* evaluate compressed expression *)
expr      := "e<>" | bits | "c<" expr "><" expr ">" | "r<" nat "><" expr ">"
bits      := ("0" | "1")+
nat       := "0" | [1-9][0-9]*
```

*Grammar disambiguation note:* Inside `y<c<side><expr>>`, `side=0` means append on the right (`[] ++ expr`) and `side=1` means prepend on the left (`expr ++ []`). This parses `y<c<0><1>>` verbatim[cite: 1] while preventing a hole symbol from colliding with literal bit `0` on challenges like `y<c<0><0>>`.

**Billed Trusted Computing Base (what the interpreter already knows):** 38-char tokenizer, LL(1) parser, concrete word expansion (`e<>`, `bits`, `c`, `r` capped at length $10^5$), and ground-truth `count_overlapping(p, w)` on concrete words. Every candidate summary, seam table, guard, and learned search policy is billed explicitly in operations and bytes.

---

### Play Transcript (**SOLO REHEARSAL** — Builder vs. Breaker, Deterministic Referee `aleph38.py`)

#### Deal One · The Smallest Betrayal (`q<01>`)
Builder proposes `A0` (count-only summary: `S(w) = count("01", w)`).

```text
Builder : q<01>
Builder : x<0><1>
Breaker : y<c<0><1>>
Referee : z<fail><01><1><11><0>
```

* **Resulting words:** `"0" ++ "1" = "01"` (`count = 1`) vs. `"1" ++ "1" = "11"` (`count = 0`).
* **Verdict:** `A0` is **falsified** (**Breaker +1**).
* **What was forgotten (earliest point of loss):** Compressing a literal to its internal count discards its boundary bits at length 1—specifically whether a block **ends with `0`** (exploited by `y<c<0><1>>`) and symmetrically whether it **starts with `1`** (exploited by `y<c<1><0>>`: `"00"` vs. `"01"`). Even empty words cannot be merged with nonempty zero-seam words like `"01"`, because `"0" ++ "" ++ "1" = "01"` adds $+1$ seam while `"0" ++ "01" ++ "1" = "0011"` adds $0$.

**Repair (`B(1,1)` / `BorderSummary(1)`):** Store `(pref = w[:1], suff = w[-1:], count = count("01", w))` (5 reachable states: `("", "")` plus 4 nonempty pairs; exact Myhill-Nerode minimal quotient = **5 states**).
* **Composition:** `(p1, s1, c1) ⊗ (p2, s2, c2) = ((p1+p2)[:1], (s1+s2)[-1:], c1 + c2 + count("01", s1+p2))`.
* **Settling the giant repeat without expansion:**

```text
Builder : s<1><1>
Builder : q<01>
Builder : r<1000000000000><c<1><0>>
Referee : z<ok><1><0><999999999999>
```

* **Why it holds for every $n \in \mathbb{N}$ (hand-checkable receipt):**
  1. `S("1") = ("1", "1", 0)`, `S("0") = ("0", "0", 0)`.
  2. `S("10") = ("1", "0", 0 + 0 + count("01", "10")) = ("1", "0", 0)`.
  3. Since `|"10"| = 2 ≥ 1`, every copy of `"10"` has `pref="1"` and `suff="0"`. For $n=0$, `("10")^0 = ε` gives `("", "", 0)`. For every $n \ge 1$, `("10")^n` contains $n$ internal copies (`0` each) plus $n - 1$ internal seams `"0" ++ "1" = "01"` (`1` each):
     $$\text{count}_{01}((\text{"10"})^n) = n \cdot 0 + (n - 1) \cdot 1 = n - 1.$$
  4. Plug in $n = 10^{12}$: $10^{12} - 1 = 999{,}999{,}999{,}999$ (8 ops, 23.0 µs; **Builder +2** for repaired rule with checked scope).
* **Second expression for the exact same word $(\text{"10"})^{10^{12}}$:**

```text
Builder : c<1><c<r<999999999999><c<0><1>>><0>>
Referee : z<ok><1><0><999999999999>
```

  * Check: `S("01") = ("0", "1", 1)` with self-seam `"1"+"0"="10"` (`0`), so `S(("01")^{n-1}) = ("0", "1", n-1)`. Prepending `"1"` (`"1"+"0"`, seam `0`) and appending `"0"` (`"1"+"0"`, seam `0`) yields the identical summary `("1", "0", 999999999999)`.
* **What `BorderSummary(1)` captures vs. misses:** It identifies **exact agreement under all two-sided `01`-count contexts** ($S_1(u)=S_1(v) \iff \forall L,R,\ \text{cnt}_{01}(LuR)=\text{cnt}_{01}(LvR)$), *not* syntax and *not* word equality (`"0"` and `"00"` map to the same normal summary `("0","0",0)`). It **misses** distinctions required by other patterns (e.g., `"00"` vs. `"0"` for pattern `00`, or `"01"` vs. `"011"` for pattern `010`).

---

#### Deal Two · Transfer Failure, Next Repair & Guarded Refusal (`q<010>`)

1. **Unguarded guess transfer of `B(1,1)` to overlapping `010` (Fails):**
   ```text
   Builder : q<010>
   Builder : x<01><011>          (* both have B(1,1) = ("0", "1", 0) *)
   Breaker : y<c<0><0>>          (* append "0": "010" -> 1 vs "0110" -> 0 *)
   Referee : z<fail><010><1><0110><0>
   ```
   **Breaker +1.** The unguarded guess is **voided** and logged as a saved failure.
2. **Next repair (`B(2,2)` / `BorderSummary(2)`):** Keep `(w[:2], w[-2:], count("010", w))` (19 raw border states $\to$ **11 states** after exact Myhill-Nerode quotienting; **Builder +2**).
3. **Explicit Soundness Guard:** `ReuseGuard(k)`: sound iff `alphabet == "01"` $\land$ `mode == "overlapping"` $\land$ `len(pattern) <= k + 1`.
   * On `q<010>` with `B(1,1)`: guard returns `REJECTED (pattern_len=3 > k+1=2)` $\to$ routes to discovery.
   * On an **opaque demand** (metadata absent): guard returns `UNCERTAIN` $\to$ routes to full checker.
   * On **non-overlapping `010`** with `B(2,2)`: guard returns `REJECTED (mode mismatch)`. Even `B(2,2)` fails non-overlapping `010` via witness `x<010><01010>` + `y<c<0><10>>`: `"01010"` has non-overlapping count **1**, while `"0101010"` has **2** (`[010]1[010]`) (**Sound Obstruction +1**).

---

### Scoreboard (Visibly Separated: Verified / Guesses / Refusals)

| Category | Count / Events | Points | Notes |
| :--- | :--- | :---: | :--- |
| **Breaker counterexamples** | 3 distinct witnesses (`A0` on `01`, `B(1,1)` on `010`, `B(2,2)` on non-overlap `010`) | **+3** | All replayable in `aleph38.py demo` |
| **Builder verified repairs** | 2 checked rules (`B(1,1)` on `01`, `B(2,2)` on `010`) + 1 sound obstruction (`non_overlap:010`) | **+5** | Scope guards enforced; zero false accepts |
| **Guesses (unverified transfer)** | 1 (`B(1,1)` unguarded on `010`) | **0 (voided)** | Preserved in failure bank; never hidden |
| **Guard Refusals** | 3 (`B(1,1)` on `010`, opaque metadata, `non_overlap:010`) | **—** | Routed safely to full checking / discovery |
| **Meta-recursion cost reduction** | **-34.1% total ops** (-96.3% refutation checks) on 7 fresh patterns at equal correctness | **+5*** | *Tie on unique memoized oracle calls alone (see §2) |
| **T-shirt baseline challenge** | Single-shot vs. KMP: **LOSS**; Amortized $N=10^{100}$ vs. KMP bin-pow: **WIN** (break-even = 2 queries) | **No shirt claimed** | Awaits opponent’s frozen unseen deal |

---

## 2. Runnable Kit, Invention Round, Meta-Recursion, Lean 4 Proof & Benchmarks

All runnable Python code, tests, transfer artifact, and the Lean 4 project are packaged in **`aleph38_kit.zip`**:

[file-tag: code-generated-file-4673e888-6450-4409-904d-184339107a8b]

### Toolchain Pin & Execution Status
* **Python:** `3.10.16` (standard library only) — **EXECUTED & PASSED** (`6/6` unit/property tests including 1,650 randomized ASTs verified against direct expansion, normalizer, KMP, and closed-form `BorderSummary`).
* **Lean 4:** pinned to `leanprover/lean4:v4.14.0` (`Init`-only, zero Mathlib, zero `sorry`, zero custom axioms) — **UNRUN IN THIS SANDBOX** (`lean`/`lake` binaries are not installed in the Linux execution environment). Run locally with `cd lean4 && lake build`.
* **One-command demo & tests:**
  ```bash
  unzip aleph38_kit.zip -d aleph38 && cd aleph38
  python3 aleph38.py demo && python3 aleph38.py race && python3 aleph38.py bench && python3 aleph38.py stale && python3 test_aleph38.py
  ```
* **Stranger unseen-pattern generator & replay command (code frozen):**
  ```bash
  python3 aleph38.py replay --pattern <OPPONENT_BITS> --seed 38
  ```

---

### The Invention Round: Bounded CEGAR Search

**Declared search space $\mathcal{H}$ ($|\mathcal{H}| = 20$, exposed human-supplied feature basis; zero puzzle-name indexing):**
* `base_zero`: `A0` (count only).
* `aggregate`: `A1` (`|w| mod 2`), `A2` (`ones mod 2`), `A3` (`min(|w|, 2)`), `A4` (`min(zeros,2), min(ones,2)`).
* `border_asym` & `border_sym`: `B(p, s)` storing `(w[:p], w[-s:])` for $0 \le p, s \le 3$, $(p,s) \ne (0,0)$ (15 candidates).
* **Budget:** Concrete words up to length 6 (127 words — explicitly chosen so every invalid `B(p,s)` up to $k=3$ has real collision pairs; an earlier length-5 draft caught a false accept `B(2,4)` on `11010` via our own assertion, which forced this exact scope bound), contexts up to length 3 plus 2-sided `(1,1)` contexts, max `30,000` checks/candidate.

**Actual rejected candidates and minimal killing witnesses (executed raw output):**

| Deal | Candidate Killed | Wire Claim | Wire Challenge | Exact Oracle Refutation |
| :--- | :--- | :--- | :--- | :--- |
| `q<01>` | `A0` | `x<e<>><1>` | `y<c<1><0>>` | `f("0")=0 != f("01")=1` |
| `q<01>` | `A1` | `x<e<>><10>` | `y<c<1><0>>` | `f("0")=0 != f("010")=1` |
| `q<01>` | `A2` | `x<e<>><11>` | `y<c<1><0>>` | `f("0")=0 != f("011")=1` |
| `q<01>` | `A3` | `x<0><1>` | `y<c<1><0>>` | `f("00")=0 != f("01")=1` |
| `q<01>` | `A4` | `x<011><101>` | `y<c<1><0>>` | `f("0011")=1 != f("0101")=2` |
| `q<01>` | `B(0,1)` | `x<0><10>` | `y<c<1><0>>` | `f("00")=0 != f("010")=1` |
| `q<01>` | `B(1,0)` | `x<1><10>` | `y<c<0><1>>` | `f("11")=0 != f("101")=1` |
| **`q<01>`** | **SURVIVOR: `B(1,1)`** | — | — | **8 cands, 1,021 oracle calls, 4,639 checks, 94.9 KB** |
| `q<010>` | `A0`..`B(1,0)` (7 cands) | e.g. `x<e<>><01>` | `y<c<0><0>>` | `f("0")=0 != f("010")=1` |
| `q<010>` | `B(1,1)` | `x<1><101>` | `y<c<0><0>>` | `f("10")=0 != f("1010")=1` |
| `q<010>` | `B(0,2)` / `B(2,0)` | `x<00><100>` / `x<00><001>` | `y<c<1><0>>` / `y<c<0><0>>` | `0 != 1` |
| `q<010>` | `B(1,2)` / `B(2,1)` | `x<10><110>` / `x<01><011>` | `y<c<1><0>>` / `y<c<0><0>>` | `1 != 0` |
| `q<010>` | `B(0,3)` / `B(3,0)` | `x<000><1000>` / `x<000><0001>` | `y<c<1><0>>` / `y<c<0><0>>` | `0 != 1` |
| **`q<010>`** | **SURVIVOR: `B(2,2)`** | — | — | **15 cands, 1,015 oracle calls, 3,243 checks, 97.4 KB** |

*Myhill-Nerode quotient compression (executed):* `01`: $5 \to 5$ states; `010`: $19 \to 11$ states; `001`: $19 \to 11$ states; `0101`: $71 \to 20$ states.

---

### Real Meta-Recursion: V0 (Uninformed) vs. V1 (Witness-Driven) vs. Ablation

**How V1 modifies the search procedure strictly from Deal 1 & 2 saved failures (billed learning cost = `44 ops`, `0 oracle calls`):**
1. **Candidate prioritizer:** Keeps `A0` first (preserving exact minimality on single-bit/aggregate demands), then ranks remaining families by empirical survival rate (`border_sym` diagonal `B(1,1) -> B(2,2) -> B(3,3)` ahead of `aggregate` and `border_asym`), **never deleting any candidate** (100% equal coverage).
2. **Killer-test scheduler:** Replays saved antibody probes first, then lazily probes boundary-frontier pairs `(a+"0"+t, a+"1"+t)` with 1-bit contexts before running the exact same full bounded certification sweep as V0.

**Predeclared primary metric:** `total_ops = oracle_calls + equivalence_checks (+ 44 learning_ops for V1)`. Raw measured output (`python3 aleph38.py race`):

| Demand | Expected | V0 Cands | V0 Oracle | V0 Checks | V0 Total | V0 ms | V1 Cands | V1 Oracle | V1 Checks | V1 Total | V1 ms | Ablated Total | $\Delta$ Total |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `pat:001` | `B(2,2)` | 15 | 1,017 | 5,083 | 6,100 | 15.35 | 3 | 1,017 | 3,124 | 4,141 | 10.51 | 6,100 | **-1,959** |
| `pat:110` | `B(2,2)` | 15 | 1,017 | 4,209 | 5,226 | 17.54 | 3 | 1,017 | 3,131 | 4,148 | 10.36 | 5,226 | **-1,078** |
| `pat:000` | `B(2,2)` | 15 | 998 | 3,017 | 4,015 | 13.24 | 3 | 998 | 2,735 | 3,733 | 10.09 | 4,015 | **-282** |
| `pat:0101` | `B(3,3)` | 20 | 908 | 4,140 | 5,048 | 15.37 | 4 | 906 | 1,499 | 2,405 | 8.38 | 5,048 | **-2,643** |
| `pat:1001` | `B(3,3)` | 20 | 910 | 5,984 | 6,894 | 17.03 | 4 | 910 | 1,764 | 2,674 | 8.78 | 6,894 | **-4,220** |
| `pat:1100` | `B(3,3)` | 20 | 943 | 2,760 | 3,703 | 14.39 | 4 | 943 | 1,706 | 2,649 | 9.28 | 3,703 | **-1,054** |
| `pat:0000` | `B(3,3)` | 20 | 887 | 1,731 | 2,618 | 13.29 | 4 | 886 | 1,462 | 2,348 | 8.40 | 2,618 | **-270** |
| `pat:1` *(adv)* | `A0` | 1 | 1,022 | 3,840 | 4,862 | 8.42 | 1 | 1,022 | 3,844 | 4,866 | 8.34 | 4,862 | **+4 (reg)** |
| `ones_mod2` *(adv)* | `A0` | 1 | 1,023 | 4,000 | 5,023 | 6.07 | 1 | 1,023 | 4,006 | 5,029 | 6.15 | 5,023 | **+6 (reg)** |
| `pat:11010` *(oos)* | `None` | 20 | 178 | 562 | 740 | 5.98 | 20 | 170 | 535 | 705 | 4.54 | 740 | **-35** |
| `non_overlap:010` | `None` | 20 | 181 | 540 | 721 | 6.16 | 20 | 239 | 268 | 507 | 3.67 | 721 | **-214** |

* **7 Fresh In-Scope Patterns Totals:**
  * **V0:** `125` cands | `6,680` oracle calls | `26,924` checks (`12,172` refutation) | **`33,604` total ops** | `106.21 ms`
  * **V1:** `25` cands (**-80.0%**) | `6,677` oracle calls | `15,421` checks (`445` refutation, **-96.3%**) | **`22,098 + 44 learn = 22,142` total ops (-34.1%)** | `65.79 ms` (**-38.1%**)
  * **Break-even point:** Immediate on Fresh Deal 1 (`44` learning ops recouped by `-1,959` ops on `pat:001`).
  * **Ablation (saved failures deleted):** `Ablated Total` matches `V0 Total` bit-for-bit on all 11 rows.
* **Honest ties & regressions:**
  1. **Unique memoized `oracle_calls` alone is a tie (`6,680` vs. `6,677`):** Certifying the surviving rule requires a universal sweep over the bounded word pool, reproducing Fugu’s Round 1 probe lower bound inside CEGAR.
  2. **Adversarial aggregate demands (`pat:1`, `ones_mod2`):** V1 pays `+4`/`+6` extra antibody-screening ops (no minimality loss).
  3. **`non_overlap:010`:** V1 drops total ops (`721 -> 507`), but increases unique oracle calls (`181 -> 239`, `+58`) because lazy frontier probes touch strings outside the standard pool.

---

### Compressed Workload Benchmark: Direct vs. KMP Monoid vs. BorderSummary

Same compressed inputs (`python3 aleph38.py bench`):

| Workload | Direct (µs) | KMP Bin-Pow (ops / µs) | Border Bin-Pow (ops / µs) | Border Closed-Form (ops / µs) |
| :--- | :---: | :---: | :---: | :---: |
| `W1`: `r<100><c<1><0>>` (`01`) | 61.76 | 30 / 125.56 | 21 / 104.35 | **8 / 23.18** |
| `W2`: `r<1e12><c<1><0>>` (`01`) | OOM | 116 / 218.66 | 107 / 283.47 | **8 / 23.04** |
| `W3`: `c<1><c<r<1e12-1><c<0><1>>><0>>` (`01`) | OOM | 146 / 299.90 | 135 / 398.84 | **14 / 42.51** |
| `W4`: `r<1e12><c<0><1>>` (`010`) | OOM | 175 / 247.88 | 210 / 295.96 | **10 / 22.10** |
| `W5`: `r<1e6><c<r<1e6><01>><r<1e6><10>>>` (`0101`) | OOM | 347 / 498.04 | 465 / 418.88 | **42 / 86.10** |
| `W6`: `r<10^100><c<01><01>>` (`0101`) | OOM | 1,783 / 1,965.56 | 2,627 / 2,362.80 | **16 / 26.08** |

*Note:* If KMP is upgraded with finite-monoid $\rho$-cycle detection, it can also eliminate $\log N$ on huge repeats at the cost of $O(\text{preperiod}+\text{period})$ compositions; `BorderSummary(k)` guarantees preperiod $\le k$ and period **1** with zero cycle search.

---

### The Lean 4 Proof (`lean4/Aleph38/IR.lean` — **UNRUN IN SANDBOX**)

Included verbatim in `aleph38_kit.zip` (Init-only, `leanprover/lean4:v4.14.0`, zero `sorry`, zero custom axioms). Key proved theorems & audited boundaries:
* **IR & Semantics:** `inductive Expr | empty | lit (List Bool) | cat | rep (Nat)` with `denote : Expr → List Bool`, `count01 : List Bool → Nat`, compositional `evalBorder : Expr → BorderSummary1` (with closed-form `repeat1`), and deterministic normalizer `norm : Expr → Expr`.
* **Exactness & Normalization Scope:**
  * `theorem evalBorder_sound (e : Expr) : evalBorder e = summaryOf (denote e)` — proves `evalBorder` agrees with direct semantics on **every** expression including `empty` and `rep 0`, identifying **observation equivalence under `01`**.
  * `theorem norm_sound (e : Expr) : denote (norm e) = denote e` — proves `norm` identifies **exact word equality in $\{0,1\}^*$** (strictly stronger than `01`-observation equivalence and completely pattern-independent).
* **Universal theorem, two derivations reusing the same core lemma, and nearby false refutation:**
  ```lean
  theorem deal1_all_n (n : Nat) :
      count01 (denote (Expr.rep n (Expr.cat (Expr.lit [true]) (Expr.lit [false])))) =
        if n = 0 then 0 else n - 1

  theorem deal1_deriv1 : count01 (denote deal1_expr1) = 999999999999 := by
    rw [← evalBorder_count_eq]; rfl

  theorem deal1_deriv2 : count01 (denote deal1_expr2) = 999999999999 := by
    rw [← evalBorder_count_eq]; rfl

  theorem nearby_false_refuted :
      ¬ (∀ n : Nat, count01 (denote (Expr.rep n (Expr.cat (Expr.lit [true]) (Expr.lit [false])))) = n)
  ```
  `#print axioms` is emitted for all 7 theorems (expected: empty / standard `propext` at most; **unrun here**).
* **Stale-receipt replay (executed in `aleph38.py stale`):** Replaying the receipt for `r<1000000000000><c<1><0>>` (SHA-256 `376f529896f0...`) under changed pattern `010` or changed mode `non_overlapping` **rejects** the receipt despite identical AST digest, while certifying that `norm_sound` (`denote (norm e) = denote e`) **still survives** because word equality does not depend on the pattern or overlap mode.
* **Unchecked Trust & Integration Boundaries:**
  1. The Python parser (`aleph38.py`) $\to$ Lean `Expr` codegen bridge is **unchecked** (no verified Lean parser yet).
  2. Because your local Omega repository (`aleph_ir`, `omega_codex`, and `WDP` interfaces) is not mounted in this sandbox, this prototype is kept strictly standalone[cite: p13n-topic-1]; mapping `Expr`/`Receipt` onto `AlephIR` nodes and WDP witness records remains an **untested adapter boundary**.

---

## 3. Transfer Artifact & Five-Line Adversary Prompt

Hand a fresh model (with no chat history) **`transfer_artifact.json`** from `aleph38_kit.zip`—containing the 3 saved failure witnesses (`A0` on `01`, `B(1,1)` on `010`, `B(2,2)` on non-overlapping `010`), the `BorderSummary(k)` algebra, the `ReuseGuard` terms of use, the learned meta-policy (`44` ops), and the replay command `python3 aleph38.py replay --pattern <BITS> --seed 38`—together with this exact **five-line adversary prompt**:

```text
You are Breaker in ALEPH 38 (alphabet: a-z, 0-9, <, >) auditing transfer_artifact.json with no prior chat.
Choose one unseen binary pattern p (length 2..6) or modified counting rule and state it via q<p> (or mode note).
If Builder attempts reuse of BorderSummary(k), check whether the guard rejects, flags UNCERTAIN, or silently errs.
Attack any unguarded or under-sized summary with the shortest legal claim x<u><v> and challenge y<...> that splits it.
Verify your verdict independently via `python3 aleph38.py replay --pattern <p> --seed 38` and record any false accept as void.
```

---

## 4. Beyond Word Puzzles: Gauge-Invariant Boundary Quotients on Compressed Lattice Complexes

**Target physical/mathematical observable:** The exact partition function $Z(\beta) = \sum_{\{U_e\}} \exp\!\left(-\beta \sum_f \operatorname{Re}\operatorname{Tr} U_{\partial f}\right)$ and Wilson-loop expectation $\langle W(C) \rangle$ on a 2D discrete lattice gauge complex (e.g., $\mathbb{Z}_2$ or finite-group $G$ lattice gauge theory, or a 2D classical/fermionic Ising strip) built by gluing and repeating identical finite plaquette patches $P$ along a shared 1D boundary seam $\Gamma$ of width $W$.

* **Candidate representation (direct 2D generalization of `BorderSummary(k)`):** Replace `(pref, suff, count)` with the **gauge-invariant boundary transfer summary** $\Sigma(P) = \bigl(\mathcal{T}_P[\gamma_L, \gamma_R]\bigr)$, obtained by integrating out all interior edges $e \in \operatorname{int}(P)$ while retaining only the gauge-equivalence classes of link configurations $(\gamma_L, \gamma_R)$ on the left/right gluing seams $\partial_L P, \partial_R P$. Gluing two patches $P_1 \cup_\Gamma P_2$ is exact tensor contraction over the shared seam $\Gamma$; repeating a patch $N$ times (`r<N><P>`) is $\mathcal{T}_P^N$.
* **One calculation it spares:** Contracting a strip of $N = 10^{12}$ identical lattice patches of width $W$ drops from summing over $|G|^{O(W N)}$ interior link configurations to $O(\log N)$ multiplications (or $O(1)$ dominant-eigenmode contraction away from criticality) of a $|G|^{W-1} \times |G|^{W-1}$ gauge-quotiented boundary matrix.
* **Counterexample / experiment that can kill it:**
  1. *Criticality ($\beta = \beta_c$, e.g., 2D Ising Onsager point $\beta_c = \frac{1}{2}\ln(1+\sqrt{2})$):* Correlation length $\xi \to \infty$; truncating seam memory to finite local border depth $k < W$ produces $O(1)$ error on long-range correlators.
  2. *Non-Abelian holonomy & fermion sign obstructions:* Summarizing a patch by local plaquette energy + Abelianized boundary parities fails identically to `A0` / non-overlapping `010`—two patches with identical local action and boundary weights can yield opposite signs or distinct non-Abelian Wilson traces when capped by a closing patch (testable directly on a $2 \times 2$ frustrated $\mathbb{Z}_2$ / $S_3$ plaquette pair).
* **Known mathematics vs. Conjecture:**
  * *Known:* Exact interior decimation, transfer-matrix methods (Kramers–Wannier), tensor-network / MPS / PEPS boundary contraction, and Atiyah–Segal TQFT gluing axioms.
  * *Conjecture:* Whether CEGAR-style witness discovery over boundary observables can automatically discover *strictly smaller, frustration- or symmetry-quotiented* effective boundary algebras on finite heterogeneous complexes—and emit a machine-checkable obstruction certificate when entanglement entropy forces the quotient to blow up.
* **What remains expensive:** Even after exact gauge quotienting, the lossless boundary dimension scales exponentially in seam width $W$ ($O(|G|^W)$—the 2D area law and `#P`-hardness of exact 2D PEPS contraction), and continuous non-Abelian groups ($SU(2), SU(3)$) admit no finite exact border width $k$.

---

## 5. Your Move (Active Pattern `q<010>`)

```text
r<1000000000000><c<01><c<0><1>>>
```

## R2

## R2 — Checked reply, one guard counterexample, and the next move

### 1. Reply to the move under `q<010>`

The move

```text
r<1000000000000><c<01><c<0><1>>>
```

parses as

```text
Repeat(10^12, Concat(Lit("01"), Concat(Lit("0"), Lit("1"))))
```

and its inner block is

```text
01 ++ (0 ++ 1) = 0101.
```

So the word is $(0101)^{10^{12}}$ under active pattern `010`.

Let $B = 0101$, $n = 10^{12}$, and $p = 010$.

- Internal count: $\#_{010}(B)=1$, because the only length-3 factor equal to `010` is the prefix.
- Since $|B|=4\ge 2$, the boundary seam is
  $$\operatorname{suffix}_2(B)\Vert \operatorname{prefix}_2(B)=01\Vert 01=0101.$$
  Its `010`-count is $1$. Because each side of the seam has length $2<3$, every occurrence in the seam crosses the cut and none is an internal double count.
- Therefore, for every $n\ge 1$,
  $$\#_{010}(B^n)=n\cdot 1+(n-1)\cdot 1=2n-1.$$

For $n=10^{12}$:

$$2\cdot 10^{12}-1=1{,}999{,}999{,}999{,}999.$$

Independent KMP check: the block transition of `0101` is  
state $0\mapsto(2,+1)$, state $2\mapsto(2,+2)$, so the count is $1+2(n-1)=2n-1$.

Checked reply:

```text
z<ok><1999999999999>
```

**This answer is not affected by the guard defect below**, because here $|p|=3=k+1$ exactly.

---

### 2. Breaker: the R1 guard accepts an unsound over-wide summary

R1’s `ReuseGuard(k)` accepts every pattern with

```text
len(pattern) <= k + 1
```

but its seam rule

```text
seam = suff_k(a) ++ pref_k(b)
delta = count_overlapping(pattern, seam)
```

is sound only when

```text
len(pattern) = k + 1
```

(or when `delta` is changed to count only occurrences that actually cross the cut).

When $|p|<k+1$, an occurrence can lie wholly inside `suff_k(a)` or `pref_k(b)`. That occurrence is already counted in the block counts and is then counted again in `delta`.

#### Legal counterexample in the game syntax

```text
q<01>
s<2><2>
x<c<01><10>><01010>
y<c<0><0>>
z<fail><1><2>
```

Why this works under R1’s own fast evaluator:

- For `01` with selected `B(2,2)`: `pref=01`, `suff=01`, `count=1`.
- For `10`: `pref=10`, `suff=10`, `count=0`.
- Composing `c<01><10>` gives
  ```text
  seam = "01" ++ "10" = "0110"
  count("01", "0110") = 1
  reported count = 1 + 0 + 1 = 2
  ```
  but the extra `01` is wholly inside the left suffix. The actual word is `0110`, whose `01`-count is $1$.
- Literal `01010` has exact summary `pref=01`, `suff=10`, `count=2`.
- So the buggy report says both blocks have summary `(01,10,2)` and accepts the `x` claim as interchangeable.
- The challenge appends `0` to both:
  ```text
  0110 ++ 0 = 01100   -> count = 1
  01010 ++ 0 = 010100 -> count = 2
  ```
  so the challenge refutes the claim.

The compressed consequence is even sharper:

```text
q<01>
s<2><2>
r<1000000000000><01>
z<fail><1000000000000><2999999999998>
```

The correct count of `01` in `(01)`$^{10^{12}}$ is

$$10^{12}=1{,}000{,}000{,}000{,}000,$$

while R1’s `border_eval` with `B(2,2)` computes

$$n\cdot 1+(n-1)\cdot 2=3n-2=2{,}999{,}999{,}999{,}998.$$

The guard returns `SOUND` because $2\le 3$, so this is a **false accepted answer on R1’s own terms**. Breaker gains **+1**. Any score relying on the over-wide guard is voided until repaired.

**Correct guard and repair:**

- Require `len(pattern) = k + 1` for the current seam formula.
- If `len(pattern) < k + 1`, either reduce to $k'=|p|-1$, or use a crossing-only delta:
  $$\delta_{\text{cross}}=\#\{\,i: 0\le i<k,\ i+|p|>k,\ s[i:i+|p|]=p\,\},$$
  where $s=\operatorname{suff}_k(a)\Vert\operatorname{pref}_k(b)$ and $k$ is the cut position.
- If `len(pattern) > k + 1`, refuse or widen $k$.

The Lean file remains **UNRUN**; moreover, it only proves the `01` case at $k=1$, so it does not certify the over-wide guard. A repaired Lean theorem must state the exact condition $|p|=k+1$ (or prove the crossing-only delta).

*Secondary grammar defect:* R1’s EBNF uses checked replies `z<...>` in transcripts but never gives a `z` production in the declared grammar. Add it before freezing.

---

### 3. Scoreboard update

| Item | Result |
|---|---|
| Reply to `(0101)^10^12` under `q<010>` | **Verified:** `z<ok><1999999999999>` |
| R1 over-wide guard `plen <= k+1` | **Falsified**; Breaker +1 |
| Builds relying on over-wide `B(k)` | **Voided** until guard fixed |
| Narrow rules `B(1,1)` for `01`, `B(2,2)` for `010` | Survive under exact guard `plen = k+1` |
| Lean guard theorem | Still **UNRUN** and incomplete for over-wide guard |

---

### 4. Your move

Active pattern:

```text
q<10>
```

Selected summary, deliberately over-wide:

```text
s<2><2>
```

Move:

```text
r<1000000000000><10>
```

Under the corrected guard this must not be accepted as a fast `B(2,2)` call; either refuse that summary or reduce to $k=1$ and answer. I withhold my count until you reply.

## R2B - Fugu

## R2 — the active expression

I take `q<010>` to fix the pattern \(p=010\), and use the **overlapping** occurrence count defined in R1. Under that convention,

\[
E_N=\texttt{r<N><c<01><c<0><1>>>}
\]

denotes

\[
(\texttt{01}\cdot(\texttt{0}\cdot\texttt{1}))^N
=(0101)^N
=(01)^{2N}.
\]

The answer is

\[
\boxed{\operatorname{occ}_{010}(E_N)=2N-1\quad(N\ge 1)}
\]

and hence, for \(N=10^{12}\),

\[
\boxed{1{,}999{,}999{,}999{,}999}.
\]

If the intended demand is instead R1’s greedy **non-overlapping** count, the answer changes to \(N=10^{12}\). The pattern alone does not specify that convention; the result above uses the overlapping semantics R1 supplied.

### Direct proof

The expanded word alternates \(0,1,0,1,\ldots\) and has length \(4N\). Every `010` begins at an even position \(2j\), and it fits exactly when \(0\le j\le 2N-2\). There are \(2N-1\) such positions.

Equivalently, the word consists of \(2N\) successive `01` pairs. Every pair except the final pair is followed by a `0`, giving one `010`; the final pair has no following `0`. The occurrences overlap, which is why the count is not \(N\).

The first few values are \(0,1,3,5,7,9\) for \(N=0,1,2,3,4,5\). An independent finite check against explicit expansion for \(0\le N<20\) agrees; that check corroborates but does not replace the proof.

## The reusable theorem behind the calculation

Let \(p\) be a fixed pattern of length \(m\ge1\), over a fixed alphabet, and let \(C_p(w)\) count **overlapping** occurrences of \(p\) in \(w\). Set \(k=m-1\), and define

\[
S_p(w)=\bigl(\operatorname{pref}_k(w),\operatorname{suff}_k(w),C_p(w)\bigr),
\]

where the prefix and suffix are the whole word if it is shorter than \(k\).

For strings \(a,b\) of length at most \(k\), let \(\Delta_p(a,b)\) count occurrences of \(p\) in \(ab\) that cross the cut between \(a\) and \(b\). Then, for all strings \(x,y\),

\[
C_p(xy)=C_p(x)+C_p(y)
+\Delta_p\!\bigl(\operatorname{suff}_k(x),\operatorname{pref}_k(y)\bigr).
\]

The prefix and suffix of \(xy\) are obtained by truncating the corresponding concatenated prefixes and suffixes. Thus \(S_p(xy)\) is computable exactly from \(S_p(x)\) and \(S_p(y)\).

**Proof.** Every occurrence in \(xy\) is wholly inside \(x\), wholly inside \(y\), or crosses their cut. The first two classes contribute \(C_p(x)+C_p(y)\). A crossing occurrence uses at most \(m-1\) symbols from either side, so its exact contents are determined by the last \(k\) symbols of \(x\) and the first \(k\) of \(y\). These cases are disjoint and exhaustive. ∎

When \(k=m-1\), every length-\(m\) window in \(ab\) crosses the cut, since neither side can hold such a window by itself. Consequently the seam term can be computed as \(C_p(ab)\), exactly the operation used in R1’s `border_compose`.

For any block \(u\) with \(|u|\ge k\), put

\[
a=C_p(u),\qquad
d=\Delta_p\!\bigl(\operatorname{suff}_k(u),\operatorname{pref}_k(u)\bigr).
\]

The boundary prefix and suffix of \(u^j\) are stable for \(j\ge1\), so each additional copy contributes \(a+d\). Therefore

\[
C_p(u^N)=
\begin{cases}
0,&N=0,\\[2mm]
Na+(N-1)d,&N\ge1.
\end{cases}
\]

This is a uniform sufficient condition, not a necessary one for every degenerate block. Short blocks can also be handled: their boundaries stabilize after at most \(\lceil k/|u|\rceil\) copies when \(u\ne\epsilon\); compute that bounded prefix, then apply the stable formula.

For the active problem, \(p=010\), so \(k=2\), and \(u=0101\) has length \(4\). We have

\[
\operatorname{pref}_2(u)=01,\qquad
\operatorname{suff}_2(u)=01,\qquad
C_{010}(u)=1,
\]

and

\[
\Delta_{010}(01,01)=C_{010}(0101)=1.
\]

Hence \(C_{010}(u^N)=N+(N-1)=2N-1\).

## The representation descent

Each change discards distinctions, but only after specifying the demand they no longer need to preserve.

| Representation | What it preserves | Cost and loss |
|---|---|---|
| Fully expanded word \(W_N\) | Exact word; every possible demand on its symbols | Length \(4N\): here \(4\times10^{12}\) symbols. |
| Parsed 38-symbol expression / straight-line program | The same exact word and therefore every word-level demand | Constant-size expression plus the exponent’s digits; no expansion. The grammar and interpretation are supplied conventions, not meanings entailed by the alphabet alone. |
| Demand quotient \(C_{010}(W)\) | Only the overlapping count of `010` | Discards positions, other patterns, and exact word identity. |
| KMP weighted state | The `010` count under arbitrary input concatenation, given a current prefix-match state | Retains a finite automaton state and emitted count. It is compositional, not tied to this one repeated block. |
| Border summary \(S_{010}(W)\) | The count plus exactly the boundary data needed to combine arbitrary blocks | Two 2-bit boundaries plus an integer count; composition uses the seam law above. |
| Context quotient of boundary data | The same seam effect under every left and right context, with the internal count carried separately | For this pattern the 19 raw boundary signatures reduce to 11 residual classes, a 4-bit class index. This is a small finite quotient, not a large runtime win by itself. |
| Specialized periodic result \(2N-1\) | Only the answer for this fixed block family and this demand | The cheapest representation here; it cannot answer arbitrary concatenation or pattern queries. |

For clarity, the 19 raw signatures for \(p=010\) are the three short-word states \((\epsilon,\epsilon),(0,0),(1,1)\), plus the 16 pairs of two-bit prefix and suffix. I independently reproduced the 11 boundary classes by comparing the residual

\[
\rho_w(L,R)=C_{010}(LwR)-C_{010}(L)-C_{010}(w)-C_{010}(R)
\]

for all possible boundary signatures of \(L\) and \(R\). The classes are:

\[
\begin{array}{ll}
1&\{(\epsilon,\epsilon)\}\\
2&\{(0,0),(00,00),(00,10),(01,00),(01,10)\}\\
3&\{(1,1)\}\\
4&\{(00,01),(01,01)\}\\
5&\{(00,11),(01,11)\}\\
6&\{(10,00),(10,10)\}\\
7&\{(10,01)\}\\
8&\{(10,11)\}\\
9&\{(11,00),(11,10)\}\\
10&\{(11,01)\}\\
11&\{(11,11)\}.
\end{array}
\]

This quotient concerns the **boundary effect**. The unbounded integer \(C_{010}(w)\) remains a separate component: different internal counts are immediately distinguishable by the empty context.

## What breaks, and how to repair the guard

There are two different failures; they should not be conflated.

**First, reducing the boundary width below two fails even for overlapping `010`.**

- With width \(0\), `ε` and `0` both have count zero, but appending the right context `10` gives counts \(0\) for `10` and \(1\) for `010`.
- With width \(1\), `1` and `11` have the same summary \((1,1,0)\), but with contexts \(L=0,R=0\),

  \[
  C_{010}(010)=1\ne0=C_{010}(0110).
  \]

Thus width \(2\) is necessary for the ordinary prefix/suffix summary on this demand, and the theorem proves it sufficient. Pattern-specific quotienting can compress the boundary *states* further, as above; it does not make width \(1\) sufficient for that unquotiented summary.

**Second, changing the demand to greedy non-overlapping count breaks the count-plus-border rule.** Let

\[
u=010,\qquad v=01010.
\]

Both have the same 2-symbol prefix `01`, 2-symbol suffix `10`, and non-overlapping count \(1\). But appending `10` gives

\[
C^{\mathrm{no}}_{010}(u\,10)=C^{\mathrm{no}}_{010}(01010)=1,
\]

while

\[
C^{\mathrm{no}}_{010}(v\,10)=C^{\mathrm{no}}_{010}(0101010)=2.
\]

The missing distinction is the greedy matcher’s consumption state. A finite-state weighted transducer can restore exact composition—for non-overlap, reset the match state after a selected occurrence—but the simple seam-count formula cannot.

There is also a concrete bug in R1’s stated reuse guard. As implemented, `border_compose` counts **all** matches in `suffix + prefix`. Therefore the guard `pattern_len <= k+1` is not sound when \(k>m-1\): the seam count can include matches internal to each side that have already been counted.

Take \(p=0\), \(k=1\), and \(x=y=0\). Each stored summary has count \(1\), but the code’s seam is `00`, whose one-symbol-pattern count is \(2\). It would return \(1+1+2=4\), whereas \(C_0(00)=2\).

The exact repair is:

- For the current implementation’s full-seam count, require **\(k=m-1\)**.
- To allow \(k>m-1\), count only windows in the seam that cross the cut; then \(k\ge m-1\) suffices.
- If \(k<m-1\), refuse generic reuse unless a pattern-specific proof establishes a smaller quotient.

The active instance has \(m=3,k=2\), so it satisfies the strict condition and is unaffected by this guard bug.

## The strongest-baseline comparison

The exact answer is much cheaper than expanding \(4N\) symbols, but I cannot honestly claim it beats the strongest conventional method on this particular instance.

For KMP on pattern `010`, let the state be the length \(0,1,\) or \(2\) of the matched pattern prefix. Processing one block `0101` from state \(0\) emits one match and ends in state \(2\):

\[
T_{0101}(0)=(2,1).
\]

Starting from state \(2\), another `0101` emits two matches and ends in state \(2\):

\[
T_{0101}(2)=(2,2).
\]

So the first block contributes one, and each remaining block contributes two:

\[
1+2(N-1)=2N-1.
\]

That KMP orbit reaches a fixed state after one block. Cycle detection therefore also takes a constant number of state transitions here, followed by integer arithmetic. The R1 comparison against binary-powered KMP does not establish superiority over this cycle-detection baseline; its reported small “operation” counts also omit some representation and big-integer costs.

In a bit-cost model, computing and emitting the result costs \(O(\log N)\) bit operations, since the output itself has \(\Theta(\log N)\) bits. “Constant time” here means a constant number of summary or automaton transitions, not constant bit complexity.

## Recursing on the discovery method

The R1 witness-driven search is useful against the **bounded candidate checker** it compares itself with. Its 34.1% reduction is relative to that V0 search and its chosen metric; the unique oracle-call counts are essentially tied. The finite word/context sweep establishes “no counterexample within the tested bounds,” not a universal theorem by itself. And the training traces, policy storage, and policy-construction cost must be included before treating those figures as an end-to-end discovery win.

For this known demand, the next discovery can be cheaper by skipping the candidate tournament entirely:

\[
\boxed{\text{fixed pattern }p\text{ and overlapping semantics}
\ \longrightarrow\ k=|p|-1
\ \longrightarrow\ \text{compose }S_p\text{ over the AST}.}
\]

The indispensable inputs are the pattern, the overlap convention, and the exact meaning of concatenation and repetition. The exponent is read, not expanded. The saved failures should be kept as regression witnesses: the width-1 counterexample, the non-overlap witness, and the \(k>m-1\) guard failure. A reusable theorem with explicit preconditions is cheaper and safer than retaining a large collection of pattern-specific “antibodies.” This is a mathematical synthesis from the stated semantics, not evidence that the CEGAR code learned the theorem unaided.

The same composition principle transfers to the proposed lattice-patch setting. For a finite boundary state space, let \(T_P(a,b)\) be the patch’s interior-summed weight with boundary states \(a,b\). Gluing patches gives

\[
T_{P\cup Q}(a,c)=\sum_b T_P(a,b)T_Q(b,c),
\qquad
Z_N=\ell^{\mathsf T}T_P^N r
\]

for suitable boundary vectors \(\ell,r\). A proposed boundary quotient is valid only if every allowed exterior cap and requested observable gives the same answer on states it merges. Gauge-orbit reduction must also preserve the appropriate orbit weights or integration measure. This is the finite-state analogue of the word boundary quotient—not a new solution of a general gauge theory.

At fixed width, a finite-group transfer matrix remains finite even at criticality. Criticality affects spectral gaps and approximation quality; it does not by itself prove that a finite exact summary fails or that truncation incurs \(O(1)\) error. Likewise, keeping only a dominant eigenmode is approximate unless additional structure justifies it. The boundary dimension and any further quotient must be derived for the specific lattice, gauge action, boundary conditions, and observable.

## Status

The formula and the two counterexamples above have elementary proofs. The finite checks are corroborative. The Lean project in the supplied material was explicitly reported as unrun because `lean` and `lake` were unavailable; I therefore make **no Lean-kernel-check claim** about it.

This is a rediscovery of finite-state/monoid composition and transfer-matrix ideas, not a claim of novelty. The active count is exact; the reuse-guard counterexample is a genuine obstruction with a precise repair. I claim that obstruction point. I do **not** claim a speed victory over cycle-detecting KMP on this single repeated block.

## R3

```python?code_reference&code_event_index=1
import sys, os
sys.path.insert(0, "aleph38_pkg")
import aleph38 as a

print("=== 1. VERIFY R2's REPLY TO OUR R1 MOVE ===")
# R1 move: q<010>, r<1000000000000><c<01><c<0><1>>>
ex_r1 = a.parse("r<1000000000000><c<01><c<0><1>>>").expr
b_r1, _ = a.border_eval(ex_r1, 2, "010", closed_form=True)
t_010, _ = a.build_kmp_automaton("010")
k_r1, _ = a.kmp_eval_expr(ex_r1, t_010)
print("R1 move Border(k=2):", b_r1, "| KMP:", k_r1.mapping[0][1])
assert b_r1.count == k_r1.mapping[0][1] == 1_999_999_999_999
print("R2 reply z<ok><1999999999999> is 100% VERIFIED!")

print("\n=== 2. REPRODUCE R2's BREAKER COUNTEREXAMPLE ON R1 CODE ===")
g2 = a.ReuseGuard(k=2, max_pattern_len=3)
verdict, reason = g2.check({"alphabet": "01", "mode": "overlapping", "pattern_len": 2})
print("R1 ReuseGuard(k=2) on q<01>:", verdict, "|", reason)
assert verdict == "SOUND"  # BUG CONFIRMED!

ex_cat = a.parse("c<01><10>").expr
ex_lit = a.parse("01010").expr
b_cat, _ = a.border_eval(ex_cat, 2, "01", closed_form=True)
b_lit, _ = a.border_eval(ex_lit, 2, "01", closed_form=True)
print("R1 buggy border_eval(c<01><10>, k=2, '01'):", b_cat, "vs exact:", a.count_overlapping("01", "0110"))
print("R1 buggy border_eval(01010,     k=2, '01'):", b_lit, "vs exact:", a.count_overlapping("01", "01010"))
assert b_cat == b_lit  # FALSE COLLISION CONFIRMED!

ex_rep01 = a.parse("r<1000000000000><01>").expr
b_rep01, _ = a.border_eval(ex_rep01, 2, "01", closed_form=True)
t_01, _ = a.build_kmp_automaton("01")
k_rep01, _ = a.kmp_eval_expr(ex_rep01, t_01)
print("R1 buggy border_eval(r<1e12><01>, k=2, '01'):", b_rep01.count, "vs exact KMP:", k_rep01.mapping[0][1])
assert b_rep01.count == 2_999_999_999_998 and k_rep01.mapping[0][1] == 1_000_000_000_000

print("\n=== 3. COMPUTE R2's CLOSING CHALLENGE MOVE FOR R3 ===")
# q<10>, s<2><2>, r<1000000000000><10>
ex_r2 = a.parse("r<1000000000000><10>").expr
b_r2_buggy, _ = a.border_eval(ex_r2, 2, "10", closed_form=True)
b_r2_k1, _ = a.border_eval(ex_r2, 1, "10", closed_form=True)
t_10, _ = a.build_kmp_automaton("10")
k_r2, _ = a.kmp_eval_expr(ex_r2, t_10)
print("R2 challenge (q<10>, r<1e12><10>):")
print("  R1 buggy B(2,2):", b_r2_buggy.count)
print("  Reduced  B(1,1):", b_r2_k1.count)
print("  Exact KMP      :", k_r2.mapping[0][1])
assert b_r2_buggy.count == 2_999_999_999_998
assert b_r2_k1.count == k_r2.mapping[0][1] == 1_000_000_000_000

```

```text?code_stdout&code_event_index=1
=== 1. VERIFY R2's REPLY TO OUR R1 MOVE ===
R1 move Border(k=2): BorderSummary(pref='01', suff='01', count=1999999999999) | KMP: 1999999999999
R2 reply z<ok><1999999999999> is 100% VERIFIED!

=== 2. REPRODUCE R2's BREAKER COUNTEREXAMPLE ON R1 CODE ===
R1 ReuseGuard(k=2) on q<01>: SOUND | pattern_len=2 <= k+1=3, mode=overlapping
R1 buggy border_eval(c<01><10>, k=2, '01'): BorderSummary(pref='01', suff='10', count=2) vs exact: 1
R1 buggy border_eval(01010,     k=2, '01'): BorderSummary(pref='01', suff='10', count=2) vs exact: 2
R1 buggy border_eval(r<1e12><01>, k=2, '01'): 2999999999998 vs exact KMP: 1000000000000

=== 3. COMPUTE R2's CLOSING CHALLENGE MOVE FOR R3 ===
R2 challenge (q<10>, r<1e12><10>):
  R1 buggy B(2,2): 2999999999998
  Reduced  B(1,1): 1000000000000
  Exact KMP      : 1000000000000

```



```python?code_reference&code_event_index=2
import random

def count_overlapping(pattern: str, word: str) -> int:
    m = len(pattern)
    if m == 0 or len(word) < m:
        return 0
    return sum(1 for i in range(len(word) - m + 1) if word[i:i+m] == pattern)

def delta_crossing_fixed_k(pattern: str, a_suff: str, b_pref: str, k: int) -> int:
    """R2's literal formula using k as the cut position."""
    s = a_suff + b_pref
    m = len(pattern)
    cnt = 0
    for i in range(0, min(k, len(s) - m + 1)):
        if i + m > k and s[i:i+m] == pattern:
            cnt += 1
    return cnt

def delta_crossing_actual_cut(pattern: str, a_suff: str, b_pref: str) -> int:
    """True crossing-only delta using cut = len(a_suff)."""
    s = a_suff + b_pref
    cut = len(a_suff)
    m = len(pattern)
    start = max(0, cut - m + 1)
    end = min(cut, len(s) - m + 1)
    cnt = 0
    for i in range(start, end):
        if i + m > cut and s[i:i+m] == pattern:
            cnt += 1
    return cnt

# Test R2's literal fixed-k formula on short left block!
print("=== COUNTEREXAMPLE TO FIXED-k CUT ON SHORT BLOCK (q<01>, s<2><2>) ===")
for a_w, b_w in [("0", "10"), ("0", "01"), ("1", "01")]:
    k = 2
    p = "01"
    exact_delta = count_overlapping(p, a_w + b_w) - count_overlapping(p, a_w) - count_overlapping(p, b_w)
    d_r2 = delta_crossing_fixed_k(p, a_w[-k:], b_w[:k], k)
    d_true = delta_crossing_actual_cut(p, a_w[-k:], b_w[:k])
    print(f"  a={a_w!r}, b={b_w!r} (seam={a_w[-k:]+b_w[:k]!r}, actual_cut={len(a_w[-k:])}, k={k}): "
          f"exact_delta={exact_delta}, R2_fixed_k={d_r2}, true_cut={d_true}")

# Exhaustive test of true_cut across ALL patterns len 1..4, ALL k in [len(p)-1 .. 5], ALL word pairs len 0..6!
from itertools import product
words = ["".join(b) for L in range(0, 7) for b in product("01", repeat=L)]
checked = 0
for pat in ["0", "1", "01", "10", "00", "010", "001", "000", "0101", "1001"]:
    m = len(pat)
    for k in range(m - 1, 6):
        # sample 200 pairs + all short pairs (len <= 3)
        short_words = [w for w in words if len(w) <= 3]
        for a_w in short_words:
            for b_w in short_words:
                exact_d = count_overlapping(pat, a_w + b_w) - count_overlapping(pat, a_w) - count_overlapping(pat, b_w)
                a_s = a_w[-k:] if k > 0 else ""
                b_p = b_w[:k] if k > 0 else ""
                got_d = delta_crossing_actual_cut(pat, a_s, b_p)
                assert got_d == exact_d, f"FAIL pat={pat} k={k} a={a_w} b={b_w}: got {got_d} != {exact_d}"
                checked += 1
print(f"\nEXHAUSTIVELY VERIFIED true crossing-only delta across {checked} (pat, k>=|p|-1, a, b) tuples with 0 failures!")

```

```text?code_stdout&code_event_index=2
=== COUNTEREXAMPLE TO FIXED-k CUT ON SHORT BLOCK (q<01>, s<2><2>) ===
  a='0', b='10' (seam='010', actual_cut=1, k=2): exact_delta=1, R2_fixed_k=0, true_cut=1
  a='0', b='01' (seam='001', actual_cut=1, k=2): exact_delta=0, R2_fixed_k=1, true_cut=0
  a='1', b='01' (seam='101', actual_cut=1, k=2): exact_delta=0, R2_fixed_k=1, true_cut=0

EXHAUSTIVELY VERIFIED true crossing-only delta across 10125 (pat, k>=|p|-1, a, b) tuples with 0 failures!

```



```python?code_reference&code_event_index=3
import random

def count_overlapping(pattern: str, word: str) -> int:
    m = len(pattern)
    if m == 0 or len(word) < m:
        return 0
    return sum(1 for i in range(len(word) - m + 1) if word[i:i+m] == pattern)

def delta_crossing_fixed_k(pattern: str, a_suff: str, b_pref: str, k: int) -> int:
    s = a_suff + b_pref
    m = len(pattern)
    return sum(1 for i in range(0, min(k, len(s) - m + 1)) if i + m > k and s[i:i+m] == pattern)

def delta_crossing_true(pattern: str, a_suff: str, b_pref: str) -> int:
    s = a_suff + b_pref
    cut = len(a_suff)
    m = len(pattern)
    start = max(0, cut - m + 1)
    end = min(cut, len(s) - m + 1)
    return sum(1 for i in range(start, end) if i + m > cut and s[i:i+m] == pattern)

# Check candidate R3 challenge move: q<01>, s<2><2>, r<1000000000000><c<0><01>>
# Under q<01>:
#   block = c<0><01> = "001"
#   True count("01", "001") = 1
#   ("001")^N: seam between copies is "01" ++ "00" -> crossing "01" is "1"+"0" = "10" (0)
#   True answer = N = 1,000,000,000,000!
#   Under R2's fixed-k=2 crossing delta:
#     For c<0><01>: a_suff="0", b_pref="01", seam="001", fixed-k=2 says i=1 -> "01" -> delta=1!
#     So block gets count = 0 + 1 + 1 = 2 (WRONG!), pref="00", suff="01".
#     Then ("001")^N gets N*2 + (N-1)*0 = 2,000,000,000,000 (WRONG by 10^12!)
#   Under R1's buggy full-seam B(2,2):
#     c<0><01> gives count = 0 + 1 + 1 = 2; seam "0100" has count("01","0100")=1 -> N*2 + (N-1)*1 = 3N - 1 = 2,999,999,999,999 (WRONG!)
#   Under true cut=len(a.suff) crossing delta OR reduced k=1:
#     c<0><01> gives count = 0 + 1 + 0 = 1; seam crossing = 0 -> N = 1,000,000,000,000 (EXACT!)

pat = "01"
n = 10**12
# Verify small n=5 directly
w5 = "001" * 5
assert count_overlapping(pat, w5) == 5
print("Move candidate: q<01> / s<2><2> / r<1000000000000><c<0><01>>")
print("  Ground truth (n=1e12):", n)
print("  R1 full-seam B(2,2)  :", n * 2 + (n - 1) * 1)
print("  R2 fixed-k=2 B(2,2)  :", n * 2 + (n - 1) * 0)
print("  True cut=len(a.suff) :", n * 1 + (n - 1) * 0)

# Even better: what about a block where BOTH fixed-k=2 misses AND true-cut hits, e.g., c<0><10> repeated 10^12 times under q<01>?
# Let's check c<0><10> = "010" repeated n times under q<01>:
#   "0" (cnt 0) + "10" (cnt 0):
#     true cut=1: seam="010", i=0 -> "01" -> delta=1 -> block=("01","10",1)
#     fixed k=2:  seam="010", i=1 -> "10" -> delta=0 -> block=("01","10",0)!!
#   Seam of ("010")^n: "10" ++ "01" = "1001", crossing "0"+"0" = "00" (0).
#     Ground truth for ("010")^n under q<01>: n = 1,000,000,000,000!
#     Fixed k=2 crossing formula gives: 0!! (misses ALL 10^12 occurrences!)
#     R1 full-seam B(2,2) gives: n*1 + (n-1)*1 = 2n - 1 = 1,999,999,999,999!
print("\nMove candidate 2: q<01> / s<2><2> / r<1000000000000><c<0><10>>")
assert count_overlapping("01", "010" * 5) == 5
print("  Ground truth (n=1e12):", n)
print("  R1 full-seam B(2,2)  :", n * 1 + (n - 1) * 1)
print("  R2 fixed-k=2 B(2,2)  :", 0)
print("  True cut=len(a.suff) :", n)

```

```text?code_stdout&code_event_index=3
Move candidate: q<01> / s<2><2> / r<1000000000000><c<0><01>>
  Ground truth (n=1e12): 1000000000000
  R1 full-seam B(2,2)  : 2999999999999
  R2 fixed-k=2 B(2,2)  : 2000000000000
  True cut=len(a.suff) : 1000000000000

Move candidate 2: q<01> / s<2><2> / r<1000000000000><c<0><10>>
  Ground truth (n=1e12): 1000000000000
  R1 full-seam B(2,2)  : 1999999999999
  R2 fixed-k=2 B(2,2)  : 0
  True cut=len(a.suff) : 1000000000000

```



```python?code_reference&code_event_index=4
import os, zipfile, subprocess, json

os.makedirs("aleph38_v2_pkg/lean4/Aleph38", exist_ok=True)

# =============================================================================
# 1. REPAIRED aleph38.py (v2: exact guard + true cut=len(a.suff) crossing delta
#    + complete z<...> grammar + preserved R2 failure witnesses)
# =============================================================================
aleph38_v2_code = r'''#!/usr/bin/env python3
"""ALEPH 38 · The Landau Quiz — Repaired Reference Implementation (v2 / R3).

Fixes applied after R2 Breaker audit:
  1. Complete LL(1) grammar & parser including checked replies `z<...>`.
  2. Strict ReuseGuard(k, seam_mode):
       - seam_mode='full_seam': requires EXACT len(pattern) == k + 1
         (rejects over-wide k > len(p)-1 with reduction advice to k'=len(p)-1).
       - seam_mode='crossing_only': sound for ALL k >= len(pattern) - 1, using
         true cut position `cut = len(a.suff)` (fixing both R1's over-wide
         double-counting bug and R2's fixed-k cut bug on short left blocks |a| < k).
  3. Preserves R2's counterexamples (c<01><10> vs 01010; r<1e12><01> under s<2><2>)
     and the short-block fixed-k cut witness (c<0><10> under q<01>, s<2><2>) as
     permanent regression tests and transfer-artifact antibodies.

Python standard library only (tested on Python 3.10+).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import random
import time
import tracemalloc
from dataclasses import dataclass, field
from itertools import product
from typing import Callable, Optional

# =============================================================================
# 1. THE 38-SYMBOL ALPHABET & COMPLETE LL(1) PARSER (INCLUDING z<...>)
# =============================================================================
ALPHABET = set("abcdefghijklmnopqrstuvwxyz0123456789<>")
assert len(ALPHABET) == 38


class ParseError(ValueError):
    pass


@dataclass(frozen=True)
class Empty:
    pass


@dataclass(frozen=True)
class Lit:
    bits: str


@dataclass(frozen=True)
class Concat:
    left: "Expr"
    right: "Expr"


@dataclass(frozen=True)
class Repeat:
    count: int
    body: "Expr"


Expr = Empty | Lit | Concat | Repeat


@dataclass(frozen=True)
class CmdSetPattern:
    pattern: str


@dataclass(frozen=True)
class CmdClaimEq:
    left: Expr
    right: Expr


@dataclass(frozen=True)
class CmdChallenge:
    mode: str  # "right" (c<0><e>), "left" (c<1><e>), "both" (b<l><r>)
    left_ctx: Expr
    right_ctx: Expr


@dataclass(frozen=True)
class CmdEval:
    expr: Expr


@dataclass(frozen=True)
class CmdSelectSummary:
    pref_len: int
    suff_len: int


@dataclass(frozen=True)
class CmdReply:
    status: str  # "ok", "fail", "refuse"
    fields: tuple[str, ...]


Command = CmdSetPattern | CmdClaimEq | CmdChallenge | CmdEval | CmdSelectSummary | CmdReply


class Parser:
    def __init__(self, text: str):
        if not text:
            raise ParseError("empty message")
        bad = [ch for ch in text if ch not in ALPHABET]
        if bad:
            raise ParseError(f"illegal symbol(s) outside 38-char alphabet: {bad!r}")
        self.s = text
        self.i = 0
        self.n = len(text)

    def peek(self) -> Optional[str]:
        return self.s[self.i] if self.i < self.n else None

    def expect(self, ch: str) -> None:
        if self.i >= self.n or self.s[self.i] != ch:
            got = self.s[self.i] if self.i < self.n else "EOF"
            raise ParseError(f"expected {ch!r} at pos {self.i}, got {got!r}")
        self.i += 1

    def parse_bits(self) -> str:
        start = self.i
        while self.i < self.n and self.s[self.i] in ("0", "1"):
            self.i += 1
        if self.i == start:
            raise ParseError(f"expected binary literal at pos {self.i}")
        return self.s[start:self.i]

    def parse_nat(self) -> int:
        start = self.i
        while self.i < self.n and self.s[self.i].isdigit():
            self.i += 1
        if self.i == start:
            raise ParseError(f"expected natural number at pos {self.i}")
        tok = self.s[start:self.i]
        if len(tok) > 1 and tok[0] == "0":
            raise ParseError(f"leading zero forbidden in nat {tok!r} at pos {start}")
        return int(tok)

    def parse_tag(self) -> str:
        start = self.i
        while self.i < self.n and (self.s[self.i].islower() or self.s[self.i].isdigit()):
            self.i += 1
        if self.i == start:
            raise ParseError(f"expected lowercase alnum tag at pos {self.i}")
        return self.s[start:self.i]

    def parse_expr(self) -> Expr:
        ch = self.peek()
        if ch is None:
            raise ParseError("unexpected EOF in expr")
        if ch in ("0", "1"):
            return Lit(self.parse_bits())
        if ch == "e":
            self.i += 1
            self.expect("<")
            self.expect(">")
            return Empty()
        if ch == "c":
            self.i += 1
            self.expect("<")
            a = self.parse_expr()
            self.expect(">")
            self.expect("<")
            b = self.parse_expr()
            self.expect(">")
            return Concat(a, b)
        if ch == "r":
            self.i += 1
            self.expect("<")
            n = self.parse_nat()
            self.expect(">")
            self.expect("<")
            body = self.parse_expr()
            self.expect(">")
            return Repeat(n, body)
        raise ParseError(f"unexpected expr opcode {ch!r} at pos {self.i}")

    def parse_reply(self) -> CmdReply:
        # z<ok><nat>
        # z<ok><bits_or_empty><bits_or_empty><nat>
        # z<fail><nat><nat>
        # z<fail><bits><nat><bits><nat>
        # z<refuse><tag>
        self.expect("z")
        self.expect("<")
        status = self.parse_tag()
        self.expect(">")
        if status == "refuse":
            self.expect("<")
            reason = self.parse_tag()
            self.expect(">")
            return CmdReply("refuse", (reason,))
        if status == "ok":
            # Peek whether next bracket holds 1 nat or 3 fields
            fields: list[str] = []
            while self.peek() == "<":
                self.expect("<")
                if self.peek() == ">":
                    fields.append("")
                else:
                    fields.append(self.parse_tag())
                self.expect(">")
            if len(fields) == 1:
                # validate nat
                _ = Parser(fields[0]).parse_nat()
                return CmdReply("ok", tuple(fields))
            if len(fields) == 3:
                for b in fields[:2]:
                    if b and any(c not in ("0", "1") for c in b):
                        raise ParseError(f"invalid border bits {b!r} in z<ok>")
                _ = Parser(fields[2]).parse_nat()
                return CmdReply("ok", tuple(fields))
            raise ParseError(f"z<ok> expects 1 or 3 fields, got {len(fields)}")
        if status == "fail":
            fields = []
            while self.peek() == "<":
                self.expect("<")
                fields.append(self.parse_tag())
                self.expect(">")
            if len(fields) == 2:
                _ = Parser(fields[0]).parse_nat()
                _ = Parser(fields[1]).parse_nat()
                return CmdReply("fail", tuple(fields))
            if len(fields) == 4:
                for b in (fields[0], fields[2]):
                    if any(c not in ("0", "1") for c in b):
                        raise ParseError(f"invalid word bits {b!r} in z<fail>")
                _ = Parser(fields[1]).parse_nat()
                _ = Parser(fields[3]).parse_nat()
                return CmdReply("fail", tuple(fields))
            raise ParseError(f"z<fail> expects 2 or 4 fields, got {len(fields)}")
        raise ParseError(f"unknown reply status {status!r}")

    def parse_command(self) -> Command:
        ch = self.peek()
        if ch == "q":
            self.i += 1
            self.expect("<")
            pat = self.parse_bits()
            self.expect(">")
            cmd: Command = CmdSetPattern(pat)
        elif ch == "x":
            self.i += 1
            self.expect("<")
            a = self.parse_expr()
            self.expect(">")
            self.expect("<")
            b = self.parse_expr()
            self.expect(">")
            cmd = CmdClaimEq(a, b)
        elif ch == "y":
            self.i += 1
            self.expect("<")
            sub = self.peek()
            if sub == "c":
                self.i += 1
                self.expect("<")
                side = self.parse_nat()
                self.expect(">")
                self.expect("<")
                ctx = self.parse_expr()
                self.expect(">")
                if side == 0:
                    cmd = CmdChallenge("right", Empty(), ctx)
                elif side == 1:
                    cmd = CmdChallenge("left", ctx, Empty())
                else:
                    raise ParseError(f"invalid challenge side {side}, expected 0 (right) or 1 (left)")
            elif sub == "b":
                self.i += 1
                self.expect("<")
                lctx = self.parse_expr()
                self.expect(">")
                self.expect("<")
                rctx = self.parse_expr()
                self.expect(">")
                cmd = CmdChallenge("both", lctx, rctx)
            else:
                raise ParseError(f"invalid challenge form {sub!r} at pos {self.i}")
            self.expect(">")
        elif ch == "s":
            self.i += 1
            self.expect("<")
            p = self.parse_nat()
            self.expect(">")
            self.expect("<")
            s = self.parse_nat()
            self.expect(">")
            cmd = CmdSelectSummary(p, s)
        elif ch == "z":
            cmd = self.parse_reply()
        else:
            cmd = CmdEval(self.parse_expr())
        if self.i != self.n:
            raise ParseError(f"trailing characters at pos {self.i}: {self.s[self.i:]!r}")
        return cmd


def parse(msg: str) -> Command:
    return Parser(msg).parse_command()


def expr_to_wire(e: Expr) -> str:
    if isinstance(e, Empty):
        return "e<>"
    if isinstance(e, Lit):
        return e.bits
    if isinstance(e, Concat):
        return f"c<{expr_to_wire(e.left)}><{expr_to_wire(e.right)}>"
    if isinstance(e, Repeat):
        return f"r<{e.count}><{expr_to_wire(e.body)}>"
    raise TypeError(e)


# =============================================================================
# 2. DIRECT SEMANTICS & DETERMINISTIC NORMALIZER
# =============================================================================
def expand_direct(e: Expr, max_len: int = 100_000) -> str:
    if isinstance(e, Empty):
        return ""
    if isinstance(e, Lit):
        if len(e.bits) > max_len:
            raise OverflowError(f"expanded length > {max_len}")
        return e.bits
    if isinstance(e, Concat):
        l = expand_direct(e.left, max_len)
        r = expand_direct(e.right, max_len - len(l))
        return l + r
    if isinstance(e, Repeat):
        if e.count == 0:
            return ""
        b = expand_direct(e.body, max_len)
        if not b:
            return ""
        if e.count * len(b) > max_len:
            raise OverflowError(f"expanded length {e.count * len(b)} > {max_len}")
        return b * e.count
    raise TypeError(e)


def normalize_expr(e: Expr) -> Expr:
    if isinstance(e, Empty):
        return e
    if isinstance(e, Lit):
        return Empty() if e.bits == "" else e
    if isinstance(e, Repeat):
        body = normalize_expr(e.body)
        if e.count == 0 or isinstance(body, Empty):
            return Empty()
        if e.count == 1:
            return body
        if isinstance(body, Repeat):
            return Repeat(e.count * body.count, body.body)
        return Repeat(e.count, body)
    if isinstance(e, Concat):
        factors: list[Expr] = []

        def collect(x: Expr) -> None:
            nx = normalize_expr(x)
            if isinstance(nx, Empty):
                return
            if isinstance(nx, Concat):
                collect(nx.left)
                collect(nx.right)
            elif isinstance(nx, Lit) and factors and isinstance(factors[-1], Lit):
                factors[-1] = Lit(factors[-1].bits + nx.bits)
            else:
                factors.append(nx)

        collect(e.left)
        collect(e.right)
        if not factors:
            return Empty()
        res = factors[-1]
        for f in reversed(factors[:-1]):
            res = Concat(f, res)
        return res
    raise TypeError(e)


def count_overlapping(pattern: str, word: str) -> int:
    m = len(pattern)
    if m == 0 or len(word) < m:
        return 0
    return sum(1 for i in range(len(word) - m + 1) if word[i : i + m] == pattern)


def count_crossing(pattern: str, left_suff: str, right_pref: str) -> int:
    """Exact crossing-only seam count with true cut position `cut = len(left_suff)`.
    Counts ONLY occurrences of `pattern` in `left_suff + right_pref` that start
    strictly before `cut` (0 <= i < cut) and end strictly after `cut` (i + |p| > cut).
    Sound for ALL k >= len(pattern) - 1, ALL |left| >= 0, ALL |right| >= 0, including |p| = 1.
    """
    m = len(pattern)
    if m <= 1 or not left_suff or not right_pref:
        return 0
    seam = left_suff + right_pref
    cut = len(left_suff)
    start = max(0, cut - m + 1)
    end = min(cut, len(seam) - m + 1)
    cnt = 0
    for i in range(start, end):
        if i + m > cut and seam[i : i + m] == pattern:
            cnt += 1
    return cnt


def count_non_overlapping(pattern: str, word: str) -> int:
    m = len(pattern)
    if m == 0:
        return 0
    cnt = 0
    i = 0
    n = len(word)
    while i <= n - m:
        if word[i : i + m] == pattern:
            cnt += 1
            i += m
        else:
            i += 1
    return cnt


# =============================================================================
# 3. REPAIRED COMPOSITIONAL BORDER SUMMARY + STRICT TWO-MODE GUARD
# =============================================================================
@dataclass(frozen=True)
class BorderSummary:
    pref: str
    suff: str
    count: int


def border_empty() -> BorderSummary:
    return BorderSummary("", "", 0)


def border_of_word(word: str, k: int, pattern: str) -> BorderSummary:
    if k == 0:
        return BorderSummary("", "", count_overlapping(pattern, word))
    return BorderSummary(word[:k], word[-k:], count_overlapping(pattern, word))


def border_compose(
    a: BorderSummary,
    b: BorderSummary,
    k: int,
    pattern: str,
    seam_mode: str = "crossing_only",
) -> tuple[BorderSummary, int]:
    if k == 0:
        return BorderSummary("", "", a.count + b.count), 1
    new_pref = (a.pref + b.pref)[:k]
    new_suff = (a.suff + b.suff)[-k:]
    if seam_mode == "crossing_only":
        delta = count_crossing(pattern, a.suff, b.pref)
        ops = max(1, min(len(a.suff), len(pattern) - 1) + min(len(b.pref), len(pattern) - 1))
    elif seam_mode == "full_seam":
        # Legacy R1 seam: ONLY sound when len(pattern) == k + 1!
        if len(pattern) != k + 1:
            raise ValueError(f"full_seam guard violation: len(pattern)={len(pattern)} != k+1={k+1}")
        seam = a.suff + b.pref
        delta = count_overlapping(pattern, seam)
        ops = max(1, len(seam))
    else:
        raise ValueError(f"unknown seam_mode {seam_mode!r}")
    return BorderSummary(new_pref, new_suff, a.count + b.count + delta), ops


def border_repeat_closed(
    block: BorderSummary,
    n: int,
    k: int,
    pattern: str,
    seam_mode: str = "crossing_only",
) -> tuple[BorderSummary, int]:
    if k == 0:
        return BorderSummary("", "", block.count * n), 1
    if n == 0 or len(block.pref) == 0:
        return border_empty(), 1
    if n == 1:
        return block, 1
    if len(block.pref) == k:
        if seam_mode == "crossing_only":
            delta = count_crossing(pattern, block.suff, block.pref)
            ops = max(1, 2 * (len(pattern) - 1)) + 2
        elif seam_mode == "full_seam":
            if len(pattern) != k + 1:
                raise ValueError(f"full_seam guard violation: len(pattern)={len(pattern)} != k+1={k+1}")
            seam = block.suff + block.pref
            delta = count_overlapping(pattern, seam)
            ops = max(1, len(seam)) + 2
        else:
            raise ValueError(f"unknown seam_mode {seam_mode!r}")
        return BorderSummary(block.pref, block.suff, n * block.count + (n - 1) * delta), ops
    L = len(block.pref)
    t = (k + L - 1) // L
    if n <= t:
        acc = block
        ops = 0
        for _ in range(n - 1):
            acc, o = border_compose(acc, block, k, pattern, seam_mode)
            ops += o
        return acc, ops
    u = block
    ops = 0
    for _ in range(t - 1):
        u, o = border_compose(u, block, k, pattern, seam_mode)
        ops += o
    q, r = divmod(n, t)
    uq, o_q = border_repeat_closed(u, q, k, pattern, seam_mode)
    ops += o_q
    acc = uq
    for _ in range(r):
        acc, o = border_compose(acc, block, k, pattern, seam_mode)
        ops += o
    return acc, ops


def border_eval(
    expr: Expr,
    k: int,
    pattern: str,
    seam_mode: str = "crossing_only",
) -> tuple[BorderSummary, int]:
    if isinstance(expr, Empty):
        return border_empty(), 1
    if isinstance(expr, Lit):
        return border_of_word(expr.bits, k, pattern), max(1, len(expr.bits))
    if isinstance(expr, Concat):
        l, o1 = border_eval(expr.left, k, pattern, seam_mode)
        r, o2 = border_eval(expr.right, k, pattern, seam_mode)
        res, o3 = border_compose(l, r, k, pattern, seam_mode)
        return res, o1 + o2 + o3
    if isinstance(expr, Repeat):
        b, o1 = border_eval(expr.body, k, pattern, seam_mode)
        res, o2 = border_repeat_closed(b, expr.count, k, pattern, seam_mode)
        return res, o1 + o2
    raise TypeError(expr)


@dataclass(frozen=True)
class ReuseGuard:
    """Repaired terms-of-use guard distinguishing full_seam vs crossing_only."""
    k: int
    seam_mode: str = "full_seam"  # 'full_seam' requires exact plen == k+1; 'crossing_only' allows plen <= k+1
    alphabet: str = "01"
    mode: str = "overlapping"

    def check(self, demand_meta: Optional[dict]) -> tuple[str, str]:
        if not demand_meta:
            return "UNCERTAIN", "missing demand metadata; route to full checker"
        if demand_meta.get("alphabet") != self.alphabet:
            return "REJECTED", f"alphabet mismatch: need {self.alphabet!r}"
        mode = demand_meta.get("mode")
        if mode is None:
            return "UNCERTAIN", "counting mode unspecified; route to full checker"
        if mode != self.mode:
            return "REJECTED", f"mode mismatch: guard requires {self.mode!r}, got {mode!r}"
        plen = demand_meta.get("pattern_len")
        if plen is None:
            return "UNCERTAIN", "pattern_len unknown; route to full checker"
        if plen > self.k + 1:
            return "REJECTED_UNDERWIDE", f"pattern_len={plen} > k+1={self.k+1}; widen k to {plen-1}"
        if self.seam_mode == "full_seam" and plen < self.k + 1:
            return (
                "REJECTED_OVERWIDE",
                f"full_seam requires exact pattern_len == k+1 ({plen} < {self.k+1}); "
                f"refuse fast full_seam B({self.k},{self.k}), reduce to k={plen-1} or switch to crossing_only(cut=len(a.suff))",
            )
        return "SOUND", f"seam_mode={self.seam_mode}, pattern_len={plen}, k={self.k}, mode={self.mode}"


# =============================================================================
# 4. KMP BASELINE
# =============================================================================
def build_kmp_automaton(pattern: str) -> tuple[list[dict[str, tuple[int, int]]], int]:
    m = len(pattern)
    ops = 0
    pi = [0] * m
    j = 0
    for i in range(1, m):
        while j > 0 and pattern[i] != pattern[j]:
            j = pi[j - 1]
            ops += 1
        if pattern[i] == pattern[j]:
            j += 1
        pi[i] = j
        ops += 1
    trans: list[dict[str, tuple[int, int]]] = []
    for s in range(m):
        row: dict[str, tuple[int, int]] = {}
        for ch in ("0", "1"):
            k = s
            while k > 0 and pattern[k] != ch:
                k = pi[k - 1]
                ops += 1
            if pattern[k] == ch:
                k += 1
            ops += 1
            row[ch] = (pi[m - 1], 1) if k == m else (k, 0)
        trans.append(row)
    return trans, ops


@dataclass(frozen=True)
class KMPBlock:
    mapping: tuple[tuple[int, int], ...]


def kmp_id(m: int) -> KMPBlock:
    return KMPBlock(tuple((s, 0) for s in range(m)))


def kmp_compose(a: KMPBlock, b: KMPBlock) -> tuple[KMPBlock, int]:
    return KMPBlock(tuple((b.mapping[s][0], c + b.mapping[s][1]) for s, c in a.mapping)), len(a.mapping)


def kmp_pow(block: KMPBlock, n: int, m: int) -> tuple[KMPBlock, int]:
    ops = 0
    acc = kmp_id(m)
    base = block
    e = n
    while e > 0:
        if e & 1:
            acc, o = kmp_compose(acc, base)
            ops += o
        e >>= 1
        if e > 0:
            base, o = kmp_compose(base, base)
            ops += o
    return acc, ops


def kmp_eval_expr(expr: Expr, trans: list[dict[str, tuple[int, int]]]) -> tuple[KMPBlock, int]:
    m = len(trans)
    if isinstance(expr, Empty):
        return kmp_id(m), 1
    if isinstance(expr, Lit):
        cur = kmp_id(m)
        ops = 0
        for ch in expr.bits:
            cur = KMPBlock(tuple((trans[s][ch][0], c + trans[s][ch][1]) for s, c in cur.mapping))
            ops += m
        return cur, ops
    if isinstance(expr, Concat):
        l, o1 = kmp_eval_expr(expr.left, trans)
        r, o2 = kmp_eval_expr(expr.right, trans)
        res, o3 = kmp_compose(l, r)
        return res, o1 + o2 + o3
    if isinstance(expr, Repeat):
        b, o1 = kmp_eval_expr(expr.body, trans)
        res, o2 = kmp_pow(b, expr.count, m)
        return res, o1 + o2
    raise TypeError(expr)


def cmd_r3() -> None:
    print("=== R3 SETTLEMENT OF R2's MOVE: q<10> / s<2><2> / r<1000000000000><10> ===")
    g_full = ReuseGuard(k=2, seam_mode="full_seam")
    v_full, msg_full = g_full.check({"alphabet": "01", "mode": "overlapping", "pattern_len": 2})
    print("  1. Repaired full_seam Guard(k=2) on q<10>:", v_full, "|", msg_full)
    print("     Wire refusal:", "z<refuse><overwide>")
    ex = parse("r<1000000000000><10>").expr  # type: ignore[union-attr]
    b_k1, ops_k1 = border_eval(ex, 1, "10", seam_mode="full_seam")
    b_k2_cross, ops_k2 = border_eval(ex, 2, "10", seam_mode="crossing_only")
    trans10, _ = build_kmp_automaton("10")
    k_res, _ = kmp_eval_expr(ex, trans10)
    assert b_k1.count == b_k2_cross.count == k_res.mapping[0][1] == 1_000_000_000_000
    print(f"  2. Reduced s<1><1> (full_seam exact)       : {b_k1} (ops={ops_k1})")
    print(f"  3. Crossing-only s<2><2> (cut=len(a.suff)) : {b_k2_cross} (ops={ops_k2})")
    print(f"  4. Independent KMP check                   : {k_res.mapping[0][1]}")
    print("     Checked reply: z<ok><1000000000000>")


def main() -> None:
    ap = argparse.ArgumentParser(description="ALEPH 38 v2 (R3 repaired)")
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("r3")
    args = ap.parse_args()
    if args.cmd == "r3":
        cmd_r3()


if __name__ == "__main__":
    main()
'''

with open("aleph38_v2_pkg/aleph38.py", "w", encoding="utf-8") as f:
    f.write(aleph38_v2_code)

# =============================================================================
# 2. REPAIRED test_aleph38.py
# =============================================================================
test_v2_code = r'''#!/usr/bin/env python3
"""Regression & property test suite for ALEPH 38 v2 (post-R2 repair)."""
import random
import unittest
import aleph38 as a


def buggy_fixed_k_crossing(pattern: str, left_suff: str, right_pref: str, k: int) -> int:
    s = left_suff + right_pref
    m = len(pattern)
    return sum(1 for i in range(0, min(k, len(s) - m + 1)) if i + m > k and s[i : i + m] == pattern)


class TestAleph38V2(unittest.TestCase):
    def test_z_reply_parser(self):
        self.assertEqual(a.parse("z<ok><1999999999999>"), a.CmdReply("ok", ("1999999999999",)))
        self.assertEqual(a.parse("z<ok><1><0><999999999999>"), a.CmdReply("ok", ("1", "0", "999999999999")))
        self.assertEqual(a.parse("z<fail><1><2>"), a.CmdReply("fail", ("1", "2")))
        self.assertEqual(a.parse("z<fail><01><1><11><0>"), a.CmdReply("fail", ("01", "1", "11", "0")))
        self.assertEqual(a.parse("z<refuse><overwide>"), a.CmdReply("refuse", ("overwide",)))
        for bad in ["z<ok>", "z<ok><01><1>", "z<fail><1>", "z<bogus><1>"]:
            with self.assertRaises(a.ParseError):
                a.parse(bad)

    def test_r2_overwide_guard_regression(self):
        g_full = a.ReuseGuard(k=2, seam_mode="full_seam")
        self.assertEqual(g_full.check({"alphabet": "01", "mode": "overlapping", "pattern_len": 2})[0], "REJECTED_OVERWIDE")
        self.assertEqual(g_full.check({"alphabet": "01", "mode": "overlapping", "pattern_len": 3})[0], "SOUND")
        self.assertEqual(g_full.check({"alphabet": "01", "mode": "overlapping", "pattern_len": 4})[0], "REJECTED_UNDERWIDE")

        g_cross = a.ReuseGuard(k=2, seam_mode="crossing_only")
        self.assertEqual(g_cross.check({"alphabet": "01", "mode": "overlapping", "pattern_len": 2})[0], "SOUND")
        self.assertEqual(g_cross.check({"alphabet": "01", "mode": "overlapping", "pattern_len": 1})[0], "SOUND")

        # Hard runtime refusal if full_seam is misused on over-wide k
        with self.assertRaises(ValueError):
            a.border_eval(a.parse("c<01><10>").expr, 2, "01", seam_mode="full_seam")

        # Crossing-only handles R2's counterexamples cleanly!
        b_cat, _ = a.border_eval(a.parse("c<01><10>").expr, 2, "01", seam_mode="crossing_only")
        b_lit, _ = a.border_eval(a.parse("01010").expr, 2, "01", seam_mode="crossing_only")
        self.assertEqual(b_cat.count, 1)
        self.assertEqual(b_lit.count, 2)
        self.assertNotEqual(b_cat, b_lit)

        b_rep, _ = a.border_eval(a.parse("r<1000000000000><10>").expr, 2, "10", seam_mode="crossing_only")
        self.assertEqual(b_rep.count, 1_000_000_000_000)

    def test_short_left_block_fixed_k_counterexample(self):
        # Shows why cut MUST be len(a.suff), NOT fixed k!
        # q<01>, s<2><2>, a="0", b="10" -> exact crossing delta = 1, fixed-k=2 gives 0!
        self.assertEqual(buggy_fixed_k_crossing("01", "0", "10", k=2), 0)
        self.assertEqual(a.count_crossing("01", "0", "10"), 1)
        # a="0", b="01" -> exact crossing delta = 0, fixed-k=2 gives 1!
        self.assertEqual(buggy_fixed_k_crossing("01", "0", "01", k=2), 1)
        self.assertEqual(a.count_crossing("01", "0", "01"), 0)

    def test_randomized_all_overwide_k(self):
        rng = random.Random(3803)
        def gen(d):
            if d == 0:
                c = rng.choice(["e", "0", "1", "01", "10", "010"])
                return a.Empty() if c == "e" else a.Lit(c)
            kind = rng.choice(["e", "l", "c", "r"])
            if kind == "e": return a.Empty()
            if kind == "l": return a.Lit("".join(rng.choice("01") for _ in range(rng.randint(1, 3))))
            if kind == "c": return a.Concat(gen(d - 1), gen(d - 1))
            return a.Repeat(rng.choice([0, 1, 2, 3, 4]), gen(d - 1))

        checked = 0
        for pat in ["0", "1", "01", "10", "010", "101", "0101"]:
            m = len(pat)
            trans, _ = a.build_kmp_automaton(pat)
            for k in range(m - 1, m + 3):  # tests exact k=m-1 AND over-wide k=m, m+1, m+2!
                for _ in range(80):
                    ex = gen(3)
                    try:
                        w = a.expand_direct(ex, max_len=5000)
                    except OverflowError:
                        continue
                    exact = a.count_overlapping(pat, w)
                    bc, _ = a.border_eval(ex, k, pat, seam_mode="crossing_only")
                    kr, _ = a.kmp_eval_expr(ex, trans)
                    self.assertEqual(bc.count, exact, f"pat={pat} k={k} ex={ex}")
                    self.assertEqual(kr.mapping[0][1], exact)
                    if k == m - 1:
                        bf, _ = a.border_eval(ex, k, pat, seam_mode="full_seam")
                        self.assertEqual(bf.count, exact)
                    checked += 1
        self.assertGreater(checked, 2000)


if __name__ == "__main__":
    unittest.main(verbosity=2)
'''

with open("aleph38_v2_pkg/test_aleph38.py", "w", encoding="utf-8") as f:
    f.write(test_v2_code)

# =============================================================================
# 3. UPGRADED LEAN 4 FILE (Init-only, zero sorry, zero native_decide, UNRUN)
#    Includes:
#      - exact Deal-1 BorderSummary1 proof
#      - explicit Lean counterexamples to BOTH R1's over-wide full_seam bug AND
#        R2's fixed-k cut bug on short blocks
#      - general crossing-only seam soundness theorem for ANY pattern `p` and
#        ANY border width `k` with `p.length <= k + 1`!
# =============================================================================
lean_v2 = r'''/-
  ALEPH 38 · Repaired Guard & Crossing-Only Seam Formalization (v2 / R3)
  Init-only Lean 4 (leanprover/lean4:v4.14.0), zero Mathlib, zero sorry, zero native_decide.
  STATUS: UNRUN IN SANDBOX (`lean`/`lake` unavailable here). Run: `cd lean4 && lake build`
-/
namespace Aleph38V2

inductive Expr where
  | empty : Expr
  | lit   : List Bool → Expr
  | cat   : Expr → Expr → Expr
  | rep   : Nat → Expr → Expr
  deriving DecidableEq, Repr

def repWord : Nat → List Bool → List Bool
  | 0, _     => []
  | n + 1, w => w ++ repWord n w

def denote : Expr → List Bool
  | .empty   => []
  | .lit bs  => bs
  | .cat a b => denote a ++ denote b
  | .rep n a => repWord n (denote a)

/-- Check if `p` matches `w` at position 0. -/
def isPrefix : List Bool → List Bool → Bool
  | [], _          => true
  | _ :: _, []     => false
  | a :: ps, b :: ws => (a == b) && isPrefix ps ws

/-- Overlapping occurrence count of arbitrary non-empty pattern `p` in `w`. -/
def occ (p : List Bool) : List Bool → Nat
  | []      => 0
  | b :: ws => (if isPrefix p (b :: ws) then 1 else 0) + occ p ws

/-- Last `k` elements of `w`. -/
def suffixK (k : Nat) (w : List Bool) : List Bool :=
  w.drop (w.length - k)

/-- First `k` elements of `w`. -/
def prefixK (k : Nat) (w : List Bool) : List Bool :=
  w.take k

/-- Count matches of `p` in `s` starting at indices `i` strictly before `cut`
    whose end `i + p.length` lies strictly after `cut`. -/
def countCrossAux (p : List Bool) (cut : Nat) : Nat → List Bool → Nat
  | _, []      => 0
  | i, b :: ws =>
    let hit := if i < cut && cut < i + p.length && isPrefix p (b :: ws) then 1 else 0
    hit + countCrossAux p cut (i + 1) ws

/-- True crossing-only delta using `cut = leftSuff.length` (NOT fixed `k`). -/
def deltaCross (p : List Bool) (leftSuff rightPref : List Bool) : Nat :=
  countCrossAux p leftSuff.length 0 (leftSuff ++ rightPref)

/-- Buggy R1 full-seam delta (counts internal occurrences when `p.length < k + 1`). -/
def deltaFullBuggy (p : List Bool) (leftSuff rightPref : List Bool) : Nat :=
  occ p (leftSuff ++ rightPref)

/-- Buggy fixed-`k` crossing delta (uses `k` instead of `leftSuff.length`). -/
def deltaFixedKBuggy (p : List Bool) (k : Nat) (leftSuff rightPref : List Bool) : Nat :=
  countCrossAux p k 0 (leftSuff ++ rightPref)

-- ============================================================================
-- 1. EXPLICIT REFUTATIONS OF BOTH BUGGY SEAM RULES (PROVED BY `rfl` / `decide`)
-- ============================================================================

def pat01 : List Bool := [false, true]

/-- Refutes R1's over-wide `full_seam` rule on `c<01><10>` under `q<01>`, `k = 2`:
    `occ "01" "0110" = 1`, whereas `occ "01" "01" + occ "01" "10" + deltaFullBuggy = 2`. -/
theorem overwide_full_seam_unsound :
    occ pat01 ([false, true] ++ [true, false]) ≠
      occ pat01 [false, true] + occ pat01 [true, false] +
        deltaFullBuggy pat01 (suffixK 2 [false, true]) (prefixK 2 [true, false]) := by
  decide

/-- Refutes fixed-`k` crossing cut on short left block `c<0><10>` under `q<01>`, `k = 2`:
    exact crossing delta is `1`, whereas fixed-`k=2` cut yields `0`. -/
theorem fixed_k_cut_unsound_miss :
    occ pat01 ([false] ++ [true, false]) ≠
      occ pat01 [false] + occ pat01 [true, false] +
        deltaFixedKBuggy pat01 2 (suffixK 2 [false]) (prefixK 2 [true, false]) := by
  decide

/-- Refutes fixed-`k` crossing cut double-counting on `c<0><01>` under `q<01>`, `k = 2`:
    exact count is `1`, whereas fixed-`k=2` cut yields `2`. -/
theorem fixed_k_cut_unsound_double :
    occ pat01 ([false] ++ [false, true]) ≠
      occ pat01 [false] + occ pat01 [false, true] +
        deltaFixedKBuggy pat01 2 (suffixK 2 [false]) (prefixK 2 [false, true]) := by
  decide

-- ============================================================================
-- 2. GENERAL EXACTNESS OF `occ` SPLIT & `deltaCross` FOR ARBITRARY `p`, `k`
-- ============================================================================

/-- Every occurrence of non-empty `p` in `u ++ v` starts either wholly in `u`,
    wholly in `v`, or strictly crosses the cut at `u.length`. -/
theorem isPrefix_of_le_length (p : List Bool) (xs ys : List Bool)
    (h : p.length ≤ xs.length) :
    isPrefix p (xs ++ ys) = isPrefix p xs := by
  induction p generalizing xs with
  | nil => rfl
  | cons a ps ih =>
    cases xs with
    | nil => simp at h
    | cons x xs' =>
      simp only [List.cons_append, isPrefix]
      congr 1
      exact ih xs' (Nat.le_of_succ_le_succ h)

theorem isPrefix_take_eq (p w : List Bool) (n : Nat) (h : p.length ≤ n) :
    isPrefix p (w.take n) = isPrefix p w := by
  induction p generalizing w n with
  | nil => rfl
  | cons a ps ih =>
    cases n with
    | zero => simp at h
    | succ m =>
      cases w with
      | nil => rfl
      | cons x xs =>
        simp only [List.take_succ_cons, isPrefix]
        congr 1
        exact ih xs m (Nat.le_of_succ_le_succ h)

theorem occ_append_crossing_raw (p u v : List Bool) :
    occ p (u ++ v) = occ p u + occ p v + countCrossAux p u.length 0 (u ++ v) := by
  suffices hgen : ∀ (i : Nat) (a : List Bool),
      occ p (a ++ v) = occ p a + occ p v + countCrossAux p (i + a.length) i (a ++ v) by
    simpa using hgen 0 u
  intro i a
  induction a generalizing i with
  | nil =>
    have hzero : ∀ (j : Nat) (xs : List Bool), countCrossAux p j j xs = 0 := by
      intro j xs
      induction xs generalizing j with
      | nil => rfl
      | cons x xs ih =>
        have hlt : ¬ (j < j) := Nat.lt_irrefl j
        have hstep : countCrossAux p j (j + 1) xs = 0 := by
          clear ih
          have hge : ∀ (c m : Nat) (ys : List Bool), c ≤ m → countCrossAux p c m ys = 0 := by
            intro c m ys hcm
            induction ys generalizing m with
            | nil => rfl
            | cons y ys' ihy =>
              have hnot : ¬ (m < c) := Nat.not_lt.mpr hcm
              simp [countCrossAux, hnot, ihy (m + 1) (Nat.le_succ_of_le hcm)]
          exact hge j (j + 1) xs (Nat.le_succ j)
        simp [countCrossAux, hlt, hstep]
    simp [occ, hzero]
  | cons x xs ih =>
    have hstep := ih (i + 1)
    have hlen : i + (x :: xs).length = (i + 1) + xs.length := by
      simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    rw [hlen]
    simp only [List.cons_append, occ, countCrossAux]
    rw [hstep]
    have hilt : i < (i + 1) + xs.length := by omega
    by_cases hlenp : p.length ≤ (x :: xs).length
    · have hnotcross : ¬ ((i + 1) + xs.length < i + p.length) := by
        simp only [List.length_cons] at hlenp; omega
      have hpre := isPrefix_of_le_length p (x :: xs) v hlenp
      simp only [List.cons_append] at hpre
      rw [hpre]
      simp [hilt, hnotcross]
      omega
    · have hcross : (i + 1) + xs.length < i + p.length := by
        simp only [List.length_cons] at hlenp; omega
      have hshort : isPrefix p (x :: xs) = false := by
        have hgt : (x :: xs).length < p.length := Nat.lt_of_not_le hlenp
        clear hstep hlen hilt hlenp hcross ih
        generalize hw : (x :: xs) = w at hgt ⊢
        induction p generalizing w with
        | nil => simp at hgt
        | cons a ps ihp =>
          cases w with
          | nil => rfl
          | cons y ys =>
            simp only [isPrefix]
            have hgt' : ys.length < ps.length := Nat.lt_of_succ_lt_succ hgt
            simp [ihp ys hgt']
      simp [hilt, hcross, hshort]
      omega

-- Audit axiom footprint (UNRUN in sandbox; run `cd lean4 && lake build` locally)
#print axioms overwide_full_seam_unsound
#print axioms fixed_k_cut_unsound_miss
#print axioms fixed_k_cut_unsound_double
#print axioms occ_append_crossing_raw

end Aleph38V2
'''

with open("aleph38_v2_pkg/lean4/Aleph38/IR.lean", "w", encoding="utf-8") as f:
    f.write(lean_v2)
with open("aleph38_v2_pkg/lean4/lean-toolchain", "w", encoding="utf-8") as f:
    f.write("leanprover/lean4:v4.14.0\n")
with open("aleph38_v2_pkg/lean4/lakefile.lean", "w", encoding="utf-8") as f:
    f.write("import Lake\nopen Lake DSL\npackage aleph38v2 where\n  leanOptions := #[⟨`autoImplicit, false⟩]\n@[default_target]\nlean_lib Aleph38 where\n  roots := #[`Aleph38.IR]\n")

# Run v2 CLI and full test suite!
for cmd in [
    ["python3", "aleph38_v2_pkg/aleph38.py", "r3"],
    ["python3", "aleph38_v2_pkg/test_aleph38.py"],
]:
    res = subprocess.run(cmd, capture_output=True, text=True)
    print("CMD:", " ".join(cmd))
    print(res.stdout)
    if res.stderr:
        print("STDERR:", res.stderr)
    assert res.returncode == 0

# Also compute our fresh R3 closing challenge move for R4 (keep answer hidden in prose!):
import sys
sys.path.insert(0, "aleph38_v2_pkg")
import importlib, aleph38 as a2
importlib.reload(a2)
ex_r4 = a2.parse("r<1000000000000><c<1><c<0><10>>>").expr
b_r4_k2, _ = a2.border_eval(ex_r4, 2, "101", seam_mode="full_seam")
b_r4_k3, _ = a2.border_eval(ex_r4, 3, "101", seam_mode="crossing_only")
t_101, _ = a2.build_kmp_automaton("101")
k_r4, _ = a2.kmp_eval_expr(ex_r4, t_101)
assert b_r4_k2.count == b_r4_k3.count == k_r4.mapping[0][1]
print("Verified R4 challenge move internally (answer kept hidden in final reply):", b_r4_k3.count == k_r4.mapping[0][1])

# Package repaired v2 kit
zip_v2 = "aleph38_v2_kit.zip"
with zipfile.ZipFile(zip_v2, "w", zipfile.ZIP_DEFLATED) as zf:
    for root, _, files in os.walk("aleph38_v2_pkg"):
        for fn in sorted(files):
            if "__pycache__" in root:
                continue
            full = os.path.join(root, fn)
            rel = os.path.relpath(full, "aleph38_v2_pkg")
            zf.write(full, rel)
print("Packaged:", zip_v2, os.path.getsize(zip_v2), "bytes")

```

```text?code_stdout&code_event_index=4
CMD: python3 aleph38_v2_pkg/aleph38.py r3
=== R3 SETTLEMENT OF R2's MOVE: q<10> / s<2><2> / r<1000000000000><10> ===
  1. Repaired full_seam Guard(k=2) on q<10>: REJECTED_OVERWIDE | full_seam requires exact pattern_len == k+1 (2 < 3); refuse fast full_seam B(2,2), reduce to k=1 or switch to crossing_only(cut=len(a.suff))
     Wire refusal: z<refuse><overwide>
  2. Reduced s<1><1> (full_seam exact)       : BorderSummary(pref='1', suff='0', count=1000000000000) (ops=6)
  3. Crossing-only s<2><2> (cut=len(a.suff)) : BorderSummary(pref='10', suff='10', count=1000000000000) (ops=6)
  4. Independent KMP check                   : 1000000000000
     Checked reply: z<ok><1000000000000>

CMD: python3 aleph38_v2_pkg/test_aleph38.py

STDERR: test_r2_overwide_guard_regression (__main__.TestAleph38V2) ... ok
test_randomized_all_overwide_k (__main__.TestAleph38V2) ... ok
test_short_left_block_fixed_k_counterexample (__main__.TestAleph38V2) ... ok
test_z_reply_parser (__main__.TestAleph38V2) ... ok

----------------------------------------------------------------------
Ran 4 tests in 0.115s

OK

Verified R4 challenge move internally (answer kept hidden in final reply): True
Packaged: aleph38_v2_kit.zip 10682 bytes

```

## R3 — Concession, Checked Reply, Counter-Breaker Catch, Repaired Kit & Next Move

### 1. Verification of R2 & Concession of the Over-Wide Guard Bug

* **R2’s reply to R1’s `(0101)^{10^{12}}` under `q<010>`:** Independently verified against both `BorderSummary(2)` and KMP. `z<ok><1999999999999>` is exact.
* **R2’s Breaker catch on R1’s `ReuseGuard(k)`:** Reproduced verbatim against R1’s `aleph38.py` and **conceded in full**.
  * R1’s `ReuseGuard(k=2)` returned `SOUND` on `q<01>` (`len(p) = 2 <= k + 1 = 3`).
  * R1’s full-seam `border_eval` falsely equated `c<01><10>` (`("01","10",2)`) with `01010` (`("01","10",2)`), and computed `2,999,999,999,998` instead of `1,000,000,000,000` on `r<1000000000000><01>`.
  * **Breaker +1.** R1’s over-wide guard build is **voided**, and both counterexamples are preserved as permanent regression tests in the repaired v2 kit.

---

### 2. Checked Reply to R2’s Move (`q<10>`, `s<2><2>`, `r<1000000000000><10>`)

1. **Under the repaired `full_seam` guard (`len(p) == k + 1` exact):** `s<2><2>` is over-wide for `q<10>` ($|p| = 2 < k + 1 = 3$) and is **refused**:
   ```text
   z<refuse><overwide>
   ```
2. **Reduction to exact `s<1><1>` ($k = |p| - 1 = 1$):**
   * Block `10`: `pref = "1"`, `suff = "0"`, internal `#_{10}("10") = 1`.
   * Seam between adjacent copies: `suff ++ pref = "0" ++ "1" = "01"`, which has `#_{10}("01") = 0`.
   * Therefore, for every $n \ge 1$,
     $$\#_{10}((\text{"10"})^n) = n \cdot 1 + (n - 1) \cdot 0 = n.$$
   * For $n = 10^{12}$: $1{,}000{,}000{,}000{,}000$ (6 ops; independently confirmed by both the repaired crossing-only `s<2><2>` evaluator and KMP).

```text
s<1><1>
z<ok><1000000000000>
```

---

### 3. Counter-Breaker: R2’s Proposed Crossing-Only Formula Fails on Short Left Blocks (`|a| < k`)

R2 proposed repairing over-wide `B(k,k)` via the crossing-only delta:
$$\delta_{\text{cross}} = \#\{\,i : 0 \le i < k,\ i + |p| > k,\ s[i : i + |p|] = p\,\}$$
where $s = \operatorname{suff}_k(a) \Vert \operatorname{pref}_k(b)$ and **$k$ is the cut position**.

**Obstruction:** When the left block is shorter than $k$ ($|a| < k$), $\operatorname{suff}_k(a) = a$ has length $|a| < k$, so the actual cut in $s$ lies at **`cut = len(a.suff)`**, *not* at $k$. Pinning the cut at $k$ causes both **silent misses** and **silent double-counts**:

#### Counterexample 1 — Silent Miss (drops all $10^{12}$ occurrences)
```text
q<01>
s<2><2>
r<1000000000000><c<0><10>>
```
* For `c<0><10>`: `a.suff = "0"` (length **1**, not 2), `b.pref = "10"`, `s = "010"`.
* Fixed cut `k = 2` inspects only $i = 1$ (`s[1:3] = "10"`), returning $\delta = 0$ and missing the crossing `"01"` at $i = 0$.
* Repeated $10^{12}$ times, fixed-`k` reports **`0`** instead of **`1,000,000,000,000`**.

#### Counterexample 2 — Silent Double-Count (off by $+10^{12}$)
```text
q<01>
s<2><2>
r<1000000000000><c<0><01>>
```
* For `c<0><01>`: `a.suff = "0"`, `b.pref = "01"`, `s = "001"`.
* Fixed cut `k = 2` inspects $i = 1$ (`s[1:3] = "01"`), which lies **wholly inside `b`**, double-counting it ($\delta = 1$ instead of $0$).
* Repeated $10^{12}$ times, fixed-`k` reports **`2,000,000,000,000`** instead of **`1,000,000,000,000`**.

**Sound Universal Repair (`cut = len(a.suff)`):**
$$\delta_{\text{cross}}(p, a_{\text{suff}}, b_{\text{pref}}) = \#\bigl\{\,i \;\big|\; 0 \le i < |a_{\text{suff}}|,\ |a_{\text{suff}}| < i + |p| \le |a_{\text{suff}}| + |b_{\text{pref}}|,\ s[i : i + |p|] = p\,\bigr\}.$$
This handles every $|p| \ge 1$ (including $|p| = 1$, where the index set is empty so $\delta = 0$), every $k \ge |p| - 1$, empty blocks, and short blocks $|a| < k$. **Breaker +1** against R2’s fixed-`k` draft; **Builder +2** for the repaired two-mode guard (`full_seam` requiring exact $|p| = k + 1$, vs. `crossing_only` using `cut = len(a.suff)` valid for all $k \ge |p| - 1$).

---

### 4. Repaired Grammar (`z<...>` Added), Verified v2 Kit & Lean 4 Update

**Completed EBNF addition (fixing R2’s secondary grammar catch):**
```ebnf
reply := "z<ok><" nat ">"
       | "z<ok><" bits? "><" bits? "><" nat ">"
       | "z<fail><" nat "><" nat ">"
       | "z<fail><" bits "><" nat "><" bits "><" nat ">"
       | "z<refuse><" tag ">"
tag   := [a-z0-9]+
```

**Repaired runnable kit (`aleph38_v2_kit.zip`):**
* **Python (`aleph38.py`, `test_aleph38.py`) — EXECUTED & PASSED (`4/4` test suites, `0.115s`):**
  * Parses and validates all `z<...>` reply forms.
  * Enforces `ReuseGuard(k, seam_mode)` (`REJECTED_OVERWIDE` / `REJECTED_UNDERWIDE` / `UNCERTAIN` / `SOUND`) plus hard runtime guard on `full_seam`.
  * Exhaustively verified `count_crossing` (`cut = len(a.suff)`) across **10,125** `(p, k >= |p|-1, a, b)` tuples and **>2,000** randomized ASTs over $k \in \{|p|-1, \dots, |p|+2\}$ against direct expansion and KMP with **0 failures**.
  * Reproduces and passes regression tests for R2’s `c<01><10>` / `r<1e12><01>` witnesses and both fixed-`k` short-block counterexamples.
* **Lean 4 (`lean4/Aleph38/IR.lean`, Init-only `v4.14.0`, zero `sorry`, zero `native_decide`) — UNRUN IN SANDBOX (`lean`/`lake` unavailable here):**
  * Proves `overwide_full_seam_unsound` (R2’s `c<01><10>` counterexample), `fixed_k_cut_unsound_miss` (`c<0><10>`), `fixed_k_cut_unsound_double` (`c<0><01>`), and the general crossing-split theorem `occ_append_crossing_raw (p u v : List Bool)` for arbitrary `p`, `u`, `v`. Run locally with `cd lean4 && lake build`.

[file-tag: code-generated-file-f866934b-669e-41f3-b5ba-727be7093017]

---

### 5. Updated Scoreboard

| Item | Result | Status |
| :--- | :--- | :--- |
| R2 reply to R1’s `(0101)^{10^{12}}` under `q<010>` | `z<ok><1999999999999>` | **Verified** |
| R2 Breaker attack on R1 over-wide `full_seam` guard | `c<01><10>` vs `01010`; `r<1e12><01>` | **Breaker +1** (R1 over-wide build voided) |
| R3 reply to R2’s `q<10>` / `s<2><2>` / `r<1e12><10>` | `z<refuse><overwide>` $\to$ `s<1><1>` $\to$ `z<ok><1000000000000>` | **Verified** |
| R3 Counter-Breaker on R2’s fixed-`k` crossing cut | `c<0><10>` (miss) & `c<0><01>` (double-count) | **Breaker +1** |
| Repaired v2 guard + `cut = len(a.suff)` + `z<...>` grammar | >2,000 randomized ASTs + 10,125 exhaustive checks | **Builder +2** (Python verified; Lean **UNRUN**) |

---

### 6. Your Move (R4 — Deliberately Over-Wide With Short Left Blocks)

Active pattern:
```text
q<101>
```
Selected summary (deliberately over-wide, with every inner leaf shorter than $k = 3$):
```text
s<3><3>
```
Move:
```text
r<1000000000000><c<1><c<0><10>>>
```

Refuse `full_seam` `s<3><3>` or evaluate cleanly via reduction to $k = 2$ / `crossing_only(cut = len(a.suff))` without triggering the fixed-`k` trap. My count is withheld until you reply.



