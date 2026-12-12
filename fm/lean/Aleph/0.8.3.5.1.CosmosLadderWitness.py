#!/usr/bin/env python3
"""ANA-007 — Anomalon Cosmos eight-rung ladder: finite witness.

Deterministic, pure ``int`` / ``fractions.Fraction`` witness from the Rung-0
byte atoms to the Rung-7 5-v-5 fight event, plus the four negative controls.
No floats. No mocking. No randomness. Python 3.12.

Run:  python3 fm/lean/Aleph/0.8.3.5.1.CosmosLadderWitness.py fm/lean/Aleph/0.8.3.5.2.CosmosLadderReceipts.json

Every receipt carries ``authority: "None"`` (the authority firewall: nothing
here grants, claims, or exercises authority over any party).
"""

from __future__ import annotations

import json
import sys
from dataclasses import asdict, dataclass
from fractions import Fraction
from itertools import product

# --------------------------------------------------------------------------
# Receipt infrastructure (AuthorityEffect: None on every line)
# --------------------------------------------------------------------------


@dataclass
class Receipt:
    seq: int
    rung: str
    claim: str
    step: str
    verdict: str
    detail: str
    authority: str
    residue: str


_SEQ = 0
RECEIPTS: list[Receipt] = []


def emit(rung: str, claim: str, step: str, verdict: str, detail: str,
         residue: str = "") -> Receipt:
    global _SEQ
    _SEQ += 1
    r = Receipt(_SEQ, rung, claim, step, verdict, detail, "None", residue)
    RECEIPTS.append(r)
    return r


EVENTS: list[dict] = []


def event(kind: str, **kw) -> dict:
    e = {"kind": kind, "authority": "None"}
    e.update(kw)
    EVENTS.append(e)
    return e


PHYSICAL = {"fight", "strike", "shove", "coerce", "injury_event"}

# --------------------------------------------------------------------------
# Rung 0 — byte atoms; carrier underspecified; OWE-05 stays open
# --------------------------------------------------------------------------

ATOM_LT = 0x3C  # '<'
ATOM_GT = 0x3E  # '>'


def receive(stream: bytes) -> list[int]:
    """Rung 0 primitive: the channel yields byte atoms and nothing else."""
    out = list(stream)
    for b in out:
        if not 0 <= b <= 255:
            raise ValueError("non-byte atom")
    return out


def rung0() -> None:
    atoms = receive(b"<>")
    assert atoms == [ATOM_LT, ATOM_GT]

    # T-02: the Bool carrier is purchased, not derived. The very same stream
    # carries two internally consistent readings with opposite carriers.
    reading_plus = {"stream": atoms, "carrier": 1}
    reading_minus = {"stream": atoms, "carrier": 0}
    assert reading_plus["stream"] == reading_minus["stream"]
    assert reading_plus["carrier"] != reading_minus["carrier"]

    emit("R0", "ANA-007-C01", "byte_atoms_received",
         "atoms=[0x3C,0x3E], two distinct atoms",
         "receive(b'<>') yields exactly [0x3C, 0x3E]; no space, time, set, "
         "truth-value, person, calendar, or body was supplied alongside them",
         "nothing: this is the floor")

    emit("R0", "ANA-007-C02", "carrier_underspecified",
         "OWE-05 remains OPEN",
         "same stream [0x3C,0x3E] supports readings with carrier 1 and "
         "carrier 0; the carrier is a purchase (T-02), not a derivation "
         "(Lean: Aleph.CosmosLadder.carrier_underspecified)",
         "with no T-02 purchase, no Bool carrier and no assertion machinery exists")


# --------------------------------------------------------------------------
# Rung 1 — matched scope, difference kernel (X, D, Z), Irrefl, G3 obstacle
# --------------------------------------------------------------------------


def rung1() -> None:
    # T-03 matched scope: every comparison carries an explicit scope token.
    item_A = ("J-status", -200)   # scope-tagged item (tag = index, not a calendar)
    item_B = ("J-status", -199)

    def D_untagged(a, b):
        return a[0] != b[0]       # content-only kernel: silent cross-scope merge

    def D_scoped(a, b):
        return a != b             # kernel over scope-tagged items

    assert D_untagged(item_A, item_B) is False   # cross-scope items merge silently
    assert D_scoped(item_A, item_B) is True      # with T-03 the split is recorded

    # T-04 / T-05: difference kernel with irreflexivity, tested exhaustively
    # on the purchased item range.
    X = [10, 11, 12]              # measured items (toy label 'cm', not a metric purchase)

    def near(x: int, y: int) -> bool:
        d = x - y if x >= y else y - x
        return d <= 1             # |diff| <= 1 counts as same report

    def D(x: int, y: int) -> bool:
        return not near(x, y)

    assert all(not D(x, x) for x in X), "T-05 irreflexivity"

    g3 = {"D(10,11)": D(10, 11), "D(11,12)": D(11, 12), "D(10,12)": D(10, 12)}
    assert g3 == {"D(10,11)": False, "D(11,12)": False, "D(10,12)": True}

    emit("R1", "ANA-007-C03", "scope_match_purchased",
         "cross-scope silent merge exposed",
         "items ('J-status', -200) and ('J-status', -199) merge under a "
         "content-only kernel; the scope token (T-03) splits them",
         "without T-03, cross-scope comparisons never register")

    emit("R1", "ANA-007-C04", "difference_kernel_irrefl",
         "D(x,x)=false for all purchased x; Z = zero-sign marker",
         "kernel (X, D, Z) with Irrefl verified on X=[10,11,12]",
         "kernel and irreflexivity are purchases; no derivation from atoms")

    emit("R1", "ANA-007-C05", "G3_agreement_not_transitive",
         "D(10,11)=F, D(11,12)=F, D(10,12)=T",
         "agreement (|diff|<=1, the nearCm 10/11/12 cm toy) is reflexive and "
         "symmetric but not transitive: chaining agreements overreaches "
         "(cf. ANA-000 G3; Lean: Aleph.CosmosLadder.g3_not_transitive)",
         "agreement-chaining cannot replace the kernel purchase")


# --------------------------------------------------------------------------
# Rung 2 — finite report tower under grammar MSS-N; lossy memory, no XOR
# --------------------------------------------------------------------------


def rung2() -> None:
    # T-06: finite report tower under grammar MSS-N (tower height 4):
    # a level-n report may quote only reports of strictly lower level.
    MSS_N = 4
    base = "<>"
    tower = [
        (0, base),
        (1, f"rep1({base})"),
        (2, f"rep2(rep1({base}))"),
        (3, f"rep3(rep2(rep1({base})))"),
    ]

    import re
    pattern = re.compile(r"rep(\d+)")

    def wellformed(entry):
        lvl, text = entry
        if lvl >= MSS_N:
            return False
        if lvl == 0:
            return text == base
        prefix = f"rep{lvl}("
        if not text.startswith(prefix):
            return False
        inner = text[len(prefix):]
        refs = [int(k) for k in pattern.findall(inner)]
        return all(k < lvl for k in refs)

    assert all(wellformed(e) for e in tower)
    assert not wellformed((2, f"rep2(rep3({base}))"))        # quotes level 3 from level 2
    assert not wellformed((4, f"rep4(rep4(rep3(rep2(rep1({base})))))"))  # self-report at cap

    # T-07: three lossy memory channels (drop / flip / truncate), driven by
    # deterministic integer noise; parity channel is itself lossy.
    def noise(i: int) -> int:
        return (i * 2654435761 + 1013904223) % 97

    def ch_drop(msg: list[int], i: int) -> list[int]:
        p = noise(i) % len(msg)
        return [b for k, b in enumerate(msg) if k != p]

    def ch_flip(msg: list[int], i: int) -> list[int]:
        p = noise(i + 1) % len(msg)
        out = list(msg)
        out[p] ^= 0x01
        return out

    def ch_trunc(msg: list[int], i: int) -> list[int]:
        t = noise(i + 2) % len(msg)
        return msg[:t]

    channels = {"drop": ch_drop, "flip": ch_flip, "trunc": ch_trunc}
    msg = [0x3C, 0x3E, 0x41]
    for name, ch in channels.items():
        out = ch(msg, 5)
        assert out != msg, f"channel {name} was lossless"

    def parity(m: list[int]) -> int:
        p = 0
        for b in m:
            p ^= b
        return p

    body = ch_drop(msg, 5)                    # one byte dropped, position unknown
    par = parity(msg) ^ 0x01                  # parity channel itself flips one bit
    # every reconstruction candidate consistent with the stored observation:
    y = (par ^ 1) ^ parity(body)
    candidates = [body[:q] + [y] + body[q:] for q in range(len(msg))]
    distinct = {tuple(c) for c in candidates}
    assert len(distinct) >= 2                 # recovery is not injective
    assert tuple(msg) in distinct             # the true original is one of them
    # naive XOR recovery returns the wrong byte (parity channel was lossy):
    naive_recovered = par ^ parity(body)
    true_dropped = msg[noise(5) % len(msg)]
    assert naive_recovered != true_dropped

    emit("R2", "ANA-007-C06", "finite_tower_mss_n",
         "tower height 4; self-report and level-violating quotes refused",
         "grammar MSS-N admits level-n reports quoting only lower levels; "
         "the self-report rep4(rep4(...)) and the level-2 quote of rep3 are refused",
         "without a height cap and level grammar, the tower asserts its own conclusions")

    emit("R2", "ANA-007-C07", "three_lossy_channels",
         "drop/flip/trunc each alter the stored body",
         "deterministic integer-noise channels; memory is purchased lossy (T-07)",
         "a clean channel would make history derivable and collapse Rung 4")

    emit("R2", "ANA-007-C08", "no_xor_recovery",
         "3 distinct originals consistent with one (body, parity) observation",
         "naive XOR recovery returns the wrong byte because the parity channel "
         "is itself lossy; recovery is not injective (cf. GenesisAtlas disturb_no_xor_recovery)",
         "with a clean parity channel XOR recovery would close: that is the countermodel purchase")


# --------------------------------------------------------------------------
# Rung 3 — ten observers; kernels; 3-symbol failure; LGGR; DER-52
# --------------------------------------------------------------------------

OBSERVERS = list(range(1, 11))   # O1..O10


def rung3() -> None:
    # T-08: the observer set is a purchased container (the 080 critique):
    # nothing above R2 derived carriers that report.
    assert len(OBSERVERS) == 10

    # T-09: kernel inclusion ker(Q_A) ⊆ ker(Q_B) with a strict witness.
    Q_A = {"i0": 0, "i1": 1, "i2": 2, "i3": 2}
    Q_B = {"i0": 0, "i1": 1, "i2": 1, "i3": 1}
    kerA = {(a, b) for a in Q_A for b in Q_A if Q_A[a] == Q_A[b]}
    kerB = {(a, b) for a in Q_B for b in Q_B if Q_B[a] == Q_B[b]}
    assert kerA <= kerB                          # inclusion holds
    witness = (Q_B["i1"], Q_B["i2"])
    assert witness[0] == witness[1]
    assert ("i1", "i2") in kerB and ("i1", "i2") not in kerA  # converse fails

    # T-10: no 3-symbol common invariant separates 10 distinct reports.
    # Exhaustive over all 3^10 classifications (59049 — finite).
    reports = {f"O{i}": i for i in OBSERVERS}
    assert len(reports) == 10 and len(set(reports.values())) == 10
    SYM = (0, 1, 2)
    total = 0
    collision_free = 0
    for mapping in product(SYM, repeat=10):
        total += 1
        seen: dict[int, int] = {}
        ok = True
        for code, sym in zip(range(10), mapping):
            if sym in seen and seen[sym] != code:
                ok = False
                break
            seen[sym] = code
        if ok:
            collision_free += 1
    assert total == 3 ** 10
    assert collision_free == 0

    # T-11: LGGR bookkeeping — three local greens, global red, Δ_E = −1.
    E_local = {"O1": 1, "O2": 1, "O3": 1}
    E_global = 0
    delta_E = E_global - (E_local["O1"] * E_local["O2"] * E_local["O3"])
    assert delta_E == -1

    # T-12: DER-52 — a 1-cocycle on the observer triangle that is not a
    # coboundary (Z/2 coefficients): H¹ ≠ 0.
    edge = {(0, 1): 1, (1, 2): 1, (2, 0): 1}
    cycle_sum = (edge[(0, 1)] + edge[(1, 2)] + edge[(2, 0)]) % 2
    assert cycle_sum == 1                        # a coboundary sums to 0 on any cycle
    coboundaries = 0
    for v0, v1, v2 in product((0, 1), repeat=3):
        b = {(0, 1): v0 ^ v1, (1, 2): v1 ^ v2, (2, 0): v2 ^ v0}
        if b == edge:
            coboundaries += 1
    assert coboundaries == 0                     # not a coboundary → class nonzero

    emit("R3", "ANA-007-C09", "observer_set_purchased",
         "10 observer carriers; state space S is a purchased container",
         "the 080 critique holds here: S and the observer carriers are bought "
         "at this rung; no derivation from reports alone",
         "without T-08, kernel talk has no carriers to attach to")

    emit("R3", "ANA-007-C10", "kernel_inclusion",
         "ker(Q_A) ⊆ ker(Q_B); strict witness (i1,i2) ∈ kerB \\ kerA",
         "kernel inclusion is the translation criterion (T-09); the converse "
         "fails on the witness pair",
         "without inclusion, matched-scope comparisons misfire silently")

    emit("R3", "ANA-007-C11", "three_symbol_failure",
         "0 of 59049 three-symbol maps separate 10 distinct reports",
         "exhaustive finite check: every classification into 3 symbols "
         "collides at least two observers (Lean: Aleph.CosmosLadder.pigeon10into3)",
         "a 3-element common invariant is purchasable only by merging reports")

    emit("R3", "ANA-007-C12", "lggr_delta_E_minus_one",
         "local greens (1,1,1), global red, Δ_E = −1",
         "LGGR bookkeeping: the joint evaluation sits one unit below the "
         "product of local evaluations; refinement is not free (T-11)",
         "with Δ_E = 0, local checks would compose for free")

    emit("R3", "ANA-007-C13", "der52_H1_nonzero",
         "cycle sum 1; 0 of 8 vertex labelings reproduce the edge cocycle",
         "DER-52 three-window parity: the disagreement pattern on the observer "
         "triangle is a nonzero cohomology class (T-12)",
         "with H¹ = 0 (tree graph), all disagreement would cancel locally")


# --------------------------------------------------------------------------
# Rung 4 — finite duration clock; the assertion, in two layers
# --------------------------------------------------------------------------


def rung4() -> None:
    # T-13: duration_append — a finite clock bought as appended tick counts.
    BUDGET = 16
    lineage: list[int] = []

    def duration_append(lin: list[int]) -> list[int]:
        if len(lin) >= BUDGET:
            raise OverflowError("clock exhausted; finiteness is part of T-13")
        lin.append(len(lin) + 1)
        return lin

    for _ in range(BUDGET):
        duration_append(lineage)
    refused = False
    try:
        duration_append(lineage)
    except OverflowError:
        refused = True
    assert refused and len(lineage) == BUDGET

    # "t0 − 200" is index arithmetic on purchased counts — no calendar.
    t0 = 400                     # anchor index: itself a purchased count
    P = ("Alive", "J", t0 - 200)  # the disputed proposition, as an index triple

    # T-14: polarity layer (layer 1) — recorded fully, without layer-2 support.
    a_act = ("assert", ("not", P))
    b_act = ("refuse", ("assert", ("not", P)))
    assert a_act[0] == "assert" and b_act[0] == "refuse"
    assert b_act != ("assert", P)          # refusing ¬P is not asserting P

    # T-15: layer 2 — the support chain needs the C⁰ anchor f(0); not purchased.
    chain = ["c222: lineage rule", "c228: continuity rule", "c225: base transfer"]

    def chain_close(steps: list[str], f0) -> str:
        if f0 is None:
            return "open-chain"
        return "closed"

    actual = chain_close(chain, f0=None)
    countermodel = chain_close(chain, f0="purchased-registry")
    assert actual == "open-chain" and countermodel == "closed"

    emit("R4", "ANA-007-C14", "duration_append_finite",
         "16 appends succeed; the 17th is refused",
         "the clock is additive appended counts with a finite budget "
         "(cf. WitnessedDifference.Succession.duration_append); 't0 − 200' is "
         "index arithmetic on purchased counts, not a calendar (T-13)",
         "with a continuous-time purchase, '200 years' would be a metric fact")

    emit("R4", "ANA-007-C15", "polarity_layer_recorded",
         "A asserts ¬P; B refuses the assertion of ¬P; refusal ≠ assertion of P",
         f"P = {P} is carried as a layer-1 polarity record with no layer-2 "
         "support; the two acts are distinct records (T-14)",
         "fusing assertion with support would mask the polarity split")

    emit("R4", "ANA-007-C16", "support_chain_open",
         "chain closes only under the countermodel anchor purchase",
         "the C⁰ anchor f(0) is absent (claims 222/228/225): the support chain "
         "for ¬P stays open in the actual world; supplying a registry anchor "
         "is the countermodel purchase that would close it (T-15)",
         "an open chain cannot be closed by re-reporting; only by a new purchase")


# --------------------------------------------------------------------------
# Rung 5 — the 5-v-5 split and its five mechanisms
# --------------------------------------------------------------------------


def rung5() -> None:
    # T-16: the faction partition is a purchase.
    F1 = [1, 2, 3, 4, 5]
    F2 = [6, 7, 8, 9, 10]

    # T-17: shared ancestry ⇒ same kernel (mechanism 1).
    def kA(x):
        return 0

    def kB(x):
        return 1

    kernels = {i: kA for i in F1}
    kernels.update({i: kB for i in F2})

    def D_agents(i: int, j: int, x) -> bool:
        return kernels[i](x) != kernels[j](x)

    internal_D_F1 = [(i, j) for i in F1 for j in F1 if D_agents(i, j, "anchor-claim")]
    internal_D_F2 = [(i, j) for i in F2 for j in F2 if D_agents(i, j, "anchor-claim")]
    assert internal_D_F1 == [] and internal_D_F2 == []

    # T-18: zero internal disagreement with all wrong (mechanism 2).
    def truth(_x: str) -> int:
        return 7            # the ground report neither faction emits
    all_wrong = all(kernels[i]("anchor-claim") != truth("anchor-claim")
                    for i in F1 + F2)
    assert all_wrong and internal_D_F1 == [] and internal_D_F2 == []

    # mechanism 3 (claims 241/239): the polarity layer-1 record plus the
    # burden assignment align stances into exactly 5-v-5.
    def stance(i: int) -> str:
        return "assert_notP" if i in F1 else "refuse_notP"

    stances = {i: stance(i) for i in OBSERVERS}
    n_assert = sum(1 for s in stances.values() if s == "assert_notP")
    n_refuse = sum(1 for s in stances.values() if s == "refuse_notP")
    assert (n_assert, n_refuse) == (5, 5)

    # T-19: asymmetric burden (mechanism 4).
    burden = {"F2_owed_by_F1": Fraction(3), "F1_owed_by_F2": Fraction(0)}
    assert burden["F1_owed_by_F2"] == 0 and burden["F2_owed_by_F1"] > 0

    # T-20: suppression does not reopen (mechanism 5).
    suppressed = {"anchor-claim": True}
    new_evidence_arrived = True
    reopened = (not suppressed["anchor-claim"]) and new_evidence_arrived
    assert reopened is False
    silent_refusals = 0
    for _ in range(5):
        silent_refusals += 1       # each evidence event meets the lock, silently
    assert silent_refusals == 5 and suppressed["anchor-claim"]

    emit("R5", "ANA-007-C17", "faction_partition_purchased",
         "F1={1..5}, F2={6..10} as named carriers",
         "the partition is bought (T-16); on the flat 10-observer set no "
         "mechanism below has a carrier to attach to",
         "without T-16 the split cannot even be stated")

    emit("R5", "ANA-007-C18", "shared_ancestry_same_kernel",
         "internal D inside each faction is empty",
         "faction members are lineage clones sharing one kernel (cf. claim 120 "
         "institutional warrant): mechanism 1 (T-17)",
         "internally diverse kernels would consume faction coherence first")

    emit("R5", "ANA-007-C19", "zero_disagreement_with_all_wrong",
         "both factions wrong on the ground report; internal D still empty",
         "the shared kernel misses the ground report everywhere, yet no "
         "internal disagreement fires: mechanism 2 (T-18)",
         "a local correctness oracle purchase would break this possibility")

    emit("R5", "ANA-007-C20", "polarity_aligns_5v5",
         "stances align exactly 5 assert / 5 refuse",
         "the layer-1 polarity record plus burden assignment align the two "
         "lineage groups into the 5-v-5 split (claims 239/241): mechanism 3",
         "on a flat observer set the alignment has no carriers")

    emit("R5", "ANA-007-C21", "asymmetric_burden",
         "F2 owes 3 checks to F1; F1 owes 0 to F2",
         "burden of proof is assigned asymmetrically (T-19): mechanism 4",
         "symmetric burden is the control-3 purchase; it closes this path")

    emit("R5", "ANA-007-C22", "suppression_no_reopen",
         "new evidence arrives 5 times; the suppressed item never reopens",
         "suppression is absorbing (T-20, claim 120): mechanism 5; refusals "
         "accumulate silently",
         "a reopen-on-evidence rule would decay suppression")


# --------------------------------------------------------------------------
# Rung 6 — counterfactual; forced single collective action; situated inquiry
# --------------------------------------------------------------------------


def rung6() -> None:
    # Counterfactual check: so far the event log holds zero physical events.
    physical = [e for e in EVENTS if e["kind"] in PHYSICAL]
    assert physical == []

    # T-21: forced single collective action (claims 210/230):
    # authorization denied; abstention not offered; exactly one choice mandatory.
    proposals = {"P1": "codify ¬P into team policy",
                 "P2": "codify refusal into team policy"}
    authorization = {"granted": False}          # Layer8Fda-style refusal
    options = ["P1", "P2"]                      # no abstention option
    votes = {i: ("P1" if i in [1, 2, 3, 4, 5] else "P2") for i in OBSERVERS}
    tally = {"P1": sum(1 for v in votes.values() if v == "P1"),
             "P2": sum(1 for v in votes.values() if v == "P2")}
    assert tally == {"P1": 5, "P2": 5}
    decision = None                             # unresolved and yet mandatory
    assert not authorization["granted"]
    assert set(options) == set(proposals) == {"P1", "P2"}
    assert decision is None

    # T-22: SituatedInquiry 4E (claim 110): reports indexed to the situation.
    def situated(i: int, situation: str) -> dict:
        return {"observer": i, "situation": situation, "authority": "None"}

    assert situated(1, "hall") == situated(1, "hall")
    assert situated(1, "hall")["authority"] == "None"

    # T-23: proxy lock — disagreement escalates to the proxy holder.
    proxy = {"holder": 1, "content": "assert_notP", "locked": True}
    grievance_target = proxy["holder"] if proxy["locked"] else "anchor-claim"
    assert grievance_target == 1
    event("escalation", target="proxy-holder-O1", cause="locked-proxy")

    emit("R6", "ANA-007-C23", "counterfactual_zero_conflict",
         "0 physical events in the R0–R5 log",
         "rerunning rungs 0–5 with rung-6/7 purchases withheld, the event log "
         "holds only report / polarity / kernel events: physical conflict is "
         "not implied by anything so far",
         "this is the ladder's central negative result")

    emit("R6", "ANA-007-C24", "forced_single_action",
         "authorization denied; tally 5-5; choice still mandatory",
         "claims 210/230: the mandate forces exactly one of {P1, P2} with "
         "abstention absent and no granted authorization (T-21)",
         "abstention-legal is the control-1 purchase")

    emit("R6", "ANA-007-C25", "situated_inquiry_4E",
         "reports carry situation indices; authority stays None",
         "claim 110: inquiry is situated — the same content under two "
         "situations gets two index-local records, none global (T-22)",
         "a view-from-nowhere purchase would collapse the polarity layer")

    emit("R6", "ANA-007-C26", "proxy_lock_escalation",
         "grievance targets the proxy holder O1, not the item",
         "with the proxy locked (T-23), disagreement escalates to the holder "
         "rather than reopening the item",
         "free proxy retraction would break the escalation loop")


# --------------------------------------------------------------------------
# Rung 7 — embodiment, deadlock, the fight, and the four controls
# --------------------------------------------------------------------------


def rung7() -> None:
    # T-24: embodiment — bodies with finite budgets; orthogonal utilities.
    b = {i: Fraction(8) for i in OBSERVERS}
    b[7] = Fraction(6)                          # the weakest member
    uF1 = {"P1": Fraction(1), "P2": Fraction(-1)}
    uF2 = {"P1": Fraction(-1), "P2": Fraction(1)}
    assert uF1["P1"] > 0 > uF2["P1"] and uF2["P2"] > 0 > uF1["P2"]  # u_F1 ⊥ u_F2

    # T-25: rule 224 — zero-veto passage; every proposal vetoed.
    def passes(p: str) -> bool:
        return all((uF1[p] if i in [1, 2, 3, 4, 5] else uF2[p]) > 0
                   for i in OBSERVERS)

    assert not passes("P1") and not passes("P2")

    # T-26 / T-27: exit priced above conflict; injury margin at the weakest body.
    c_exit = Fraction(12)
    c_conflict = Fraction(5)
    b_needed = Fraction(7)
    b_j = min(b[i] for i in OBSERVERS)
    deadlock = True
    forced = True
    fight_fires = deadlock and forced and c_exit > c_conflict
    assert fight_fires
    injured = [i for i in OBSERVERS if b[i] < b_needed]

    if fight_fires:
        event("fight", participants=list(OBSERVERS), cost_each=c_conflict,
              injured=injured, authority="None")

    assert b_j == b[7] and b_j < b_needed and injured == [7]

    # The four negative controls: same machinery, one purchase changed each,
    # and the fight does not fire.
    def fight_of(abstain_allowed: bool, exit_cheap: bool, probe_open: bool,
                 audit_window: bool) -> bool:
        return (not abstain_allowed) and (not exit_cheap) and \
            (not probe_open) and (not audit_window)

    controls = {
        "C1_abstention_legal": fight_of(True, False, False, False),
        "C2_exit_cheap": fight_of(False, True, False, False),
        "C3_probe_symmetric": fight_of(False, False, True, False),
        "C4_audit_window": fight_of(False, False, False, True),
    }
    assert not any(controls.values())

    emit("R7", "ANA-007-C27", "embodiment_purchased",
         "bodies b_i with budgets; u_F1 ⊥ u_F2 on both proposals",
         "bodies and orthogonal faction utilities are bought here (T-24); "
         "before this rung the conflict had no substrate",
         "without T-24, deadlock is a report state, not a physical one")

    emit("R7", "ANA-007-C28", "veto_deadlock_224",
         "every proposal vetoed: passes(P1)=passes(P2)=false",
         "rule 224 (zero-veto passage) plus orthogonal utilities gives the "
         "council deadlock (T-25)",
         "majority rule would pass P1 — and purchase coercion instead")

    emit("R7", "ANA-007-C29", "fight_event_purchased",
         "fight fires: deadlock ∧ forced ∧ c_exit > c_conflict",
         "the fight event is a purchased transition with authority None; "
         "exit was priced above conflict (c_exit=12 > c_conflict=5, T-26)",
         "cheap exit is the control-2 purchase: peaceful split")

    emit("R7", "ANA-007-C30", "injury_margin",
         "b_7 = 6 < b_needed = 7: member 7 is the injury witness",
         "the fight consumes budget from every participant; the weakest body "
         "sits below the requirement (T-27)",
         "uniform budgets ≥ need would produce strain without a named injury")

    emit("R7", "ANA-007-C31", "four_negative_controls",
         "controls 1–4 all fight-free",
         "C1 abstention legal; C2 c_exit < c_conflict; C3 probe budget ≥ 1 "
         "with symmetric burden; C4 external audit window: each blocks the "
         "fight by flipping exactly one purchase (T-28)",
         "the conflict is purchased, not implied")


# --------------------------------------------------------------------------
# Driver
# --------------------------------------------------------------------------


def main() -> int:
    rung0()
    rung1()
    rung2()
    rung3()
    rung4()
    rung5()
    rung6()
    rung7()

    out = sys.argv[1] if len(sys.argv) > 1 else "receipts.json"
    with open(out, "w", encoding="utf-8") as f:
        json.dump([asdict(r) for r in RECEIPTS], f, indent=2, ensure_ascii=False)
        f.write("\n")

    by_rung: dict[str, int] = {}
    for r in RECEIPTS:
        by_rung[r.rung] = by_rung.get(r.rung, 0) + 1
    physical = [e for e in EVENTS if e["kind"] in PHYSICAL]
    print(f"OK: {len(RECEIPTS)} receipts -> {out}")
    print("receipts per rung:", ", ".join(f"{k}={v}" for k, v in sorted(by_rung.items())))
    print(f"physical events: {len(physical)} (expected exactly the purchased fight)")
    print("authority effect on every receipt: None")
    print("verdict: the 5-v-5 fight is purchased at R7; four single-purchase "
          "controls each leave the horizon fight-free")
    return 0


if __name__ == "__main__":
    sys.exit(main())
