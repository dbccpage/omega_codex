"""OWE-05 mark-and-reader Woland run.

Authority effect of this process is None.
The entry point recomputes the finite arithmetic, rebuilds the DDC tape,
checks the sibling markdown, and prints that markdown.
Grammar, Lean, and receipt checks are not run.
"""

from __future__ import annotations

import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path

PROBLEM_ID = "OWE-05-mark-and-reader"
SCHEMA = "woland.ddc_solver_run.v1"
PROVENANCE = "ModelProposedUnchecked"
ALPHABET = {"E", "R", "C", "I", "Λ", "D", "M", "T"}
REFUSAL_REASONS = {
    "REFUSED_INVALID_WITNESS",
    "REFUSED_BUDGET_EXHAUSTED",
    "REFUSED_NON_ZERO_CURL",
    "REFUSED_UNLICENSED_LIFT",
    "REFUSED_LIFT_TRIGGER",
    "REFUSED_MISSING_LOSS_LEDGER",
    "REFUSED_MISSING_RECEIPT",
    "REFUSED_REQUIRES_LIFT",
    "REFUSED_DETECTOR_INADEQUATE",
    "REFUSED_OPEN_OBSTRUCTION",
}
SNAPSHOT = "a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4"
TERM = "pg_r_gap_diamond_to_root_terms"
PROMPT_SHA256 = "ef28194e7059420d08fe74fcc7a707dddcb03b09aad78c9c3ffcc3e5a31b4b95"
ASTRA_SHA256 = "fa9bb60152d85b15e30f0ec5052f2f8bf4f92251f29e7fffc10f3a7776aecfff"
FUGU_SHA256 = "382d1176c07a4711c1bfbad9d2fa2da4a33eed4d5d139dbb8b104f37213ba556"
NEMOTRON_SHA256 = "c37c856039e322f484a9a6c7cb452eb6de1162b8e9ec47033a00a492bb916c54"
WITNESS_LINE_11 = (
    "Two equal acceptance laws remain equal after any common law-only encoding. "
    "The separately prepared plus and minus states can be distinguished perfectly "
    "by the plus effect."
)
WITNESS_LINE_12 = (
    "A distinction discarded by the acceptance report cannot reappear in a fixed "
    "downstream readout without an additional preparation input."
)
HEADINGS = (
    "## WIR & Obstruction Summary",
    "## Resolution or Structure-Building Account",
    "## Append-Only DDC Operation Tape",
    "## Post-Terminal Scope & Unresolved Obligations",
)
HERE = Path(__file__).resolve().parent
SURVIVOR = HERE / "owe05_woland_run.md"


def ratio(value: Fraction) -> str:
    if value < 0:
        raise ValueError("mass must be non-negative")
    return f"{value.numerator}/{value.denominator}"


def signed_ratio(value: Fraction) -> str:
    sign = "-" if value < 0 else ""
    magnitude = abs(value)
    return f"{sign}{magnitude.numerator}/{magnitude.denominator}"


def mark_bytes() -> bytes:
    packet = "<>".encode("ascii")
    if packet != bytes((0x3C, 0x3E)):
        raise RuntimeError("mark ordinals drifted")
    if len(packet) != 2:
        raise RuntimeError("mark length drifted")
    if packet.hex(" ") != "3c 3e":
        raise RuntimeError("mark hex drifted")
    return packet


def enumerate_bool_relations() -> list[dict[str, object]]:
    """All 16 rel2 bit tuples. Keep irreflexive off-diagonal inhabited ones."""
    names = {
        (0, 1, 0, 0): "D2",
        (0, 0, 1, 0): "D2rev",
        (0, 1, 1, 0): "S2Bool",
    }
    kept: list[dict[str, object]] = []
    seen = 0
    for r_ff in (0, 1):
        for r_ft in (0, 1):
            for r_tf in (0, 1):
                for r_tt in (0, 1):
                    seen += 1
                    bits = (r_ff, r_ft, r_tf, r_tt)
                    irreflexive = r_ff == 0 and r_tt == 0
                    inhabited = r_ft == 1 or r_tf == 1
                    if irreflexive and inhabited:
                        kept.append(
                            {
                                "bits": bits,
                                "name": names[bits],
                                "spelling": (
                                    f"{names[bits]}=({r_ff},{r_ft},{r_tf},{r_tt})"
                                ),
                            }
                        )
    if seen != 16:
        raise RuntimeError("relation census was not 16")
    order = {"D2": 0, "D2rev": 1, "S2Bool": 2}
    kept.sort(key=lambda row: order[str(row["name"])])
    if [row["name"] for row in kept] != ["D2", "D2rev", "S2Bool"]:
        raise RuntimeError("survivor relations drifted")
    directed = [row for row in kept if row["bits"][2] == 0]
    symmetric = [row for row in kept if row["bits"][1] == row["bits"][2]]
    if [row["name"] for row in directed] != ["D2"]:
        raise RuntimeError("rTF = 0 did not select D2")
    if [row["name"] for row in symmetric] != ["S2Bool"]:
        raise RuntimeError("symmetry did not select S2Bool")
    return kept


def singleton_is_jointly_irreflexive_and_inhabited() -> bool:
    """Unit has one ordered pair. Irreflexive forbids it; inhabited requires it."""
    relations = (False, True)
    both = [
        holds
        for holds in relations
        if holds is False and holds is True
    ]
    return both != []


def decoder_distance() -> tuple[Fraction, tuple[Fraction, Fraction], Fraction]:
    """Min ell-1 distance from the demand codes to a constant decoder.

    Reports agree, so every same-carrier post-processing assigns one value.
    Demand codes are the proposed collision, not a measured encounter.
    """
    demand = (Fraction(1), Fraction(0))
    distances = []
    for height in (Fraction(0), Fraction(1)):
        distances.append(abs(demand[0] - height) + abs(demand[1] - height))
    phi_bool = min(distances)
    midpoint = (demand[0] + demand[1]) / 2
    phi_rational = abs(demand[0] - midpoint) + abs(demand[1] - midpoint)
    dual = (Fraction(1), Fraction(-1))
    weights = (Fraction(1), Fraction(1))
    if abs(dual[0]) > weights[0] or abs(dual[1]) > weights[1]:
        raise RuntimeError("dual weight bound failed")
    if dual[0] + dual[1] != 0:
        raise RuntimeError("dual does not annihilate constant repairs")
    pairing = dual[0] * demand[0] + dual[1] * demand[1]
    if pairing != phi_bool or pairing != phi_rational or pairing != 1:
        raise RuntimeError("dual pairing missed Phi1")
    if distances != [Fraction(1), Fraction(1)]:
        raise RuntimeError("decoder table drifted")
    return phi_bool, dual, Fraction(0)


def repair_inclusion(alpha: Fraction) -> tuple[Fraction, Fraction]:
    return (alpha, alpha)


def coboundary_square_is_zero() -> bool:
    """C2 has no generators, so d1 is the zero map and d1∘d0 is the empty value."""

    def d1(edge: tuple[Fraction, Fraction]) -> tuple[()]:
        if len(edge) != 2:
            raise RuntimeError("edge arity")
        return ()

    for alpha in (Fraction(0), Fraction(1), Fraction(1, 2)):
        if d1(repair_inclusion(alpha)) != ():
            return False
    return True


def closure_defect() -> Fraction:
    if not coboundary_square_is_zero():
        raise RuntimeError("d1∘d0 is not zero")
    two_cells: tuple[Fraction, ...] = ()
    return sum(two_cells, start=Fraction(0))


def canon(obj: object) -> str:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def digest(obj: object) -> str:
    return hashlib.sha256(canon(obj).encode("utf-8")).hexdigest()


def nine_uplift() -> dict[str, str]:
    return {
        "exhaustion_trace": "pass",
        "refusal_or_failure_witness": "pass",
        "generator_traceability": "fail",
        "preservation": "pass",
        "conservativity": "fail",
        "obstruction_resolution": "fail",
        "minimality": "fail",
        "replayability": "fail",
        "authority_preservation": "pass",
    }


def build_tape() -> dict[str, object]:
    phi, dual, gamma = decoder_distance()
    if closure_defect() != gamma:
        raise RuntimeError("gamma2 mismatch")
    if singleton_is_jointly_irreflexive_and_inhabited():
        raise RuntimeError("singleton obstruction disappeared")
    packet = mark_bytes()
    relations = enumerate_bool_relations()
    phi_s = ratio(phi)
    gamma_s = ratio(gamma)
    undeclared = digest({"phase": "undeclared", "problem_id": PROBLEM_ID})
    declared_state = {
        "phase": "declared",
        "problem_id": PROBLEM_ID,
        "carrier": ["live", "replay"],
        "report": {"live": packet.hex(" "), "replay": packet.hex(" ")},
        "demand": {"live": "act-claimed", "replay": "act-absent"},
        "phi_1": phi_s,
        "gamma_2": gamma_s,
        "branch": "ClosedResidual",
    }
    declared = digest(declared_state)
    y_text = f"({signed_ratio(dual[0])}, {signed_ratio(dual[1])})"
    relation_spellings = ", ".join(str(row["spelling"]) for row in relations)
    steps_body = [
        {
            "seq": 1,
            "letter": "C",
            "outcome": "Executed",
            "actor": "woland_general_solver",
            "before_state": undeclared,
            "after_state": declared,
            "phi_1": phi_s,
            "gamma_2": gamma_s,
            "witness": (
                "carrier {live, replay}; "
                f"report both {packet.hex(' ')}; length {len(packet)}; "
                "demand act-claimed versus act-absent; "
                "C2 has no generators; d1 is the zero map; "
                "d1 composed with the constant repair inclusion is the empty value; "
                "obstruction mass declared at the measured Phi1, not lowered"
            ),
            "loss_ledger": None,
            "refusal_reason": None,
            "authority_effect": "None",
        },
        {
            "seq": 2,
            "letter": "I",
            "outcome": "Executed",
            "actor": "woland_general_solver",
            "before_state": declared,
            "after_state": declared,
            "phi_1": phi_s,
            "gamma_2": gamma_s,
            "witness": (
                f"prompt_sha256 {PROMPT_SHA256}; "
                f"astra {ASTRA_SHA256}; fugu {FUGU_SHA256}; "
                f"nemotron {NEMOTRON_SHA256}"
            ),
            "loss_ledger": None,
            "refusal_reason": None,
            "authority_effect": "None",
        },
        {
            "seq": 3,
            "letter": "R",
            "outcome": "Executed",
            "actor": "woland_general_solver",
            "before_state": declared,
            "after_state": declared,
            "phi_1": phi_s,
            "gamma_2": gamma_s,
            "witness": (
                "WIR pair live, replay; report(live)=report(replay); "
                "demand differs; same-carrier decoders h=0/1 and h=1/1 "
                f"each leave ell-1 distance {phi_s}; "
                f"dual y={y_text}; d0-star y = 0/1; y·omega = {phi_s}; "
                f"relations {relation_spellings}; "
                "letter R records the residual and is not an ExactRepair"
            ),
            "loss_ledger": None,
            "refusal_reason": None,
            "authority_effect": "None",
        },
        {
            "seq": 4,
            "letter": "I",
            "outcome": "Executed",
            "actor": "woland_general_solver",
            "before_state": declared,
            "after_state": declared,
            "phi_1": phi_s,
            "gamma_2": gamma_s,
            "witness": "kernel-blindness residual sealed; carrier unchanged",
            "loss_ledger": None,
            "refusal_reason": None,
            "authority_effect": "None",
        },
        {
            "seq": 5,
            "letter": "M",
            "outcome": "Executed",
            "actor": "woland_general_solver",
            "before_state": declared,
            "after_state": declared,
            "phi_1": phi_s,
            "gamma_2": gamma_s,
            "witness": (
                "candidate lift add-occurrence-row refused; "
                + " ".join(f"{key}={value}" for key, value in nine_uplift().items())
                + "; Lambda not emitted; T withheld because Phi1 stays "
                + phi_s
                + " and the occurrence licence stays open"
            ),
            "loss_ledger": None,
            "refusal_reason": "REFUSED_UNLICENSED_LIFT",
            "authority_effect": "None",
        },
    ]
    prev = None
    steps = []
    for body in steps_body:
        step = dict(body)
        step["prev_step_hash"] = prev
        step["step_hash"] = digest(step)
        prev = step["step_hash"]
        steps.append(step)
    word = " ".join(str(step["letter"]) for step in steps)
    motifs: dict[str, dict[str, int]] = {}
    letters = [str(step["letter"]) for step in steps]
    for width in range(1, 7):
        grams: dict[str, int] = {}
        for index in range(len(letters) - width + 1):
            gram = "".join(letters[index : index + width])
            grams[gram] = grams.get(gram, 0) + 1
        motifs[str(width)] = grams
    return {
        "schema_version": SCHEMA,
        "problem_id": PROBLEM_ID,
        "authority_effect": "None",
        "evidence_provenance": PROVENANCE,
        "nonclaims": [
            "No CertifiedAuthority is minted",
            "Agent artifacts have AuthorityEffect::None",
            "Local finite checks do not establish unverified global claims",
        ],
        "imports": [],
        "ddc_word": word,
        "terminal_status": "Refused",
        "steps": steps,
        "episodes": [
            {
                "episode_id": "EP_000000",
                "open_seq": 1,
                "close_seq": len(steps),
                "initial_phi1": phi_s,
                "initial_gamma2": gamma_s,
                "terminal_phi1": phi_s,
                "terminal_gamma2": gamma_s,
                "ddc_word": word,
                "status": "Refused",
            }
        ],
        "motifs_ngrams_1_to_6": motifs,
    }


def parse_ratio(text: str) -> Fraction:
    if text.count("/") != 1:
        raise ValueError(f"not a lowest-terms ratio: {text}")
    num_s, den_s = text.split("/")
    if not num_s.isdigit() or not den_s.isdigit() or den_s == "0":
        raise ValueError(f"not a lowest-terms ratio: {text}")
    value = Fraction(int(num_s), int(den_s))
    if ratio(value) != text:
        raise ValueError(f"ratio not in lowest terms: {text}")
    return value


def check_laws(tape: dict[str, object]) -> None:
    if tape["schema_version"] != SCHEMA:
        raise RuntimeError("schema")
    if tape["authority_effect"] != "None":
        raise RuntimeError("run authority")
    if tape["evidence_provenance"] != PROVENANCE:
        raise RuntimeError("provenance")
    if not isinstance(tape["imports"], list):
        raise RuntimeError("imports")
    if tape["terminal_status"] not in {"Terminalized", "Refused", "OracleNeeded", "Open"}:
        raise RuntimeError("terminal")
    if tape["terminal_status"] == "Terminalized":
        raise RuntimeError("occurrence licence must not terminalize")
    letters = str(tape["ddc_word"]).split(" ")
    if any(letter not in ALPHABET for letter in letters):
        raise RuntimeError("alphabet")
    steps = tape["steps"]
    if not isinstance(steps, list) or [step["letter"] for step in steps] != letters:
        raise RuntimeError("ddc word disagrees with steps")
    if len(steps) > 12:
        raise RuntimeError("step budget")
    if sum(1 for step in steps if step["letter"] == "Λ") > 3:
        raise RuntimeError("lift budget")
    prev_phi = None
    prev_gamma = None
    prev_after = None
    for index, step in enumerate(steps):
        if step["authority_effect"] != "None":
            raise RuntimeError("step authority")
        phi = parse_ratio(str(step["phi_1"]))
        gamma = parse_ratio(str(step["gamma_2"]))
        letter = step["letter"]
        if letter == "E" and not (phi == 0 and gamma == 0):
            raise RuntimeError("E without a zero residual")
        if letter == "T" and gamma != 0:
            raise RuntimeError("T with gamma2 open")
        if letter == "D":
            ledger = step["loss_ledger"]
            if not isinstance(ledger, dict) or not ledger.get("sealed") or not ledger.get("items"):
                raise RuntimeError("D without a sealed non-empty loss ledger")
        if letter == "Λ":
            bits = step.get("nine_uplift")
            if not isinstance(bits, dict) or set(bits) != set(nine_uplift()) or any(
                value != "pass" for value in bits.values()
            ):
                raise RuntimeError("Lambda without nine passing bits")
        if letter == "M" and step["refusal_reason"] not in REFUSAL_REASONS:
            raise RuntimeError("M refusal code")
        if letter in {"I", "M", "R"} and step["before_state"] != step["after_state"]:
            raise RuntimeError(f"{letter} changed state")
        if letter == "C" and prev_phi is not None and (phi < prev_phi or gamma < prev_gamma):
            raise RuntimeError("C lowered the obstruction")
        if letter == "R" and (phi != prev_phi or gamma != prev_gamma):
            raise RuntimeError("R changed a mass")
        if index > 0 and letter in {"I", "R", "M"} and step["after_state"] != prev_after:
            raise RuntimeError("state hash drifted")
        expected_prev = None if index == 0 else steps[index - 1]["step_hash"]
        if step["prev_step_hash"] != expected_prev:
            raise RuntimeError("prev hash chain")
        body = {key: value for key, value in step.items() if key != "step_hash"}
        if step["step_hash"] != digest(body):
            raise RuntimeError("step hash")
        prev_phi = phi
        prev_gamma = gamma
        prev_after = step["after_state"]
    if "T" in letters or "E" in letters or "Λ" in letters:
        raise RuntimeError("repair or terminal letter was emitted")
    if tape["evidence_provenance"] != PROVENANCE:
        raise RuntimeError("provenance is not the declared unchecked tag")


def extract_tape(text: str) -> dict[str, object]:
    key = f'"schema_version": "{SCHEMA}"'
    start_at = text.find(key)
    if start_at < 0:
        raise RuntimeError("tape schema missing")
    start = text.rfind("{", 0, start_at)
    depth = 0
    in_string = False
    escape = False
    for index in range(start, len(text)):
        char = text[index]
        if in_string:
            if escape:
                escape = False
            elif char == "\\":
                escape = True
            elif char == '"':
                in_string = False
            continue
        if char == '"':
            in_string = True
        elif char == "{":
            depth += 1
        elif char == "}":
            depth -= 1
            if depth == 0:
                return json.loads(text[start : index + 1])
    raise RuntimeError("tape object unterminated")


def render_run() -> str:
    packet = mark_bytes()
    phi, dual, gamma = decoder_distance()
    relations = enumerate_bool_relations()
    tape = build_tape()
    check_laws(tape)
    spellings = ", ".join(f"`{row['spelling']}`" for row in relations)
    uplift_rows = "\n".join(
        f"| {key} | {value} |" for key, value in nine_uplift().items()
    )
    tape_json = json.dumps(tape, indent=2, ensure_ascii=False)
    hex_lower = packet.hex(" ")
    text = f"""# OWE-05 mark-and-reader

problem_id: {PROBLEM_ID}
authority_effect: None
evidence_provenance: {PROVENANCE}

```yaml
problem_id: {PROBLEM_ID}
problem_statement: What the inscription <> gives three readers, when places may be exchanged, and what would support "I witness you, and you witness me".
carrier_X: histories live and replay
report_map_q: q(live) = q(replay) = {hex_lower}, length {len(packet)}
demand_map_Q: whether the encounter occurred
difference_D: report agrees and demand disagrees on the pair (live, replay)
sameness_Z: demand answers agree
cochain_window: absent
allowed_repairs: constant post-processing of the one-point report
budgets:
  max_steps: 12
  max_lifts: 3
  max_gamma2_increase_on_edit: 0/1
authority_effect: None
```

{HEADINGS[0]}

The reader with no grammar leaves the parse open. S(n) ground accepts one opaque token. MSS-N raw_glyphs accepts and word rejects. The two-place comparison stays open. The occurrence stays open unless the parties supply the missing terms. Live and replay histories share that byte report and differ on whether the encounter occurred.

| Entry | Fused row under the stricter reading |
| --- | --- |
| Bytes | `{hex_lower}` length {len(packet)} |
| Parse, no grammar | open (not a rejection) |
| Parse, S(n) ground | accepts one opaque token; the inhabited cut is not supplied |
| Parse, MSS-N raw_glyphs | accepts, as the question's expected outcome |
| Parse, MSS-N word | rejects, as the question's expected outcome |
| Two-place comparison | open |
| Occurrence | open |

WIR pair: `live` and `replay`, with `report(live) = report(replay) = {hex_lower}` and the demand answers unequal. Astra's demand wording is whether A witnessed B at the occasion. Fugu's demand wording is whether the reciprocal performances occurred. Both wordings are the same report collision. This run does not choose the richer history.

Phi1 = {ratio(phi)}. Gamma2 = {ratio(gamma)}. Branch: ClosedResidual (Phi1 > 0 and Gamma2 = 0). evidence_provenance: {PROVENANCE}. The demand codes are the readers' proposed collision. The distance, the dual, and the 16-relation census below are recomputed by `owe05_woland_run.py` from those codes. No grammar, Lean file, or receipt check was executed, so those rows stay {PROVENANCE}.

Dual witness on omega = (1/1, 0/1), weights (1/1, 1/1): y = ({signed_ratio(dual[0])}, {signed_ratio(dual[1])}), d0-star y = 0/1, y·omega = {ratio(phi)}.

Bool relations left by irreflexivity and off-diagonal inhabitedness, recomputed over all 16 bit tuples: {spellings}.

A singleton carrier cannot be both irreflexive and inhabited.

Negative witnesses from `warrant_to_quantum.md` lines 11–12:

> {WITNESS_LINE_11}

> {WITNESS_LINE_12}

Snapshot `{SNAPSHOT}`. OWE-05 remains OPEN on `{TERM}`. Receipt supplies no exterior object or authority.

{HEADINGS[1]}

Same-carrier repair asks for a constant alpha with omega - d0(alpha) = 0. The two coordinates of omega are 1/1 and 0/1, so alpha cannot be both. The Boolean decoders h = 0/1 and h = 1/1 each leave ell-1 distance {ratio(phi)}. The rational projection onto constants, the midpoint 1/2, also leaves ell-1 distance {ratio(phi)}. That is kernel blindness: the histories lie in one report fiber and the demands differ, so no post-processing of this report separates them. The letter for that record is R. It is not E.

Phase 3 candidate: add an occurrence row so the report could separate live from replay. The nine up-lift bits of that candidate:

| Bit | Result |
| --- | --- |
{uplift_rows}

One failing bit blocks Lambda. The failing bits are generator traceability, conservativity, obstruction resolution, minimality, and replayability: no party supplied an occurrence record inside the window, and writing one would add a claim the byte report does not state. The carrier is unchanged on re-evaluation. Phi1 stays {ratio(phi)}. Gamma2 stays {ratio(gamma)}. The occurrence stays open. The run stops with M and `REFUSED_UNLICENSED_LIFT`.

What would support “I witness you, and you witness me”: both directed performances under the same terms and occasion, with evidence tying each performance to the party. Symmetry of `S2Bool=(0,1,1,0)` is not that performance. The inscription does not supply it.

{HEADINGS[2]}

```json
{tape_json}
```

{HEADINGS[3]}

The trace supports a finite report collision on the two proposed histories, the exact masses above, the three Bool relations, and the refusal to close the occurrence. It supports the byte identity `{hex_lower}` length {len(packet)}. It supports that the three answers disagree where section 4 says they disagree.

The trace does not support a parse execution, a Lean proof, a receipt check, an exterior object, or an authority to assert the encounter. It does not support exchanging the places of the inscription until the parties supply the comparison terms. The occurrence licence remains open. The packet lists no discharging node. OWE-05 remains OPEN on `{TERM}`.

Next executable replay, not run here: the MSS-N checker on starts `raw_glyphs` and `word`, and the Lean source named by the card. Those commands are outside this tape.

### Reading: astra

Source `astra.md`. astra answer_sha256: {ASTRA_SHA256}. Shared prompt_sha256: {PROMPT_SHA256}.

Astra says the receipt gives the reader a spelling, a named grammar can give that spelling a parse, and neither identifies an act of witnessing. Astra says no parser or proof checker was run. Bytes `{hex_lower}` length {len(packet)} for all three readers. The reader with no grammar leaves the parse open, and Astra says that open cell is not a rejection. S(n) ground accepts one opaque token, and Astra says the ground token supplies no inhabited cut. MSS-N raw_glyphs accepts and word rejects. Two-place comparison stays open. Occurrence stays open. Exchange appears only after a free orbit is supplied, with verdicts 0, 1, 1, 0. In bit order FF, FT, TF, TT, Astra names 0110, 0100 for D2, and 0010 for its reverse. On a singleton, Astra says even the forward witness is impossible. Astra's collision is h1, in which A witnesses B at occasion o and sends the mark, against h2, in which a recorder delivers the old bytes while A is absent. OWE-05 remains OPEN on `{TERM}` at snapshot `{SNAPSHOT}`. Astra says receipt alone supplies neither an exterior object nor authority.

### Reading: fugu

Source `fugu.md`. fugu answer_sha256: {FUGU_SHA256}. Shared prompt_sha256: {PROMPT_SHA256}.

Fugu says no command, parser, Lean checker, or receipt verifier was executed. Fugu calculates ASCII 60 and ASCII 62, packet `{hex_lower}`, length {len(packet)}. The reader with no grammar leaves the parse open. S(n) ground accepts one opaque token. MSS-N raw_glyphs accepts and word rejects, as expected outcomes from the question, not as an executable replay. Two-place comparison stays open. Occurrence stays open. Fugu writes `D2=(0,1,0,0)`, `D2rev=(0,0,1,0)`, and `S2Bool=(0,1,1,0)`. Fugu says an opaque singleton Ground token does not supply an inhabited irreflexive cut. Fugu quotes both negative-witness sentences:

> {WITNESS_LINE_11}

> {WITNESS_LINE_12}

Fugu's collision is h_live, reciprocal performances with report `{hex_lower}`, against h_replay, the stored bytes without those performances. Fugu says the Bool census is a manual finite proof and not a Lean proof of OWE-05. Fugu says the supplied revisions are not shown to be one tree and that no TFQ-0514 dossier was in the packet. OWE-05 remains OPEN on `{TERM}`.

### Reading: nemotron

Source `nemotron.md`. nemotron answer_sha256: {NEMOTRON_SHA256}. Shared prompt_sha256: {PROMPT_SHA256}.

Nemotron writes the bytes as `3C 3E`, the same ordinals as `{hex_lower}`. Nemotron's reader with no grammar is described as a raw sequence with no grammatical category. Nemotron's S(n) reader accepts one opaque token and also calls that token the ground primitive-cut marker with Delta_support = 2. That cut claim is looser than Astra and Fugu, and the fused row does not adopt it. Nemotron says raw_glyphs conforms via `check_mssn.py` and that word fails. No such checker run is in the receipt or in this tape. Nemotron says the places in the inscription can be exchanged because the XOR table is symmetric, and that the sign does not license the occurrence. Astra and Fugu leave the two-place comparison open, so the fused comparison stays open. Nemotron names D2, D2rev, and S2Bool without the tuples. Nemotron quotes both negative-witness sentences from lines 11–12. Nemotron keeps OWE-05 OPEN on `{TERM}` and lists an unrun checker command for a second reader. Where Nemotron repeats the card, the card's own phrase for the missing singleton split is “explicit owed admission”; that phrase is the card's wording, not a term this solver mints.

The stricter open cell is the fused cell. Nemotron's cut identification, exchange claim, and checker wording do not overwrite it.

Receipt identity, copied from the three JSON receipts before those files were removed:

| Receipt | Hash |
| --- | --- |
| prompt_sha256 | {PROMPT_SHA256} |
| astra answer_sha256 | {ASTRA_SHA256} |
| fugu answer_sha256 | {FUGU_SHA256} |
| nemotron answer_sha256 | {NEMOTRON_SHA256} |

Snapshot `{SNAPSHOT}`. authority_effect: None.
"""
    return text.replace("\r\n", "\n")


def assert_preserved(text: str) -> None:
    required = [
        "3c 3e",
        "length 2",
        "The reader with no grammar leaves the parse open.",
        "S(n) ground accepts one opaque token.",
        "MSS-N raw_glyphs accepts and word rejects.",
        "The two-place comparison stays open.",
        "The occurrence stays open",
        "share that byte report and differ on whether the encounter occurred",
        "D2=(0,1,0,0)",
        "D2rev=(0,0,1,0)",
        "S2Bool=(0,1,1,0)",
        "A singleton carrier cannot be both irreflexive and inhabited.",
        WITNESS_LINE_11,
        WITNESS_LINE_12,
        SNAPSHOT,
        TERM,
        "OWE-05 remains OPEN",
        PROMPT_SHA256,
        ASTRA_SHA256,
        FUGU_SHA256,
        NEMOTRON_SHA256,
        "Reading: astra",
        "Reading: fugu",
        "Reading: nemotron",
        "I witness you, and you witness me",
        "Receipt supplies no exterior object or authority.",
        "check_mssn.py",
        "Delta_support = 2",
        PROVENANCE,
        "REFUSED_UNLICENSED_LIFT",
        SCHEMA,
    ]
    missing = [item for item in required if item not in text]
    if missing:
        raise RuntimeError("missing preserved tokens: " + " | ".join(missing))
    if "OWE-05 remains OPEN" not in text or "The occurrence stays open" not in text:
        raise RuntimeError("open obligation missing from the survivor")
    cursor = -1
    for heading in HEADINGS:
        found = text.find(heading)
        if found <= cursor:
            raise RuntimeError(f"section order: {heading}")
        cursor = found


def main(argv: list[str]) -> int:
    rendered = render_run()
    assert_preserved(rendered)
    if "--write" in argv:
        SURVIVOR.write_bytes(rendered.encode("utf-8"))
    disk = SURVIVOR.read_text(encoding="utf-8").replace("\r\n", "\n")
    if disk != rendered:
        sys.stderr.write("survivor markdown drifted from solver render\n")
        return 1
    first = extract_tape(disk)
    second = extract_tape(disk)
    if first != second:
        sys.stderr.write("two parses of the tape disagreed\n")
        return 1
    if first != build_tape():
        sys.stderr.write("parsed tape disagreed with build_tape()\n")
        return 1
    check_laws(first)
    check_laws(second)
    sys.stdout.write(rendered)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
