"""Combined finite witness suite across `glm/`, `genesis_original/`, and `cosmos/`.

AuthorityEffect: None.
Imports and executes `genesis_original/chain.py`, `genesis_original/open_owe05.py`,
and `cosmos/cosmos.py` directly, adds finite witnesses for `glm/` and cross-folder
bridges, implements an exact-rational (`Fraction`) cochain-complex primal-dual
checker for `(Phi1, Gamma2)` with `d1 * d0 = 0`, and verifies
`woland.ddc_solver_run.v1` DDC operation tapes.
"""

from __future__ import annotations

import hashlib
import importlib.util
import json
import re
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent


def _load_module(name: str, path: Path):
    if name in sys.modules:
        return sys.modules[name]
    spec = importlib.util.spec_from_file_location(name, str(path))
    if spec is None or spec.loader is None:
        raise ImportError(f"Cannot load module {name} from {path}")
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


chain = _load_module("genesis_original_chain", PARENT / "genesis_original" / "chain.py")
open_owe05 = _load_module("genesis_original_open_owe05", PARENT / "genesis_original" / "open_owe05.py")
cosmos = _load_module("compressed_cosmos", PARENT / "cosmos" / "cosmos.py")


# ---------------------------------------------------------------------------
# Explicit Finite Cochain Complex C0 --d0--> C1 --d1--> C2 over Q (Fraction)
# ---------------------------------------------------------------------------

COCHAIN_VERTICES = ("glm", "genesis_original", "cosmos")

COCHAIN_EDGES = (
    ("e0", 0, 1, "sym_ground_difference"),
    ("e1", 1, 2, "sym_lean_collisions_gen_cos"),
    ("e2", 2, 0, "sym_killed_and_blocked"),
    ("e3", 0, 1, "sym_lean_collisions_glm_gen"),
    ("e4", 1, 2, "sym_stage_capacity"),
    ("e5", 2, 0, "sym_sn_mssn"),
    ("e6", 0, 0, "sym_python_and_prose"),
)

COCHAIN_TRIANGLES = (
    ("T_ground", (0, 1, 2)),
    ("T_sn", (3, 4, 5)),
)

COCHAIN_WEIGHTS = tuple(Fraction(1, 1) for _ in COCHAIN_EDGES)


def cochain_d0_matrix() -> tuple[tuple[Fraction, ...], ...]:
    """7x3 coboundary matrix d0: C0 -> C1 where (d0 alpha)_{u->v} = alpha_v - alpha_u."""
    rows = []
    for _eid, u, v, _name in COCHAIN_EDGES:
        row = [Fraction(0, 1)] * len(COCHAIN_VERTICES)
        if u != v:
            row[u] -= Fraction(1, 1)
            row[v] += Fraction(1, 1)
        rows.append(tuple(row))
    return tuple(rows)


def cochain_d1_matrix() -> tuple[tuple[Fraction, ...], ...]:
    """2x7 coboundary matrix d1: C1 -> C2 summing directed edges around each triangle."""
    rows = []
    for _tid, edge_indices in COCHAIN_TRIANGLES:
        row = [Fraction(0, 1)] * len(COCHAIN_EDGES)
        for idx in edge_indices:
            row[idx] += Fraction(1, 1)
        rows.append(tuple(row))
    return tuple(rows)


def verify_d1_d0_zero() -> bool:
    """Verify exact matrix identity d1 * d0 == 0 over Q."""
    d0 = cochain_d0_matrix()
    d1 = cochain_d1_matrix()
    for r in range(len(d1)):
        for c in range(len(COCHAIN_VERTICES)):
            acc = sum((d1[r][e] * d0[e][c] for e in range(len(COCHAIN_EDGES))), Fraction(0, 1))
            if acc != 0:
                return False
    return True


def _fmt_frac(value: Fraction) -> str:
    return f"{value.numerator}/{value.denominator}"


def verify_cochain_state(
    omega: tuple[Fraction, ...],
    alpha: tuple[Fraction, ...],
    dual_y: tuple[Fraction, ...],
) -> dict:
    """Compute and certify exact (Phi1, Gamma2) via primal-dual L1 optimality."""
    if not verify_d1_d0_zero():
        raise ValueError("Invalid cochain complex: d1 * d0 != 0")
    if len(omega) != len(COCHAIN_EDGES) or len(dual_y) != len(COCHAIN_EDGES):
        raise ValueError("omega and dual_y must have length 7")
    if len(alpha) != len(COCHAIN_VERTICES):
        raise ValueError("alpha must have length 3")

    d0 = cochain_d0_matrix()
    d1 = cochain_d1_matrix()

    d0_alpha = tuple(
        sum((d0[e][v] * alpha[v] for v in range(len(COCHAIN_VERTICES))), Fraction(0, 1))
        for e in range(len(COCHAIN_EDGES))
    )
    residual = tuple(omega[e] - d0_alpha[e] for e in range(len(COCHAIN_EDGES)))
    primal_l1 = sum((COCHAIN_WEIGHTS[e] * abs(residual[e]) for e in range(len(COCHAIN_EDGES))), Fraction(0, 1))

    d0_star_y = tuple(
        sum((d0[e][v] * dual_y[e] for e in range(len(COCHAIN_EDGES))), Fraction(0, 1))
        for v in range(len(COCHAIN_VERTICES))
    )
    dual_feasible = all(val == 0 for val in d0_star_y) and all(
        abs(dual_y[e]) <= COCHAIN_WEIGHTS[e] for e in range(len(COCHAIN_EDGES))
    )
    dual_obj = sum((dual_y[e] * omega[e] for e in range(len(COCHAIN_EDGES))), Fraction(0, 1))

    if not dual_feasible:
        raise ValueError(f"Dual witness infeasible: d0*y={d0_star_y}, y={dual_y}")
    if primal_l1 != dual_obj:
        raise ValueError(f"Primal-dual gap: primal={primal_l1} != dual={dual_obj}")

    d1_omega = tuple(
        sum((d1[t][e] * omega[e] for e in range(len(COCHAIN_EDGES))), Fraction(0, 1))
        for t in range(len(COCHAIN_TRIANGLES))
    )
    gamma2 = sum((abs(val) for val in d1_omega), Fraction(0, 1))

    if gamma2 > 0:
        branch = "ActiveClosureFailure"
    elif primal_l1 > 0:
        branch = "ClosedResidual"
    else:
        branch = "Exact"

    return {
        "d1_d0_zero": True,
        "omega": [_fmt_frac(x) for x in omega],
        "alpha": [_fmt_frac(x) for x in alpha],
        "dual_y": [_fmt_frac(x) for x in dual_y],
        "d1_omega": [_fmt_frac(x) for x in d1_omega],
        "phi_1": _fmt_frac(primal_l1),
        "gamma_2": _fmt_frac(gamma2),
        "branch": branch,
    }


LOOP_COCHAIN_STATES = {
    "X0": (
        tuple(Fraction(x, 1) for x in (1, 1, 1, 1, 1, 1, 1)),
        tuple(Fraction(x, 1) for x in (0, 0, 0)),
        tuple(Fraction(x, 1) for x in (1, 1, 1, 1, 1, 1, 1)),
    ),
    "X1": (
        tuple(Fraction(x, 1) for x in (1, -1, 0, -1, 1, 0, 1)),
        tuple(Fraction(x, 1) for x in (0, 0, 0)),
        tuple(Fraction(x, 1) for x in (1, -1, 0, -1, 1, 0, 1)),
    ),
    "X2": (
        tuple(Fraction(x, 1) for x in (1, -1, 0, 0, 0, 0, 1)),
        tuple(Fraction(x, 1) for x in (0, 0, 0)),
        tuple(Fraction(x, 1) for x in (1, -1, 0, -1, 1, 0, 1)),
    ),
    "X3": (
        tuple(Fraction(x, 1) for x in (0, 0, 0, 0, 0, 0, 1)),
        tuple(Fraction(x, 1) for x in (0, 0, 0)),
        tuple(Fraction(x, 1) for x in (0, 0, 0, 0, 0, 0, 1)),
    ),
    "X4": (
        tuple(Fraction(x, 1) for x in (0, 0, 0, 0, 0, 0, 0)),
        tuple(Fraction(x, 1) for x in (0, 0, 0)),
        tuple(Fraction(x, 1) for x in (0, 0, 0, 0, 0, 0, 0)),
    ),
}


def cochain_audit_all_loops() -> dict[str, dict]:
    return {
        state_id: verify_cochain_state(omega, alpha, dual_y)
        for state_id, (omega, alpha, dual_y) in LOOP_COCHAIN_STATES.items()
    }


# ---------------------------------------------------------------------------
# GLM Finite Witnesses & Cross-Folder Bridge Checks
# ---------------------------------------------------------------------------


def glm_pow2(n: int) -> int:
    if n < 0:
        raise ValueError("n must be non-negative")
    return 1 << n


def glm_backlog(s: int) -> int:
    if s < 0:
        raise ValueError("s must be non-negative")
    return glm_pow2(s) - s


def glm_frugal_table(count: int = 10) -> list[dict]:
    rows = []
    for n in range(count):
        s = n
        u = glm_backlog(s)
        rows.append(
            {
                "n": n,
                "S": s,
                "pow2_S": glm_pow2(s),
                "U": u,
                "delta_next": glm_pow2(s) - 1,
            }
        )
    return rows


def glm_greedy_table(count: int = 5) -> list[dict]:
    """Greedy S(0)=0, S(n+1)=2^S(n) up to count rungs (default 5 -> S(4)=65536)."""
    s = 0
    rows = []
    for n in range(count):
        rows.append(
            {
                "n": n,
                "S": s,
                "U_digits": len(str((1 << s) - s)),
                "U": (1 << s) - s if n <= 4 else None,
            }
        )
        s = 1 << s
    return rows


def glm_verify_schedule_laws(schedule: list[int]) -> dict:
    """Check `Universe` laws (`S 0 = 0`, `S n + 1 <= S(n+1)`, `S(n+1) <= 2^S(n)`) and `U_min_frugal`."""
    if not schedule:
        raise ValueError("schedule must be non-empty")
    ground_ok = schedule[0] == 0
    floor_ok = all(schedule[n] + 1 <= schedule[n + 1] for n in range(len(schedule) - 1))
    cap_ok = all(schedule[n + 1] <= glm_pow2(schedule[n]) for n in range(len(schedule) - 1))
    u_vals = [glm_backlog(s) for s in schedule]
    frugal_u = [glm_backlog(n) for n in range(len(schedule))]
    u_min_frugal_ok = all(frugal_u[n] <= u_vals[n] for n in range(len(schedule)))
    forced_opening_ok = (
        (len(schedule) < 2 or schedule[1] == 1)
        and (len(schedule) < 3 or schedule[2] == 2)
        and (len(schedule) < 4 or schedule[3] in (3, 4))
    )
    return {
        "ground_ok": ground_ok,
        "floor_ok": floor_ok,
        "cap_ok": cap_ok,
        "valid_universe": ground_ok and floor_ok and cap_ok,
        "u_min_frugal_ok": u_min_frugal_ok,
        "forced_opening_ok": forced_opening_ok,
        "U": u_vals,
    }


def glm_three_way_cap_counterexample() -> dict:
    """The `{a}` 3-way separation witness: stock 3 > 2^1 = 2 exits `Universe.lift_cap`."""
    return {
        "start_glyphs": 1,
        "pow2_1": glm_pow2(1),
        "needed_glyphs": 3,
        "violates_lift_cap": glm_pow2(1) < 3,
    }


def glm_diagonal_witness(s: int, f_map: list[tuple[int, ...]]) -> dict:
    """Constructive witness `w` for `diagonal (s : Nat) (hs : 0 < s) (f : Fin (2^s) -> List (Fin s))`."""
    if s <= 0:
        raise ValueError("diagonal requires 0 < s")
    expected_patterns = glm_pow2(s)
    if len(f_map) != expected_patterns:
        raise ValueError(f"f_map must have length {expected_patterns}")
    for row in f_map:
        if any(g < 0 or g >= s for g in row):
            raise ValueError("sayings must only use glyphs in Fin s")
    max_len = max((len(row) for row in f_map), default=0)
    witness = (0,) * (max_len + 1)
    return {
        "s": s,
        "pattern_count": expected_patterns,
        "max_len": max_len,
        "witness": witness,
        "missed_by_all": all(tuple(row) != witness for row in f_map),
        "uses_only_existing_glyphs": True,
    }


def glm_unbounded_list_capacity_bypass(m: int = 3) -> dict:
    """Witness `glm_unbounded_list_bypasses_capacity`: 1 glyph with `List (Fin 1)` separates `m` demands."""
    if m < 1:
        raise ValueError("m must be >= 1")
    reports = {i: (0,) * i for i in range(m)}
    distinct_reports = len(set(reports.values())) == m
    return {
        "glyphs": 1,
        "demands": m,
        "reports": reports,
        "obstruction_free": distinct_reports,
        "bypasses_cap_id": distinct_reports and m > 1,
    }


def glm_off_image_retract_gap() -> dict:
    """Witness `glm_lift_allows_off_image_fabrication` vs `GenesisOriginal.LawfulLift.retract_off_image_none`."""
    embed = {0: 0}
    off_image_glyph = 1
    glm_retract = {0: 0, 1: 0}
    lawful_retract = {0: 0, 1: None}
    return {
        "off_image_glyph": off_image_glyph,
        "in_embed_image": off_image_glyph in embed.values(),
        "glm_retract_on_off_image": glm_retract[off_image_glyph],
        "genesis_lawful_retract_on_off_image": lawful_retract[off_image_glyph],
        "glm_fabricates_old_glyph": glm_retract[off_image_glyph] is not None,
    }


# ---------------------------------------------------------------------------
# Strict Exact-Rational DDC Operation Tape Verifier (`woland.ddc_solver_run.v1`)
# ---------------------------------------------------------------------------


def parse_exact_rational(value: str) -> Fraction:
    """Parse strict `p/q` rational string (no floats, no decimals)."""
    if not isinstance(value, str) or not re.fullmatch(r"-?[0-9]+/[0-9]+", value):
        raise ValueError(f"Expected exact 'p/q' rational string, got {value!r}")
    num_str, den_str = value.split("/")
    den = int(den_str)
    if den <= 0:
        raise ValueError(f"Denominator must be positive in {value!r}")
    frac = Fraction(int(num_str), den)
    if f"{frac.numerator}/{frac.denominator}" != value:
        raise ValueError(f"Rational {value!r} is not in lowest terms")
    return frac


ALLOWED_DDC_LETTERS = frozenset({"E", "R", "C", "I", "Λ", "D", "M", "T"})
ALLOWED_TERMINAL_STATUSES = frozenset({"Terminalized", "Refused", "OracleNeeded", "Open"})
ALLOWED_EPISODE_STATUSES = frozenset({"OpenObstruction", "Resolved", "Refused", "Terminalized"})
ALLOWED_REFUSAL_REASONS = frozenset(
    {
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
)
ALLOWED_PROVENANCE = frozenset(
    {"VerifierProduced", "ModelProposedUnchecked", "FixtureDrivenStructuralDemo"}
)


def compute_step_hash(step_without_hash: dict) -> str:
    payload = json.dumps(step_without_hash, sort_keys=True, ensure_ascii=False, separators=(",", ":"))
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()


def compute_ngrams_1_to_6(letters: list[str]) -> dict[str, int]:
    counts: Counter[str] = Counter()
    n_letters = len(letters)
    for k in range(1, 7):
        for i in range(n_letters - k + 1):
            counts[" ".join(letters[i : i + k])] += 1
    return dict(counts)


def _has_nonempty_witness(witness: object) -> bool:
    if isinstance(witness, str):
        return bool(witness.strip())
    if isinstance(witness, (dict, list)):
        return bool(witness)
    return False


def verify_solver_tape(
    tape: dict,
    *,
    max_steps: int = 24,
    max_lifts: int = 3,
    max_episodes: int = 5,
) -> dict:
    """Exact-rational structural verifier for `woland.ddc_solver_run.v1` JSON tapes."""
    errors: list[str] = []
    if tape.get("schema_version") != "woland.ddc_solver_run.v1":
        errors.append("bad schema_version")
    if tape.get("authority_effect") != "None":
        errors.append("root authority_effect must be 'None'")
    if tape.get("evidence_provenance") not in ALLOWED_PROVENANCE:
        errors.append("invalid evidence_provenance")
    terminal_status = tape.get("terminal_status")
    if terminal_status not in ALLOWED_TERMINAL_STATUSES:
        errors.append("invalid terminal_status")
    if not isinstance(tape.get("imports"), list):
        errors.append("imports must be a list")
    if not isinstance(tape.get("nonclaims"), list) or not tape.get("nonclaims"):
        errors.append("nonclaims must be a non-empty list")

    steps = tape.get("steps")
    if not isinstance(steps, list) or not steps:
        errors.append("steps must be a non-empty list")
        return {"ok": False, "errors": errors, "step_count": 0}
    if len(steps) > max_steps:
        errors.append(f"step count {len(steps)} exceeds max_steps {max_steps}")

    letters: list[str] = []
    parsed_masses: list[tuple[Fraction, Fraction]] = []
    prev_hash = None
    prev_after_state = None
    prev_phi1 = None
    prev_gamma2 = None
    lift_count = 0
    terminated = False

    for idx, step in enumerate(steps, start=1):
        if step.get("seq") != idx:
            errors.append(f"seq {step.get('seq')} != {idx}")
        letter = step.get("letter")
        if letter not in ALLOWED_DDC_LETTERS:
            errors.append(f"step {idx}: illegal letter {letter!r}")
        else:
            letters.append(letter)
        actor = step.get("actor")
        if not isinstance(actor, str) or not actor.strip():
            errors.append(f"step {idx}: actor must be a non-empty string")
        outcome = step.get("outcome")
        if letter == "M":
            if outcome not in ("Executed", "RefusedToExecute"):
                errors.append(f"step {idx} (M): invalid outcome {outcome!r}")
        elif outcome != "Executed":
            errors.append(f"step {idx} ({letter}): outcome must be 'Executed', got {outcome!r}")
        if letter != "M" and step.get("refusal_reason") is not None:
            errors.append(f"step {idx} ({letter}): refusal_reason must be null")
        if letter not in ("D", "Λ") and step.get("loss_ledger") is not None:
            errors.append(f"step {idx} ({letter}): loss_ledger must be null")
        if step.get("authority_effect") != "None":
            errors.append(f"step {idx}: authority_effect must be 'None'")
        if step.get("prev_step_hash") != prev_hash:
            errors.append(f"step {idx}: prev_step_hash mismatch")
        try:
            phi1 = parse_exact_rational(step["phi_1"])
            gamma2 = parse_exact_rational(step["gamma_2"])
        except Exception as exc:
            errors.append(f"step {idx}: rational parse error: {exc}")
            continue
        if phi1 < 0 or gamma2 < 0:
            errors.append(f"step {idx}: negative mass")
        parsed_masses.append((phi1, gamma2))

        if terminated:
            if letter not in ("C", "Λ", "T"):
                errors.append(f"step {idx} ({letter}): illegal step after T/M without explicit C/Λ/T restart")
            elif letter in ("C", "Λ"):
                terminated = False

        before_state = step.get("before_state")
        after_state = step.get("after_state")
        if not before_state or not after_state:
            errors.append(f"step {idx}: before_state and after_state must be non-empty")
        if idx > 1 and prev_after_state != before_state:
            errors.append(
                f"step {idx}: state continuity mismatch ({prev_after_state!r} != {before_state!r})"
            )

        witness = step.get("witness")
        cochain_keys = {"omega", "dual_y", "alpha", "d1_omega", "branch"}
        if isinstance(witness, dict) and cochain_keys.intersection(witness.keys()):
            if "omega" not in witness or "dual_y" not in witness:
                errors.append(f"step {idx}: partial cochain witness must include both omega and dual_y")
            else:
                raw_omega = witness.get("omega")
                raw_dual_y = witness.get("dual_y")
                raw_alpha = witness.get("alpha", ["0/1"] * len(COCHAIN_VERTICES))
                if (
                    not isinstance(raw_omega, list)
                    or not isinstance(raw_dual_y, list)
                    or not isinstance(raw_alpha, list)
                ):
                    errors.append(f"step {idx}: witness omega/dual_y/alpha must be lists")
                else:
                    try:
                        w_omega = tuple(parse_exact_rational(x) for x in raw_omega)
                        w_dual_y = tuple(parse_exact_rational(x) for x in raw_dual_y)
                        w_alpha = tuple(parse_exact_rational(x) for x in raw_alpha)
                        cochain_res = verify_cochain_state(w_omega, w_alpha, w_dual_y)
                    except ValueError as exc:
                        errors.append(f"step {idx}: cochain replay failed: {exc}")
                    else:
                        if cochain_res["phi_1"] != _fmt_frac(phi1):
                            errors.append(
                                f"step {idx}: cochain phi_1 {cochain_res['phi_1']} != step phi_1 {_fmt_frac(phi1)}"
                            )
                        if cochain_res["gamma_2"] != _fmt_frac(gamma2):
                            errors.append(
                                f"step {idx}: cochain gamma_2 {cochain_res['gamma_2']} != step gamma_2 {_fmt_frac(gamma2)}"
                            )
                        if "d1_omega" in witness and witness["d1_omega"] != cochain_res["d1_omega"]:
                            errors.append(
                                f"step {idx}: witness d1_omega {witness['d1_omega']} != {cochain_res['d1_omega']}"
                            )
                        if "branch" in witness and witness["branch"] != cochain_res["branch"]:
                            errors.append(
                                f"step {idx}: witness branch {witness['branch']} != {cochain_res['branch']}"
                            )

        if letter == "C":
            if prev_phi1 is not None and (phi1 < prev_phi1 or gamma2 < prev_gamma2):
                errors.append(f"step {idx} (C): context exposure must not lower phi_1 or gamma_2")
            if not isinstance(witness, dict) or witness.get("d1_d0_eq_zero") is not True:
                errors.append(f"step {idx} (C): requires witness.d1_d0_eq_zero == true")
        elif letter == "I":
            if before_state != after_state:
                errors.append(f"step {idx} (I): state must stay identical")
            if prev_phi1 is not None and (phi1 != prev_phi1 or gamma2 != prev_gamma2):
                errors.append(f"step {idx} (I): phi_1 and gamma_2 must remain unchanged")
            if not _has_nonempty_witness(witness):
                errors.append(f"step {idx} (I): requires non-empty witness")
        elif letter == "R":
            if prev_phi1 is not None and (phi1 != prev_phi1 or gamma2 != prev_gamma2):
                errors.append(f"step {idx} (R): phi_1 and gamma_2 must remain unchanged")
            if not _has_nonempty_witness(witness):
                errors.append(f"step {idx} (R): requires non-empty witness")
        elif letter == "E":
            if prev_gamma2 is not None and prev_gamma2 > 0:
                errors.append(f"step {idx} (E): forbidden when gamma_2 > 0")
            if phi1 != 0 or gamma2 != 0:
                errors.append(f"step {idx} (E): after state must have phi_1=0 and gamma_2=0")
            if not _has_nonempty_witness(witness):
                errors.append(f"step {idx} (E): requires non-empty repair+replay witness")
        elif letter == "D":
            ledger = step.get("loss_ledger")
            if not isinstance(ledger, dict):
                errors.append(f"step {idx} (D): missing loss_ledger dict")
            else:
                dropped = ledger.get("dropped_items")
                items = ledger.get("items")
                if not isinstance(dropped, int) or dropped <= 0 or not isinstance(items, list) or len(items) != dropped:
                    errors.append(f"step {idx} (D): loss_ledger must record dropped_items > 0 matching items")
            if not _has_nonempty_witness(witness):
                errors.append(f"step {idx} (D): requires non-empty witness")
            if prev_phi1 is not None and prev_gamma2 is not None:
                if phi1 > prev_phi1 or gamma2 > prev_gamma2 or (phi1 == prev_phi1 and gamma2 == prev_gamma2):
                    errors.append(f"step {idx} (D): must strictly reduce phi_1 or gamma_2 without raising either")
        elif letter == "Λ":
            lift_count += 1
            if prev_phi1 is None or (prev_phi1 == 0 and prev_gamma2 == 0):
                errors.append(f"step {idx} (Λ): lift requires live obstruction (phi_1 > 0 or gamma_2 > 0)")
            if not isinstance(witness, dict) or not isinstance(witness.get("up_lift_gate"), dict):
                errors.append(f"step {idx} (Λ): missing up_lift_gate dict")
            else:
                if not witness.get("F_bullet"):
                    errors.append(f"step {idx} (Λ): missing F_bullet transport map")
                required_bits = {
                    "exhaustion_trace",
                    "refusal_or_failure_witness",
                    "generator_traceability",
                    "preservation",
                    "conservativity",
                    "obstruction_resolution",
                    "minimality",
                    "replayability",
                    "authority_preservation",
                }
                gate = witness["up_lift_gate"]
                if not required_bits.issubset(gate.keys()) or not all(gate[k] is True for k in required_bits):
                    errors.append(f"step {idx} (Λ): incomplete 9-bit up_lift_gate")
            ledger = step.get("loss_ledger")
            if not isinstance(ledger, dict):
                errors.append(f"step {idx} (Λ): missing explicit Transport Law loss_ledger")
            else:
                dropped = ledger.get("dropped_items")
                items = ledger.get("items")
                if not isinstance(dropped, int) or dropped < 0 or not isinstance(items, list) or len(items) != dropped:
                    errors.append(f"step {idx} (Λ): invalid loss_ledger counts")
        elif letter == "M":
            if before_state != after_state:
                errors.append(f"step {idx} (M): state must stay identical")
            if prev_phi1 is not None and (phi1 != prev_phi1 or gamma2 != prev_gamma2):
                errors.append(f"step {idx} (M): phi_1 and gamma_2 must remain unchanged")
            if step.get("refusal_reason") not in ALLOWED_REFUSAL_REASONS:
                errors.append(f"step {idx} (M): invalid refusal_reason")
            if not _has_nonempty_witness(witness):
                errors.append(f"step {idx} (M): requires non-empty witness")
            terminated = True
        elif letter == "T":
            if before_state != after_state:
                errors.append(f"step {idx} (T): state must stay identical")
            if prev_phi1 is not None and (phi1 != prev_phi1 or gamma2 != prev_gamma2):
                errors.append(f"step {idx} (T): phi_1 and gamma_2 must remain unchanged")
            if gamma2 != 0:
                errors.append(f"step {idx} (T): forbidden when gamma_2 > 0")
            if not _has_nonempty_witness(witness):
                errors.append(f"step {idx} (T): requires non-empty closure witness")
            terminated = True

        step_copy = {k: v for k, v in step.items() if k != "step_hash"}
        expected_hash = compute_step_hash(step_copy)
        if step.get("step_hash") != expected_hash:
            errors.append(f"step {idx}: step_hash mismatch")
        prev_hash = step.get("step_hash")
        prev_after_state = after_state
        prev_phi1 = phi1
        prev_gamma2 = gamma2

    if lift_count > max_lifts:
        errors.append(f"lift count {lift_count} exceeds max_lifts {max_lifts}")

    if " ".join(letters) != tape.get("ddc_word"):
        errors.append("ddc_word does not match steps")

    if terminal_status == "Terminalized":
        if not letters or letters[-1] != "T" or prev_gamma2 != 0 or prev_phi1 != 0:
            errors.append("Terminalized requires final step T with phi_1=0 and gamma_2=0")
    elif terminal_status == "Refused":
        if not letters or letters[-1] != "M":
            errors.append("Refused requires final step M")
    elif terminal_status == "OracleNeeded":
        if not tape.get("imports"):
            errors.append("OracleNeeded requires non-empty imports")
    elif terminal_status == "Open":
        if terminated or (prev_phi1 == 0 and prev_gamma2 == 0):
            errors.append("Open requires unterminated tape with residual phi_1 > 0 or gamma_2 > 0")

    episodes = tape.get("episodes")
    if not isinstance(episodes, list) or not episodes:
        errors.append("episodes must be a non-empty list")
    else:
        if len(episodes) > max_episodes:
            errors.append(f"episode count {len(episodes)} exceeds max_episodes {max_episodes}")
        expected_open = 1
        for ep in episodes:
            status = ep.get("status")
            if status not in ALLOWED_EPISODE_STATUSES:
                errors.append(f"episode {ep.get('episode_id')}: invalid status")
            open_seq = ep.get("open_seq")
            close_seq = ep.get("close_seq")
            if open_seq != expected_open or not isinstance(close_seq, int) or close_seq < open_seq or close_seq > len(steps):
                errors.append(f"episode {ep.get('episode_id')}: non-contiguous seq span ({open_seq}, {close_seq})")
                break
            ep_letters = letters[open_seq - 1 : close_seq]
            if ep.get("ddc_word") != " ".join(ep_letters):
                errors.append(f"episode {ep.get('episode_id')}: ddc_word mismatch")
            if len(parsed_masses) == len(steps):
                init_p, init_g = parsed_masses[open_seq - 1]
                term_p, term_g = parsed_masses[close_seq - 1]
                if ep.get("initial_phi1") != _fmt_frac(init_p) or ep.get("initial_gamma2") != _fmt_frac(init_g):
                    errors.append(f"episode {ep.get('episode_id')}: initial mass mismatch")
                if ep.get("terminal_phi1") != _fmt_frac(term_p) or ep.get("terminal_gamma2") != _fmt_frac(term_g):
                    errors.append(f"episode {ep.get('episode_id')}: terminal mass mismatch")
                if status == "Resolved" and (term_p != 0 or term_g != 0):
                    errors.append(
                        f"episode {ep.get('episode_id')}: Resolved requires terminal_phi1 == 0 and terminal_gamma2 == 0"
                    )
                elif status == "Terminalized":
                    if term_g != 0 or not ep_letters or ep_letters[-1] != "T":
                        errors.append(
                            f"episode {ep.get('episode_id')}: Terminalized requires terminal_gamma2 == 0 and final T"
                        )
                elif status == "Refused":
                    if not ep_letters or ep_letters[-1] != "M":
                        errors.append(f"episode {ep.get('episode_id')}: Refused requires final M")
                elif status == "OpenObstruction":
                    if term_p == 0 and term_g == 0:
                        errors.append(
                            f"episode {ep.get('episode_id')}: OpenObstruction requires terminal_phi1 > 0 or terminal_gamma2 > 0"
                        )
            expected_open = close_seq + 1
        if expected_open != len(steps) + 1:
            errors.append("episodes do not cover all steps")

    expected_ngrams = compute_ngrams_1_to_6(letters)
    if tape.get("motifs_ngrams_1_to_6") != expected_ngrams:
        errors.append("motifs_ngrams_1_to_6 does not match 1-to-6 n-grams of ddc_word")

    return {
        "ok": not errors,
        "errors": errors,
        "step_count": len(steps),
        "lift_count": lift_count,
        "episode_count": len(episodes) if isinstance(episodes, list) else 0,
        "final_phi1": _fmt_frac(prev_phi1) if prev_phi1 is not None else None,
        "final_gamma2": _fmt_frac(prev_gamma2) if prev_gamma2 is not None else None,
        "terminal_status": terminal_status,
    }


DECLARATION_LINKS = (
    ("Combined.GLM", ("pow2", "Ground", "Stage", "Obstruction", "Lift", "MSS", "Move", "Universe", "frugal", "greedy", "U_min_frugal", "diagonal")),
    ("Combined.GenesisOriginal", ("Difference", "ZeroPred", "Sameness", "ne_of_noSameness_local", "diag_zero_failure_countermodel", "triRel", "non_transitive_blocks_quotient", "Obstruction", "not_eliminable_of_obstruction", "Stage", "LawfulLift", "LawfulLift.retract_off_image_none", "HasCapacity", "capacity_lower_bound_of_resolves", "finite_chsh_bound", "pr_box_no_global_distribution")),
    ("Combined.Cosmos", ("Difference", "ZeroRelation", "Sameness", "g03DiagonalZeroSeparates", "coveringInequality", "chsh", "g21", "g22", "g06SheetsDisagree", "g22PairNeG23Pair")),
    (
        "Combined.Bridge",
        (
            "cosmos_diff_eq_genesis",
            "cosmos_sameness_eq_genesis",
            "cosmos_g03_from_genesis_local",
            "glm_ground_to_genesis_sameness",
            "genesis_diag_failure_blocks_glm_ground",
            "glmStageToGenesis",
            "glm_obstruction_blocks_genesis_eliminable",
            "glm_obstruction_iff_nonempty_genesis",
            "glm_unbounded_list_bypasses_capacity",
            "glm_single_glyph_has_capacity",
            "glm_unbounded_list_violates_genesis_hasCapacity",
            "glm_lift_allows_off_image_fabrication",
            "genesis_lawful_lift_rejects_off_image_fabrication",
            "cosmos_chsh_exceeds_genesis_classical_bound",
            "combined_preserved_kills",
        ),
    ),
)


def combined_report() -> dict:
    """Run all three source suites plus GLM, cochain audit, and cross-folder bridge checks."""
    return {
        "authority_effect": "None",
        "cochain": cochain_audit_all_loops(),
        "glm": {
            "frugal_table": glm_frugal_table(10),
            "greedy_table": glm_greedy_table(5),
            "frugal_laws": glm_verify_schedule_laws(list(range(8))),
            "greedy_laws": glm_verify_schedule_laws([0, 1, 2, 4, 16, 65536]),
            "three_way_counterexample": glm_three_way_cap_counterexample(),
            "diagonal_s2": glm_diagonal_witness(2, [(0,), (1,), (0, 1), (1, 1)]),
        },
        "genesis_original": {
            "chain_steps": chain.run_chain(),
            "owe05": open_owe05.occurrence_reading(
                "owe05-occasion",
                (
                    {"actor": "liv", "toward": "tom", "act": "witness", "occasion": "owe05-occasion"},
                    {"actor": "tom", "toward": "liv", "act": "answer", "occasion": "owe05-occasion"},
                ),
            ),
        },
        "cosmos": cosmos.primary(),
        "bridge": {
            "unbounded_list_bypass": glm_unbounded_list_capacity_bypass(3),
            "off_image_retract_gap": glm_off_image_retract_gap(),
        },
    }


if __name__ == "__main__":
    summary = combined_report()
    print(
        "combined ok:",
        "chain_steps=", len(summary["genesis_original"]["chain_steps"]),
        "cosmos_keys=", len(summary["cosmos"]),
        "glm_frugal_U9=", summary["glm"]["frugal_table"][-1]["U"],
        "X0=", (summary["cochain"]["X0"]["phi_1"], summary["cochain"]["X0"]["gamma_2"]),
        "X4=", (summary["cochain"]["X4"]["phi_1"], summary["cochain"]["X4"]["gamma_2"]),
    )
