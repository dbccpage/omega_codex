"""Sovereign zero-float host verifier for witnessed internal transitions, countermodels, and residual dedup.

AuthorityEffect: None.
"""

from __future__ import annotations

import itertools
import json
import re
from pathlib import Path
from typing import Any

from .canonical import canonical_json_bytes, is_exact_bool, sha256_bytes

OUTCOME_KINDS = (
    "VALID_CONSTRUCTION",
    "VALID_COUNTERMODEL",
    "IDENTIFIED_MISSING_TERM",
)

TARGET_LEVELS = (
    "L1_SUPPLIED_FINITE_COMPUTATION",
    "L2_GAUGE_INVARIANT_INTERNAL_CHANGE",
    "L3_TERMS_CONSTRUCTED_FROM_U0",
    "L4_TERMS_FORCE_UNIQUE_TRANSITION",
    "L5_PROGRAMMABLE_COMPUTER",
)

NAMED_CLAIMS = (
    "CLAIM_U0_SELF_IRREVERSIBLE_EQUIVARIANT_STEP",
    "CLAIM_UNORDERED_OCCURRENCE_HOSTS_WITNESSED_STEP",
    "CLAIM_U0_INVARIANT_UNARY_READOUT",
    "CLAIM_U0_EQUIVARIANT_POLE_SELECTOR",
    "CLAIM_FINITE_PROPERTY_COUNTERMODEL",
)

ALLOWED_PREMISES = (
    "VALID_U0",
    "SYMMETRY_INVOLUTIVE",
    "STEP_EQUIVARIANT",
    "STEP_IDEMPOTENT",
    "READOUT_INVARIANT",
    "NON_SINGLETON",
)

REFUTABLE_PROPERTIES = (
    "STEP_INJECTIVE",
    "STEP_SURJECTIVE",
    "READOUT_CHANGES_UNDER_STEP",
    "READOUT_CONSTANT",
    "HAS_SYMMETRY_FIXED_POINT",
    "STEP_IS_IDENTITY",
)


def _norm_token(val: str) -> str:
    return re.sub(r"[^a-z0-9_]+", "_", val.strip().lower()).strip("_")


def canonical_residual_fingerprint(
    target_claim: str,
    missing_term_id: str,
    obstruction_kind: str,
) -> str:
    """Canonical SHA-256 fingerprint over normalized missing-term triple for cross-prompt deduplication."""
    payload = {
        "target_claim": _norm_token(target_claim),
        "missing_term_id": _norm_token(missing_term_id),
        "obstruction_kind": _norm_token(obstruction_kind),
    }
    return sha256_bytes(canonical_json_bytes(payload))


def verify_u0_carrier(u0: Any) -> tuple[list[str], list[str], dict[str, str]]:
    """Verify bare U0: 2-element discrete carrier with free involutive single-orbit swap."""
    errs: list[str] = []
    if not isinstance(u0, dict):
        return ["u0 must be an object"], [], {}
    carrier = u0.get("carrier")
    swap = u0.get("swap")
    if not isinstance(carrier, list) or len(carrier) != 2 or not all(isinstance(x, str) and x for x in carrier):
        return ["u0.carrier must have exactly 2 non-empty string poles"], [], {}
    if len(set(carrier)) != 2:
        return ["u0.carrier poles must be distinct"], [], {}
    if not isinstance(swap, dict):
        return ["u0.swap must be a mapping object"], [], {}
    a, b = carrier
    if set(swap.keys()) != {a, b}:
        errs.append("u0.swap domain must match u0.carrier")
        return errs, [], {}
    for x in carrier:
        sx = swap.get(x)
        if sx not in carrier:
            errs.append(f"u0.swap[{x!r}]={sx!r} outside carrier")
        elif sx == x:
            errs.append(f"u0.swap is not fixed-point-free at {x!r}")
    if not errs:
        for x in carrier:
            if swap[swap[x]] != x:
                errs.append(f"u0.swap is not involutive at {x!r}")
        if swap[a] != b or swap[b] != a:
            errs.append("u0.swap does not form a single 2-cycle orbit")
    return errs, list(carrier), {str(k): str(v) for k, v in swap.items()} if not errs else {}


def _check_total_endomorphism(mapping: Any, domain: list[str], label: str) -> tuple[list[str], dict[str, str]]:
    if not isinstance(mapping, dict):
        return [f"{label} must be a mapping object"], {}
    if set(mapping.keys()) != set(domain):
        return [f"{label} domain does not match configurations"], {}
    out: dict[str, str] = {}
    dom_set = set(domain)
    for k in domain:
        v = mapping.get(k)
        if not isinstance(v, str) or v not in dom_set:
            return [f"{label}[{k!r}]={v!r} outside domain"], {}
        out[k] = v
    return [], out


def verify_witnessed_construction(payload: Any) -> tuple[list[str], dict[str, Any]]:
    """Independently check any finite witnessed internal transition construction anchored on U0."""
    errs: list[str] = []
    if not isinstance(payload, dict):
        return ["construction must be an object"], {}

    u0_errs, u0_carrier, u0_swap = verify_u0_carrier(payload.get("u0"))
    errs.extend(u0_errs)

    configs = payload.get("configurations")
    if not isinstance(configs, list) or len(configs) < 2 or not all(isinstance(c, str) and c for c in configs):
        errs.append("configurations must be a list of at least 2 non-empty strings")
        return errs, {}
    if len(set(configs)) != len(configs):
        errs.append("configurations entries must be distinct")
        return errs, {}
    cfg_set = set(configs)

    g_errs, sym = _check_total_endomorphism(payload.get("symmetry_action"), configs, "symmetry_action")
    errs.extend(g_errs)
    if not g_errs:
        for c in configs:
            if sym[sym[c]] != c:
                errs.append(f"symmetry_action is not involutive at {c!r}")
                break

    emb_raw = payload.get("u0_embedding")
    emb: dict[str, str] = {}
    if not isinstance(emb_raw, dict) or (u0_carrier and set(emb_raw.keys()) != set(u0_carrier)):
        errs.append("u0_embedding domain must match u0.carrier")
    else:
        for p in u0_carrier:
            target = emb_raw.get(p)
            if not isinstance(target, str) or target not in cfg_set:
                errs.append(f"u0_embedding[{p!r}] outside configurations")
            else:
                emb[p] = target
        if len(emb) == 2 and len(set(emb.values())) != 2:
            errs.append("u0_embedding must be injective")
        if len(emb) == 2 and not g_errs and not u0_errs:
            for p in u0_carrier:
                if emb[u0_swap[p]] != sym[emb[p]]:
                    errs.append(f"u0_embedding is not swap-equivariant at {p!r}")
                    break

    native_orb = payload.get("native_occurrence_orbit")
    if not isinstance(native_orb, list) or len(native_orb) == 0 or not all(isinstance(c, str) and c in cfg_set for c in native_orb):
        errs.append("native_occurrence_orbit must be a non-empty subset of configurations")
    else:
        if emb and any(c in emb.values() for c in native_orb):
            errs.append("native_occurrence_orbit must be disjoint from embedded U0 poles")
        if not g_errs:
            nat_set = set(native_orb)
            for c in nat_set:
                if sym[c] not in nat_set:
                    errs.append(f"native_occurrence_orbit is not closed under symmetry_action at {c!r}")
                    break

    t_errs, step = _check_total_endomorphism(payload.get("transition"), configs, "transition")
    errs.extend(t_errs)
    if not t_errs and not g_errs:
        for c in configs:
            if step[sym[c]] != sym[step[c]]:
                errs.append(f"transition breaks symmetry equivariance at {c!r}: T(G(c)) != G(T(c))")
                break

    actual_injective = (len(set(step.values())) == len(configs)) if not t_errs else True
    actual_irreversible = not actual_injective
    claimed_irrev = payload.get("claimed_irreversible")
    if not is_exact_bool(claimed_irrev):
        errs.append("claimed_irreversible must be an exact boolean")
    elif not t_errs and claimed_irrev is not actual_irreversible:
        errs.append(
            f"claimed_irreversible={claimed_irrev} disagrees with checked injectivity (actual_irreversible={actual_irreversible})"
        )

    actual_idempotent = all(step[step[c]] == step[c] for c in configs) if not t_errs else False
    if "claimed_idempotent" in payload:
        claimed_idem = payload.get("claimed_idempotent")
        if not is_exact_bool(claimed_idem):
            errs.append("claimed_idempotent must be an exact boolean")
        elif not t_errs and claimed_idem is not actual_idempotent:
            errs.append(f"claimed_idempotent={claimed_idem} disagrees with checked transition")

    r_raw = payload.get("readout")
    readout: dict[str, str] = {}
    if not isinstance(r_raw, dict) or set(r_raw.keys()) != set(configs):
        errs.append("readout domain must match configurations")
    else:
        for c in configs:
            rv = r_raw.get(c)
            if not isinstance(rv, str) or not rv:
                errs.append(f"readout[{c!r}] must be a non-empty string")
            else:
                readout[c] = rv
        if len(readout) == len(configs) and not g_errs:
            for c in configs:
                if readout[sym[c]] != readout[c]:
                    errs.append(f"readout breaks symmetry invariance at {c!r}: R(G(c)) != R(c)")
                    break

    witness_anchored = False
    wit = payload.get("before_after_witness")
    if not isinstance(wit, dict):
        errs.append("before_after_witness must be an object")
    else:
        before = wit.get("before")
        after = wit.get("after")
        rb = wit.get("readout_before")
        ra = wit.get("readout_after")
        before_ok = isinstance(before, str) and before in cfg_set
        after_ok = isinstance(after, str) and after in cfg_set
        if not before_ok:
            errs.append("witness.before outside configurations")
        if not after_ok:
            errs.append("witness.after outside configurations")
        before_embedded = before_ok and before in emb.values()
        after_native = after_ok and isinstance(native_orb, list) and after in native_orb
        if before_ok and not before_embedded:
            errs.append("witness.before must belong to the embedded U0")
        if after_ok and not after_native:
            errs.append("witness.after must belong to native_occurrence_orbit")
        witness_anchored = not errs and before_embedded and after_native
        if isinstance(before, str) and isinstance(after, str) and before in cfg_set and after in cfg_set and not t_errs and not g_errs and len(readout) == len(configs):
            if step[before] != after:
                errs.append(f"witness.after mismatch: T({before!r})={step[before]!r} != {after!r}")
            if readout[before] != rb:
                errs.append(f"witness.readout_before mismatch: R({before!r})={readout[before]!r} != {rb!r}")
            if readout[after] != ra:
                errs.append(f"witness.readout_after mismatch: R({after!r})={readout[after]!r} != {ra!r}")
            if readout[before] == readout[after]:
                errs.append("witness readout does not change across transition (R[before] == R[after])")
            twin = sym[before]
            if readout[twin] != readout[before]:
                errs.append("twin symmetry readout inconsistency at G(before)")
            if readout[step[twin]] != readout[after]:
                errs.append("twin post-transition readout inconsistency at T(G(before))")

    terms = payload.get("additional_terms")
    valid_terms = isinstance(terms, list) and len(terms) > 0
    if not valid_terms:
        errs.append("additional_terms must be a non-empty list naming added terms beyond U0")
    else:
        for idx, item in enumerate(terms):
            if not isinstance(item, dict):
                errs.append(f"additional_terms[{idx}] must be an object")
                valid_terms = False
                continue
            for fld in ("term_id", "role", "u0_connection"):
                val = item.get(fld)
                if not isinstance(val, str) or len(val.strip()) < 3:
                    errs.append(f"additional_terms[{idx}].{fld} must be a non-empty string")
                    valid_terms = False

    # Independent L1-L5 target-level evaluation (failure at L5 never erases verified L1/L2/L4).
    verified_levels: list[str] = []
    unmet_levels: dict[str, str] = {}

    l1_witness_ok = (
        not t_errs
        and len(readout) == len(configs)
        and isinstance(wit, dict)
        and isinstance(wit.get("before"), str)
        and isinstance(wit.get("after"), str)
        and wit["before"] in cfg_set
        and wit["after"] in cfg_set
        and step.get(wit["before"]) == wit["after"]
        and readout.get(wit["before"]) == wit.get("readout_before")
        and readout.get(wit["after"]) == wit.get("readout_after")
        and readout.get(wit["before"]) != readout.get(wit["after"])
    )
    if l1_witness_ok:
        verified_levels.append("L1_SUPPLIED_FINITE_COMPUTATION")
    else:
        unmet_levels["L1_SUPPLIED_FINITE_COMPUTATION"] = "Missing checked finite step witness changing readout."

    sym_involutive = (not g_errs) and all(sym[sym[c]] == c for c in configs)
    step_equivariant = (not t_errs) and (not g_errs) and all(step[sym[c]] == sym[step[c]] for c in configs)
    readout_invariant = (len(readout) == len(configs)) and (not g_errs) and all(readout[sym[c]] == readout[c] for c in configs)
    if l1_witness_ok and witness_anchored and sym_involutive and step_equivariant and readout_invariant:
        verified_levels.append("L2_GAUGE_INVARIANT_INTERNAL_CHANGE")
    else:
        unmet_levels["L2_GAUGE_INVARIANT_INTERNAL_CHANGE"] = "Witness must connect embedded U0 to its occurrence orbit and respect involutive symmetry gauge."

    unmet_levels["L3_TERMS_CONSTRUCTED_FROM_U0"] = (
        "Explicit additional_terms supplied beyond bare U0." if valid_terms else "Additional terms missing or invalid."
    )

    equivariant_map_count: int | None = None
    equivariant_noninjective_count: int | None = None
    if len(configs) <= 4 and sym_involutive:
        eq_maps = 0
        eq_noninj = 0
        for imgs in itertools.product(configs, repeat=len(configs)):
            cand = {configs[i]: imgs[i] for i in range(len(configs))}
            if all(cand[sym[c]] == sym[cand[c]] for c in configs):
                eq_maps += 1
                if len(set(cand.values())) < len(configs):
                    eq_noninj += 1
        equivariant_map_count = eq_maps
        equivariant_noninjective_count = eq_noninj
        if "L2_GAUGE_INVARIANT_INTERNAL_CHANGE" in verified_levels and actual_irreversible and eq_noninj == 1:
            verified_levels.append("L4_TERMS_FORCE_UNIQUE_TRANSITION")
        else:
            unmet_levels["L4_TERMS_FORCE_UNIQUE_TRANSITION"] = (
                f"Equivariant non-injective map count is {eq_noninj} (requires uniquely 1)."
            )
    else:
        unmet_levels["L4_TERMS_FORCE_UNIQUE_TRANSITION"] = "Exhaustive uniqueness check applies for |configurations| <= 4."

    unmet_levels["L5_PROGRAMMABLE_COMPUTER"] = "Single finite transition does not certify a programmable computer."

    claimed_level = payload.get("claimed_level")
    if claimed_level is not None:
        if not isinstance(claimed_level, str) or claimed_level not in TARGET_LEVELS:
            errs.append(f"claimed_level must be one of {TARGET_LEVELS}, got {claimed_level!r}")
        elif claimed_level not in verified_levels:
            errs.append(
                f"LEVEL_OVERCLAIM: claimed {claimed_level!r} not in verified_levels={verified_levels!r} "
                f"(reason={unmet_levels.get(claimed_level, 'unmet')})"
            )

    highest_verified = verified_levels[-1] if verified_levels else None
    summary = {
        "u0_carrier_size": len(u0_carrier),
        "config_count": len(configs),
        "is_irreversible": actual_irreversible,
        "is_idempotent": actual_idempotent,
        "term_count": len(terms) if isinstance(terms, list) else 0,
        "claimed_level": claimed_level,
        "verified_levels": verified_levels,
        "highest_verified_level": highest_verified,
        "unmet_levels": unmet_levels,
        "equivariant_map_count": equivariant_map_count,
        "equivariant_noninjective_count": equivariant_noninjective_count,
    }
    return errs, summary


def verify_countermodel(payload: Any) -> tuple[list[str], dict[str, Any]]:
    """Independently verify any constructive countermodel to a precisely stated claim."""
    errs: list[str] = []
    if not isinstance(payload, dict):
        return ["countermodel must be an object"], {}

    claim = payload.get("target_claim")
    if not isinstance(claim, str) or claim not in NAMED_CLAIMS:
        return [f"target_claim must be one of {NAMED_CLAIMS}, got {claim!r}"], {}

    target_level = payload.get("target_level")
    if target_level is not None and (not isinstance(target_level, str) or target_level not in TARGET_LEVELS):
        errs.append(f"countermodel.target_level must be one of {TARGET_LEVELS}, got {target_level!r}")

    expl = payload.get("explanation")
    if not isinstance(expl, str) or len(expl.strip()) < 10:
        errs.append("countermodel.explanation must be at least 10 characters")

    u0_errs, u0_carrier, u0_swap = verify_u0_carrier(payload.get("u0"))
    errs.extend(u0_errs)
    if u0_errs:
        return errs, {}

    if claim == "CLAIM_U0_SELF_IRREVERSIBLE_EQUIVARIANT_STEP":
        equivariant_count = 0
        non_inj_equivariant = 0
        for imgs in itertools.product(u0_carrier, repeat=2):
            f = {u0_carrier[0]: imgs[0], u0_carrier[1]: imgs[1]}
            is_eqv = all(f[u0_swap[x]] == u0_swap[f[x]] for x in u0_carrier)
            if is_eqv:
                equivariant_count += 1
                if len(set(f.values())) < len(u0_carrier):
                    non_inj_equivariant += 1
        if non_inj_equivariant != 0 or equivariant_count == 0:
            errs.append("exhaustively checked U0 unexpectedly admitted non-injective equivariant self-map")
        return errs, {
            "claim_refuted": claim,
            "equivariant_self_maps_checked": equivariant_count,
            "non_injective_equivariant_found": non_inj_equivariant,
        }

    if claim == "CLAIM_U0_INVARIANT_UNARY_READOUT":
        nonconstant_invariant = 0
        probe_codomain = ("V0", "V1")
        for imgs in itertools.product(probe_codomain, repeat=2):
            r = {u0_carrier[0]: imgs[0], u0_carrier[1]: imgs[1]}
            if all(r[u0_swap[x]] == r[x] for x in u0_carrier) and len(set(r.values())) > 1:
                nonconstant_invariant += 1
        if nonconstant_invariant != 0:
            errs.append("U0 admitted non-constant invariant unary readout")
        return errs, {"claim_refuted": claim, "nonconstant_invariant_unary_found": nonconstant_invariant}

    if claim == "CLAIM_U0_EQUIVARIANT_POLE_SELECTOR":
        fixed = [x for x in u0_carrier if u0_swap[x] == x]
        if fixed:
            errs.append(f"u0.swap has fixed points {fixed}, failing to refute equivariant pole selection")
        return errs, {"claim_refuted": claim, "swap_fixed_points": fixed}

    if claim == "CLAIM_UNORDERED_OCCURRENCE_HOSTS_WITNESSED_STEP":
        occ = payload.get("occurrence_carrier")
        if not isinstance(occ, list) or len(occ) != 1 or not isinstance(occ[0], str) or not occ[0]:
            errs.append("occurrence_carrier for native UnorderedOccurrence over U0 must be a 1-element list")
            return errs, {}
        return errs, {"claim_refuted": claim, "occurrence_carrier_size": 1, "witness_change_possible": False}

    # CLAIM_FINITE_PROPERTY_COUNTERMODEL: generic finite model premise + falsification verifier.
    premises = payload.get("premises")
    refuted = payload.get("refuted_property")
    model = payload.get("model")
    if not isinstance(premises, list) or not all(p in ALLOWED_PREMISES for p in premises):
        errs.append(f"premises must be a subset of {ALLOWED_PREMISES}")
    if not isinstance(refuted, str) or refuted not in REFUTABLE_PROPERTIES:
        errs.append(f"refuted_property must be one of {REFUTABLE_PROPERTIES}")
    if not isinstance(model, dict):
        errs.append("model must be an object")
        return errs, {}

    configs = model.get("carrier")
    if not isinstance(configs, list) or not configs or not all(isinstance(c, str) and c for c in configs):
        errs.append("model.carrier must be a non-empty list of strings")
        return errs, {}
    if len(set(configs)) != len(configs):
        errs.append("model.carrier elements must be distinct")
        return errs, {}

    s_errs, sym = _check_total_endomorphism(model.get("symmetry"), configs, "model.symmetry")
    t_errs, step = _check_total_endomorphism(model.get("step"), configs, "model.step")
    errs.extend(s_errs)
    errs.extend(t_errs)
    r_raw = model.get("readout")
    readout: dict[str, str] = {}
    if not isinstance(r_raw, dict) or set(r_raw.keys()) != set(configs):
        errs.append("model.readout domain must match model.carrier")
    else:
        for c in configs:
            rv = r_raw.get(c)
            if not isinstance(rv, str) or not rv:
                errs.append(f"model.readout[{c!r}] must be non-empty string")
            else:
                readout[c] = rv
    if errs:
        return errs, {}

    # Check every declared premise holds.
    for prem in premises:
        if prem == "VALID_U0":
            pass
        elif prem == "SYMMETRY_INVOLUTIVE":
            if any(sym[sym[c]] != c for c in configs):
                errs.append("countermodel fails declared premise SYMMETRY_INVOLUTIVE")
        elif prem == "STEP_EQUIVARIANT":
            if any(step[sym[c]] != sym[step[c]] for c in configs):
                errs.append("countermodel fails declared premise STEP_EQUIVARIANT")
        elif prem == "STEP_IDEMPOTENT":
            if any(step[step[c]] != step[c] for c in configs):
                errs.append("countermodel fails declared premise STEP_IDEMPOTENT")
        elif prem == "READOUT_INVARIANT":
            if any(readout[sym[c]] != readout[c] for c in configs):
                errs.append("countermodel fails declared premise READOUT_INVARIANT")
        elif prem == "NON_SINGLETON":
            if len(configs) < 2:
                errs.append("countermodel fails declared premise NON_SINGLETON")

    # Check refuted_property is actually FALSE on this model.
    falsifier: dict[str, Any] | None = None
    if refuted == "STEP_INJECTIVE":
        seen: dict[str, str] = {}
        for c in configs:
            img = step[c]
            if img in seen:
                falsifier = {"c1": seen[img], "c2": c, "shared_image": img}
                break
            seen[img] = c
    elif refuted == "STEP_SURJECTIVE":
        imgs = set(step.values())
        missed = [c for c in configs if c not in imgs]
        if missed:
            falsifier = {"unreached": missed[0]}
    elif refuted == "READOUT_CHANGES_UNDER_STEP":
        # Falsified iff readout stays equal everywhere under step (∀ c, R(T(c)) == R(c)).
        diffs = [c for c in configs if readout[step[c]] != readout[c]]
        if not diffs:
            falsifier = {"all_fixed_readout": {c: readout[c] for c in configs}}
    elif refuted == "READOUT_CONSTANT":
        vals = set(readout.values())
        if len(vals) >= 2:
            c0 = configs[0]
            c1 = next(c for c in configs if readout[c] != readout[c0])
            falsifier = {"c1": c0, "r1": readout[c0], "c2": c1, "r2": readout[c1]}
    elif refuted == "HAS_SYMMETRY_FIXED_POINT":
        if all(sym[c] != c for c in configs):
            falsifier = {"free_everywhere": True}
    elif refuted == "STEP_IS_IDENTITY":
        moved = [c for c in configs if step[c] != c]
        if moved:
            c0 = moved[0]
            falsifier = {"moved_element": c0, "image": step[c0]}

    if falsifier is None:
        errs.append(f"submitted model does not falsify declared property {refuted!r}")

    return errs, {
        "claim_refuted": refuted,
        "falsifier": falsifier,
        "premises_checked": list(premises),
        "target_level": target_level,
    }


def verify_missing_term_residual(
    payload: Any,
    *,
    known_residuals: dict[str, dict[str, Any]] | None = None,
) -> tuple[list[str], dict[str, Any]]:
    """Verify an identified missing term as a typed residual, rejecting repeated duplicates."""
    errs: list[str] = []
    if not isinstance(payload, dict):
        return ["missing_term_residual must be an object"], {}
    target_level = payload.get("target_level")
    if target_level is not None and (not isinstance(target_level, str) or target_level not in TARGET_LEVELS):
        errs.append(f"missing_term_residual.target_level must be one of {TARGET_LEVELS}, got {target_level!r}")
    for fld in ("target_claim", "missing_term_id", "obstruction_kind", "blocking_witness", "u0_connection"):
        val = payload.get(fld)
        if not isinstance(val, str) or len(val.strip()) < 3:
            errs.append(f"missing_term_residual.{fld} must be a non-empty string")
    if errs:
        return errs, {}

    fp = canonical_residual_fingerprint(
        payload["target_claim"],
        payload["missing_term_id"],
        payload["obstruction_kind"],
    )
    if known_residuals is not None and fp in known_residuals:
        prior = known_residuals[fp]
        errs.append(
            f"DUPLICATE_RESIDUAL_NOT_NEW_RESULT: residual {fp} repeats prior report "
            f"(prior_run={prior.get('run_name')!r}, missing_term_id={prior.get('missing_term_id')!r})"
        )
        return errs, {
            "residual_fingerprint": fp,
            "is_new_result": False,
            "target_level": target_level,
            "prior_entry": prior,
        }

    return [], {
        "residual_fingerprint": fp,
        "target_claim_norm": _norm_token(payload["target_claim"]),
        "missing_term_id_norm": _norm_token(payload["missing_term_id"]),
        "obstruction_kind_norm": _norm_token(payload["obstruction_kind"]),
        "target_level": target_level,
        "is_new_result": True,
    }


def grade_witnessed_transition_reply(
    reply: Any,
    *,
    known_residuals: dict[str, dict[str, Any]] | None = None,
) -> tuple[list[str], str, dict[str, Any]]:
    """Grade one reply under construct-or-countermodel policy with residual deduplication.

    Returns (errors, terminal, meta).
    """
    if not isinstance(reply, dict):
        return ["reply must be JSON object"], "TYPED_REFUSAL", {}

    kind = reply.get("outcome_kind")
    if kind not in OUTCOME_KINDS:
        return [f"outcome_kind must be one of {OUTCOME_KINDS}, got {kind!r}"], "TYPED_REFUSAL", {}

    if kind == "VALID_CONSTRUCTION":
        if reply.get("construction") is None:
            return ["VALID_CONSTRUCTION requires non-null construction object"], "TYPED_REFUSAL", {}
        errs, meta = verify_witnessed_construction(reply.get("construction"))
        terminal = "HOST_ACCEPTED" if not errs else "TYPED_REFUSAL"
        return errs, terminal, {"outcome_kind": kind, **meta}

    if kind == "VALID_COUNTERMODEL":
        if reply.get("countermodel") is None:
            return ["VALID_COUNTERMODEL requires non-null countermodel object"], "TYPED_REFUSAL", {}
        errs, meta = verify_countermodel(reply.get("countermodel"))
        terminal = "HOST_ACCEPTED" if not errs else "TYPED_REFUSAL"
        return errs, terminal, {"outcome_kind": kind, **meta}

    # IDENTIFIED_MISSING_TERM
    if reply.get("missing_term_residual") is None:
        return ["IDENTIFIED_MISSING_TERM requires non-null missing_term_residual object"], "TYPED_REFUSAL", {}
    errs, meta = verify_missing_term_residual(
        reply.get("missing_term_residual"),
        known_residuals=known_residuals,
    )
    if not errs:
        return [], "TYPED_RESIDUAL", {"outcome_kind": kind, **meta}
    if meta.get("is_new_result") is False:
        return errs, "DUPLICATE_RESIDUAL_NOT_NEW_RESULT", {"outcome_kind": kind, **meta}
    return errs, "TYPED_REFUSAL", {"outcome_kind": kind, **meta}


class ResidualLedger:
    """Append-only SHA-256 hash-chained ledger of seen missing-term residuals across prompts."""

    def __init__(self, path: Path) -> None:
        self.path = path

    def read_entries(self) -> list[dict[str, Any]]:
        if not self.path.exists():
            return []
        entries: list[dict[str, Any]] = []
        prev = "sha256:" + ("0" * 64)
        for line_no, raw in enumerate(self.path.read_text(encoding="utf-8").splitlines(), start=1):
            if not raw.strip():
                continue
            rec = json.loads(raw)
            if rec.get("prev_sha256") != prev:
                raise ValueError(f"ResidualLedger chain break at line {line_no}")
            expected_digest = sha256_bytes(canonical_json_bytes({"prev_sha256": prev, "payload": rec["payload"]}))
            if rec.get("entry_sha256") != expected_digest:
                raise ValueError(f"ResidualLedger tampered payload at line {line_no}")
            prev = expected_digest
            entries.append(rec)
        return entries

    def known_fingerprints(self) -> dict[str, dict[str, Any]]:
        """Map seen residual_fingerprint -> first recorded payload."""
        seen: dict[str, dict[str, Any]] = {}
        for rec in self.read_entries():
            p = rec.get("payload", {})
            fp = p.get("residual_fingerprint")
            if isinstance(fp, str) and fp not in seen:
                seen[fp] = dict(p)
        return seen

    def record_if_novel(
        self,
        *,
        run_name: str,
        prompt_digest: str,
        residual_payload: dict[str, Any],
    ) -> dict[str, Any]:
        """Record a validated missing-term residual if novel, or return duplicate marker without appending."""
        existing = self.known_fingerprints()
        fp = canonical_residual_fingerprint(
            str(residual_payload.get("target_claim", "")),
            str(residual_payload.get("missing_term_id", "")),
            str(residual_payload.get("obstruction_kind", "")),
        )
        if fp in existing:
            return {
                "recorded": False,
                "terminal": "DUPLICATE_RESIDUAL_NOT_NEW_RESULT",
                "residual_fingerprint": fp,
                "prior": existing[fp],
            }
        entries = self.read_entries()
        prev = entries[-1]["entry_sha256"] if entries else "sha256:" + ("0" * 64)
        payload = {
            "residual_fingerprint": fp,
            "run_name": run_name,
            "prompt_digest": prompt_digest,
            "target_claim": residual_payload["target_claim"],
            "missing_term_id": residual_payload["missing_term_id"],
            "obstruction_kind": residual_payload["obstruction_kind"],
        }
        entry_sha = sha256_bytes(canonical_json_bytes({"prev_sha256": prev, "payload": payload}))
        record = {"prev_sha256": prev, "payload": payload, "entry_sha256": entry_sha}
        self.path.parent.mkdir(parents=True, exist_ok=True)
        with self.path.open("a", encoding="utf-8") as f:
            f.write(json.dumps(record, sort_keys=True) + "\n")
        return {
            "recorded": True,
            "terminal": "TYPED_RESIDUAL",
            "residual_fingerprint": fp,
            "entry": record,
        }
