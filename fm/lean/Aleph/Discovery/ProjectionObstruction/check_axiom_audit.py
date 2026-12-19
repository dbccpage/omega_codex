#!/usr/bin/env python3
"""Reproducible axiom audit for PO->Aleph staged canonical modules (Slice C).

Compiles the 7 staged modules in dependency order, then #print axioms for the
93 manifest theorems. Fails (exit 1) on sorryAx or any axiom outside
{propext, Classical.choice, Quot.sound}. No Mathlib, Lean core only.

Usage (in repo):  python3 check_axiom_audit.py --source-root fm/lean \
    --dep-lean-path fm/lean/.lake/build/lib/lean --out-dir /tmp/audit_c
Usage (staging):  --source-root <stage>/fm/lean --dep-lean-path <dir with Aleph/*.olean> ...
Dependency oleans must come from `lake build Aleph` on the exact tree for an
aggregate claim; assembled-closure oleans only support an assembled claim.
"""
import argparse, collections, hashlib, os, pathlib, re, subprocess, sys

MODULES = [  # dependency order; import name, source file under <source-root>/Aleph/
 ("Aleph.\u00ab0.4.1.11.0.MaximalGaugeEndpoint\u00bb", "0.4.1.11.0.MaximalGaugeEndpoint.lean"),
 ("Aleph.\u00ab0.4.1.12.1.PlanarRotationGauge\u00bb", "0.4.1.12.1.PlanarRotationGauge.lean"),
 ("Aleph.\u00ab0.4.1.12.2.CycleQuotient\u00bb", "0.4.1.12.2.CycleQuotient.lean"),
 ("Aleph.\u00ab0.4.1.6.0.SignedCoordinateGauge\u00bb", "0.4.1.6.0.SignedCoordinateGauge.lean"),
 ("Aleph.\u00ab0.2.3.1.8.FiberDescentClassifier\u00bb", "0.2.3.1.8.FiberDescentClassifier.lean"),
 ("Aleph.\u00ab0.4.1.13.11.CoveringHigherSynthesis\u00bb", "0.4.1.13.11.CoveringHigherSynthesis.lean"),
 ("Aleph.\u00ab0.4.2.11.0.ObserverDynamicsSeparation\u00bb", "0.4.2.11.0.ObserverDynamicsSeparation.lean"),
]
NAMES = ['Aleph.Discovery.FiberDescent.kernelLe_iff_fiberConstant', 'Aleph.Discovery.FiberDescent.kernelLe_iff_refines', 'Aleph.Discovery.FiberDescent.kernelLe_iff_realized_decode', 'Aleph.Discovery.FiberDescent.kernelLe_iff_subtype_decoder', 'Aleph.Discovery.FiberDescent.kernelLe_iff_recoverable', 'Aleph.Discovery.FiberDescent.ambient_factors_iff_kernelLe_and_nonempty', 'Aleph.Discovery.FiberDescent.descent_classifier', 'Aleph.Discovery.FiberDescent.findPartner_some', 'Aleph.Discovery.FiberDescent.findPartner_none', 'Aleph.Discovery.FiberDescent.findPartner_complete', 'Aleph.Discovery.FiberDescent.findObstruction_some', 'Aleph.Discovery.FiberDescent.findObstruction_none', 'Aleph.Discovery.FiberDescent.findObstruction_complete', 'Aleph.Discovery.FiberDescent.obstructionIn_eq_true_iff_findObstruction_some', 'Aleph.Discovery.FiberDescent.kernelLe_of_findObstruction_none_cover', 'Aleph.Discovery.FiberDescent.findObstruction_none_not_covering_countermodel', 'Aleph.Discovery.FiberDescent.findObstruction_singleton_none', 'Aleph.Discovery.FiberDescent.mistake_iff_O', 'Aleph.Discovery.FiberDescent.joint_admissible', 'Aleph.Discovery.FiberDescent.joint_coarsest_admissible', 'Aleph.Discovery.FiberDescent.admissible_iff_refines_joint', 'Aleph.Discovery.FiberDescent.joint_kernel_eq_of_kernelLe', 'Aleph.Discovery.FiberDescent.joint_strictly_finer_at_obstruction', 'Aleph.Discovery.FiberDescent.fiber_law_of_selected_comp_all_inner', 'Aleph.Discovery.FiberDescent.adequate_of_selected_comp_all_inner', 'Aleph.Discovery.FiberDescent.selected_comp_single_inner_not_enough_T2', 'Aleph.Discovery.FiberDescent.directed_not_obstruction_applied', 'Aleph.Discovery.FiberDescent.quotient_descent_iff_and_unique', 'Aleph.Discovery.FiberDescent.descent_unique_applied', 'Aleph.Discovery.FiberDescent.surjective_of_unique_descent', 'Aleph.Discovery.FiberDescent.induced_unique_on_image_applied', 'Aleph.CoveringHigher.pairwise_agree_glues', 'Aleph.CoveringHigher.finite_support_defect_criterion', 'Aleph.CoveringHigher.pairwise_satisfiable_not_joint', 'Aleph.CoveringHigher.cycle_family_local_green_global_red', 'Aleph.CoveringHigher.bell_local_green_global_red', 'Aleph.CoveringHigher.payload_green_curvature_red', 'Aleph.CoveringHigher.flatness_is_the_triple_condition', 'Aleph.CoveringHigher.cech_cocycle_without_generic_h2', 'Aleph.CoveringHigher.holonomy_exactness', 'Aleph.CoveringHigher.hollow_vs_filled_triangle', 'Aleph.CoveringHigher.coefficient_dependence_of_exactness', 'Aleph.CoveringHigher.context_graph_boundary_exactness', 'Aleph.CoveringHigher.cap_search_none_is_family_exact', 'Aleph.CoveringHigher.complementary_projection_dynamics', 'Aleph.CoveringHigher.noncommuting_idempotents', 'Aleph.CoveringHigher.retraction_defect_separation', 'Aleph.CoveringHigher.product_projector_dynamics', 'Aleph.CoveringHigher.zero_residual_is_not_demand_fidelity', 'Aleph.CoveringHigher.graded_square_fence', 'Aleph.ObserverDynamicsSeparation.no_decoder_of_collision', 'Aleph.ObserverDynamicsSeparation.scalar_sum_not_vector_demand', 'Aleph.ObserverDynamicsSeparation.sqNorm_not_vector_demand', 'Aleph.ObserverDynamicsSeparation.sqNorm_sign_blind', 'Aleph.ObserverDynamicsSeparation.quadratic_sign_blind', 'Aleph.ObserverDynamicsSeparation.quadratic_plus_linear_separates', 'Aleph.ObserverDynamicsSeparation.indefinite_isotropic_nonzero', 'Aleph.ObserverDynamicsSeparation.int_sq_eq_zero', 'Aleph.ObserverDynamicsSeparation.positive_form_faithful_at_zero', 'Aleph.ObserverDynamicsSeparation.abs_det_orientation_blind', 'Aleph.ObserverDynamicsSeparation.frame_coordinates_ambiguous', 'Aleph.ObserverDynamicsSeparation.population_shadow_coherence_blind', 'Aleph.ObserverDynamicsSeparation.static_adequate_dynamically_inadequate', 'Aleph.ObserverDynamicsSeparation.dynamical_adequate_of_report_preserving', 'Aleph.ObserverDynamicsSeparation.axisProj_idempotent', 'Aleph.ObserverDynamicsSeparation.zero_residual_not_fidelity', 'Aleph.ObserverDynamicsSeparation.leakage_grows_report_constant', 'Aleph.ObserverDynamicsSeparation.projAxis_idempotent', 'Aleph.ObserverDynamicsSeparation.projDiag_idempotent', 'Aleph.ObserverDynamicsSeparation.projections_do_not_commute', 'Aleph.ObserverDynamicsSeparation.adaptive_refinement_separates', 'Aleph.ObserverDynamicsSeparation.budget_exhaustion_not_impossibility', 'Aleph.ObserverDynamicsSeparation.replay_one_trajectory_not_universal', 'Aleph.ObserverDynamicsSeparation.asserted_certificate_not_authority', 'Aleph.ObserverDynamicsSeparation.checked_certificate_sound', 'Aleph.ObserverDynamicsSeparation.checked_certificate_rejects_violation', 'Aleph.ObserverDynamicsSeparation.checked_certificate_accepts_valid', 'Aleph.MaximalGaugeEndpoint.compat_comp', 'Aleph.MaximalGaugeEndpoint.compat_not_literal_unique', 'Aleph.MaximalGaugeEndpoint.compat_scale', 'Aleph.MaximalGaugeEndpoint.greatest_monoid_least_gauge_class', 'Aleph.MaximalGaugeEndpoint.maximal_admissible_not_greatest', 'Aleph.PlanarRotationGauge.l1Gauge2_quarterTurn_invariant', 'Aleph.PlanarRotationGauge.l1Gauge2_reflection_invariant', 'Aleph.PlanarRotationGauge.maxGauge2_quarterTurn_invariant', 'Aleph.PlanarRotationGauge.maxGauge2_reflection_invariant', 'Aleph.PlanarRotationGauge.quarterTurn_invariance_not_select', 'Aleph.CycleQuotient.empty_cycle_circulation_zero', 'Aleph.CycleQuotient.weighted_cycle_zero_weight_not_faithful', 'Aleph.CycleQuotient.weighted_quotient_faithful_needs_positive', 'Aleph.SignedCoordinateGauge.coordWeighted_basis', 'Aleph.SignedCoordinateGauge.coordWeighted_eq_zero_of_forall_zero', 'Aleph.SignedCoordinateGauge.coordWeighted_weights_unique']
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--source-root", required=True, help="dir containing Aleph/*.lean")
    ap.add_argument("--dep-lean-path", action="append", default=[],
                    help="dir containing Aleph/*.olean for imports (repeatable)")
    ap.add_argument("--lean", default="lean")
    ap.add_argument("--out-dir", required=True)
    a = ap.parse_args()
    src, out = pathlib.Path(a.source_root), pathlib.Path(a.out_dir)
    build = out / "build"; (build / "Aleph").mkdir(parents=True, exist_ok=True)
    # Merge dependency oleans into build/Aleph (symlinks): a single LEAN_PATH
    # root avoids first-root shadowing of the Aleph namespace.
    for dep in a.dep_lean_path:
        for o in pathlib.Path(dep).glob("Aleph/**/*.olean"):
            dst = build / o.relative_to(dep)
            dst.parent.mkdir(parents=True, exist_ok=True)
            if not dst.exists(): dst.symlink_to(o.resolve())
    lean_path = str(build)
    env = dict(os.environ, LEAN_PATH=lean_path)
    ver = subprocess.run([a.lean, "--version"], capture_output=True, text=True)
    hashes, log = {}, []
    for mod, fn in MODULES:
        p = src / "Aleph" / fn
        hashes[fn] = hashlib.sha256(p.read_bytes()).hexdigest()
        target = build / "Aleph" / (fn[:-5] + ".olean")
        if target.is_symlink(): target.unlink()  # never write through a dep symlink
        r = subprocess.run([a.lean, "-o", str(target), str(p)],
                           capture_output=True, text=True, env=env)
        log.append(f"compile {fn}: exit {r.returncode}")
        if r.returncode: print(r.stdout, r.stderr); print("\n".join(log)); return 1
    audit = out / "AuditC.lean"
    audit.write_text("\n".join([f"import {m}" for m, _ in MODULES] +
                               [f"#print axioms {n}" for n in NAMES]) + "\n")
    r = subprocess.run([a.lean, str(audit)], capture_output=True, text=True, env=env)
    (out / "AXIOM_AUDIT_C_raw.txt").write_text(r.stdout + r.stderr)
    if r.returncode: print(r.stdout, r.stderr); return 1
    # parse: 'Name' does not depend on any axioms | depends on axioms: [..] (may wrap)
    flat = re.sub(r"\s+", " ", r.stdout)
    found = re.findall(r"'([^']+)' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])", flat)
    seen = {n: (() if kind.startswith("does") else tuple(x.strip() for x in axs.split(",")))
            for n, kind, axs in found}
    missing = [n for n in NAMES if n not in seen]
    bad = {n: axs for n, axs in seen.items() if set(axs) - ALLOWED}
    counts = collections.Counter(seen.get(n, ("MISSING",)) for n in NAMES)
    receipt = ["# Axiom audit receipt — Slice C (PO→Aleph staged canonical modules)", "",
        f"- lean: `{ver.stdout.strip()}`",
        f"- source-root: `{a.source_root}`; dep-lean-path: `{a.dep_lean_path}`",
        "- scope: assembled closure of the 7 staged modules against supplied dependency oleans; "
        "NOT `lake build Aleph` on the exact tree (aggregate BLOCKED, no HEAD mirror in staging).",
        f"- manifest theorems: {len(NAMES)}; reported: {len(seen)}; missing: {missing}",
        f"- sorryAx / non-standard axioms: {bad if bad else 'none (0)'}",
        "- axiom-set counts: " + "; ".join(f"{'+'.join(k) if k else 'none'}: {v}" for k, v in sorted(counts.items())),
        "- compile log: " + "; ".join(log), "", "Source sha256:"]
    receipt += [f"- `{fn}` {h}" for fn, h in hashes.items()]
    receipt += ["", "Raw output: `AXIOM_AUDIT_C_raw.txt` (same directory as generated receipt).",
                "Reproduce: `python3 check_axiom_audit.py --source-root <fm/lean> "
                "--dep-lean-path <olean dir> --lean <lean 4.33.0> --out-dir <dir>`"]
    (out / "AXIOM_AUDIT_RECEIPT_C.md").write_text("\n".join(receipt) + "\n")
    print("\n".join(receipt))
    return 1 if (missing or bad) else 0

if __name__ == "__main__":
    sys.exit(main())
