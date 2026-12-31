/-
  ANA000000008 — Lean-core countermodel: local restrictions do not
  determine a global state (abstract logic countermodel ONLY).

  Status: KERNEL-CHECKED in this file for exactly one claim — the
  abstract statement that two restriction maps into trivial local
  types cannot distinguish two distinct global states. This is NOT a
  quantum model: it contains no Hilbert spaces, no amplitudes, no
  density operators. The quantum version of the claim is the Bell
  counterexample (Phi+ vs Phi-, identical marginals I/2), checked
  exactly over the rationals in
  ANA000000008-PYTHON-Finite-Toy-Checks.py (Check A), and its Lean
  formalization remains an UNCOMPILED obligation (see the repair
  note's obligations table).

  Provenance / repair: the fragment was supplied UNCOMPILED in the
  2026-12-27 update. As supplied, its final `decide` did NOT
  elaborate under Lean 4.35.0 core-only ("failed to synthesize
  Decidable (true ≠ false)"). The minimal repair replaces that one
  proof term with `fun h => Bool.noConfusion h`; the statement is
  unchanged. Compiled with Lean v4.35.0, core/Init only, no sorry,
  no axiom, no admit. `#print axioms` (kept at the end of this file)
  reports: does not depend on any axioms.
-/

structure RestrictionModel where
  Global : Type
  LocalE : Type
  LocalI : Type
  restrictE : Global → LocalE
  restrictI : Global → LocalI

def badModel : RestrictionModel where
  Global := Bool
  LocalE := Unit
  LocalI := Unit
  restrictE := fun _ => ()
  restrictI := fun _ => ()

theorem local_restrictions_do_not_determine_global :
    ∃ g₁ g₂ : badModel.Global,
      g₁ ≠ g₂ ∧
      badModel.restrictE g₁ = badModel.restrictE g₂ ∧
      badModel.restrictI g₁ = badModel.restrictI g₂ :=
  ⟨true, false, fun h => Bool.noConfusion h, rfl, rfl⟩

#print axioms local_restrictions_do_not_determine_global
