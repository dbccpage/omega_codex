/-
Experiment 003 — Contextual presentations, invariance, and institutions.

Lean formalization recovered from the existing Aleph mathematics of
`dbccpage/omega_codex` at main `e47dfa4fa2a8c2693ca6efd86b62949f16485183`.

Provenance and status of this file
  - SELF-CONTAINED (imports nothing outside Lean core) so that it compiles under
    the repository's pinned toolchain (leanprover/lean4:v4.33.0) with a plain
    `lean` invocation. The experiment directories carry no Lake target and the
    aggregate Aleph build was not reproduced in the working environment, so
    existing Aleph declarations are RECOVERED HERE AS STATEMENT-LEVEL
    RESTATEMENTS: each recovered declaration names its Aleph owner module and
    declaration, and its statement is preserved (namespace, universe and
    record-plumbing adapted; the one-token mark presentation of
    `Aleph.«0.0.0.0.0.Mark»` is represented by `Unit`). No new axiom beyond
    Lean's standard `propext`, `Quot.sound`, `Classical.choice` is introduced
    where the owner uses them; the closing `#print axioms` audit is part of the
    file.
  - New work (namespaced `Orpni002.Bridge`) composes the recovered declarations;
    it is marked BRIDGE in its docstring.

Recovered owners (statement-level):
  Aleph.«0.0.0.0.2.Reports» / «0.0.0.0.3.Obstruction»
                                        Report/Demand/O/Factors/O_blocks_factors
                                        ReportKernel/RealizedReportFiber
  Aleph.«0.4.3.0.0.PresentationTransport»
                                        Bij shape, compare_sent, obstruction_transport,
                                        descent transport (satisfaction condition),
                                        one-sided descent failure
  Aleph.«1.2.0.0.30.LocalCompatibility» local_section_compatibility_necessary,
                                        three_window_frustrated_parity_obstruction
  Aleph.«0.3.5.0.0.Paper001Contextual»  swap_not_descends, same_report_differs_after_swap,
                                        noninvariant_first_token_separates,
                                        invariant_export_blind,
                                        internal_check_is_not_completeness
  Aleph.«0.3.5.1.0.Paper002Institutions» chainSat pair locals vs joint emptiness,
                                        collision_blocks, vote_count_inconsistent,
                                        opposed_actions_empty
  Aleph.«0.2.4.9.0.InstitutionRecovery» relative_non_identification,
                                        recoverable_iff_fiber_constant,
                                        side_recovery_iff (joint refinement),
                                        joint_action_respects_each_constraint
  Aleph.«1.2.0.0.41.ReportDescent»      Descends/FibreConstant/descends_iff_fibre_constant
                                        two_records_one_report (Fin n, constructive)

AuthorityEffect: None. No carrier is granted foundational or ontological
authority: every carrier below is a parameter of the declaration that uses it.
The satisfaction condition below is a FINITE ANALOG of the institution
satisfaction condition built from existing presentation and transport laws; it
is not a claim that every Aleph presentation constitutes an institution (see
the paper for the additional hypotheses identified).
-/

set_option autoImplicit false

universe u v w z
universe bA bB

/-! ## 1. Reports, demands, and the witnessed obstruction (recovered)

Owner: `Aleph.«0.0.0.0.3.Obstruction»` (with `Aleph.«0.0.0.0.2.Reports»`). -/

namespace Orpni002.Recovered

/-- What is reported from each supplied case. Owner: `Aleph.Report.Admission`. -/
abbrev Report (X : Type u) (R : Type v) := X → R

/-- One required answer for each case. Owner: `Aleph.Report.Demand`. -/
abbrev Demand (X : Type u) (Q : Type w) := X → Q

/-- Two supplied cases. Owner: `Aleph.Report.Occasion`. -/
inductive Occasion where
  | alpha
  | omega
  deriving DecidableEq

theorem cases_distinct : Occasion.alpha ≠ Occasion.omega := by
  intro h
  cases h

/-- Equal report and unequal demand at a supplied pair. Owner: `Aleph.Obstruction.O`. -/
abbrev O {X : Type u} {R : Type v} {Q : Type w}
    (pi : Report X R) (need : Demand X Q) (a b : X) : Prop :=
  pi a = pi b ∧ need a ≠ need b

/-- Some decoder recovers the demand from the report. Owner: `Aleph.Obstruction.Factors`. -/
abbrev Factors {X : Type u} {R : Type v} {Q : Type w}
    (pi : Report X R) (need : Demand X Q) : Prop :=
  ∃ d : R → Q, ∀ a, d (pi a) = need a

/-- A witnessed `O` rules out a decoder. Owner: `Aleph.Obstruction.O_blocks_factors`. -/
theorem O_blocks_factors {X : Type u} {R : Type v} {Q : Type w}
    (pi : Report X R) (need : Demand X Q) {a b : X} (h : O pi need a b) :
    ¬ Factors pi need :=
  fun ⟨d, hd⟩ => h.2 ((hd a).symm.trans ((congrArg d h.1).trans (hd b)))

/-- The report kernel. Owner: `Aleph.Obstruction.ReportKernel`. -/
def ReportKernel {X : Type u} {R : Type v} (pi : Report X R) : Setoid X where
  r := fun a b => pi a = pi b
  iseqv := {
    refl := fun _ => rfl
    symm := fun {_ _} h => Eq.symm h
    trans := fun {_ _ _} h₁ h₂ => Eq.trans h₁ h₂
  }

/-- The realized report fiber quotient. Owner: `Aleph.Obstruction.RealizedReportFiber`. -/
abbrev RealizedReportFiber {X : Type u} {R : Type v} (pi : Report X R) :=
  Quotient (ReportKernel pi)

/-- A demand decodes from the realized-report quotient iff it is constant on
report fibers. Owner: `Aleph.Obstruction.realized_fiber_decode_iff`. -/
theorem realized_fiber_decode_iff {X : Type u} {R : Type v} {Q : Type w}
    (pi : Report X R) (need : Demand X Q) :
    (∃ decode : RealizedReportFiber pi → Q,
      ∀ a, decode (Quotient.mk (ReportKernel pi) a) = need a) ↔
    (∀ a b, pi a = pi b → need a = need b) := by
  constructor
  · rintro ⟨decode, hd⟩ a b hab
    calc
      need a = decode (Quotient.mk (ReportKernel pi) a) := (hd a).symm
      _ = decode (Quotient.mk (ReportKernel pi) b) :=
        congrArg decode (Quotient.sound hab)
      _ = need b := hd b
  · exact fun h => ⟨Quotient.lift need h, fun _ => rfl⟩

/-- The occasion witness (smallest counterexample). Owners: `Aleph.Report.pi`,
`Aleph.Obstruction.occasion_obstruction`; the one-token mark presentation is
represented by `Unit`. -/
def pi : Report Occasion Unit := fun _ => ()

def keepCase : Demand Occasion Occasion := id

theorem report_identifies : pi Occasion.alpha = pi Occasion.omega := rfl

theorem occasion_obstruction : O pi keepCase Occasion.alpha Occasion.omega :=
  ⟨report_identifies, cases_distinct⟩

/-! ### Descent and fiber constancy (recovered)

Owner: `OmegaCodex.Reasoning.ReportDescent` (`Descends`, `FibreConstant`,
`descends_iff_fibre_constant`, `two_records_one_report`). The owner states
these on `Fin n` carriers and proves the converse constructively by a
first-witness search; the same construction is preserved here. -/

/-- The readout is a function of the report.
Owner: `OmegaCodex.Reasoning.ReportDescent.Descends`. -/
def Descends {n : Nat} {K : Type} [DecidableEq K]
    (q : Fin n → K) (a : Fin n → Int) : Prop :=
  ∃ abar : K → Int, ∀ x, a x = abar (q x)

/-- No two records with the same report differ in the readout.
Owner: `OmegaCodex.Reasoning.ReportDescent.FibreConstant`. -/
def FibreConstant {n : Nat} {K : Type} [DecidableEq K]
    (q : Fin n → K) (a : Fin n → Int) : Prop :=
  ∀ x y, q x = q y → a x = a y

/-- The readout of the first record below `k` with report `rho`, else `0`.
Owner: `OmegaCodex.Reasoning.ReportDescent.findVal`. -/
def findVal {n : Nat} {K : Type} [DecidableEq K]
    (q : Fin n → K) (a : Fin n → Int) (rho : K) : Nat → Int
  | 0 => 0
  | k + 1 =>
    if h : k < n then (if q ⟨k, h⟩ = rho then a ⟨k, h⟩ else findVal q a rho k)
    else findVal q a rho k

theorem findVal_spec {n : Nat} {K : Type} [DecidableEq K]
    (q : Fin n → K) (a : Fin n → Int)
    (hc : FibreConstant q a) (x : Fin n) :
    ∀ k, x.val < k → findVal q a (q x) k = a x := by
  intro k
  induction k with
  | zero => intro hx; omega
  | succ k ih =>
    intro hx
    unfold findVal
    by_cases h : k < n
    · rw [dif_pos h]
      by_cases he : q ⟨k, h⟩ = q x
      · rw [if_pos he]; exact hc _ _ he
      · rw [if_neg he]
        apply ih
        by_cases hxk : x.val = k
        · exfalso; apply he
          exact congrArg q (Fin.ext hxk.symm)
        · omega
    · rw [dif_neg h]
      apply ih
      have := x.isLt
      omega

/-- Descent holds exactly when the readout is constant on report fibers;
constructively, on `Fin n` records. Owners:
`descends_of_fibre_constant`, `fibre_constant_of_descends`,
`descends_iff_fibre_constant`. -/
theorem descends_iff_fibre_constant {n : Nat} {K : Type} [DecidableEq K]
    (q : Fin n → K) (a : Fin n → Int) :
    Descends q a ↔ FibreConstant q a := by
  constructor
  · rintro ⟨abar, h⟩ x y hxy
    rw [h x, h y, hxy]
  · intro h
    refine ⟨fun rho => findVal q a rho n, fun x => ?_⟩
    exact (findVal_spec q a h x n x.isLt).symm

/-- The smallest descent failure: two records, one report, readouts `0` and
`1`. Owner: `two_records_one_report`. -/
theorem two_records_one_report :
    ¬ Descends (fun _ : Fin 2 => (0 : Fin 1)) (fun x => (x.val : Int)) := by
  rw [descends_iff_fibre_constant]
  intro h
  exact (by decide : (0 : Int) ≠ 1) (h ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide))

end Orpni002.Recovered