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
The Section 4 satisfaction condition is a FINITE ANALOG of the institution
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

/-! ## 2. Presentation transport and the satisfaction condition (recovered shape)

Owner-shape: `Aleph.«0.4.3.0.0.PresentationTransport»`, whose `Bij`,
`compare_sent`, `obstruction_transport`, `descent_transport` and
`one_sided_descent_fails` come from `WitnessedDifference.PresentationIdentity`
and `WitnessedDifference.UniversalImageDescent`. The bundled presentation is
reduced here to its comparison report; the statements are preserved. -/

namespace Orpni002.Recovered

/-- A two-sided bijection. Owner-shape: `Bij` of
`WitnessedDifference.PresentationIdentity` as used by
`Aleph.«0.4.3.0.0.PresentationTransport»`. -/
structure Bij (A : Type bA) (B : Type bB) where
  fwd : A → B
  bwd : B → A
  fwd_bwd : ∀ y, fwd (bwd y) = y
  bwd_fwd : ∀ x, bwd (fwd x) = x

/-- A bijection is injective in the forward direction. -/
theorem bij_fwd_injective {A : Type bA} {B : Type bB} (e : Bij A B) :
    Function.Injective e.fwd := by
  intro x y h
  have h' := congrArg e.bwd h
  rw [e.bwd_fwd x, e.bwd_fwd y] at h'
  exact h'

/-- A presentation of a carrier through a comparison report. Owner-shape:
`WitnessedDifference.PresentationIdentity.Pres` reduced to its comparison. -/
structure Presentation (X : Type u) (R : Type v) where
  delta : X → X → R

/-- The comparison report as a function on input pairs.
Owner: `Aleph.PresentationTransport.comparison`. -/
def comparison {X : Type u} {R : Type v} (p : Presentation X R) (pair : X × X) : R :=
  p.delta pair.1 pair.2

/-- A translation of presentations: a carrier bijection and a readout
bijection commuting with the comparison. Owner-shape: a witnessed
presentation path (`WPath`) reduced to its two bijections and
`delta_transport`. -/
structure Translation {X : Type u} {R : Type v} {X' : Type w} {R' : Type z}
    (p : Presentation X R) (p' : Presentation X' R') where
  carrier : Bij X X'
  readout : Bij R R'
  commutes : ∀ x y, p'.delta (carrier.fwd x) (carrier.fwd y)
      = readout.fwd (p.delta x y)

/-- Send an input pair through the carrier translation.
Owner: `Aleph.PresentationTransport.sendPair`. -/
def send {X : Type u} {R : Type v} {X' : Type w} {R' : Type z}
    (p : Presentation X R) (p' : Presentation X' R') (t : Translation p p')
    (pair : X × X) : X' × X' :=
  (t.carrier.fwd pair.1, t.carrier.fwd pair.2)

/-- Pull an input pair back through the carrier translation.
Owner: `Aleph.PresentationTransport.pullPair`. -/
def pull {X : Type u} {R : Type v} {X' : Type w} {R' : Type z}
    (p : Presentation X R) (p' : Presentation X' R') (t : Translation p p')
    (pair : X' × X') : X × X :=
  (t.carrier.bwd pair.1, t.carrier.bwd pair.2)

/-- Pull after send is the identity. Owner: `Aleph.PresentationTransport.pull_send`. -/
theorem pull_send {X : Type u} {R : Type v} {X' : Type w} {R' : Type z}
    (p : Presentation X R) (p' : Presentation X' R') (t : Translation p p')
    (pair : X × X) : pull p p' t (send p p' t pair) = pair :=
  Prod.ext (t.carrier.bwd_fwd _) (t.carrier.bwd_fwd _)

/-- Send after pull is the identity. Owner: `Aleph.PresentationTransport.send_pull`. -/
theorem send_pull {X : Type u} {R : Type v} {X' : Type w} {R' : Type z}
    (p : Presentation X R) (p' : Presentation X' R') (t : Translation p p')
    (pair : X' × X') : send p p' t (pull p p' t pair) = pair :=
  Prod.ext (t.carrier.fwd_bwd _) (t.carrier.fwd_bwd _)

/-- The comparison commutes with the translation.
Owner: `Aleph.PresentationTransport.compare_sent`. -/
theorem compare_sent {X : Type u} {R : Type v} {X' : Type w} {R' : Type z}
    (p : Presentation X R) (p' : Presentation X' R') (t : Translation p p')
    (pair : X × X) : comparison p' (send p p' t pair) = t.readout.fwd (comparison p pair) :=
  t.commutes pair.1 pair.2

/-- Satisfaction of a predicate on comparison results at a supplied pair. -/
def Sat {R : Type v} (phi : R → Prop) (result : R) : Prop := phi result

/-- BRIDGE (satisfaction condition, finite analog). Along a translation, the
translated sentence holds of the translated model exactly when the original
sentence holds of the original model:
`Mod(sigma)(M) |= Sen(sigma)(phi)  <=>  M |= phi`.
This is the transport of descent along a presentation isomorphism; owner:
`Aleph.PresentationTransport.descent_transport` (there stated for the
universal-image predicate `allAlong`; the pointwise form below is the same
computation through `compare_sent` and bijectivity). -/
theorem satisfaction_condition {X : Type u} {R : Type v} {X' : Type w} {R' : Type z}
    (p : Presentation X R) (p' : Presentation X' R') (t : Translation p p')
    (phi : R → Prop) (pair : X × X) :
    phi (t.readout.bwd (comparison p' (send p p' t pair))) ↔
      phi (comparison p pair) := by
  rw [compare_sent p p' t pair, t.readout.bwd_fwd]

/-- BRIDGE (obstruction transport). A witnessed obstruction transports along
a translation in both directions. Owner:
`Aleph.PresentationTransport.obstruction_transport`. -/
theorem obstruction_transport {X : Type u} {R : Type v} {X' : Type w} {R' : Type z}
    {Q : Type} (p : Presentation X R) (p' : Presentation X' R') (t : Translation p p')
    (need : X × X → Q) (a b : X × X) :
    O (comparison p') (fun pair => need (pull p p' t pair)) (send p p' t a) (send p p' t b) ↔
      O (comparison p) need a b := by
  constructor
  · rintro ⟨heq, hne⟩
    refine ⟨?_, ?_⟩
    · have h1 : t.readout.fwd (comparison p a) = t.readout.fwd (comparison p b) := by
        rw [← compare_sent p p' t a, ← compare_sent p p' t b]
        exact heq
      exact bij_fwd_injective t.readout h1
    · intro habs
      have hEq : (fun pair => need (pull p p' t pair)) (send p p' t a)
          = (fun pair => need (pull p p' t pair)) (send p p' t b) := by
        show need (pull p p' t (send p p' t a)) = need (pull p p' t (send p p' t b))
        rw [pull_send p p' t a, pull_send p p' t b]
        exact habs
      exact hne hEq
  · rintro ⟨heq, hne⟩
    refine ⟨?_, ?_⟩
    · calc comparison p' (send p p' t a)
          = t.readout.fwd (comparison p a) := compare_sent p p' t a
        _ = t.readout.fwd (comparison p b) := congrArg t.readout.fwd heq
        _ = comparison p' (send p p' t b) := (compare_sent p p' t b).symm
    · show need (pull p p' t (send p p' t a)) ≠ need (pull p p' t (send p p' t b))
      rw [pull_send p p' t a, pull_send p p' t b]
      exact hne

/-! ### Finite transport witness

A concrete presentation on `Bool` (comparison: equality of the two bits' first
coordinates) and the negation translation. The obstruction at the pair
`(true, false)/(false, true)` transports successfully to the moved pair
`(false, true)/(true, false)`. This is the forward direction of
`obstruction_transport` at an explicitly enumerated instance. -/

/-- The equality comparison presentation on `Bool`. -/
def boolEqPresentation : Presentation Bool Bool := ⟨fun x y => x == y⟩

/-- The identity bijection on a type. -/
def idBij (A : Type) : Bij A A := ⟨id, id, fun _ => rfl, fun _ => rfl⟩

/-- The negation bijection on `Bool`. -/
def notBij : Bij Bool Bool :=
  ⟨Bool.not, Bool.not, by intro y; cases y <;> rfl, by intro x; cases x <;> rfl⟩

/-- The negation translation commutes with the equality comparison. -/
def notTranslation : Translation boolEqPresentation boolEqPresentation :=
  ⟨notBij, idBij Bool, by intro x y; cases x <;> cases y <;> decide⟩

/-- The demanded reading: the first coordinate of the pair. -/
def firstBit (pair : Bool × Bool) : Int := if pair.1 then 1 else 0

/-- The obstruction before transport: both pairs report `false`, the demand
reads `1` and `0`. -/
theorem base_obstruction :
    O (comparison boolEqPresentation) firstBit (true, false) (false, true) :=
  ⟨by decide, by decide⟩

/-- Successful transport: the obstruction holds at the moved pair under the
pulled-back demand. -/
theorem transported_obstruction :
    O (comparison boolEqPresentation)
        (fun pair => firstBit (pull boolEqPresentation boolEqPresentation notTranslation pair))
        (send boolEqPresentation boolEqPresentation notTranslation (true, false))
        (send boolEqPresentation boolEqPresentation notTranslation (false, true)) :=
  (obstruction_transport boolEqPresentation boolEqPresentation notTranslation firstBit
    (true, false) (false, true)).mp base_obstruction

/-- Failed invariance under a non-invertible change of presentation: two
carriers with the same projection, whose swapped presentations differ. The
report does not determine the post-operation report, so no satisfaction
condition can be stated for the projection as a translation.
Owners: `Paper001Contextual.swap_not_descends`,
`Paper001Contextual.same_report_differs_after_swap`. -/
abbrev K2 := Bool × Bool

def proj (s : K2) : Bool := s.1

def swapK2 (s : K2) : K2 := (s.2, s.1)

theorem swap_not_descends :
    ¬ ∃ f : Bool → Bool, ∀ s : K2, proj (swapK2 s) = f (proj s) := by
  intro ⟨f, hf⟩
  have h1 : false = f false := hf (false, false)
  have h2 : true = f false := hf (false, true)
  rw [← h1] at h2
  exact Bool.false_ne_true h2.symm

theorem same_report_differs_after_swap :
    proj (false, false) = proj (false, true) ∧
      ¬ (proj (swapK2 (false, false)) = proj (swapK2 (false, true))) := by
  decide

end Orpni002.Recovered

/-! ## 3. Invariance with and without discrimination (recovered)

Owners: `Paper001Contextual.invariant_export_blind`,
`Paper001Contextual.noninvariant_first_token_separates`; the constant-map
counterexample is packaged as a bridge from `Aleph.Obstruction`. -/

namespace Orpni002.Recovered

/-- An invariant export carries every invariant verdict blindly: if the
export is constant along `g`, any downstream verdict composed with it is
constant along `g` too. Owner: `Paper001Contextual.invariant_export_blind`. -/
theorem invariant_export_blind {C X R : Type} (Exp : C → X) (Vbar : X → R) (g : C → C)
    (hExp : ∀ K, Exp (g K) = Exp K) (K : C) :
    Vbar (Exp (g K)) = Vbar (Exp K) := by
  rw [hExp]

/-- A non-invariant observable separates the relabeling orbit: changing the
presentation changes the reading. Owner:
`Paper001Contextual.noninvariant_first_token_separates`. -/
def relabel01 (n : Nat) : Nat :=
  if n = 0 then 1 else if n = 1 then 0 else n

def relabelCarrier (k : List Nat) : List Nat :=
  k.map relabel01

def firstIsZero (k : List Nat) : Bool :=
  match k with
  | [] => false
  | n :: _ => n == 0

theorem noninvariant_first_token_separates :
    ¬ (firstIsZero [0] = firstIsZero (relabelCarrier [0])) := by
  decide

end Orpni002.Recovered

namespace Orpni002.Bridge

open Orpni002.Recovered

/-- BRIDGE (invariance without discrimination is inadequate, S-02/D-3). The
constant report is invariant under every endomap of the carrier — repeatable
under every tested transformation — and yet it obstructs the case-keeping
demand: its kernel contains everything, so it keeps no distinction. This
packages `O_blocks_factors` with the trivial-invariance observation. -/
def constReport (X : Type) : X → Unit := fun _ => ()

theorem constant_report_invariant_yet_obstructing (τ : Occasion → Occasion) :
    (∀ a b : Occasion, constReport Occasion a = constReport Occasion b) ∧
      (∀ a : Occasion, constReport Occasion (τ a) = constReport Occasion a) ∧
      ¬ Factors (constReport Occasion) keepCase := by
  refine ⟨fun _ _ => rfl, fun _ => rfl, ?_⟩
  exact O_blocks_factors (constReport Occasion) keepCase
    (a := Occasion.alpha) (b := Occasion.omega) ⟨rfl, cases_distinct⟩

end Orpni002.Bridge

/-! ## 4. Local compatibility versus global coherence (recovered)

Owners: `WitnessedDifference.LocalCompatibility`
(`local_section_compatibility_necessary`,
`three_window_frustrated_parity_obstruction`),
`Paper001Contextual.internal_check_is_not_completeness`,
`Paper002Institutions.chainSat` pair locals versus joint emptiness. -/

namespace Orpni002.Recovered

/-- Necessary overlap condition for global section existence: if a global
assignment restricts to local sections `sA` on `A` and `sB` on `B`, then the
local sections agree on every vertex in `A ∩ B`. Owner:
`WitnessedDifference.LocalCompatibility.local_section_compatibility_necessary`. -/
theorem local_section_compatibility_necessary {V Val : Type}
    (inA inB : V → Prop) (sA sB : V → Val)
    (hglobal : ∃ g : V → Val, (∀ v, inA v → g v = sA v) ∧ (∀ v, inB v → g v = sB v)) :
    ∀ v, inA v → inB v → sA v = sB v := by
  rcases hglobal with ⟨g, hA, hB⟩
  intro v hvA hvB
  exact (hA v hvA).symm.trans (hB v hvB)

/-- Explicit 3-window parity frustration: three local windows, each
satisfiable and pairwise compatible on their shared vertex, with no global
assignment. Owner:
`WitnessedDifference.LocalCompatibility.three_window_frustrated_parity_obstruction`. -/
theorem three_window_frustrated_parity_obstruction :
    (∃ x0 x1 : Bool, x0 = x1 ∧ x1 = x1) ∧
    (∃ x1 x2 : Bool, x1 = x2 ∧ x2 = x2) ∧
    (∃ x2 x0 : Bool, x2 ≠ x0 ∧ x0 = x0) ∧
    ¬ (∃ x0 x1 x2 : Bool, x0 = x1 ∧ x1 = x2 ∧ x2 ≠ x0) := by
  refine ⟨⟨false, false, rfl, rfl⟩, ⟨false, false, rfl, rfl⟩, ⟨false, true, by decide, rfl⟩, ?_⟩
  rintro ⟨x0, x1, x2, h01, h12, h20⟩
  exact h20 (h12.symm.trans h01.symm)

/-- Local chain constraints of paper 002: each pair is satisfiable, the joint
chain is empty. Owners: `Paper002Institutions.pair01/pair02/pair12`,
`pair_locals`, `joint_chain_empty`, `chainSat`. -/
def chainSat (t0 t1 t2 : Bool) : Bool :=
  (t0 == t1) && (t1 == t2) && (t2 != t0)

theorem joint_chain_empty (t0 t1 t2 : Bool) : chainSat t0 t1 t2 = false := by
  cases t0 <;> cases t1 <;> cases t2 <;> rfl

def pair01 (t0 t1 t2 : Bool) : Bool := (t0 == t1) && (t1 == t2)
def pair02 (t0 t1 t2 : Bool) : Bool := (t0 == t1) && (t2 != t0)
def pair12 (t0 t1 t2 : Bool) : Bool := (t1 == t2) && (t2 != t0)

theorem pair_locals :
    pair01 false false false = true ∧
      pair02 false false true = true ∧
      pair12 false true true = true := by
  decide

/-- Local chain verification passes on a truncated history while the pinned
tip separates: a local check is not completeness. Owner:
`Paper001Contextual.internal_check_is_not_completeness` (with its
`verifyFrom`, `hh`, `ledger`, `tip`). -/
def verifyFrom (h : Nat → Nat → Nat) : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | prev, (payload, recorded) :: rest =>
      (recorded == h prev payload) && verifyFrom h recorded rest

def hh (prev payload : Nat) : Nat := 2 * prev + payload + 1

def ledger : List (Nat × Nat) := [(5, 6), (7, 20)]

/-- The chain tip. Owner: `Paper001Contextual.tip`. -/
def tip (genesis : Nat) : List (Nat × Nat) → Nat
  | [] => genesis
  | [e] => e.2
  | _ :: rest => tip genesis rest

def completeAgainst (h : Nat → Nat → Nat) (genesis pinned : Nat) (es : List (Nat × Nat)) : Bool :=
  verifyFrom h genesis es && (tip genesis es == pinned)

theorem internal_check_is_not_completeness :
    verifyFrom hh 0 ledger = true ∧
    verifyFrom hh 0 (ledger.take 1) = true ∧
    completeAgainst hh 0 20 ledger = true ∧
    completeAgainst hh 0 20 (ledger.take 1) = false := by
  decide

end Orpni002.Recovered

/-! ## 5. Institutions: satisfaction, refinement, and the fiber theorem (recovered)

Owners: `Aleph.«0.2.4.9.0.InstitutionRecovery»` (`relative_non_identification`,
`recoverable_iff_fiber_constant`, `side_recovery_iff`,
`joint_action_respects_each_constraint`), `Paper002Institutions`
(`collision_blocks`, `vote_count_inconsistent`, `opposed_actions_empty`,
`inAll`, `containsN`). -/

namespace Orpni002.Recovered

/-- If an admitted relation preserves an invariant, then no separating pair
is admitted: preservation plus separation blocks the relation. Owner:
`InstitutionalReasoning.relative_non_identification` (also
`Paper002Institutions.relative_non_identification`). -/
theorem relative_non_identification {P V : Type} (admitted : P → P → Prop) (J : P → V)
    (preserves : ∀ a b, admitted a b → J a = J b)
    (a b : P) (separates : J a ≠ J b) : ¬ admitted a b := by
  intro h
  exact separates (preserves a b h)

/-- Recoverability on the actual image is fiber constancy, choice-free.
Owner: `InstitutionalReasoning.recoverable_iff_fiber_constant` (with
`Image`, `compress`, `FiberConstant`, `Recoverable`). -/
def Image {X : Type u} {Y : Type v} (C : X → Y) :=
  Quot (fun x x' : X => C x = C x')

def compress {X : Type u} {Y : Type v} (C : X → Y) (x : X) : Image C :=
  Quot.mk _ x

def FiberConstant {X : Type u} {Y : Type v} {Z : Type w}
    (C : X → Y) (q : X → Z) : Prop :=
  ∀ x x', C x = C x' → q x = q x'

def Recoverable {X : Type u} {Y : Type v} {Z : Type w}
    (C : X → Y) (q : X → Z) : Prop :=
  ∃ d : Image C → Z, ∀ x, d (compress C x) = q x

theorem recoverable_iff_fiber_constant {X : Type u} {Y : Type v} {Z : Type w}
    (C : X → Y) (q : X → Z) : Recoverable C q ↔ FiberConstant C q := by
  constructor
  · rintro ⟨d, hd⟩ x x' h
    have he : compress C x = compress C x' := Quot.sound h
    exact (hd x).symm.trans ((congrArg d he).trans (hd x'))
  · intro h
    exact ⟨Quot.lift q h, fun _ => rfl⟩

/-- A side record refines exactly the fibers its values distinguish: joint
refinement of two observers. Owner:
`InstitutionalReasoning.side_recovery_iff`. -/
theorem side_recovery_iff {X : Type u} {Y : Type v} {Z : Type w} {S : Type z}
    (C : X → Y) (side : X → S) (q : X → Z) :
    Recoverable (fun x => (C x, side x)) q ↔
      ∀ x x', C x = C x' → side x = side x' → q x = q x' := by
  rw [recoverable_iff_fiber_constant]
  constructor
  · intro h x x' hc hs
    exact h x x' (Prod.ext hc hs)
  · intro h x x' he
    exact h x x' (congrArg Prod.fst he) (congrArg Prod.snd he)

/-- Intersection membership gives each constraint. Owner:
`InstitutionalReasoning.joint_action_respects_each_constraint` (the
sufficiency direction of the institutional fiber theorem). -/
theorem joint_action_respects_each_constraint {I : Type u} {A : Type v}
    (acceptable : I → A → Prop) (a : A) (joint : ∀ i, acceptable i a)
    (i : I) : acceptable i a :=
  joint i

/-- A stored decoder agreeing on a collision forces the queried answers to
agree. Owner: `Paper002Institutions.collision_blocks`. -/
theorem collision_blocks {Y Z : Type} (C : Nat -> Y) (q : Nat -> Z) (d : Y -> Z)
    (x x' : Nat) (same : C x = C x') (hx : d (C x) = q x) (hx' : d (C x') = q x') :
    q x = q x' := by
  rw [← hx, ← hx', same]

/-- Two stored rows with one key and different answers are inconsistent.
Owner: `Paper002Institutions.vote_count_inconsistent` (with
`findAnswer`, `consistent`). -/
def findAnswer : List (Nat × Nat) -> Nat -> Option Nat
  | [], _ => none
  | (y, z) :: rest, y' => if Nat.beq y y' then some z else findAnswer rest y'

def consistent : List (Nat × Nat) -> Bool
  | [] => true
  | (y, z) :: rest =>
      consistent rest &&
        match findAnswer rest y with
        | none => true
        | some z' => Nat.beq z z'

def voteRows : List (Nat × Nat) := [(2, 0), (2, 1)]

theorem vote_count_inconsistent : consistent voteRows = false := by
  decide

/-- Membership in every list: the shared-action test. Owner:
`Paper002Institutions.inAll` (with `containsN`). -/
def containsN : List Nat -> Nat -> Bool
  | [], _ => false
  | y :: ys, a => (y == a) || containsN ys a

def inAll : List (List Nat) -> Nat -> Bool
  | [], _ => true
  | s :: rest, a => containsN s a && inAll rest a

/-- A shared repair exists for one fiber and not for another; opposed
admitted actions share nothing. Owner:
`Paper002Institutions.shutdown_in_both`, `repair_not_shared`,
`opposed_actions_empty`. -/
theorem shared_and_opposed_actions :
    inAll [[0, 1], [0, 2]] 0 = true ∧
      inAll [[0, 1], [0, 2]] 1 = false ∧
      inAll [[0], [1]] 0 = false ∧ inAll [[0], [1]] 1 = false := by
  decide

end Orpni002.Recovered

/-! ## 6. Bridge: the institutional fiber theorem (E-01) and its finite witnesses -/

namespace Orpni002.Bridge

open Orpni002.Recovered

/-- BRIDGE (E-01, both directions). A compression `Q` admits a deterministic
policy that is permitted on every presentation exactly when every fiber of
`Q` has a common permitted action. Necessity is fiber reasoning; sufficiency
selects a member of each nonempty intersection (with `Classical.choice`; the
finite witnesses below are choice-free). This composes
`joint_action_respects_each_constraint` (sufficiency at a supplied member)
with the necessity half that the source paper states for finite fibers. -/
theorem fiber_policy_iff_common_action (P D Actions : Type)
    (Q : P → D) (A : P → Actions → Prop) :
    (∃ d : D → Actions, ∀ p, A p (d (Q p))) ↔
      (∀ d0 : D, ∃ a, ∀ p, Q p = d0 → A p a) := by
  constructor
  · rintro ⟨d, hd⟩ d0
    exact ⟨d d0, fun p hp => by
      have hv := hd p
      rw [congrArg d hp] at hv
      exact hv⟩
  · intro h
    refine ⟨fun d0 => Classical.choose (h d0), fun p => ?_⟩
    exact Classical.choose_spec (h (Q p)) p rfl

/-- BRIDGE (E-01 finite necessity witness). Two presentations in one fiber
with no common permitted action admit no policy. -/
def opposedA (p : Bool) (a : Nat) : Prop := if p then a = 1 else a = 0

theorem opposed_actions_no_policy :
    ¬ ∃ d : Unit → Nat, ∀ p : Bool, opposedA p (d ()) := by
  rintro ⟨d, hd⟩
  have h0 := hd false
  have h1 := hd true
  simp [opposedA] at h0 h1
  rw [h0] at h1
  exact absurd h1 (by decide)

/-- BRIDGE (E-01 finite sufficiency witness). One shared permitted action
yields a policy. -/
theorem shared_action_policy :
    ∃ d : Unit → Nat, ∀ p : Bool, (fun _ a => 0 < a ∧ a < 2) p (d ()) :=
  ⟨fun _ => 1, fun p => ⟨by decide, by decide⟩⟩

end Orpni002.Bridge

/-! ## 7. Finite executable witnesses -/

namespace Orpni002.Witness

open Orpni002.Recovered

/- Witness: successful transport of the obstruction. -/
#eval decide (comparison boolEqPresentation (true, false) = comparison boolEqPresentation (false, true))
#eval decide (firstBit (true, false) ≠ firstBit (false, true))
#eval decide (comparison boolEqPresentation (send boolEqPresentation boolEqPresentation
  notTranslation (true, false)) = false)

/- Witness: failed invariance under the projection-plus-swap change. -/
#eval decide (proj (false, false) = proj (false, true))
#eval decide (proj (swapK2 (false, false)) ≠ proj (swapK2 (false, true)))
#eval decide (firstIsZero [0] ≠ firstIsZero (relabelCarrier [0]))

/- Witness: local checks pass while the pinned tip separates. -/
#eval decide (verifyFrom hh 0 (ledger.take 1) = true)
#eval decide (completeAgainst hh 0 20 (ledger.take 1) = false)

/- Witness: local pair constraints satisfiable, joint chain empty. -/
#eval decide (pair01 false false false = true ∧ pair12 false true true = true)
#eval decide (chainSat false false false = false)

/- Witness: shared and opposed institutional actions. -/
#eval decide (inAll [[0], [1]] 0 = false)
#eval decide (inAll [[0, 1], [0, 2]] 0 = true)

end Orpni002.Witness

#print axioms Orpni002.Recovered.O_blocks_factors
#print axioms Orpni002.Recovered.realized_fiber_decode_iff
#print axioms Orpni002.Recovered.occasion_obstruction
#print axioms Orpni002.Recovered.descends_iff_fibre_constant
#print axioms Orpni002.Recovered.two_records_one_report
#print axioms Orpni002.Recovered.satisfaction_condition
#print axioms Orpni002.Recovered.obstruction_transport
#print axioms Orpni002.Recovered.transported_obstruction
#print axioms Orpni002.Recovered.swap_not_descends
#print axioms Orpni002.Recovered.same_report_differs_after_swap
#print axioms Orpni002.Recovered.invariant_export_blind
#print axioms Orpni002.Recovered.noninvariant_first_token_separates
#print axioms Orpni002.Recovered.local_section_compatibility_necessary
#print axioms Orpni002.Recovered.three_window_frustrated_parity_obstruction
#print axioms Orpni002.Recovered.internal_check_is_not_completeness
#print axioms Orpni002.Recovered.relative_non_identification
#print axioms Orpni002.Recovered.recoverable_iff_fiber_constant
#print axioms Orpni002.Recovered.side_recovery_iff
#print axioms Orpni002.Recovered.collision_blocks
#print axioms Orpni002.Recovered.vote_count_inconsistent
#print axioms Orpni002.Bridge.constant_report_invariant_yet_obstructing
#print axioms Orpni002.Bridge.fiber_policy_iff_common_action
#print axioms Orpni002.Bridge.opposed_actions_no_policy
#print axioms Orpni002.Bridge.shared_action_policy
