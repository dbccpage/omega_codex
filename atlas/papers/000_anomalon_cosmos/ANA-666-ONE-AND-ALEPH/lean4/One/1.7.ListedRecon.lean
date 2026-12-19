import Init
import One.«1.0.Core»

set_option autoImplicit false

/-!
# One.Kernel.Listed — Choice-Free Listed Reconstruction & ReportBoundary Harvest

AuthorityEffect: None. GenesisEffect: None.

Absorbs `PreMssnListed` (`ListedHistorySummary.lean`) and the four non-duplicate
theorems from `Anomalon.ANA001.ReportBoundary` directly into `One.Kernel`:
- `recon`: first-match constructive decoder on any listed carrier with `DecidableEq R`.
- `listed_history_report_criterion`: `recon` succeeds on `xs` iff `FiberConstantOn xs pi need`.
- `recon_eq_none_iff`: off-image reports are refused with `none`.
- `o_blocks_recon`: any `One.Kernel.O` witness in `xs` blocks `recon`.
- `listed_factors_iff_fiberConstant`: on a completely listed carrier with a default `q₀ : Q`,
  `Factors pi need ↔ FiberConstant pi need` constructively (zero `Classical.choice`).
- `shadow_quotient_descent_iff_fiber_invariance` (delegates to `realized_fiber_decode_iff`).
- `shadow_coarsening_cannot_repair_collision` (delegates to `O_blocks_factors` + `postprocess_preserves_O`).
- `shadow_augmentation_must_separate_collision`.
- `shadow_derived_augmentation_cannot_repair_collision`.
-/

namespace One.Kernel

section Listed

variable {X R Q : Type}

/-- Demand `need` is constant on the fibers of `pi`, restricted to the listed carrier `xs`. -/
def FiberConstantOn (xs : List X) (pi : Report X R) (need : Demand X Q) : Prop :=
  ∀ a ∈ xs, ∀ b ∈ xs, pi a = pi b → need a = need b

instance [DecidableEq R] [DecidableEq Q] (xs : List X) (pi : Report X R) (need : Demand X Q) :
    Decidable (FiberConstantOn xs pi need) :=
  inferInstanceAs (Decidable (∀ a ∈ xs, ∀ b ∈ xs, pi a = pi b → need a = need b))

/-- First-match constructive decoder: returns the demand value of the first listed element
    whose report is `r`, or `none` when no listed element reports `r`. -/
def recon [DecidableEq R] (xs : List X) (pi : Report X R) (need : Demand X Q) (r : R) : Option Q :=
  (xs.find? (fun x => decide (pi x = r))).map need

/-- Report image subtype for image-restricted factorization. -/
def ReportImage (pi : Report X R) := { r : R // ∃ x, pi x = r }

/-! ## Private List Lemmas (Choice-Free) -/

private theorem find?_cons_true {p : X → Bool} {a : X} {t : List X} (ha : p a = true) :
    (a :: t).find? p = some a := by
  show (match p a with | true => some a | false => t.find? p) = some a
  rw [ha]

private theorem find?_cons_false {p : X → Bool} {a : X} {t : List X} (ha : p a = false) :
    (a :: t).find? p = t.find? p := by
  show (match p a with | true => some a | false => t.find? p) = t.find? p
  rw [ha]

private theorem find?_of_mem {p : X → Bool} :
    ∀ {xs : List X} {x : X}, x ∈ xs → p x = true →
      ∃ x₀, xs.find? p = some x₀ ∧ x₀ ∈ xs ∧ p x₀ = true
  | [], _, hmem, _ => absurd hmem List.not_mem_nil
  | a :: t, x, hmem, hp => by
    cases ha : p a with
    | true => exact ⟨a, find?_cons_true ha, List.mem_cons_self, ha⟩
    | false =>
      have hmem' : x ∈ t := by
        cases hmem with
        | head => exact absurd hp (by rw [ha]; exact Bool.false_ne_true)
        | tail _ ht => exact ht
      obtain ⟨x₀, hfind, hmem₀, hp₀⟩ := find?_of_mem hmem' hp
      refine ⟨x₀, ?_, List.mem_cons_of_mem a hmem₀, hp₀⟩
      rw [find?_cons_false ha]
      exact hfind

private theorem find?_eq_none_iff' {p : X → Bool} :
    ∀ {xs : List X}, xs.find? p = none ↔ ∀ x ∈ xs, p x = false
  | [] => ⟨fun _ _ hmem => absurd hmem List.not_mem_nil, fun _ => rfl⟩
  | a :: t => by
    constructor
    · intro hnone x hmem
      cases ha : p a with
      | true =>
        rw [find?_cons_true ha] at hnone
        exact nomatch hnone
      | false =>
        rw [find?_cons_false ha] at hnone
        cases hmem with
        | head => exact ha
        | tail _ hmem' => exact find?_eq_none_iff'.mp hnone x hmem'
    · intro hall
      have ha : p a = false := hall a List.mem_cons_self
      rw [find?_cons_false ha]
      exact find?_eq_none_iff'.mpr (fun x hmem => hall x (List.mem_cons_of_mem a hmem))

private theorem option_get_of_eq_some {α : Type} {o : Option α} {a : α}
    (e : o = some a) (hs : o.isSome = true) : o.get hs = a := by
  subst e
  rfl

/-! ## Core Reconstruction & Refusal Theorems -/

theorem recon_of_fiberConstant [DecidableEq R]
    (xs : List X) (pi : Report X R) (need : Demand X Q)
    (hc : FiberConstantOn xs pi need) :
    ∀ x ∈ xs, recon xs pi need (pi x) = some (need x) := by
  intro x hmem
  have hp : decide (pi x = pi x) = true := decide_eq_true rfl
  obtain ⟨x₀, hfind, hmem₀, hp₀⟩ :=
    find?_of_mem (p := fun y => decide (pi y = pi x)) hmem hp
  have heq : pi x₀ = pi x := of_decide_eq_true hp₀
  unfold recon
  rw [hfind]
  show some (need x₀) = some (need x)
  rw [hc x₀ hmem₀ x hmem heq]

theorem fiberConstant_of_recon [DecidableEq R]
    (xs : List X) (pi : Report X R) (need : Demand X Q)
    (hr : ∀ x ∈ xs, recon xs pi need (pi x) = some (need x)) :
    FiberConstantOn xs pi need := by
  intro a ha b hb heq
  have e1 := hr a ha
  have e2 := hr b hb
  rw [heq] at e1
  rw [e1] at e2
  exact Option.some.inj e2

theorem listed_history_report_criterion [DecidableEq R]
    (xs : List X) (pi : Report X R) (need : Demand X Q) :
    (∀ x ∈ xs, recon xs pi need (pi x) = some (need x)) ↔
      FiberConstantOn xs pi need :=
  ⟨fiberConstant_of_recon xs pi need, recon_of_fiberConstant xs pi need⟩

theorem recon_eq_none_iff [DecidableEq R]
    (xs : List X) (pi : Report X R) (need : Demand X Q) (r : R) :
    recon xs pi need r = none ↔ ∀ x ∈ xs, pi x ≠ r := by
  unfold recon
  constructor
  · intro hnone x hmem hr
    cases hfind : xs.find? (fun y => decide (pi y = r)) with
    | none =>
      have hall := find?_eq_none_iff'.mp hfind x hmem
      have : decide (pi x = r) = true := decide_eq_true hr
      rw [this] at hall
      exact Bool.noConfusion hall
    | some _ =>
      rw [hfind] at hnone
      exact nomatch hnone
  · intro hne
    have hnone : xs.find? (fun y => decide (pi y = r)) = none :=
      find?_eq_none_iff'.mpr (fun x hmem => decide_eq_false (hne x hmem))
    rw [hnone]
    rfl

theorem recon_unique [DecidableEq R]
    (xs : List X) (pi : Report X R) (need : Demand X Q)
    (f : R → Option Q) (hf : ∀ x ∈ xs, f (pi x) = some (need x)) :
    ∀ x ∈ xs, recon xs pi need (pi x) = f (pi x) := by
  intro x hmem
  have hp : decide (pi x = pi x) = true := decide_eq_true rfl
  obtain ⟨x₀, hfind, hmem₀, hp₀⟩ :=
    find?_of_mem (p := fun y => decide (pi y = pi x)) hmem hp
  have heq : pi x₀ = pi x := of_decide_eq_true hp₀
  unfold recon
  rw [hfind]
  show some (need x₀) = f (pi x)
  rw [← hf x₀ hmem₀, heq]

/-! ## Direct Bridges to `One.Kernel.{O, FiberConstant, Factors}` -/

theorem fiberConstantOn_of_fiberConstant
    (xs : List X) (pi : Report X R) (need : Demand X Q)
    (hc : FiberConstant pi need) :
    FiberConstantOn xs pi need :=
  fun a _ b _ heq => hc a b heq

theorem fiberConstant_iff_fiberConstantOn_complete
    (xs : List X) (pi : Report X R) (need : Demand X Q)
    (complete : ∀ x, x ∈ xs) :
    FiberConstant pi need ↔ FiberConstantOn xs pi need :=
  ⟨fiberConstantOn_of_fiberConstant xs pi need,
   fun hc a b heq => hc a (complete a) b (complete b) heq⟩

/-- Any `One.Kernel.O` witness inside `xs` blocks listed reconstruction. -/
theorem o_blocks_recon [DecidableEq R]
    (xs : List X) (pi : Report X R) (need : Demand X Q)
    {a b : X} (ha : a ∈ xs) (hb : b ∈ xs) (hO : O pi need a b) :
    ¬ ∀ x ∈ xs, recon xs pi need (pi x) = some (need x) :=
  fun hrec => hO.2 (fiberConstant_of_recon xs pi need hrec a ha b hb hO.1)

/-- Choice-free image factorization on a completely listed carrier. -/
theorem listed_factor_on_image [DecidableEq R]
    (xs : List X) (pi : Report X R) (need : Demand X Q)
    (complete : ∀ x, x ∈ xs) (hc : FiberConstant pi need) :
    ∃ factor : ReportImage pi → Q,
      ∀ x, factor ⟨pi x, ⟨x, rfl⟩⟩ = need x := by
  have hc' := fiberConstantOn_of_fiberConstant xs pi need hc
  have hsome : ∀ v : ReportImage pi, (recon xs pi need v.val).isSome = true := by
    intro v
    obtain ⟨x, hx⟩ := v.property
    rw [← hx, recon_of_fiberConstant xs pi need hc' x (complete x)]
    rfl
  refine ⟨fun v => (recon xs pi need v.val).get (hsome v), ?_⟩
  intro x
  exact option_get_of_eq_some
    (recon_of_fiberConstant xs pi need hc' x (complete x))
    (hsome ⟨pi x, ⟨x, rfl⟩⟩)

/-- Choice-free total `Factors pi need` on a completely listed carrier with a default `q₀ : Q`. -/
theorem listed_factors_of_fiberConstant [DecidableEq R]
    (xs : List X) (pi : Report X R) (need : Demand X Q)
    (complete : ∀ x, x ∈ xs) (q₀ : Q)
    (hc : FiberConstant pi need) :
    Factors pi need := by
  refine ⟨fun r => (recon xs pi need r).getD q₀, fun x => ?_⟩
  have hrec := recon_of_fiberConstant xs pi need
    (fiberConstantOn_of_fiberConstant xs pi need hc) x (complete x)
  dsimp only
  rw [hrec]
  rfl

/-- Constructive equivalence `Factors ↔ FiberConstant` on finite listed carriers. -/
theorem listed_factors_iff_fiberConstant [DecidableEq R]
    (xs : List X) (pi : Report X R) (need : Demand X Q)
    (complete : ∀ x, x ∈ xs) (q₀ : Q) :
    Factors pi need ↔ FiberConstant pi need :=
  ⟨fun ⟨d, hd⟩ a b hab => by rw [← hd a, ← hd b, hab],
   listed_factors_of_fiberConstant xs pi need complete q₀⟩

end Listed

/-! ## Harvested `Anomalon.ANA001.ReportBoundary` Theorems -/

section ReportBoundaryHarvest

universe u v w z

/-- Alias of `One.Kernel.RealizedFiber` matching the `ReportBoundary` naming. -/
abbrev ReportQuotient {X : Type u} {R : Type v} (pi : Report X R) :=
  RealizedFiber pi

/-- Canonical projection into `ReportQuotient pi`. -/
def reportClass {X : Type u} {R : Type v} (pi : Report X R) (x : X) : ReportQuotient pi :=
  Quotient.mk (ReportKernel pi) x

/-- Constructive descent to the report-equality quotient, without choosing representatives. -/
theorem shadow_quotient_descent_iff_fiber_invariance
    {Source : Type u} {Shadow : Type v} {Value : Type w}
    (shadow : Report Source Shadow) (value : Demand Source Value) :
    Factors (reportClass shadow) value ↔ FiberConstant shadow value :=
  realized_fiber_decode_iff shadow value

/-- Postcomposition cannot recover a distinction already lost by the fine report. -/
theorem shadow_coarsening_cannot_repair_collision
    {Source : Type u} {FineShadow : Type v} {CoarseShadow : Type z} {Value : Type w}
    (fineShadow : Report Source FineShadow) (coarsen : FineShadow → CoarseShadow)
    (value : Demand Source Value) (a b : Source)
    (hO : O fineShadow value a b) :
    ¬ Factors (fun source => coarsen (fineShadow source)) value :=
  O_blocks_factors (postprocess_preserves_O hO coarsen)

/-- Any successful extra coordinate in `Joint shadow extra` must separate a collision pair. -/
theorem shadow_augmentation_must_separate_collision
    {Source : Type u} {Shadow : Type v} {Extra : Type z} {Value : Type w}
    (shadow : Report Source Shadow) (extra : Report Source Extra)
    (value : Demand Source Value) (a b : Source)
    (hO : O shadow value a b)
    (decode : Shadow × Extra → Value)
    (hDecode : ∀ source : Source, decode (Joint shadow extra source) = value source) :
    extra a ≠ extra b := by
  intro hExtra
  exact hO.2 (by rw [← hDecode a, ← hDecode b, (joint_eq_iff shadow extra a b).mpr ⟨hO.1, hExtra⟩])

/-- An extra coordinate computed solely from the old report cannot repair its collision. -/
theorem shadow_derived_augmentation_cannot_repair_collision
    {Source : Type u} {Shadow : Type v} {Extra : Type z} {Value : Type w}
    (shadow : Report Source Shadow) (deriveExtra : Shadow → Extra)
    (value : Demand Source Value) (a b : Source)
    (hO : O shadow value a b) :
    ¬ Factors (Joint shadow (fun source => deriveExtra (shadow source))) value := by
  rintro ⟨decode, hDecode⟩
  exact shadow_augmentation_must_separate_collision
    shadow (fun source => deriveExtra (shadow source)) value a b hO decode hDecode
    (congrArg deriveExtra hO.1)

end ReportBoundaryHarvest

/-! ## Shared Apartness Interface (Harvested from `Anomalon.ANA001.Prelude`) -/

/-- Apartness interface. Downstream models prove its fields for their constructed carriers. -/
structure IsApart {X : Type} (r : X → X → Prop) : Prop where
  irrefl  : ∀ x, ¬ r x x
  symm    : ∀ x y, r x y → r y x
  cotrans : ∀ x y, r x y → ∀ z, r x z ∨ r z y

/-! ## General `(C, S)` Comparison, Sameness & Relational Obstruction (`SnKernel` §1–§2) -/

/-- Sameness predicate `S` applied to comparison `C a b`. -/
def Same {X V : Type}
    (C : X → X → V)
    (S : V → Prop)
    (a b : X) : Prop :=
  S (C a b)

/-- Witnessed non-sameness together with a diagonal sameness receipt yields `a ≠ b`. -/
theorem distinct_of_receipts
    {X V : Type}
    (C : X → X → V)
    (S : V → Prop)
    {a b : X}
    (self : Same C S a a)
    (apart : ¬ Same C S a b) :
    a ≠ b := by
  intro h
  cases h
  exact apart self

/-- Without a diagonal receipt `Same C S a a`, non-sameness alone does not force `a ≠ b`. -/
theorem apart_without_diagonal_no_distinct :
    ∃ (C : Unit → Unit → Unit) (S : Unit → Prop),
      ¬ Same C S () () ∧ (() : Unit) = () :=
  ⟨fun _ _ => (), fun _ => False, fun h => h, rfl⟩

/-- General `(C_R, S_R, C_Q, S_Q)` obstruction: what the report treats as the same,
    the demand treats as non-same. `One.Kernel.O` is the equality specialization. -/
def RelO {X R Q VR VQ : Type}
    (CR : R → R → VR) (SR : VR → Prop)
    (CQ : Q → Q → VQ) (SQ : VQ → Prop)
    (r : X → R) (q : X → Q) (a b : X) : Prop :=
  Same CR SR (r a) (r b) ∧ ¬ Same CQ SQ (q a) (q b)

/-- A witnessed `RelO` blocks any sameness-respecting descent `f : R → Q`
    with `∀ x, f (r x) = q x`. -/
theorem relO_blocks_respecting_factor
    {X R Q VR VQ : Type}
    {CR : R → R → VR} {SR : VR → Prop}
    {CQ : Q → Q → VQ} {SQ : VQ → Prop}
    {r : X → R} {q : X → Q} {a b : X}
    (hO : RelO CR SR CQ SQ r q a b)
    (f : R → Q)
    (hRespects : ∀ u v, Same CR SR u v → Same CQ SQ (f u) (f v)) :
    ¬ ∀ x, f (r x) = q x := by
  intro hFac
  apply hO.2
  rw [← hFac a, ← hFac b]
  exact hRespects (r a) (r b) hO.1

end One.Kernel

#print axioms One.Kernel.listed_history_report_criterion
#print axioms One.Kernel.recon_eq_none_iff
#print axioms One.Kernel.o_blocks_recon
#print axioms One.Kernel.listed_factor_on_image
#print axioms One.Kernel.listed_factors_iff_fiberConstant
#print axioms One.Kernel.shadow_quotient_descent_iff_fiber_invariance
#print axioms One.Kernel.shadow_coarsening_cannot_repair_collision
#print axioms One.Kernel.shadow_augmentation_must_separate_collision
#print axioms One.Kernel.shadow_derived_augmentation_cannot_repair_collision
#print axioms One.Kernel.distinct_of_receipts
#print axioms One.Kernel.apart_without_diagonal_no_distinct
#print axioms One.Kernel.relO_blocks_respecting_factor
