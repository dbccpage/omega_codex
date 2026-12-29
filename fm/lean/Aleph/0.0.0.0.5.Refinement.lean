import Aleph.«0.0.0.0.4.FiberObstruction»

/-!
# Aleph.Refinement — joint report

AuthorityEffect: None.

`Joint pi need` pairs the reported value with the demanded answer at each
case. It does not search for the answer, and it assigns no cost.

The old report and the demand both factor through `Joint`. A report through
which both factor also factors `Joint`. This universal property preserves
every pair distinguished by `Joint`.

On `Occasion`, `rho` is the joint report of `pi` and `keepCase`. It separates
the two occasions and supplies `keepCase`. The constant demand `sameToken`
factors through the original one-valued report.

The reading address `0.0.0.0.4` is not a parent, not a value of S(n), and not
a dimension.

Terms: `pi` and `need` are supplied. No cost order is used.
-/

set_option autoImplicit false

namespace Aleph.Refinement

universe u v w z

open Aleph.Report
open Aleph.Obstruction

/-- The report that keeps the old report and the demanded answer. -/
def Joint {X : Type u} {R : Type v} {Q : Type w} (pi : Report X R) (need : Demand X Q) : X → R × Q :=
  fun a => (pi a, need a)

/-- The old report and the demand both factor through `Joint`. -/
theorem joint_adequate {X : Type u} {R : Type v} {Q : Type w} (pi : Report X R) (need : Demand X Q) :
    (∃ p : R × Q → R, ∀ a, p (Joint pi need a) = pi a) ∧
      (∃ d : R × Q → Q, ∀ a, d (Joint pi need a) = need a) :=
  ⟨⟨Prod.fst, fun _ => rfl⟩, ⟨Prod.snd, fun _ => rfl⟩⟩

/-- Agreement of the joint report is agreement of both coordinates. -/
theorem joint_eq_iff {X : Type u} {R : Type v} {Q : Type w} (pi : Report X R) (need : Demand X Q)
    (a b : X) :
    Joint pi need a = Joint pi need b ↔ pi a = pi b ∧ need a = need b :=
  ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩,
   fun h => Prod.ext h.1 h.2⟩

/-- A report through which both coordinates factor also factors the joint report. -/
theorem joint_universal {X : Type u} {R : Type v} {Q : Type w} {R' : Type z}
    (pi : Report X R) (need : Demand X Q) (refined : X → R')
    (reportFactors : Factors refined pi) (needFactors : Factors refined need) :
    Factors refined (Joint pi need) := by
  obtain ⟨report, hr⟩ := reportFactors
  obtain ⟨answer, ha⟩ := needFactors
  exact ⟨fun r => (report r, answer r), fun a => Prod.ext (hr a) (ha a)⟩

/-- Every distinction of the joint report survives in each common refinement. -/
theorem joint_separation {X : Type u} {R : Type v} {Q : Type w} {R' : Type z}
    {pi : Report X R} {need : Demand X Q} {refined : X → R'}
    (reportFactors : Factors refined pi) (needFactors : Factors refined need)
    {a b : X} (different : Joint pi need a ≠ Joint pi need b) : refined a ≠ refined b := by
  obtain ⟨decode, agrees⟩ := joint_universal pi need refined reportFactors needFactors
  exact fun h => different ((agrees a).symm.trans ((congrArg decode h).trans (agrees b)))

/-- An adequate report preserves every distinction the demand requires. -/
theorem adequate_preserves {X : Type u} {R : Type v} {Q : Type w} (rho : Report X R) (need : Demand X Q)
    (d : R → Q) (hd : ∀ a, d (rho a) = need a) {a b : X}
    (hne : need a ≠ need b) : rho a ≠ rho b :=
  fun heq => hne ((hd a).symm.trans ((congrArg d heq).trans (hd b)))

/-- Any coordinate added to remove an obstruction must separate the obstructed pair. -/
theorem added_coordinate_must_separate {X : Type u} {R : Type v} {S : Type w} {Q : Type z}
    {pi : Report X R} {need : Demand X Q} {a b : X}
    (h : O pi need a b) (extra : X → S) (decoded : Factors (Joint pi extra) need) :
    extra a ≠ extra b := fun same =>
  O_blocks_factors (Joint pi extra) need ⟨Prod.ext h.1 same, h.2⟩ decoded

/-- Separation corollary of `joint_universal`: any report through which both
`pi` and `need` factor separates every pair `Joint pi need` separates. -/
theorem joint_least {X : Type u} {R : Type v} {Q : Type w} {R' : Type z} (pi : Report X R) (need : Demand X Q)
    (refined : X → R') (p : R' → R) (hp : ∀ a, p (refined a) = pi a)
    (d : R' → Q) (hd : ∀ a, d (refined a) = need a) {a b : X}
    (hne : Joint pi need a ≠ Joint pi need b) : refined a ≠ refined b :=
  let ⟨j, hj⟩ := joint_universal pi need refined ⟨p, hp⟩ ⟨d, hd⟩
  adequate_preserves refined (Joint pi need) j hj hne

/-- Factoring preorder reflexivity: every report factors itself via `id`. -/
theorem factors_refl {X : Type u} {R : Type v} (pi : Report X R) : Factors pi pi :=
  ⟨id, fun _ => rfl⟩

/-- Factoring preorder transitivity: decoders compose. -/
theorem factors_trans {X : Type u} {R : Type v} {S : Type w} {Q : Type z}
    {pi : Report X R} {sigma : Report X S} {need : Demand X Q}
    (h1 : Factors pi sigma) (h2 : Factors sigma need) : Factors pi need := by
  obtain ⟨d1, hd1⟩ := h1
  obtain ⟨d2, hd2⟩ := h2
  exact ⟨d2 ∘ d1, fun a => (congrArg d2 (hd1 a)).trans (hd2 a)⟩

/-- Exact categorical product universal property: the mediating map into `R × Q`
with specified projections `p : R' → R` and `d : R' → Q` is unique and satisfies
`j ∘ refined = Joint pi need`. -/
theorem joint_mediating_unique {X : Type u} {R : Type v} {Q : Type w} {R' : Type z}
    (pi : Report X R) (need : Demand X Q) (refined : X → R')
    (p : R' → R) (hp : ∀ a, p (refined a) = pi a)
    (d : R' → Q) (hd : ∀ a, d (refined a) = need a) :
    ∃ j : R' → R × Q,
      (∀ r, Prod.fst (j r) = p r) ∧
      (∀ r, Prod.snd (j r) = d r) ∧
      (∀ a, j (refined a) = Joint pi need a) ∧
      ∀ j' : R' → R × Q,
        (∀ r, Prod.fst (j' r) = p r) → (∀ r, Prod.snd (j' r) = d r) → j' = j := by
  refine ⟨fun r => (p r, d r), fun _ => rfl, fun _ => rfl,
    fun a => Prod.ext (hp a) (hd a), ?_⟩
  intro j' h1 h2
  funext r
  exact Prod.ext (h1 r) (h2 r)

/-- Partition-lattice meet: the kernel of `Joint pi need` is the intersection
of the kernels of `pi` and `need`. -/
theorem joint_kernel_iff_inter {X : Type u} {R : Type v} {Q : Type w}
    (pi : Report X R) (need : Demand X Q) (a b : X) :
    (ReportKernel (Joint pi need)).r a b ↔
      (ReportKernel pi).r a b ∧ (ReportKernel need).r a b :=
  joint_eq_iff pi need a b

/-- Joint report of the one-valued occasion report and the case-keeping demand. -/
def rho : Occasion → Aleph.Mark.Presentation × Occasion := Joint pi keepCase

theorem paired_separates : rho .alpha ≠ rho .omega :=
  fun h => cases_distinct (congrArg Prod.snd h)

theorem paired_factors : Factors rho keepCase :=
  (joint_adequate pi keepCase).2

/-- Both occasions require the mark token. -/
def sameToken : Demand Occasion Aleph.Mark.Presentation := fun _ => Aleph.Mark.token

/-- Under that constant demand, the one-valued report supplies the answer. -/
theorem constant_need_factors : Factors pi sameToken :=
  Report.constant_demand_decodes pi Aleph.Mark.token

#print axioms joint_adequate
#print axioms joint_eq_iff
#print axioms joint_universal
#print axioms joint_least
#print axioms joint_separation
#print axioms adequate_preserves
#print axioms added_coordinate_must_separate
#print axioms factors_refl
#print axioms factors_trans
#print axioms joint_mediating_unique
#print axioms joint_kernel_iff_inter
#print axioms paired_separates
#print axioms paired_factors
#print axioms constant_need_factors

end Aleph.Refinement
