import WitnessedDifference.ActivationScore

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/CompatibilityProbe.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-! Scoped audit fixture, not a constructed real host or a registered DER node.
Run explicitly with `lake env lean` (see README.md). No new global axiom. -/
namespace F2RealHostAudit
open Lean.Grind Std WitnessedDifference.LocalCalculus
open WitnessedDifference.ActivationScore
universe u
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [DecidableLE R]
set_option linter.unusedSectionVars false
attribute [local instance] Semiring.natCast Ring.intCast

/-- Nearby-point formulation using the same magnitude and field operations. -/
def PointDeriv (f : R → R) (a v : R) : Prop :=
  ∀ e, 0 < e → ∃ d, 0 < d ∧ ∀ x, x ≠ a → mag (x-a) < d →
    mag ((f x-f a)/(x-a)-v) < e

/-- Changing variables x=a+h preserves the full, two-sided punctured definition. -/
theorem point_iff_increment (f : R → R) (a v : R) :
    PointDeriv f a v ↔ HasDerivAt f a v := by
  constructor
  · intro hp e he
    obtain ⟨d,hd,hh⟩ := hp e he
    refine ⟨d,hd,fun h hn hb => ?_⟩
    have eqh : a+h-a=h := by rw [AddCommMonoid.add_comm a h, AddCommGroup.add_sub_cancel]
    have ne : a+h ≠ a := by
      intro eq
      have : h=0 := by simpa only [eqh, AddCommGroup.sub_self] using congrArg (fun x => x-a) eq
      exact hn this
    simpa only [eqh] using hh (a+h) ne (by simpa only [eqh] using hb)
  · intro hp e he
    obtain ⟨d,hd,hh⟩ := hp e he
    refine ⟨d,hd,fun x hn hb => ?_⟩
    have eqx : a+(x-a)=x := by rw [AddCommMonoid.add_comm, AddCommGroup.sub_add_cancel]
    have ne : x-a ≠ 0 := by
      intro eq
      exact hn (AddCommGroup.sub_eq_zero_iff.mp eq)
    simpa only [eqx] using hh (x-a) ne hb

/-- Same relative [0,1] maximum in increment coordinates; includes h=0. -/
def IncrementUnitMax (f : R → R) (a : R) : Prop :=
  ∃ r, 0 < r ∧ ∀ h, 0 ≤ a+h → a+h ≤ 1 → mag h < r → f (a+h) ≤ f a

theorem max_iff_increment (f : R → R) (a : R) :
    UnitLocalMax f a ↔ IncrementUnitMax f a := by
  constructor
  · rintro ⟨r,hr,hh⟩
    refine ⟨r,hr,fun h hl hu hb => ?_⟩
    have eqh : a+h-a=h := by rw [AddCommMonoid.add_comm a h, AddCommGroup.add_sub_cancel]
    exact hh (a+h) hl hu (by simpa only [eqh] using hb)
  · rintro ⟨r,hr,hh⟩
    refine ⟨r,hr,fun x hl hu hb => ?_⟩
    have eqx : a+(x-a)=x := by rw [AddCommMonoid.add_comm, AddCommGroup.sub_add_cancel]
    simpa only [eqx] using hh (x-a)
      (by simpa only [eqx] using hl) (by simpa only [eqx] using hu) hb

/-- Obligations for native host predicates on this SAME carrier and operations.
These fields are premises, not discharged real-number compatibility proofs. -/
structure Adapter (NativeDeriv : (R → R) → R → R → Prop)
    (NativeUnitMax : (R → R) → R → Prop) : Prop where
  derivative_iff : ∀ f a v, NativeDeriv f a v ↔ HasDerivAt f a v
  maximum_iff : ∀ f a, NativeUnitMax f a ↔ UnitLocalMax f a

theorem native_product_rule {ND : (R → R) → R → R → Prop}
    {NM : (R → R) → R → Prop} (bridge : Adapter ND NM)
    {C D : R → R} {a c d : R} (hC : ND C a c) (hD : ND D a d) :
    ND (score C D) a (slope C D a c d) :=
  (bridge.derivative_iff _ _ _).mpr (activation_derivative
    ((bridge.derivative_iff _ _ _).mp hC) ((bridge.derivative_iff _ _ _).mp hD))

theorem native_interior_condition {ND : (R → R) → R → R → Prop}
    {NM : (R → R) → R → Prop} (bridge : Adapter ND NM)
    {C D : R → R} {a c d : R} (ha : 0 < a) (ha1 : a < 1)
    (hC : ND C a c) (hD : ND D a d) (hm : NM (score C D) a) :
    c*(1-D a)=C a*d :=
  activation_interior_condition ha ha1 ((bridge.derivative_iff _ _ _).mp hC)
    ((bridge.derivative_iff _ _ _).mp hD) ((bridge.maximum_iff _ _).mp hm)

theorem coordinateAdapter : Adapter (PointDeriv (R := R)) (IncrementUnitMax (R := R)) :=
  ⟨point_iff_increment, fun f a => (max_iff_increment f a).symm⟩

-- Positive inhabited control: the full interface exists on Q, not on constructed reals.
open WitnessedDifference.FiniteHermitianization
example : Field Q := inferInstance
example : LawfulOrderLT Q := inferInstance
example : IsLinearOrder Q := inferInstance
example : OrderedRing Q := inferInstance
example : DecidableLE Q := inferInstance
example : Adapter (PointDeriv (R := Q)) (IncrementUnitMax (R := Q)) := coordinateAdapter

#print axioms point_iff_increment
#print axioms max_iff_increment
#print axioms native_product_rule
#print axioms native_interior_condition
#print axioms coordinateAdapter
end F2RealHostAudit
