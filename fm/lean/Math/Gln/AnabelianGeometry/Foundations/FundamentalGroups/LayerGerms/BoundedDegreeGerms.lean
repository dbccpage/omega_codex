import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.Defs
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.BoundedDegreeSubfield

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

variable {U : Ultrafilter ℕ} {Om : ℕ → Type} [∀ i, Field (Om i)]

def boundedDegreeGermSet (P : ∀ i, Om i → Prop) (dg : ∀ i, Om i → ℕ) : Set (UP U Om) :=
  {x | ∃ w : ∀ i, Om i, (∀ᶠ i in (U : Filter ℕ), P i (w i)) ∧
    (∃ C : ℕ, ∀ᶠ i in (U : Filter ℕ), dg i (w i) ≤ C) ∧ x = mk U w}

def eventuallySubadditiveSubfields (U : Ultrafilter ℕ) (P : ∀ i, Om i → Prop) (dg : ∀ i, Om i → ℕ) : Prop :=
  ∀ᶠ i in (U : Filter ℕ), P i 0 ∧ P i 1 ∧ dg i 0 = 0 ∧ dg i 1 = 0 ∧
    ∀ a b, P i a → P i b → P i (a + b) ∧ P i (a * b) ∧ P i (-a) ∧ P i a⁻¹ ∧
      dg i (a + b) ≤ dg i a + dg i b ∧ dg i (a * b) ≤ dg i a + dg i b ∧
      dg i (-a) ≤ dg i a ∧ dg i a⁻¹ ≤ dg i a

def boundedDegreeGermSubfield (P : ∀ i, Om i → Prop) (dg : ∀ i, Om i → ℕ) (h : eventuallySubadditiveSubfields U P dg) : Subfield (UP U Om) where
  carrier := boundedDegreeGermSet (U := U) P dg
  mul_mem' := by
    rintro _ _ ⟨w, hw, ⟨C, hC⟩, rfl⟩ ⟨v, hv, ⟨D, hD⟩, rfl⟩
    refine ⟨w * v, ?_, ⟨C + D, ?_⟩, (map_mul _ _ _).symm⟩
    · filter_upwards [h, hw, hv] with i hi h1 h2
      exact (hi.2.2.2.2 _ _ h1 h2).2.1
    · filter_upwards [h, hw, hv, hC, hD] with i hi h1 h2 h3 h4
      exact ((hi.2.2.2.2 _ _ h1 h2).2.2.2.2.2.1).trans (Nat.add_le_add h3 h4)
  one_mem' := ⟨1, by filter_upwards [h] with i hi; exact hi.2.1, ⟨0, by
    filter_upwards [h] with i hi; exact hi.2.2.2.1.le⟩, (map_one _).symm⟩
  add_mem' := by
    rintro _ _ ⟨w, hw, ⟨C, hC⟩, rfl⟩ ⟨v, hv, ⟨D, hD⟩, rfl⟩
    refine ⟨w + v, ?_, ⟨C + D, ?_⟩, (map_add _ _ _).symm⟩
    · filter_upwards [h, hw, hv] with i hi h1 h2
      exact (hi.2.2.2.2 _ _ h1 h2).1
    · filter_upwards [h, hw, hv, hC, hD] with i hi h1 h2 h3 h4
      exact ((hi.2.2.2.2 _ _ h1 h2).2.2.2.2.1).trans (Nat.add_le_add h3 h4)
  zero_mem' := ⟨0, by filter_upwards [h] with i hi; exact hi.1, ⟨0, by
    filter_upwards [h] with i hi; exact hi.2.2.1.le⟩, (map_zero _).symm⟩
  neg_mem' := by
    rintro _ ⟨w, hw, ⟨C, hC⟩, rfl⟩
    refine ⟨-w, ?_, ⟨C, ?_⟩, (map_neg _ _).symm⟩
    · filter_upwards [h, hw] with i hi h1
      exact (hi.2.2.2.2 _ _ h1 h1).2.2.1
    · filter_upwards [h, hw, hC] with i hi h1 h3
      exact ((hi.2.2.2.2 _ _ h1 h1).2.2.2.2.2.2.1).trans h3
  inv_mem' := by
    rintro _ ⟨w, hw, ⟨C, hC⟩, rfl⟩
    refine ⟨fun i => (w i)⁻¹, ?_, ⟨C, ?_⟩, ultraproduct_inv_mk (L := Om) w⟩
    · filter_upwards [h, hw] with i hi h1
      exact (hi.2.2.2.2 _ _ h1 h1).2.2.2.1
    · filter_upwards [h, hw, hC] with i hi h1 h3
      exact ((hi.2.2.2.2 _ _ h1 h1).2.2.2.2.2.2.2).trans h3

theorem coe_boundedDegreeGermSubfield (P : ∀ i, Om i → Prop) (dg : ∀ i, Om i → ℕ) (h : eventuallySubadditiveSubfields U P dg) :
    ((boundedDegreeGermSubfield P dg h : Subfield (UP U Om)) : Set (UP U Om)) = boundedDegreeGermSet (U := U) P dg := rfl

theorem exists_eventually_eq_const_of_eventually_le {f : ℕ → ℕ} : ∀ {N : ℕ}, (∀ᶠ i in (U : Filter ℕ), f i ≤ N) →
    ∃ d, ∀ᶠ i in (U : Filter ℕ), f i = d
  | 0, h => ⟨0, by filter_upwards [h] with i hi; omega⟩
  | N + 1, h => by
    have h' : ∀ᶠ i in (U : Filter ℕ), f i ≤ N ∨ f i = N + 1 := by
      filter_upwards [h] with i hi; omega
    rcases (Ultrafilter.eventually_or).1 h' with h1 | h1
    · exact exists_eventually_eq_const_of_eventually_le h1
    · exact ⟨N + 1, h1⟩

variable {A : ℕ → Type} [∀ i, Field (A i)]

def ultraproductMapRingHom (U : Ultrafilter ℕ) (f : ∀ i, Om i →+* A i) : UP U Om →+* UP U A :=
  Ideal.quotientMap (eventuallyZeroIdeal U A) (RingHom.pi fun i => (f i).comp (Pi.evalRingHom Om i)) (by
    intro w hw
    show ∀ᶠ i in (U : Filter ℕ), (RingHom.pi fun i => (f i).comp (Pi.evalRingHom Om i)) w i = 0
    have hw' : ∀ᶠ i in (U : Filter ℕ), w i = 0 := hw
    filter_upwards [hw'] with i hi
    show f i (w i) = 0
    rw [hi, map_zero])

theorem ultraproductMapRingHom_mk (f : ∀ i, Om i →+* A i) (w : ∀ i, Om i) :
    ultraproductMapRingHom U f (mk U w) = mk U (fun i => f i (w i)) := rfl

end UltralimitFunctionField
end G
end PadicSections
