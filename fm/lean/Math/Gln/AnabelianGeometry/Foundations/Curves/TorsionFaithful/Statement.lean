import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TorsionFaithful.OverFiniteFieldClosure

namespace PadicSections
namespace G

open PadicSections.B

def autFixedField₂ {k F : Type} [Field k] [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F) (hs : e2OverK s) :
    IntermediateField k F where
  carrier := {y | s.σ y = y}
  mul_mem' {a b} ha hb := by simp only [Set.mem_ofPred_eq] at *; rw [map_mul, ha, hb]
  add_mem' {a b} ha hb := by simp only [Set.mem_ofPred_eq] at *; rw [map_add, ha, hb]
  algebraMap_mem' c := hs c
  inv_mem' a ha := by simp only [Set.mem_ofPred_eq] at *; rw [map_inv₀, ha]

def AutFixingManyPlacesEqId : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (g : ℤ),
    IsFunField k F → IsGenus k F g → ∀ s : ConstantPreservingAut₃ k F, e2OverK s →
    ∀ P : Finset (HPlace k F), 2 * g + 3 ≤ (P.card : ℤ) → (∀ V ∈ P, HPlace.push s V = V) →
      ∀ y : F, s.σ y = y

def AutPowerFixesManyPlaces : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (g : ℤ),
    V.IsAlgebraicOverFiniteField k → IsFunField k F → IsGenus k F g → ∀ s : ConstantPreservingAut₃ k F, e2OverK s →
    ∃ n : ℕ, 0 < n ∧ ∃ P : Finset (HPlace k F), 2 * g + 3 ≤ (P.card : ℤ) ∧
      ∀ V ∈ P, HPlace.push (e2PowK s n) V = V

def FiniteOrderFixedFieldIsFunctionField : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (r : ℕ),
    IsFunField k F → 0 < r → ∀ (s : ConstantPreservingAut₃ k F) (hs : e2OverK s),
      (∀ y : F, (e2PowK s r).σ y = y) →
      IsFunField k (autFixedField₂ s hs) ∧ ∃ g₀ : ℤ, IsGenus k (autFixedField₂ s hs) g₀

def GenusLeFixedFieldGenus : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (g g₀ : ℤ) (l r : ℕ),
    V.IsAlgebraicOverFiniteField k → IsFunField k F → IsGenus k F g → l.Prime → (l : k) ≠ 0 → r.Prime →
    ∀ (s : ConstantPreservingAut₃ k F) (hs : e2OverK s), e2PicTriv l s → (∀ y : F, (e2PowK s r).σ y = y) →
      IsFunField k (autFixedField₂ s hs) → IsGenus k (autFixedField₂ s hs) g₀ → g ≤ g₀

def HurwitzPrimeOrderAut : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (g g₀ : ℤ) (r : ℕ),
    IsFunField k F → IsGenus k F g → r.Prime →
    ∀ (s : ConstantPreservingAut₃ k F) (hs : e2OverK s), (∀ y : F, (e2PowK s r).σ y = y) → (∃ y : F, s.σ y ≠ y) →
      IsFunField k (autFixedField₂ s hs) → IsGenus k (autFixedField₂ s hs) g₀ → (r : ℤ) * (2 * g₀ - 2) ≤ 2 * g - 2

theorem autFiniteOrderOverFpBar_of_fixed_places (ha : AutFixingManyPlacesEqId) (hb : AutPowerFixesManyPlaces) : AutFiniteOrderOverFpBar := by
  intro k F _ _ _ _ g hk hff hg _ s hs
  obtain ⟨n, hn, P, hP, hfix⟩ := hb k F g hk hff hg s hs
  exact ⟨n, hn, ha k F g hff hg (e2PowK s n) (aut_pow_over_constants s hs n) P hP hfix⟩

theorem primeOrderAutTrivialOverFpBar_of_hurwitz (hc : GenusLeFixedFieldGenus) (hd : HurwitzPrimeOrderAut) (he : FiniteOrderFixedFieldIsFunctionField) : PrimeOrderTorsionTrivialAutOverFpBar := by
  intro k F _ _ _ _ g l r hk hff hg hg2 hl hlk hr s hs hpic hsr
  by_contra hne
  push Not at hne
  obtain ⟨hff0, g₀, hg0⟩ := he k F r hff hr.pos s hs hsr
  have h1 := hc k F g g₀ l r hk hff hg hl hlk hr s hs hpic hsr hff0 hg0
  have h2 := hd k F g g₀ r hff hg hr s hs hsr hne hff0 hg0
  have h3 : (2 : ℤ) ≤ r := by exact_mod_cast hr.two_le
  nlinarith

end G
end PadicSections
