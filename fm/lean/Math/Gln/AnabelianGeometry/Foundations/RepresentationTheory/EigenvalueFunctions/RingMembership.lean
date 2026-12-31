import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.EigenvalueFunctions.RealizedFunctions

noncomputable section

namespace PadicSections
namespace G
namespace VirtualEigenvalueFunctions₂

open HR Polynomial Matrix

theorem support_add_mem_valuationSubring (PP : ValuationSubring Qb) (x y : UnitsGroupRing₂)
    (hx : ∀ z ∈ x.coeff.support, (z : Qb) ∈ PP) (hy : ∀ z ∈ y.coeff.support, (z : Qb) ∈ PP) :
    ∀ z ∈ (x + y).coeff.support, (z : Qb) ∈ PP := by
  classical
  intro z hz
  rw [MonoidAlgebra.coeff_add] at hz
  rcases Finset.mem_union.1 (Finsupp.support_add hz) with h | h
  exacts [hx z h, hy z h]

theorem support_mul_mem_valuationSubring (PP : ValuationSubring Qb) (x y : UnitsGroupRing₂)
    (hx : ∀ z ∈ x.coeff.support, (z : Qb) ∈ PP) (hy : ∀ z ∈ y.coeff.support, (z : Qb) ∈ PP) :
    ∀ z ∈ (x * y).coeff.support, (z : Qb) ∈ PP := by
  classical
  intro z hz
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.1 (MonoidAlgebra.support_coeff_mul_subset x y hz)
  rw [Units.val_mul]
  exact PP.mul_mem _ _ (hx a ha) (hy b hb)

theorem support_neg_mem_valuationSubring (PP : ValuationSubring Qb) (x : UnitsGroupRing₂)
    (hx : ∀ z ∈ x.coeff.support, (z : Qb) ∈ PP) :
    ∀ z ∈ (-x).coeff.support, (z : Qb) ∈ PP := by
  intro z hz
  rw [MonoidAlgebra.coeff_neg, Finsupp.support_neg] at hz
  exact hx z hz

theorem support_one_mem_valuationSubring (PP : ValuationSubring Qb) :
    ∀ z ∈ (1 : UnitsGroupRing₂).coeff.support, (z : Qb) ∈ PP := by
  intro z hz
  rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single] at hz
  have h := Finsupp.support_single_subset hz
  rw [Finset.mem_singleton] at h
  subst h
  exact PP.one_mem

theorem adjoin_rootsOfUnity_mono {N N' : ℕ} (h : N ∣ N') :
    IntermediateField.adjoin ℚ {z : Qb | z ^ N = 1} ≤
      IntermediateField.adjoin ℚ {z : Qb | z ^ N' = 1} := by
  apply IntermediateField.adjoin.mono (F := ℚ)
  intro z hz
  obtain ⟨k, rfl⟩ := h
  simp only [Set.mem_setOf_eq] at hz ⊢
  rw [pow_mul, hz, one_pow]

variable (l : ℕ) [Fact l.Prime] {H : Type} [Group H] [TopologicalSpace H]

theorem support_mem_and_sum_mem_cyclotomic (Dat : Set H) (Hs : Subgroup H) (io : Qb →+* PadicAlgCl l)
    (PP : ValuationSubring Qb) (f : SubgroupData Dat Hs → UnitsGroupRing₂) (hf : f ∈ VirtualEigenvalueFunctions l Dat Hs io PP) :
    (∀ h, ∀ y ∈ (f h).coeff.support, (y : Qb) ∈ PP) ∧
    ∃ N : ℕ, 1 ≤ N ∧ ∀ h, groupRingSumHom (f h) ∈ IntermediateField.adjoin ℚ {z : Qb | z ^ N = 1} := by
  unfold VirtualEigenvalueFunctions at hf
  exact hf.2

theorem mem_virtualEigenvalueFunctions_of_sum_mem_cyclotomic (Dat : Set H) (Hs : Subgroup H) (io : Qb →+* PadicAlgCl l)
    (PP : ValuationSubring Qb) (f g g' : SubgroupData Dat Hs → UnitsGroupRing₂) (hg : isRealisedByRep l Dat Hs io g)
    (hg' : isRealisedByRep l Dat Hs io g') (e : f = g - g')
    (hs : ∀ h, ∀ y ∈ (f h).coeff.support, (y : Qb) ∈ PP)
    (hc : ∃ N : ℕ, 1 ≤ N ∧ ∀ h, groupRingSumHom (f h) ∈ IntermediateField.adjoin ℚ {z : Qb | z ^ N = 1}) :
    f ∈ VirtualEigenvalueFunctions l Dat Hs io PP := by
  unfold VirtualEigenvalueFunctions
  refine ⟨?_, hs, hc⟩
  rw [e]
  exact exists_eigAt_pair_of_isRealisedByRep l Dat Hs io g g' hg hg'

end VirtualEigenvalueFunctions₂
end G
end PadicSections

end
