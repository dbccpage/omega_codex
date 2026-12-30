import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueNorm.EmbeddingFrobeniusPower
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerInstance.ValuationStabiliser
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.FixedField

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace ResidueFrobeniusPowers

variable {K : Type} [Field K]

theorem res_eq_iff (w : ValuationSubring (HE.Cl K)) (x y : w) :
    IsLocalRing.residue w x = IsLocalRing.residue w y ↔ w.valuation ((x : HE.Cl K) - y) < 1 := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  rfl

theorem frPow' {p : ℕ} (w0 : ValuationSubring (HE.Cl K)) (d : ℕ) (F : HE.GK K) (hF : HE.Fr p F w0 d)
    (i : ℕ) : (∀ c, (F ^ i) c ∈ w0 ↔ c ∈ w0) ∧
      ∀ c ∈ w0, w0.valuation ((F ^ i) c - c ^ ((p ^ d) ^ i)) < 1 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · refine ⟨fun c => by simp, fun c _ => by simp⟩
  · have := HR.frobenius_pow_mul_degree p F w0 d hF i hi
    refine ⟨this.2.1, fun c hc => ?_⟩
    rw [← pow_mul]; exact this.2.2 c hc

theorem pow_fix (H : Subgroup (HE.GK K)) (hO : IsOpen (H : Set (HE.GK K))) (F : HE.GK K) (i j : ℕ)
    (hij : i < j) (h : ∀ z : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H, (F ^ i) (z : HE.Cl K) = (F ^ j) (z : HE.Cl K)) :
    F ^ (j - i) ∈ H := by
  rw [← OpenSubgroupFixedField₄.fixingSubgroup_fixedField_of_isOpen₂ H hO, IntermediateField.mem_fixingSubgroup_iff]
  intro z hz
  have e : F ^ j = F ^ i * F ^ (j - i) := by rw [← pow_add]; congr 1; omega
  have := h ⟨z, hz⟩
  rw [e, AlgEquiv.mul_apply] at this
  exact ((F ^ i).injective this).symm

end ResidueFrobeniusPowers
end G
end PadicSections
