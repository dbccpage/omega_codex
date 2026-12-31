import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaQuotients.ProductIdentity
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaQuotients.SpecializationOfProducts

noncomputable section

namespace PadicSections.G.IntegerCombinationProductMembership

open PadicSections.G.ThetaVarieties PadicSections.G.ThetaQuotientsDefs PadicSections.G.IntegerCombinationIdentity PadicSections.G.FixedIntegerCombinations

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem intLinearCombination_cons₂ (T : ThetaVarietyData K Ω) {r : ℕ} (v : Fin (r + 1) → ℤ) (X : T.M) (B : Fin r → T.M) :
    T.intLinearCombination v (Fin.cons X B) = T.intLinearCombination (Fin.tail v) B + v 0 • X := by
  simp [ThetaVarietyData.intLinearCombination, Fin.sum_univ_succ, Fin.tail, add_comm]

theorem smul_intLinearCombination (T : ThetaVarietyData K Ω) {n : ℕ} (σ : Ω ≃ₐ[K] Ω) (v : Fin n → ℤ) (Y : Fin n → T.M) :
    σ • T.intLinearCombination v Y = T.intLinearCombination v (fun j => σ • Y j) := by
  unfold ThetaVarietyData.intLinearCombination
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simpa using map_zsmul (DistribSMul.toAddMonoidHom T.M σ) (v j) (Y j)

theorem thetaProduct_ne_zero (T : ThetaVarietyData K Ω) {r : ℕ} (ν : (Fin (r + 1) → ℤ) →₀ ℤ) (B : Fin r → T.M) (X : T.M)
    (h : ∀ v ∈ ν.support, T.ϑ (T.intLinearCombination v (Fin.cons X B)) ≠ 0) : gf T ν B X ≠ 0 := by
  unfold gf Finsupp.prod
  exact Finset.prod_ne_zero_iff.2 fun v hv => zpow_ne_zero _ (h v hv)

theorem gf_mem_of_theta_mem (T : ThetaVarietyData K Ω) {r : ℕ} (ν : (Fin (r + 1) → ℤ) →₀ ℤ) (B : Fin r → T.M) (X : T.M)
    (L : IntermediateField K Ω) (h : ∀ v, T.ϑ (T.intLinearCombination v (Fin.cons X B)) ∈ L) : gf T ν B X ∈ L := by
  unfold gf Finsupp.prod
  exact prod_mem fun v _ => zpow_mem (h v) _

theorem fprod_mem {ι : Type} (ν : ι →₀ ℤ) (a : ι → Ω) (L : IntermediateField K Ω)
    (h : ∀ v, a v ∈ L) : (ν.prod fun v n => a v ^ n) ∈ L := by
  unfold Finsupp.prod
  exact prod_mem fun v _ => zpow_mem (h v) _

end PadicSections.G.IntegerCombinationProductMembership
