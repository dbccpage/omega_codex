import Gln.ArtinConjecture.GaloisFields.RealGroups.GindikinIntegral.LeadingMinorRatio
import Gln.ArtinConjecture.GaloisFields.RealGroups.GindikinIntegral.CoefficientAtIdentity
set_option autoImplicit false
open Matrix MeasureTheory Complex
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.GindikinIntegralSplit
open ArtinGalois.Z

theorem mulVec_highestWeight_eq_prod_minor_ratio {N d : ℕ} (w : Fin N → ℤ) (ξ' : GL (Fin N) ℂ →* Matrix (Fin d) (Fin d) ℂ)
    (A : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ)
    (hv : ∀ b : GL (Fin N) ℂ, b.val.BlockTriangular id → ξ' b *ᵥ v = (∏ i, b.val i i ^ w i) • v)
    (hA : ∀ L : GL (Fin N) ℂ, (∀ a b : Fin N, a < b → L.val a b = 0) → (∀ a, L.val a a = 1) →
        A *ᵥ (ξ' L *ᵥ v) = v)
    (S : Matrix (Fin N) (Fin N) ℂ) (hS : S.PosDef) (h : S.det ≠ 0) :
    A *ᵥ (ξ' (GeneralLinearGroup.mkOfDetNeZero S h) *ᵥ v) =
      (∏ i : Fin N, (ArtinGalois.AutZ.minor S (i + 1) / ArtinGalois.AutZ.minor S i) ^ w i) • v := by
  obtain ⟨L, U, hLU, hL, hL1, hU⟩ := exists_lu_decomposition_of_posDef S hS
  have hLd : L.det = 1 := by
    rw [det_of_lowerTriangular _ (fun a b h => hL a b (by simpa using h))]; simp [hL1]
  have hUd : U.det ≠ 0 := by
    intro h0; apply h; rw [hLU, det_mul, h0, mul_zero]
  have hL0 : L.det ≠ 0 := by rw [hLd]; exact one_ne_zero
  have hg : GeneralLinearGroup.mkOfDetNeZero S h =
      GeneralLinearGroup.mkOfDetNeZero L hL0 * GeneralLinearGroup.mkOfDetNeZero U hUd := by
    ext : 1
    simp [hLU]
  have hUv := hv (GeneralLinearGroup.mkOfDetNeZero U hUd) (fun a b hab => hU a b hab)
  rw [hg, map_mul, ← mulVec_mulVec]
  simp only [GeneralLinearGroup.val_mkOfDetNeZero] at hUv
  rw [hUv, mulVec_smul, mulVec_smul, hA _ (by simpa using hL) (by simpa using hL1)]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [minor_ratio L U S hLU hL hL1 hU h i]

theorem highestWeightCoefficient_holds : HighestWeightCoefficient := by
  intro N _ w d ξ' hHW R c hint hval
  obtain ⟨A, v, hv0, hv, hA⟩ := avg_fix w ξ' hHW
  obtain ⟨b0, hb0⟩ : ∃ b, v b ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hv0 (funext hc)
  have hAv : A *ᵥ v = v := by
    have := hA 1 (fun a b h => by simp [one_apply_ne (ne_of_lt h)]) (fun a => by simp)
    simpa using this
  have hpt : ∀ y ∈ PosDefHermitianCone N, (∑ a, ∑ a', (A b0 a * v a') * (R (hm y) * tE ξ' (hm y) a a')) =
      (R (hm y) * ∏ i : Fin N, (ArtinGalois.AutZ.minor (hm y) (i + 1) / ArtinGalois.AutZ.minor (hm y) i) ^ (w i)) * v b0 := by
    intro y hy
    have hdet : (hm y).det ≠ 0 := hy.det_pos.ne'
    have h := congrFun (mulVec_highestWeight_eq_prod_minor_ratio w ξ' A v hv hA (hm y) hy hdet) b0
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct] at h
    simp only [tE, dif_pos hdet]
    rw [mul_assoc, ← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    ring
  have hI : ∫ y in PosDefHermitianCone N, (∑ a, ∑ a', (A b0 a * v a') * (R (hm y) * tE ξ' (hm y) a a')) = c * v b0 := by
    rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun a' _ => (hint a a').const_mul _)]
    have h2 : ∀ a, ∫ y in PosDefHermitianCone N, (∑ a', (A b0 a * v a') * (R (hm y) * tE ξ' (hm y) a a')) =
        A b0 a * v a * c := by
      intro a
      rw [integral_finsetSum _ (fun a' _ => (hint a a').const_mul _)]
      simp_rw [integral_const_mul, hval]
      simp [Finset.sum_ite_eq]
    simp_rw [h2]
    have := congrFun hAv b0
    simp only [mulVec, dotProduct] at this
    rw [← this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [setIntegral_congr_fun (measurableSet_posDefHermitianCone N) hpt, integral_mul_const] at hI
  exact (mul_right_cancel₀ hb0 hI).symm

end ArtinGaloisProofs.GindikinIntegralSplit
