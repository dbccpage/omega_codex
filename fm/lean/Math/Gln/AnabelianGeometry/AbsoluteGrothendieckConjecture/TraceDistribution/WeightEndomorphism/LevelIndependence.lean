import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.WeightEndomorphism.ExistenceUniqueness

namespace AbsoluteGrothendieck.SecondMomentModules
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions
open scoped Classical
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Main
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]

theorem primePowPullback_add_eq_pow (N : Subgroup F) (φ : MulAut F) (hφ : Continuous φ) (j k J : ℕ)
    (hJ : J = j + k) (hK : Keeps (φ ^ p ^ j : MulAut F) N)
    (hKJ : Keeps (φ ^ p ^ J : MulAut F) N) :
    primePowPullback p N φ hφ J hKJ = (primePowPullback p N φ hφ j hK) ^ (p ^ k) := by
  have hTS : (φ ^ p ^ J : MulAut F) = (φ ^ p ^ j) ^ p ^ k := by rw [hJ, pow_add, pow_mul]
  unfold primePowPullback
  rw [pullbackHQ_congr p N _ _ hTS (continuous_mulAut_pow₄ φ hφ _) hKJ (continuous_mulAut_pow₄ _ (continuous_mulAut_pow₄ φ hφ _) _)
    (keeps_mulAut_pow₂ _ N hK _)]
  exact pullbackHQ_pow p N _ (continuous_mulAut_pow₄ φ hφ _) hK _ _ _

theorem weightEigenvalue_add_eq_pow (E : ℤ_[p] → ℤ_[p]) (hE : IsExp p E) (j k J : ℕ) (hJ : J = j + k)
    (w : ℤ_[p]) : weightEigenvalue p E J w = weightEigenvalue p E j w ^ (p ^ k) := by
  unfold weightEigenvalue
  rw [← PadicInt.coe_pow, ← isExp_map_natCast_mul p E hE (p ^ k), hJ]
  congr 2
  push_cast
  ring

theorem D1j_core (N : Subgroup F) (hN : IsOpen (N : Set F)) (φ : MulAut F)
    (hφ : Continuous φ) (E : ℤ_[p] → ℤ_[p]) (hE : IsExp p E) (hEi : Function.Injective E)
    (j j' : ℕ) (W W' : Finset ℤ_[p]) (D : Module.End ℚ_[p] (ContinuousPadicHoms p N))
    (hK : Kills p φ E N j W) (hK' : Kills p φ E N j' W') (hD : IsWeightEndomorphism p φ E N j D) :
    IsWeightEndomorphism p φ E N j' D := by
  intro w' lam hlam
  have he' : primePowPullback p N φ hφ j' hK'.1 lam = weightEigenvalue p E j' w' • lam :=
    (comp_eq_mul_iff_padicHomsPullbackEnd_eq_smul p N _ _ hK'.1 _ _).1 hlam
  have hKJ : Keeps (φ ^ p ^ (j + j') : MulAut F) N := (kills_level_add p φ hφ E hE N j W hK j').1
  have hAJ1 : primePowPullback p N φ hφ (j + j') hKJ = (primePowPullback p N φ hφ j hK.1) ^ (p ^ j') :=
    primePowPullback_add_eq_pow p N φ hφ j j' (j + j') rfl hK.1 hKJ
  have hAJ2 : primePowPullback p N φ hφ (j + j') hKJ = (primePowPullback p N φ hφ j' hK'.1) ^ (p ^ j) :=
    primePowPullback_add_eq_pow p N φ hφ j' j (j + j') (add_comm j j') hK'.1 hKJ
  set A := primePowPullback p N φ hφ j hK.1 with hA
  have hlamJ : (A ^ (p ^ j')) lam = weightEigenvalue p E (j + j') w' • lam := by
    rw [← hAJ1, hAJ2, pow_apply_of_eigenvector₂ _ _ lam he', ← weightEigenvalue_add_eq_pow p E hE j' j (j + j') (add_comm j j') w']
  have hzero : ∀ w ∈ W, w ≠ w' → aeval A (Lagrange.basis W (weightEigenvalue p E j) w) lam = 0 := by
    intro w hw hne
    have hcomm : A * aeval A (Lagrange.basis W (weightEigenvalue p E j) w) =
        aeval A (Lagrange.basis W (weightEigenvalue p E j) w) * A := by
      rw [← aeval_mulX, mul_comm (Lagrange.basis W (weightEigenvalue p E j) w) X, map_mul, aeval_X]
    have h4 := LinearMap.congr_fun ((Commute.pow_left hcomm (p ^ j')).eq) lam
    rw [Module.End.mul_apply, Module.End.mul_apply] at h4
    have h1 : (A ^ (p ^ j')) (aeval A (Lagrange.basis W (weightEigenvalue p E j) w) lam) =
        weightEigenvalue p E (j + j') w • aeval A (Lagrange.basis W (weightEigenvalue p E j) w) lam := by
      rw [pow_apply_of_eigenvector₂ _ _ _ (piece_eig p N hN φ hφ E j W hK lam w hw),
        ← weightEigenvalue_add_eq_pow p E hE j j' (j + j') rfl w]
    have h2 : (A ^ (p ^ j')) (aeval A (Lagrange.basis W (weightEigenvalue p E j) w) lam) =
        weightEigenvalue p E (j + j') w' • aeval A (Lagrange.basis W (weightEigenvalue p E j) w) lam := by
      rw [h4, hlamJ, map_smul]
    have h3 : (weightEigenvalue p E (j + j') w - weightEigenvalue p E (j + j') w') •
        aeval A (Lagrange.basis W (weightEigenvalue p E j) w) lam = 0 := by
      rw [sub_smul, ← h1, ← h2, sub_self]
    have hne' : weightEigenvalue p E (j + j') w - weightEigenvalue p E (j + j') w' ≠ 0 :=
      sub_ne_zero.2 fun h => hne (weightEigenvalue_injective p E hEi _ h)
    exact (smul_eq_zero.1 h3).resolve_left hne'
  rw [weightEndomorphism_eq_sum_lagrange_basis p N hN φ hφ E hEi j W hK D hD lam]
  calc ∑ w ∈ W, (w : ℚ_[p]) • aeval A (Lagrange.basis W (weightEigenvalue p E j) w) lam
      = ∑ w ∈ W, (w' : ℚ_[p]) • aeval A (Lagrange.basis W (weightEigenvalue p E j) w) lam := by
        refine Finset.sum_congr rfl fun w hw => ?_
        by_cases hww : w = w'
        · rw [hww]
        · rw [hzero w hw hww, smul_zero, smul_zero]
    _ = (w' : ℚ_[p]) • lam := by
        rw [← Finset.smul_sum, ← eq_sum_aeval_primePowPullback_lagrange_basis p N hN φ hφ E hEi j W hK lam]

end Main

theorem D1j_thm (hE1 : E1_Cut p) : WeightEndomorphismLevelIndependent p := by
  intro F _ _ _ _ _ _ φ E hCA N hN j j' W W' D hK hK' hD
  exact D1j_core p N hN φ hCA.1.1 E hCA.1.2.2.1 (hE1 E hCA.1.2.2.1).1 j j' W W' D hK hK' hD

end
end AbsoluteGrothendieck.SecondMomentModules
