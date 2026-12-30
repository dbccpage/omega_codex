import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.TateBound.Projection

namespace AbsoluteGrothendieck.MultivariableSenOperator.TA

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Claim AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem projToFiniteQuotientFun_equiv (hKE : augmentationCoeffEquivariance p) {Cb : Type} [NontriviallyNormedField Cb]
    [IsUltrametricDist Cb] [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p]
    [MulSemiringAction (baseGaloisGroup p) Cb] (TD : CyclotomicTiltData p Cb) {h : ℕ}
    (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]) (vb : Cb) (n ν : ℕ) {CK : ℝ}
    (hK : ∀ x b, ‖scaledAugmentationCoeff (p := p) (h := h) ν (sharpRadiusElement p TD vb n) x b‖ ≤ CK) (hCK : 0 ≤ CK)
    (hc0 : sharpRadiusElement p TD vb n ≠ 0) (σ : padicInertiaSubgroup p)
    (hVb : ∀ x y, ‖untiltCocycleMatrix p TD a (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h))) vb n σ x y‖ ≤ 1)
    (hVc : ∀ y, Tendsto (fun x =>
      untiltCocycleMatrix p TD a (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h))) vb n σ x y) cofinite (𝓝 0))
    (hinj : Function.Injective (matrixActZMod p ν (a σ)))
    {v : monomialIndexType h → ℂ_[p]} (hv1 : ∀ x, ‖v x‖ ≤ 1) (hvc : Tendsto v cofinite (𝓝 0))
    (b0 : LatticeModPrimePow p h ν) :
    projToFiniteQuotientFun ν (sharpRadiusElement p TD vb n)
        (semilinearMatrixAction p (untiltCocycleMatrix p TD a (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h))) vb n) σ v)
        (matrixActZMod p ν (a σ) b0) =
      σ • projToFiniteQuotientFun ν (sharpRadiusElement p TD vb n) v b0 := by
  classical
  set c := sharpRadiusElement p TD vb n with hc
  set V := untiltCocycleMatrix p TD a (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h))) vb n σ with hV
  set b := matrixActZMod p ν (a σ) b0 with hb
  unfold projToFiniteQuotientFun
  simp only [rho_def]
  have e1 : ∀ x, (∑' y, V x y * σ • v y) * scaledAugmentationCoeff ν c x b =
      ∑' y, scaledAugmentationCoeff ν c x b * (σ • v y * V x y) := by
    intro x
    rw [← tsum_mul_right]
    exact tsum_congr (fun y => by ring)
  have ht : Tendsto (fun z : monomialIndexType h × monomialIndexType h => scaledAugmentationCoeff ν c z.1 b * (σ • v z.2 * V z.1 z.2))
      cofinite (𝓝 0) :=
    prod_tendsto (K := fun x => scaledAugmentationCoeff ν c x b) hCK (fun x => hK x b)
      (smul_tendsto σ hvc) (G := fun y x => V x y) zero_le_one (fun y x => hVb x y) hVc
  rw [tsum_congr e1, ← tsum_comm_of_tendsto_cofinite_zero (fun x y => scaledAugmentationCoeff ν c x b * (σ • v y * V x y)) ht]
  have hinner : ∀ y : monomialIndexType h, HasSum (fun x => V x y * scaledAugmentationCoeff ν c x b)
      (σ • scaledAugmentationCoeff ν c y b0) := by
    intro y
    have h1 := hKE h ν (a σ) y.2 b
    have h2 := (h1.map ((rankOneBaseCp p).ι : ℤ_[p] →+* ℂ_[p]) (rankOneBaseCp p).ι_cont).mul_left
      (((σ • c) ^ y.2.degree)⁻¹)
    have h3 := (Equiv.hasSum_iff (Equiv.uniqueProd (Fin h →₀ ℕ) (Fin 1))).mpr h2
    have hsum : (∑ b' : LatticeModPrimePow p h ν, if matrixActZMod p ν (a σ) b' = b then
        augmentationMonomialCoeff p ν y.2 b' else 0) = augmentationMonomialCoeff p ν y.2 b0 := by
      rw [Finset.sum_eq_single b0]
      · rw [if_pos rfl]
      · intro b' _ hb'
        rw [if_neg]
        intro hh
        exact hb' (hinj hh)
      · intro hh; exact absurd (Finset.mem_univ b0) hh
    rw [hsum] at h3
    have key : (fun x : monomialIndexType h => V x y * scaledAugmentationCoeff ν c x b) = fun x =>
        ((σ • c) ^ y.2.degree)⁻¹ * (rankOneBaseCp p).ι
          (coeff x.2 (∏ k, matrixBinomialSubst p (a σ) k ^ y.2 k) * augmentationMonomialCoeff p ν x.2 b) := by
      funext x
      rw [hV, untiltCocycleMatrix_apply, ← hc]
      have hx1 : x.1 = y.1 := Subsingleton.elim _ _
      rw [hx1, Matrix.one_apply_eq, one_mul]
      unfold scaledAugmentationCoeff
      rw [map_mul]
      have hcd : c ^ x.2.degree ≠ 0 := pow_ne_zero _ hc0
      rw [show (∏ k, galoisSubstSeries p a σ k ^ y.2 k) = ∏ k, matrixBinomialSubst p (a σ) k ^ y.2 k from rfl]
      field_simp
    have hval : σ • scaledAugmentationCoeff ν c y b0 =
        ((σ • c) ^ y.2.degree)⁻¹ * (rankOneBaseCp p).ι (augmentationMonomialCoeff p ν y.2 b0) := by
      unfold scaledAugmentationCoeff
      have hinv : ∀ x : ℂ_[p], σ • x⁻¹ = (σ • x)⁻¹ := fun x =>
        map_inv₀ (MulSemiringAction.toRingHom (baseGaloisGroup p) ℂ_[p] σ) x
      have hpw : ∀ (x : ℂ_[p]) (k : ℕ), σ • x ^ k = (σ • x) ^ k := fun x k =>
        map_pow (MulSemiringAction.toRingHom (baseGaloisGroup p) ℂ_[p] σ) x k
      rw [baseGaloisGroup_smul_mul, hinv, hpw, AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.b_iota_fix]
    rw [key, hval]
    exact h3
  have e2 : ∀ y, ∑' x, scaledAugmentationCoeff ν c x b * (σ • v y * V x y) = σ • (v y * scaledAugmentationCoeff ν c y b0) := by
    intro y
    rw [baseGaloisGroup_smul_mul, ← (hinner y).tsum_eq, ← tsum_mul_left]
    exact tsum_congr (fun x => by ring)
  rw [tsum_congr e2, baseGaloisGroup_smul_tsum σ (projToFiniteQuotientFun_summable hK hvc b0)]

end

end AbsoluteGrothendieck.MultivariableSenOperator.TA
