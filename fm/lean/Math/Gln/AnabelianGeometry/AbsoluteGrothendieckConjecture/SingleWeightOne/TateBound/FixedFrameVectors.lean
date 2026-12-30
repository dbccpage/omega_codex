import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.TateBound.ProjectionEquivariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.TateBound.PowerAnnihilation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.TateBound.CongruenceSubgroupAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferenceQuotients.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.AlmostSurjectiveTrace.PadicComplex

namespace AbsoluteGrothendieck.MultivariableSenOperator.TA

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Claim AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem matrixPadicPow_zero {J : Type} [Nonempty J] (Y1 : nullColMatrix ℂ_[p] J) (hY1 : ‖Y1 - 1‖ ≤ (p : ℝ)⁻¹) :
    matrixPadicPow p Y1 0 = 1 := by
  obtain ⟨hPn, -⟩ := matrixPadicPowProps_holds J Y1 hY1
  have := hPn 0
  rw [Nat.cast_zero, pow_zero] at this
  exact this

theorem projected_frame_fixed_by_level_subgroup (hp3 : 3 ≤ p) (hKB : augmentationCoeffBound p) (hKE : augmentationCoeffEquivariance p)
    {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb] [CharP Cb p]
    [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb] (TD : CyclotomicTiltData p Cb) {h : ℕ}
    (H : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]) (ha : ∀ σ ∈ H, ∀ τ ∈ H, a (σ * τ) = a τ * a σ)
    (ha1 : a 1 = 1)
    (haC : ∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H →
      ∀ i j, (p : ℤ_[p]) ^ k ∣ a σ i j - (1 : Matrix (Fin h) (Fin h) ℤ_[p]) i j)
    (vb : Cb) (ν : ℕ) (hc0 : sharpRadiusElement p TD vb ν ≠ 0)
    (hc : (p : ℝ) ^ (-(1 / (p : ℝ) ^ ν)) ≤ ‖sharpRadiusElement p TD vb ν‖)
    (hV : isIntegralContinuousCocycle p H (untiltCocycleMatrix p TD a (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h))) vb ν))
    (H' : Subgroup (padicInertiaSubgroup p)) (hH'o : IsOpen (H' : Set (padicInertiaSubgroup p))) (hH'H : H' ≤ H) (L : ℕ)
    (hF : hasFrameAtLevel H' (untiltCocycleMatrix p TD a (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h))) vb ν) L) :
    ∃ (d : ℕ) (g : Fin (d + 1) × monomialIndexType h → monomialIndexType h → ℂ_[p]) (i0 : Fin (d + 1))
      (F' : monomialIndexType h → monomialIndexType h → ℂ_[p]),
      (∀ j i, ‖g j i‖ ≤ 1) ∧ (∀ j, Tendsto (g j) cofinite (𝓝 0)) ∧
      (∀ σ ∈ levelSubgroupOf H' L, ∀ j b, projToFiniteQuotientFun ν (sharpRadiusElement p TD vb ν) (g j) (matrixActZMod p ν (a σ) b) =
        σ • projToFiniteQuotientFun ν (sharpRadiusElement p TD vb ν) (g j) b) ∧
      isNullColMatrix (fun i k => g (i0, k) i) ∧ isNullColMatrix F' ∧
      tsumMatrixMul (fun i k => g (i0, k) i) F' = infiniteIdentityMatrix ∧
      tsumMatrixMul F' (fun i k => g (i0, k) i) = infiniteIdentityMatrix ∧ matrixSupNorm F' ≤ p := by
  classical
  obtain ⟨d, g, Y1, Λ, lam0, lg, i0, F', hgb, hgc, hlam, hY1, hlg0, hact, hΛt, hlim, hFm, hF'm,
    hFF', hF'F, hF'n⟩ := hF
  refine ⟨d, g, i0, F', hgb, hgc, ?_, hFm, hF'm, hFF', hF'F, hF'n⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set c := sharpRadiusElement p TD vb ν with hcdef
  set V := untiltCocycleMatrix p TD a (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h))) vb ν with hVdef
  have hK : ∀ x b, ‖scaledAugmentationCoeff (p := p) (h := h) ν c x b‖ ≤ (p : ℝ) ^ h := scaledAugmentationCoeff_le hKB hc0 hc
  have hph : (0 : ℝ) ≤ (p : ℝ) ^ h := by positivity
  set q : Fin (d + 1) × monomialIndexType h → LatticeModPrimePow p h ν → ℂ_[p] := fun j b => projToFiniteQuotientFun ν c (g j) b
    with hqdef
  have hqb : ∀ j b, ‖q j b‖ ≤ (p : ℝ) ^ h := by
    intro j b
    have := projToFiniteQuotientFun_le hK hph zero_le_one (hgb j) b
    rwa [one_mul] at this
  have hcomb : ∀ (lamb : Fin (d + 1) × monomialIndexType h → ℂ_[p]), Tendsto lamb cofinite (𝓝 0) →
      ∀ b, projToFiniteQuotientFun ν c (fun i => ∑' j', lamb j' * g j' i) b = ∑' j', lamb j' * q j' b :=
    fun lamb hl b => projToFiniteQuotientFun_comb hK hph hl hgb hgc b
  have hlevH : ∀ σ ∈ levelSubgroupOf H' L, σ ∈ H := fun σ hσ => hH'H (levelSubgroupOf_mem.mp hσ).1
  have hpiAct : ∀ σ ∈ levelSubgroupOf H' L, ∀ j b,
      projToFiniteQuotientFun ν c (semilinearMatrixAction p V σ (g j)) (matrixActZMod p ν (a σ) b) = σ • q j b :=
    fun σ hσ j b => projToFiniteQuotientFun_equiv hKE TD a vb ν ν hK hph hc0 σ
      (fun x y => (hV.1 σ (hlevH σ hσ)).2 x y) (fun y => isNullColMatrix_tendsto_column (hV.1 σ (hlevH σ hσ)).1 y)
      (matrixActZMod_inj ha ha1 (hlevH σ hσ)) (hgb j) (hgc j) b
  have hrho : ∀ σ ∈ levelSubgroupOf H' L, ∀ j, semilinearMatrixAction p V σ (g j) =
      fun i => ∑' j', (matrixPadicPow p Y1 (lg (cyclotomicCharValue p σ))).1 j' j * g j' i :=
    fun σ hσ j => funext (hact σ hσ j)
  set Θ := (nullColScalarMatrix lam0⁻¹ * Λ : nullColMatrix ℂ_[p] (Fin (d + 1) × monomialIndexType h)) with hΘdef
  have hD0 := AbsoluteGrothendieck.SenDataFromTilt.D0.diff_quotient_limit_zero_of_tate_sen hp3 (AbsoluteGrothendieck.SenDataFromTilt.AlmostSurjectiveTrace₂.tateSenTraceCp_of_tiltData p hp3 TD)
    (AbsoluteGrothendieck.SenDataFromTilt.TateSenCyclotomicTower.cyclotomicTateSenProjection_of_three_le (p := p) hp3)
  have hΘq : ∀ j b, ∑' j', Θ.1 j' j * q j' b = 0 := by
    intro j b
    set Hc := levelSubgroupOf H' L ⊓ matrixCongruenceSubgroup H a ha ha1 ν with hHc
    have hHco : IsOpen (Hc : Set (padicInertiaSubgroup p)) :=
      (levelSubgroupOf_open hH'o L).inter (matrixCongruenceSubgroup_open hH ha ha1 haC ν)
    refine hD0 Hc (q j b) _ hHco ?_ ?_
    · intro σ hσ hχ
      have hχ' : inertiaCyclotomicChar p σ = 1 := Units.val_eq_one.mp hχ
      have hb : matrixActZMod p ν (a σ) b = b := matrixActZMod_of_cong hσ.2.2 b
      rw [← hpiAct σ hσ.1 j b, hb, hrho σ hσ.1 j, hlg0 σ hχ', matrixPadicPow_zero Y1 hY1]
      show projToFiniteQuotientFun ν c (fun i => ∑' j', (1 : nullColMatrix ℂ_[p] _).1 j' j * g j' i) b = q j b
      simp only [nullColMatrix_val_one, tsum_infiniteIdentityMatrix_mul]
      rfl
    · have hset : {σ | σ ∈ Hc ∧ inertiaCyclotomicCharVal p σ ≠ 1} = {σ | σ ∈ Hc ∧ inertiaCyclotomicChar p σ ≠ 1} := by
        ext σ; simp only [Set.mem_setOf_eq, inertiaCyclotomicCharVal_ne_one_iff]
      rw [hset, Metric.tendsto_nhds]
      intro ε hε
      have hε' : 0 < ε / (2 * ((p : ℝ) ^ h + 1)) := by positivity
      have hsub : {σ | σ ∈ Hc ∧ inertiaCyclotomicChar p σ ≠ 1} ⊆
          {σ | σ ∈ levelSubgroupOf H' L ∧ inertiaCyclotomicChar p σ ≠ 1} := fun σ hσ => ⟨hσ.1.1, hσ.2⟩
      filter_upwards [(hlim _ hε').filter_mono (nhdsWithin_mono _ hsub), self_mem_nhdsWithin]
        with σ hσl hσS
      have hσl' : σ ∈ levelSubgroupOf H' L := hσS.1.1
      have hb : matrixActZMod p ν (a σ) b = b := matrixActZMod_of_cong hσS.1.2.2 b
      set t := (cyclotomicCharCp p σ - 1)⁻¹ with ht
      have hMc : Tendsto (fun j' => (matrixPadicPow p Y1 (lg (cyclotomicCharValue p σ))).1 j' j) cofinite (𝓝 0) :=
        isNullColMatrix_tendsto_column (matrixPadicPow p Y1 (lg (cyclotomicCharValue p σ))).2 j
      have hρc : Tendsto (semilinearMatrixAction p V σ (g j)) cofinite (𝓝 0) := by
        rw [hrho σ hσl' j]
        exact czeroCombination_c0 hMc (fun j' i => hgb j' i) hgc
      have hΘc : Tendsto (fun j' => Θ.1 j' j) cofinite (𝓝 0) := isNullColMatrix_tendsto_column Θ.2 j
      have hΘgc : Tendsto (fun i => ∑' j', Θ.1 j' j * g j' i) cofinite (𝓝 0) :=
        czeroCombination_c0 hΘc (fun j' i => hgb j' i) hgc
      have hdiff : Tendsto (fun i => semilinearMatrixAction p V σ (g j) i - g j i) cofinite (𝓝 0) := by
        simpa using hρc.sub (hgc j)
      have hsc : Tendsto (fun i => t * (semilinearMatrixAction p V σ (g j) i - g j i)) cofinite (𝓝 0) := by
        simpa using hdiff.const_mul t
      have hpiw : projToFiniteQuotientFun ν c (fun i => t * (semilinearMatrixAction p V σ (g j) i - g j i) -
          ∑' j', Θ.1 j' j * g j' i) b = t * (σ • q j b - q j b) - ∑' j', Θ.1 j' j * q j' b := by
        rw [projToFiniteQuotientFun_sub hK hsc hΘgc, projToFiniteQuotientFun_smul, projToFiniteQuotientFun_sub hK hρc (hgc j), hcomb _ hΘc b]
        have e1 : projToFiniteQuotientFun ν c (semilinearMatrixAction p V σ (g j)) b = σ • q j b := by
          rw [← hpiAct σ hσl' j b, hb]
        rw [e1]
      have hwle : ∀ i, ‖t * (semilinearMatrixAction p V σ (g j) i - g j i) - ∑' j', Θ.1 j' j * g j' i‖ ≤
          ε / (2 * ((p : ℝ) ^ h + 1)) := fun i => hσl j i
      have hle := projToFiniteQuotientFun_le hK hph hε'.le hwle b
      rw [hpiw] at hle
      rw [dist_zero_right, norm_norm, iota_chi, ← ht]
      calc ‖t * (σ • q j b - q j b) - ∑' j', Θ.1 j' j * q j' b‖
          ≤ ε / (2 * ((p : ℝ) ^ h + 1)) * (p : ℝ) ^ h := hle
        _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
  have hΛq : ∀ j b, ∑' j', Λ.1 j' j * q j' b = 0 := by
    intro j b
    have h1 := hΘq j b
    have e : ∑' j', Θ.1 j' j * q j' b = lam0⁻¹ * ∑' j', Λ.1 j' j * q j' b := by
      rw [← tsum_mul_left]
      refine tsum_congr (fun j' => ?_)
      rw [hΘdef, scal_mul_val, mul_assoc]
    rw [e] at h1
    exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hlam)
  have hpn : ‖((p : ℂ_[p]) ^ h)‖ = ((p : ℝ) ^ h)⁻¹ := by
    rw [norm_pow, padicComplex_norm_prime₄, inv_pow]
  set gq : Fin (d + 1) × monomialIndexType h → LatticeModPrimePow p h ν → ℂ_[p] := fun j b => (p : ℂ_[p]) ^ h * q j b
    with hgqdef
  have hgq1 : ∀ j b, ‖gq j b‖ ≤ 1 := by
    intro j b
    rw [hgqdef, norm_mul, hpn]
    calc ((p : ℝ) ^ h)⁻¹ * ‖q j b‖ ≤ ((p : ℝ) ^ h)⁻¹ * (p : ℝ) ^ h := by gcongr; exact hqb j b
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hpc0 : ((p : ℂ_[p]) ^ h) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hPhi : ∀ (M : nullColMatrix ℂ_[p] (Fin (d + 1) × monomialIndexType h)) j b,
      frameCombinationAddHom gq hgq1 j b M = (p : ℂ_[p]) ^ h * ∑' j', M.1 j' j * q j' b := by
    intro M j b
    rw [frameCombinationAddHom_apply, ← tsum_mul_left]
    exact tsum_congr (fun j' => by rw [hgqdef]; ring)
  have hkill := frameCombination_matrixPadicPow_sub_one_eq_zero hp3 gq hgq1 Y1 Λ hY1 hΛt (fun j b => by rw [hPhi, hΛq, mul_zero])
  have hkq : ∀ (x : ℤ_[p]) j b, ∑' j', (matrixPadicPow p Y1 x - 1).1 j' j * q j' b = 0 := by
    intro x j b
    have := hkill x j b
    rw [hPhi] at this
    exact (mul_eq_zero.mp this).resolve_left hpc0
  intro σ hσ j b
  rw [← hpiAct σ hσ j b, hrho σ hσ j]
  set M := matrixPadicPow p Y1 (lg (cyclotomicCharValue p σ)) with hM
  rw [hcomb _ (isNullColMatrix_tendsto_column M.2 j)]
  have hs1 : Summable (fun j' => (M - 1).1 j' j * q j' (matrixActZMod p ν (a σ) b)) :=
    summable_mul_of_tendsto_zero_of_bounded (isNullColMatrix_tendsto_column (M - 1).2 j) (fun j' => hqb j' _)
  have hs2 : Summable (fun j' => (1 : nullColMatrix ℂ_[p] (Fin (d + 1) × monomialIndexType h)).1 j' j *
      q j' (matrixActZMod p ν (a σ) b)) :=
    summable_mul_of_tendsto_zero_of_bounded (isNullColMatrix_tendsto_column (1 : nullColMatrix ℂ_[p] _).2 j) (fun j' => hqb j' _)
  have e : ∀ j', M.1 j' j * q j' (matrixActZMod p ν (a σ) b) =
      (M - 1).1 j' j * q j' (matrixActZMod p ν (a σ) b) +
        (1 : nullColMatrix ℂ_[p] (Fin (d + 1) × monomialIndexType h)).1 j' j * q j' (matrixActZMod p ν (a σ) b) := by
    intro j'; rw [nullColMatrix_val_sub]; simp only [Pi.sub_apply]; ring
  rw [tsum_congr e, hs1.tsum_add hs2, hkq, zero_add]
  simp only [nullColMatrix_val_one, tsum_infiniteIdentityMatrix_mul]
  rfl

end

end AbsoluteGrothendieck.MultivariableSenOperator.TA
