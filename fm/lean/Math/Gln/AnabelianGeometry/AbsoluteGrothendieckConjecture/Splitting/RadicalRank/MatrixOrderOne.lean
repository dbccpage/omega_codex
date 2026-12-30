import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.RadicalRank.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.OrderOneMatrices.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionTranslates.Translation.TaylorSeries

namespace AbsoluteGrothendieck.WeightTowerSplitting.R
open AbsoluteGrothendieck.WeightTowerSplitting AbsoluteGrothendieck.SenWeightsSurfaceGroups.OrderOneMatrices AbsoluteGrothendieck.DualityKoszulLatticeNorm AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix
open AbsoluteGrothendieck.L0 (form chi shift dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv neg)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem evA_eq {d : ℕ} (ζ : Fin d → ℂ_[p]) (f : padicComplexPowerSeries p d) :
    evA p ζ f = evalCpPowerSeries p (fun k => ζ k - 1) f :=
  AbsoluteGrothendieck.TransportRankOne.Res.constantCoeff_shift₂ ζ f

theorem ofId_comp_KAug_apply {d n : ℕ} (x : KoszulGroupRing p d n) :
    ((Algebra.ofId 𝓞_ℂ_[p] ℂ_[p]).comp (KoszulAugmentation p d n)) x = ((KoszulAugmentation p d n x : 𝓞_ℂ_[p]) : ℂ_[p]) := rfl

theorem z_ofId_comp_KAug_eq_one {d n : ℕ} : algHomGeneratorValue p ((Algebra.ofId 𝓞_ℂ_[p] ℂ_[p]).comp (KoszulAugmentation p d n)) = 1 := by
  funext k
  simp [algHomGeneratorValue, KoszulAugmentation, AddMonoidAlgebra.lift_single]

theorem koszul_level_norm_inequality (d σ a n cN : ℕ) (M : Matrix (Fin d) (Fin d) (padicComplexPowerSeries p d)) (G : padicComplexPowerSeries p d) (hσ : σ < d)
    (hG : G ∈ tateAlgebraEqualRadius ℂ_[p] d (torsionPointRadius p n) ∧ polyradiusGaussNorm (fun _ : Fin d => torsionPointRadius p n) G ≤ (p : ℝ) ^ cN)
    (hM : ∀ i j, M i j ∈ tateAlgebraEqualRadius ℂ_[p] d (torsionPointRadius p n) ∧
      polyradiusGaussNorm (fun _ : Fin d => torsionPointRadius p n) (M i j) ≤ (p : ℝ) ^ (a * n + cN))
    (hz : ∀ ζ ∈ Lev p d n, (fun i => ζ i - 1) ᵥ* M.map (evA p ζ) = evA p ζ G • (fun i => ζ i - 1) ∧
      (M.map (evA p ζ)).rank ≤ σ) :
    ((p : ℝ)⁻¹ ^ (d + (a * n + cN))) ^ σ * ((p : ℝ)⁻¹ ^ (d + cN) * ‖evA p 1 G‖) ^ (σ + 1) *
      (p : ℝ)⁻¹ ^ (n * σ) ≤ (p : ℝ)⁻¹ ^ (n * d) := by
  classical
  set A := d + (a * n + cN) with hA
  set B := d + cN with hB
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hpc : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hd : 0 < d := by omega
  let F : Fin d → Fin d → (Fin d → ℂ_[p]) → ℂ_[p] :=
    fun i j ζ => evalCpPowerSeries p (fun k => ζ k - 1) (M i j)
  let FG : Fin d → Fin d → (Fin d → ℂ_[p]) → ℂ_[p] := fun _ _ ζ => evalCpPowerSeries p (fun k => ζ k - 1) G
  have hF : ∀ i j a', ‖rootsOfUnityFourierCoeff p d n (F i j) a'‖ ≤ (p : ℝ) ^ (A + B) := fun i j a' => by
    have h := Four_thm p d n _ _ (hM i j).1 (hM i j).2 (fun k => (a' k).val)
    refine h.trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ hp1 (by omega)
  have hFG : ∀ i j a', ‖rootsOfUnityFourierCoeff p d n (FG i j) a'‖ ≤ (p : ℝ) ^ B := fun i j a' => by
    have h := Four_thm p d n _ _ hG.1 hG.2 (fun k => (a' k).val)
    refine h.trans (le_of_eq ?_)
    rw [← pow_add]
  obtain ⟨Cm, hCm⟩ := exists_groupAlgebra_fourier_transform_eq p d n (A + B) F hF
  obtain ⟨Gm, hGm⟩ := exists_groupAlgebra_fourier_transform_eq p d n B FG hFG
  set gK := Gm ⟨0, hd⟩ ⟨0, hd⟩ with hgK
  have hS : ∀ ψ : KoszulGroupRing p d n →ₐ[𝓞_ℂ_[p]] ℂ_[p], algHomGeneratorValue p ψ ∈ Lev p d n :=
    fun ψ => (mem_rootsOfUnityTuples p).1 (algHomGeneratorValue_mem_rootsOfUnityTuples p ψ)
  have hev : ∀ (ψ : KoszulGroupRing p d n →ₐ[𝓞_ℂ_[p]] ℂ_[p]) (f : padicComplexPowerSeries p d),
      evalCpPowerSeries p (fun k => algHomGeneratorValue p ψ k - 1) f = evA p (algHomGeneratorValue p ψ) f := fun ψ f => (evA_eq p _ f).symm
  let sub : 𝓞_ℂ_[p] →+* ℂ_[p] := (PadicComplexInt p).subtype
  set γ : 𝓞_ℂ_[p] := (p : 𝓞_ℂ_[p]) ^ A with hγ
  have hγc : sub γ = (p : ℂ_[p]) ^ A := by rw [hγ, map_pow, map_natCast]
  have hγ0 : γ ≠ 0 := fun h => by
    have h1 : sub γ = 0 := by rw [h, map_zero]
    rw [hγc] at h1
    exact pow_ne_zero _ hpc h1
  have hrel : ∀ j, ∑ i, KoszulGenerator p d n i * Cm i j = γ • gK * KoszulGenerator p d n j := fun j => by
    refine sub_eq_zero.1 (koszulGroupRing_eq_zero_of_forall_algHom p _ fun ψ => ?_)
    have h2 := congrFun (hz (algHomGeneratorValue p ψ) (hS ψ)).1 j
    simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.map_apply] at h2
    have hal : algebraMap 𝓞_ℂ_[p] ℂ_[p] γ = (p : ℂ_[p]) ^ A := hγc
    rw [map_sub, map_sum, map_mul, map_smul, algHom_KT_eq_sub_one, Algebra.smul_def, hal, hgK, hGm]
    simp only [map_mul, algHom_KT_eq_sub_one, hCm, F, FG, hev]
    have h3 : ∀ i, (algHomGeneratorValue p ψ i - 1) * ((p : ℂ_[p]) ^ (A + B) * evA p (algHomGeneratorValue p ψ) (M i j)) =
        (p : ℂ_[p]) ^ (A + B) * ((algHomGeneratorValue p ψ i - 1) * evA p (algHomGeneratorValue p ψ) (M i j)) := fun i => by ring
    rw [Finset.sum_congr rfl fun i _ => h3 i, ← Finset.mul_sum, h2, pow_add]
    ring
  have hrk : ∀ ψ : KoszulGroupRing p d n →ₐ[𝓞_ℂ_[p]] ℂ_[p], (Cm.map ψ).rank ≤ σ := fun ψ => by
    have h : Cm.map ψ = (p : ℂ_[p]) ^ (A + B) • M.map (evA p (algHomGeneratorValue p ψ)) := by
      ext i j
      rw [Matrix.map_apply, hCm, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
      simp only [F]
      rw [hev]
    rw [h, Matrix.smul_eq_diagonal_mul]
    exact (Matrix.rank_mul_le_right _ _).trans (hz (algHomGeneratorValue p ψ) (hS ψ)).2
  have hK := koszulDivisibility_holds p d n σ Cm γ gK hγ0 hσ hrel hrk
  have haug : sub (KoszulAugmentation p d n gK) = (p : ℂ_[p]) ^ B * evA p 1 G := by
    have h1 := hGm ((Algebra.ofId 𝓞_ℂ_[p] ℂ_[p]).comp (KoszulAugmentation p d n)) ⟨0, hd⟩ ⟨0, hd⟩
    rw [z_ofId_comp_KAug_eq_one] at h1
    simp only [FG] at h1
    rw [← evA_eq] at h1
    exact h1
  obtain ⟨u, hu⟩ := hK
  have hu1 : ‖sub u‖ ≤ 1 := (mem_complexPadicInt_iff_norm_le_one p _).1 u.2
  have hn := congrArg (fun x => ‖sub x‖) hu
  simp only [map_mul, map_pow, map_natCast, hγc, haug, norm_mul, norm_pow, norm_prime_complexPadic] at hn
  rw [hn]
  exact mul_le_of_le_one_right (by positivity) hu1


theorem varyingFactorKoszulLemma_holds : varyingFactorKoszulLemma p := by
  intro d σ a n1 c M G hσ hG0 hb hz
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hq0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 hp0
  have hq1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  obtain ⟨v, hv⟩ : ∃ v : ℕ, (p : ℝ)⁻¹ ^ v ≤ ‖evA p 1 G‖ := by
    have h0 : 0 < ‖evA p 1 G‖ := norm_pos_iff.2 hG0
    obtain ⟨v, hv⟩ := exists_pow_lt_of_lt_one h0 hq1
    exact ⟨v, hv.le⟩
  obtain ⟨cN, hc⟩ : ∃ cN : ℕ, c ≤ cN := ⟨⌈c⌉₊, Nat.le_ceil c⟩
  have key : ∀ n : ℕ, n1 ≤ n →
      n * d ≤ (d + (a * n + cN)) * σ + (d + cN + v) * (σ + 1) + n * σ := fun n hn => by
    obtain ⟨⟨hG1, hG2⟩, hM⟩ := hb n hn
    have hG' : polyradiusGaussNorm (fun _ : Fin d => torsionPointRadius p n) G ≤ (p : ℝ) ^ cN := by
      refine hG2.trans ?_
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hp1.le hc
    have hM' : ∀ i j, M i j ∈ tateAlgebraEqualRadius ℂ_[p] d (torsionPointRadius p n) ∧
        polyradiusGaussNorm (fun _ : Fin d => torsionPointRadius p n) (M i j) ≤ (p : ℝ) ^ (a * n + cN) := fun i j => by
      refine ⟨(hM i j).1, (hM i j).2.trans ?_⟩
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
      push_cast
      linarith
    have h := koszul_level_norm_inequality p d σ a n cN M G hσ ⟨hG1, hG'⟩ hM' (hz n hn)
    have h2 : (p : ℝ)⁻¹ ^ ((d + (a * n + cN)) * σ + (d + cN + v) * (σ + 1) + n * σ) ≤
        (p : ℝ)⁻¹ ^ (n * d) := by
      refine le_trans ?_ h
      rw [pow_add, pow_add, pow_mul, pow_mul, pow_add _ (d + cN) v]
      gcongr
    exact (pow_le_pow_iff_right_of_lt_one₀ hq0 hq1).1 h2
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨K, hK⟩ : ∃ K, K = (d + cN) * σ + (d + cN + v) * (σ + 1) := ⟨_, rfl⟩
  have h1 := key (n1 + K + 1) (by omega)
  have h3 : (n1 + K + 1) * ((a + 1) * σ + 1) ≤ (n1 + K + 1) * d := Nat.mul_le_mul_left _ hcon
  nlinarith

end
end AbsoluteGrothendieck.WeightTowerSplitting.R
