import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.OrderOneMatrices.TateAlgebraPolynomials
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.OrderOneMatrices.GroupAlgebraCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SecondMoment.FourierInversion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.TorsionPointRadius
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.TorsionPointEvaluation

namespace AbsoluteGrothendieck.SenWeightsSurfaceGroups.OrderOneMatrices
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.DualityKoszulLatticeNorm Polynomial Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem tate_matrix_rank_level_inequality (d σ : ℕ) (f : ℤ[X]) (c n : ℕ)
    (T : Matrix (Fin d) (Fin d) (MvPowerSeries (Fin d) ℂ_[p])) (hσ : σ < d) (hf : f.eval 0 ≠ 0)
    (hT : ∀ i j, T i j ∈ tateAlgebraEqualRadius ℂ_[p] d (torsionPointRadius p n) ∧
      polyradiusGaussNorm (fun _ => torsionPointRadius p n) (T i j) ≤ (p : ℝ) ^ (n + c))
    (hz : ∀ ζ : Fin d → ℂ_[p], (∀ k, ζ k ^ (p ^ n) = 1) →
      (fun k => ζ k - 1) ᵥ* T.map (evalCpPowerSeries p fun k => ζ k - 1) = 0 ∧
      (aeval (T.map (evalCpPowerSeries p fun k => ζ k - 1)) f).rank ≤ σ) :
    ((p : ℝ)⁻¹ ^ (d + (n + c) * f.natDegree) * ‖((f.eval 0 : ℤ) : ℂ_[p])‖) ^ σ *
      (p : ℝ)⁻¹ ^ (n * σ) ≤ (p : ℝ)⁻¹ ^ (n * d) := by
  classical
  set A := d + (n + c) * f.natDegree with hA
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hpc : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hr : 0 < torsionPointRadius p n := torsionRadius_pos n
  have hM := gaussNorm_matrix_aeval_le p hr T (one_le_pow₀ hp1) hT f
  let F : Fin d → Fin d → (Fin d → ℂ_[p]) → ℂ_[p] :=
    fun i j ζ => evalCpPowerSeries p (fun k => ζ k - 1) ((aeval T f) i j)
  have hF : ∀ i j a, ‖rootsOfUnityFourierCoeff p d n (F i j) a‖ ≤ (p : ℝ) ^ A := fun i j a => by
    have h := Four_thm p d n _ _ (hM i j).1 (hM i j).2 (fun k => (a k).val)
    refine h.trans (le_of_eq ?_)
    rw [← pow_mul, ← pow_add]
  obtain ⟨Cm, hCm⟩ := exists_groupAlgebra_fourier_transform_eq p d n A F hF
  have hS : ∀ ψ : KoszulGroupRing p d n →ₐ[𝓞_ℂ_[p]] ℂ_[p], ∀ k, algHomGeneratorValue p ψ k ^ (p ^ n) = 1 :=
    fun ψ => (mem_rootsOfUnityTuples p).1 (algHomGeneratorValue_mem_rootsOfUnityTuples p ψ)
  have hev : ∀ (ψ : KoszulGroupRing p d n →ₐ[𝓞_ℂ_[p]] ℂ_[p]) (i j : Fin d), F i j (algHomGeneratorValue p ψ) =
      (aeval (T.map (evalCpPowerSeries p fun k => algHomGeneratorValue p ψ k - 1)) f) i j := fun ψ i j => by
    have hzz : ∀ k, ‖algHomGeneratorValue p ψ k - 1‖ ≤ torsionPointRadius p n := fun k =>
      torsion_norm_le_levelRadius_of_one_add_pow_eq_one p n _ (by rw [add_sub_cancel]; exact hS ψ k)
    rw [← map_evalCpPowerSeries_aeval p hzz T (fun i j => (hT i j).1) f]
    rfl
  let sub : 𝓞_ℂ_[p] →+* ℂ_[p] := (PadicComplexInt p).subtype
  set γ : 𝓞_ℂ_[p] := (p : 𝓞_ℂ_[p]) ^ A * ((f.eval 0 : ℤ) : 𝓞_ℂ_[p]) with hγ
  have hγc : sub γ = (p : ℂ_[p]) ^ A * ((f.eval 0 : ℤ) : ℂ_[p]) := by
    rw [hγ, map_mul, map_pow, map_natCast, map_intCast]
  have hγ0 : γ ≠ 0 := fun h => by
    have h1 : sub γ = 0 := by rw [h, map_zero]
    rw [hγc] at h1
    exact (mul_ne_zero (pow_ne_zero _ hpc) (Int.cast_ne_zero.2 hf)) h1
  have hrel : ∀ j, ∑ i, KoszulGenerator p d n i * Cm i j = γ • (1 : KoszulGroupRing p d n) * KoszulGenerator p d n j := fun j => by
    refine sub_eq_zero.1 (koszulGroupRing_eq_zero_of_forall_algHom p _ fun ψ => ?_)
    have h2 := congrFun (vecMul_aeval_of_vecMul_eq_zero _ _ (hz (algHomGeneratorValue p ψ) (hS ψ)).1 f) j
    simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at h2
    have hal : algebraMap 𝓞_ℂ_[p] ℂ_[p] γ = (p : ℂ_[p]) ^ A * ((f.eval 0 : ℤ) : ℂ_[p]) := hγc
    rw [map_sub, map_sum, map_mul, map_smul, map_one, algHom_KT_eq_sub_one, Algebra.smul_def, mul_one, hal]
    simp only [map_mul, algHom_KT_eq_sub_one, hCm, hev]
    have h3 : ∀ i, (algHomGeneratorValue p ψ i - 1) * ((p : ℂ_[p]) ^ A *
        (aeval (T.map (evalCpPowerSeries p fun k => algHomGeneratorValue p ψ k - 1)) f) i j) = (p : ℂ_[p]) ^ A *
        ((algHomGeneratorValue p ψ i - 1) * (aeval (T.map (evalCpPowerSeries p fun k => algHomGeneratorValue p ψ k - 1)) f) i j) :=
      fun i => by ring
    rw [Finset.sum_congr rfl fun i _ => h3 i, ← Finset.mul_sum, h2]
    ring
  have hrk : ∀ ψ : KoszulGroupRing p d n →ₐ[𝓞_ℂ_[p]] ℂ_[p], (Cm.map ψ).rank ≤ σ := fun ψ => by
    have h : Cm.map ψ = (p : ℂ_[p]) ^ A •
        aeval (T.map (evalCpPowerSeries p fun k => algHomGeneratorValue p ψ k - 1)) f := by
      ext i j
      rw [Matrix.map_apply, hCm, hev, Matrix.smul_apply, smul_eq_mul]
    rw [h, Matrix.smul_eq_diagonal_mul]
    exact (Matrix.rank_mul_le_right _ _).trans (hz (algHomGeneratorValue p ψ) (hS ψ)).2
  have hK := koszulDivisibility_holds p d n σ Cm γ 1 hγ0 hσ hrel hrk
  rw [map_one, one_pow, mul_one] at hK
  obtain ⟨u, hu⟩ := hK
  have hu1 : ‖sub u‖ ≤ 1 := (mem_complexPadicInt_iff_norm_le_one p _).1 u.2
  have hn := congrArg (fun x => ‖sub x‖) hu
  simp only [map_mul, map_pow, map_natCast, hγc, norm_mul, norm_pow, norm_prime_complexPadic] at hn
  rw [hn]
  exact mul_le_of_le_one_right (by positivity) hu1

end
end AbsoluteGrothendieck.SenWeightsSurfaceGroups.OrderOneMatrices
