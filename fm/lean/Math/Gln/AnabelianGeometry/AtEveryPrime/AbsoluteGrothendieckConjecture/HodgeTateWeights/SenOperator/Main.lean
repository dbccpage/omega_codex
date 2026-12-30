import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SenOperator.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.WeightVectorSpan.CovectorKernel
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.SenOperator.ConstantTermPolynomial
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.SenOperator.EigenHomomorphisms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.SenOperator.Fibre


namespace AbsoluteGrothendieck.CurveHodgeTateWeights.CurveSenOperator
open AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.L0 Polynomial Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : R.CtxAtEveryPrime p} (M : CurveHodgeTateWeights.WeightOneQuotientModuleAtEveryPrime X)

def homOfCoordsLinearAtEveryPrime : (Fin M.R → ℂ_[p]) →ₗ[ℂ_[p]] (M.V → ℂ_[p]) where
  toFun := homOfCoordsAtEveryPrime M
  map_add' c c' := funext fun u => by simp only [homOfCoordsAtEveryPrime, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a c := funext fun u => by
    simp only [homOfCoordsAtEveryPrime, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

variable (p) in
theorem senOperator_end_atEveryPrime : End_Cut_atEveryPrime p := by
  intro X M G J hd hP
  have hp3 : 2 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    have := X.p2
    omega
  obtain ⟨H, hHo, hHG, hRep, hDer⟩ := sen_operator_fibre_atEveryPrime p hp3 M.d 0 M.R M.act M.c Fin.elim0 M.U M.T M.bare
  have hN := aeval_constantTerm_integerWeightPolynomial_eq_zero_atEveryPrime M G J hd hP
  choose Hk hHko hHkle hK using fun j : ℕ => AbsoluteGrothendieck.SenOperatorOnFunctions.WeightVectorSpan.left_eigenvector_eq_sum_weight_covectors_atEveryPrime p X.p2 H
    (fun σ => (M.U σ).map MvPowerSeries.constantCoeff) (fun i j => MvPowerSeries.constantCoeff (M.T i j))
    hHo hRep hDer ((1 : ℤ) - j)
  set Hf : Subgroup (padicInertiaSubgroup p) := H ⊓ (Finset.range J).inf Hk
  have hHfG : Hf ≤ M.act.G := inf_le_left.trans hHG
  refine ⟨Hf, hHo.inter (isOpen_finset_inf_subgroup _ Hk hHko), hHfG.trans M.pair.1,
    fun σ hσ u => M.pair.2.1 σ (hHfG hσ) u, fun φ hφ => ?_⟩
  let S : Set (M.V → ℂ_[p]) := {ψ | ∃ k : ℤ, k ≤ 1 ∧ isCyclotomicEigenHom p X.ρ M.V Hf k ψ}
  have hmem : φ ∈ Submodule.span ℂ_[p] S := by
    have e1 : φ = homOfCoordsLinearAtEveryPrime M (fun r => φ (M.b r)) :=
      funext fun v => CleanQuotientHodgeTate.cl_expand p X.proP M.V_open M.free φ hφ v
    obtain ⟨e, he, hsum⟩ := exists_eigenvector_sum_of_aeval_eq_zero _ J hN (fun r => φ (M.b r))
    rw [e1, hsum, map_sum]
    refine Submodule.sum_mem _ fun j hj => ?_
    obtain ⟨m, c, t, hc, het⟩ := hK j (e j) fun s => by
      have h1 := he j hj s
      simp only [Matrix.of_apply] at h1
      rw [h1]
      push_cast
      ring
    rw [het, map_sum]
    refine Submodule.sum_mem _ fun l _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(1 : ℤ) - j, by omega, ?_⟩)
    exact homOfCoords_eig_atEveryPrime M Hf hHfG _ (c l) fun σ hσ s =>
      hc l σ ((inf_le_right.trans (Finset.inf_le hj) : Hf ≤ Hk j) hσ) s
  obtain ⟨n, a, g, hg⟩ := Submodule.mem_span_set'.1 hmem
  choose k hk using fun i => (g i).2
  refine ⟨n, a, fun i => g i, k, hk, ?_⟩
  rw [← hg]
  funext u
  simp [Finset.sum_apply, smul_eq_mul]

end

end AbsoluteGrothendieck.CurveHodgeTateWeights.CurveSenOperator
