import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.EulerProduct.CellIntegral
import Gln.AutomorphicForms.GeneralLinear.NumberFieldPlaces.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EulerProductOnePlace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem enorm_mul_ofReal_zpow (c : ℂ) (x : ℝ) (hx : 0 < x) (r : ℤ) : ‖c * (x : ℂ) ^ r‖ₑ = ENNReal.ofReal (x ^ r) * ‖c‖ₑ := by
  have : ((x : ℂ) ^ r) = ((x ^ r : ℝ) : ℂ) := by push_cast; rfl
  rw [enorm_mul, this, mul_comm, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem main : NumberFieldPlaces.St_q1 → SymmetricFunctions.LocalIwasawaDecomposition₃ → AdelicAnalysis.St_bas → AdelicAnalysis.St_box → AdelicAnalysis.St_cmp → AdelicAnalysis.AllIdeleLogNormProperties → St_mat → St_trans → St_mod → St_eu1 := by
  intro hq1 hi hbas _ hcmp hln hm htr hmod k _ _ _ n v ϖ H c hϖ hH hz hc
  have hb := hbas k
  have hl := hln k
  have hcm := hcmp k n
  have hq : 0 < q v := lt_of_lt_of_le (by norm_num) ((hq1 k).1 v)
  have mP := fun l => (P_clopen hi hb hcm v ϖ hϖ l).2.measurableSet
  have mN : MeasurableSet {g : G k n | NK v g} := by rw [← P_zero hm v ϖ]; exact mP 0
  have hc' : ∀ l, ∀ g ∈ {g : G k n | NK v g}, H (finitePlaceEmbedding v (dg (wt v ϖ l)) * g) = c l * H g := fun l g hg => hc g l hg
  refine ⟨?_, ?_, ?_⟩
  · rw [← P_zero hm v ϖ]; exact P_clopen hi hb hcm v ϖ hϖ 0
  · have e : ∀ l, ∫⁻ g in P v ϖ l, ‖H g‖ₑ ∂qm k n 0 =
        ‖c l * (q v : ℂ) ^ twoRhoPairing l‖ₑ * ∫⁻ g in {g | NK v g}, ‖H g‖ₑ ∂qm k n 0 := by
      intro l
      rw [pieceL hi hm hmod hb hl hcm v hq ϖ hϖ l (fun g => ‖H g‖ₑ) hH.enorm (fun y g hy => by simp only [hz y g hy]),
        enorm_mul_ofReal_zpow _ _ hq, mul_assoc, ← lintegral_const_mul _ hH.enorm]
      congr 1
      refine setLIntegral_congr_fun mN fun g hg => ?_
      rw [hc' l g hg, enorm_mul]
    rw [← ENNReal.tsum_mul_right, ← tsum_congr e, ← lintegral_iUnion mP (P_disj hi v ϖ hϖ), P_union hi v ϖ hϖ,
      Measure.restrict_univ]
  · intro hint
    have e : ∀ l, ∫ g in P v ϖ l, H g ∂qm k n 0 = c l * (q v : ℂ) ^ twoRhoPairing l * ∫ g in {g | NK v g}, H g ∂qm k n 0 := by
      intro l
      have := (htr _ _ ((qm k n 0).restrict (P v ϖ l)) ((qm k n 0).restrict {g | NK v g}) H (fun g => c l * H g)
        (q v ^ twoRhoPairing l) (by positivity) hH (hH.const_mul _) ?_).2
      · rw [this, integral_const_mul]; push_cast; ring
      · intro h hh _
        rw [pieceL hi hm hmod hb hl hcm v hq ϖ hϖ l (fun g => h (H g)) (hh.comp hH) (fun y g hy => by simp only [hz y g hy])]
        congr 1
        refine setLIntegral_congr_fun mN fun g hg => ?_
        rw [hc' l g hg]
    have := hasSum_integral_iUnion mP (P_disj hi v ϖ hϖ) (f := H) (μ := qm k n 0) hint.integrableOn
    rw [P_union hi v ϖ hϖ, Measure.restrict_univ] at this
    simpa only [e] using this

end GeneralLinearForms.Proofs₂.EulerProductOnePlace
