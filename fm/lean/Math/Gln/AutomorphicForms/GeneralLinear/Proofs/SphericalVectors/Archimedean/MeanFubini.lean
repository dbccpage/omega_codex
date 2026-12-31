import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.ArchimedeanGlobal
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.GodementJacquet.CoefficientFubini
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.VerticalStrips.StripFamilyStep
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.FourierCoefficients.Continuity
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.FourierCoefficients.Part04

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanSphericalMean
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.SphericalVectors GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem norm_unitaryWeight_mul_le {F : G k n → ℂ} {C : ℝ} (hb : ∀ g, ‖F g‖ ≤ C) {o : GL (Fin n) 𝕜} (ho : ‖bK o‖ ≤ 2) (g : G k n) :
    ‖bK o * F g‖ ≤ 2 * C := by
  rw [norm_mul]
  exact mul_le_mul ho (hb g) (norm_nonneg _) (by norm_num)

theorem norm_weightedMean_le₂ (ν : Measure (GL (Fin n) 𝕜)) [IsProbabilityMeasure ν] (j : GL (Fin n) 𝕜 →* G k n)
    (h2 : ∀ᵐ o ∂ν, ‖bK o‖ ≤ 2) {F : G k n → ℂ} {C : ℝ} (hb : ∀ g, ‖F g‖ ≤ C) (g : G k n) :
    ‖mK ν j F g‖ ≤ 2 * C := by
  have := norm_integral_le_of_norm_le_const (h2.mono fun o ho => norm_unitaryWeight_mul_le hb ho (g * j o))
  simpa [mK] using this

theorem cont [AdeleTopologyProperties k] (ν : Measure (GL (Fin n) 𝕜)) [IsProbabilityMeasure ν] (j : GL (Fin n) 𝕜 →* G k n) (hj : Continuous j)
    (hw : Continuous (bK : GL (Fin n) 𝕜 → ℂ)) (h2 : ∀ᵐ o ∂ν, ‖bK o‖ ≤ 2) {F : G k n → ℂ} {C : ℝ} (hF : Continuous F)
    (hb : ∀ g, ‖F g‖ ≤ C) : Continuous (mK ν j F) := by
  refine continuous_iff_continuousAt.2 fun g0 => ?_
  refine continuousAt_of_dominated (bound := fun _ => 2 * C)
    (Eventually.of_forall fun g => (hw.mul (hF.comp (continuous_const.mul hj))).aestronglyMeasurable) ?_
    (integrable_const _)
    (Eventually.of_forall fun a => (continuous_const.mul (hF.comp (continuous_id.mul continuous_const))).continuousAt)
  exact Eventually.of_forall fun g => h2.mono fun o ho => norm_unitaryWeight_mul_le hb ho _

theorem fx (ν : Measure (GL (Fin n) 𝕜)) (j : GL (Fin n) 𝕜 →* G k n) (hj : Continuous j)
    (hw : Continuous (bK : GL (Fin n) 𝕜 → ℂ)) {F : G k n → ℂ} (hF : Continuous F) {κ : GL (Fin n) 𝕜}
    (hm : ν.map (κ * ·) = ν) (hk : ∀ o, bK (κ * o) = bK o) (g : G k n) : mK ν j F (g * j κ) = mK ν j F g := by
  have hc : Continuous fun o : GL (Fin n) 𝕜 => bK o * F (g * j o) := hw.mul (hF.comp (continuous_const.mul hj))
  have e := integral_map (μ := ν) (φ := (κ * ·)) (continuous_const.mul continuous_id).measurable.aemeasurable
    hc.aestronglyMeasurable
  rw [hm] at e
  unfold mK
  rw [e]
  congr 1; funext o
  rw [hk, map_mul, mul_assoc]

theorem fubini_avg_compact_mean_eq_integral_avg [AdeleTopologyProperties k] (ha : St_avg) (ν : Measure (GL (Fin n) 𝕜)) [IsProbabilityMeasure ν] (j : GL (Fin n) 𝕜 →* G k n)
    (hj : Continuous j) (hw : Continuous (bK : GL (Fin n) 𝕜 → ℂ)) (h2 : ∀ᵐ o ∂ν, ‖bK o‖ ≤ 2) {F : G k n → ℂ} {C : ℝ}
    (hF : Continuous F) (hb : ∀ g, ‖F g‖ ≤ C) {κ : Type} [Fintype κ] {u : (κ → Ad k) → G k n} (hu : Continuous u)
    {χ : (κ → Ad k) → ℂ} (hχ : Continuous χ) (h1 : ∀ x, ‖χ x‖ ≤ 1) (g : G k n) :
    avg (fun x => mK ν j F (u x * g) * χ x) = ∫ o, bK o * avg (fun x => F (u x * (g * j o)) * χ x) ∂ν := by
  have A := ha k κ
  have := A.prob
  let f : (κ → Ad k) → GL (Fin n) 𝕜 → ℂ := fun x o => bK o * F (u x * g * j o) * χ x
  have cf : Continuous (Function.uncurry f) :=
    ((hw.comp continuous_snd).mul (hF.comp (((hu.comp continuous_fst).mul continuous_const).mul
      (hj.comp continuous_snd)))).mul (hχ.comp continuous_fst)
  have hC : 0 ≤ 2 * C := by have := (norm_nonneg _).trans (hb 1); linarith
  have hi : Integrable (Function.uncurry f) (((muP k κ).restrict (Set.univ.pi fun _ => D0 k)).prod ν) := by
    refine Integrable.of_bound cf.aestronglyMeasurable (2 * C) ?_
    refine (Measure.quasiMeasurePreserving_snd.ae h2).mono fun q hq => ?_
    show ‖bK q.2 * F (u q.1 * g * j q.2) * χ q.1‖ ≤ 2 * C
    rw [norm_mul]
    exact (mul_le_mul (norm_unitaryWeight_mul_le hb hq _) (h1 _) (norm_nonneg _) hC).trans (by rw [mul_one])
  calc avg (fun x => mK ν j F (u x * g) * χ x)
      = ∫ x, ∫ o, f x o ∂ν ∂((muP k κ).restrict (Set.univ.pi fun _ => D0 k)) := by
        unfold avg mK
        exact integral_congr_ae (Eventually.of_forall fun x => (integral_mul_const _ _).symm)
    _ = ∫ o, ∫ x, f x o ∂((muP k κ).restrict (Set.univ.pi fun _ => D0 k)) ∂ν := integral_integral_swap hi
    _ = _ := by
        unfold avg
        congr 1; funext o
        rw [← integral_const_mul]
        congr 1; funext x
        simp only [f]
        rw [mul_assoc (u x), mul_assoc]

end GeneralLinearForms.Proofs₂.ArchimedeanSphericalMean
