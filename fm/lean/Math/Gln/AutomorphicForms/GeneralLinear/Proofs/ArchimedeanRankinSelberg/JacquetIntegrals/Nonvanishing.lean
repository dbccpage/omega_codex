import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.TorusBoundsConcatenation
import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.BruhatCellSections

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetFunctionalNonvanishing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

theorem addChar_mul_addChar_neg {𝕜 : Type} [RCLike 𝕜] (x : 𝕜) : ek x * ek (-x) = 1 := by
  simp only [ek, ← Complex.exp_add]; simp

theorem main : ArchimedeanWhittaker.St_lam → JacquetFunctionals.St_big1 → ArchimedeanWhittakerIntegrals.UnipotentCoordinatesHaarInvariant → JacquetFunctionalNonzero := by
  intro hlam norms_le_uniformBound hnh 𝕜 _ _ _ μ n c hμ hc L _
  have := hμ.1
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have hH : (Measure.pi fun _ : {p : Fin n × Fin n // p.1 < p.2} => μ).IsAddHaarMeasure := inferInstance
  obtain ⟨hn1, -⟩ := hnh 𝕜 μ hμ.1 n
  have hS : ∀ u : {p : Fin n × Fin n // p.1 < p.2} → 𝕜, sup 0 (nN u : GL (Fin n) 𝕜) = ∑ a : Fin n, ∑ b : Fin n, if h : a.val + 1 = b.val then u ⟨(a, b), Fin.lt_def.mpr (by show a.val < b.val; omega)⟩ else 0 := by
    intro u
    unfold sup
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases h : a.val + 1 = b.val
    · rw [if_pos ⟨Nat.zero_le _, h⟩, dif_pos h]
      exact congrFun (hn1 u).2 ⟨(a, b), Fin.lt_def.mpr (by show a.val < b.val; omega)⟩
    · rw [if_neg (fun hh => h hh.2), dif_neg h]
  have hcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun u : {p : Fin n × Fin n // p.1 < p.2} → 𝕜 => ek (c * sup 0 (nN u : GL (Fin n) 𝕜)) := by
    have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun u : {p : Fin n × Fin n // p.1 < p.2} → 𝕜 => sup 0 (nN u : GL (Fin n) 𝕜) := by
      simp only [hS]
      refine ContDiff.sum fun a _ => ContDiff.sum fun b _ => ?_
      by_cases h : a.val + 1 = b.val
      · simp only [dif_pos h]; exact contDiff_apply ℝ 𝕜 _
      · simp only [dif_neg h]; exact contDiff_const
    have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun u : {p : Fin n × Fin n // p.1 < p.2} → 𝕜 => ((RCLike.re (c * sup 0 (nN u : GL (Fin n) 𝕜)) : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp ((RCLike.reCLM (K := 𝕜)).contDiff.comp (contDiff_const.mul h1))
    unfold ek
    exact (contDiff_const.mul h2).cexp
  let b : ContDiffBump (0 : {p : Fin n × Fin n // p.1 < p.2} → 𝕜) := ⟨1, 2, one_pos, by norm_num⟩
  let φ : ({p : Fin n × Fin n // p.1 < p.2} → 𝕜) → ℂ := fun u => ((b u : ℝ) : ℂ) * ek (c * sup 0 (nN u : GL (Fin n) 𝕜))
  have hφ : JacquetFunctionals.IsSmoothCompactlySupported φ := ⟨(Complex.ofRealCLM.contDiff.comp b.contDiff).mul hcd, (b.hasCompactSupport.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)).mul_right⟩
  obtain ⟨f, hf, hff⟩ := norms_le_uniformBound 𝕜 n L φ hφ
  refine ⟨f, hf, ?_⟩
  have e : (fun x => f (wl n * nN x) * ek (-(c * sup 0 (nN x : GL (Fin n) 𝕜)))) = fun x => ((b x : ℝ) : ℂ) := by
    funext x
    rw [hff]
    have := addChar_mul_addChar_neg (c * sup 0 (nN x : GL (Fin n) 𝕜))
    simp only [φ]
    linear_combination ((b x : ℝ) : ℂ) * this
  have hint : Integrable (fun x => f (wl n * nN x) * ek (-(c * sup 0 (nN x : GL (Fin n) 𝕜)))) (Measure.pi fun _ => μ) := by
    rw [e]; exact b.integrable.ofReal
  rw [(hlam 𝕜 μ n c hμ hc).int L f hf hint]
  unfold UnipotentIntegral₂
  rw [e, integral_complex_ofReal]
  exact_mod_cast (b.integral_pos (μ := Measure.pi fun _ => μ)).ne'

end GeneralLinearForms.Proofs₂.JacquetFunctionalNonvanishing
