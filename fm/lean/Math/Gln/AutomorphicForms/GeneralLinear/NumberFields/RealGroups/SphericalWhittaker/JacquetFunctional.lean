import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.Steps
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Least
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂

theorem isLam {μ : Measure ℝ} (hμ : IsSelfDualMeasure μ) (n : ℕ) : IsLam (n := n) μ 1 (lam μ 1) := s_ArchimedeanWhittaker_St_lam ℝ μ n 1 hμ one_ne_zero

theorem ctk_II_lam {μ : Measure ℝ} (hμ : IsSelfDualMeasure μ) (n : ℕ) (L : List CharacterEntry) : Ctk (NormalisedPrincipalSeries L) (lam (n := n) μ 1 L) :=
  InductionInStagesFunctional.ctk s_ArchimedeanWhittaker_St_lam jacquetFunctionals_lst_holds μ hμ n L

theorem test_vector {μ : Measure ℝ} (hμ : IsSelfDualMeasure μ) (n : ℕ) (L : List CharacterEntry) : ∃ f ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n) L,
    Integrable (fun x => f (wl n * nN x) * ek (-(1 * sup 0 (nN x)))) (Measure.pi fun _ => μ) ∧ lam μ 1 L f ≠ 0 := by
  have := hμ.1
  by_contra! h
  have hk : Continuous fun x : {p : Fin n × Fin n // p.1 < p.2} → ℝ => ek (-(1 * sup 0 (nN x))) :=
    JacquetIntegralContinuity.continuous_addChar₄.comp (continuous_const.mul JacquetSwapFormula.sup_cont).neg
  have H : ∀ᵐ x ∂(Measure.pi fun _ : {p : Fin n × Fin n // p.1 < p.2} => μ), ek (-(1 * sup 0 (nN x))) = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hk.locallyIntegrable fun g hg hgc => ?_
    have g1 : ContDiff ℝ ∞ (fun x => (g x : ℂ)) := Complex.ofRealCLM.contDiff.comp hg
    have g2 : HasCompactSupport (fun x => (g x : ℂ)) := hgc.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)
    obtain ⟨f, hf, hfx⟩ := s_JacquetFunctionals_St_big1 ℝ n L (fun x => (g x : ℂ)) ⟨g1, g2⟩
    have hi : Integrable (fun x => f (wl n * nN x) * ek (-(1 * sup 0 (nN x)))) (Measure.pi fun _ => μ) := by
      simp only [hfx]
      exact (g1.continuous.mul hk).integrable_of_hasCompactSupport g2.mul_right
    have := (isLam hμ n).int L f hf hi
    rw [h f hf hi, UnipotentIntegral₂] at this
    simp only [hfx] at this
    simp only [Complex.real_smul]
    exact this.symm
  obtain ⟨x, hx⟩ := H.exists
  exact Complex.exp_ne_zero _ hx

theorem s_mul : St_mul := by
  intro μ n L L' Δ hμ sm fix mem
  have hl := isLam hμ n
  obtain ⟨N, C, hC⟩ := ctk_II_lam hμ n L
  obtain ⟨D, -, hD⟩ := JacquetOperatorBound.prodb s_JacquetFunctionals_St_k2 N Δ sm
  obtain ⟨a, ha⟩ := archimedeanWhittaker_unq_holds ℝ μ n 1 hμ one_ne_zero L' ((lam μ 1 L).comp (LinearMap.mulLeft ℂ Δ))
    ⟨N, C * D, fun f hf B hB => (hC _ (mem f hf) _ (hD f hf.1 B hB)).trans_eq (mul_assoc ..).symm⟩ fun f hf y hy => by
      refine Eq.trans (congrArg (lam μ 1 L) ?_) (hl.typ L _ (mem f hf) y hy)
      funext x; simp [fix x y hy]
  obtain ⟨f, hf, hi, h0⟩ := test_vector hμ n L'
  have u := fun x => ((unipotent_coordinates_haar_invariant ℝ μ hμ.1 n).1 x).1
  have e : ∀ x, (Δ * f) (wl n * nN x) * ek (-(1 * sup 0 (nN x))) = Δ (wl n) * (f (wl n * nN x) * ek (-(1 * sup 0 (nN x)))) := fun x => by
    rw [Pi.mul_apply, fix _ _ (u x), mul_assoc]
  have : a = Δ (wl n) := by
    refine mul_right_cancel₀ h0 ((ha f hf).symm.trans ?_)
    rw [hl.int L' f hf hi]
    refine (hl.int L _ (mem f hf) (by simp only [e]; exact hi.const_mul _)).trans ?_
    simp only [UnipotentIntegral₂, e, integral_const_mul]
  exact fun g hg => this ▸ ha g hg

end GeneralLinearForms.Least
