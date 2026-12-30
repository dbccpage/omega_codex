import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Unfolding

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanUnfolding
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

theorem norm_addChar₆ {𝕜 : Type} [RCLike 𝕜] (x : 𝕜) : ‖ek x‖ = 1 := by
  have : ek x = Complex.exp (((2 * Real.pi * dd 𝕜 * RCLike.re x : ℝ) : ℂ) * I) := by
    simp only [ek]; congr 1; push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem continuous_addChar₅ {𝕜 : Type} [RCLike 𝕜] : Continuous (ek : 𝕜 → ℂ) := by
  unfold ek
  have : Continuous fun x : 𝕜 => ((RCLike.re x : ℝ) : ℂ) := Complex.continuous_ofReal.comp RCLike.continuous_re
  fun_prop

theorem csup {𝕜 : Type} [RCLike 𝕜] {n : ℕ} : Continuous fun y : GL (Fin n) 𝕜 => sup 0 y := by
  unfold sup
  refine continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun b _ => ?_
  split_ifs
  · exact Units.continuous_val.matrix_elem a b
  · exact continuous_const

theorem main : ArchimedeanWhittaker.St_lam → JacquetFunctionals.St_k1 → JacquetFunctionals.InducedSpaceStability → ArchimedeanWhittakerIntegrals.UnipotentCoordinatesHaarInvariant → IwasawaDecompositionBounds₂ → JacquetIntegralConvergenceBound → ArchimedeanRankinSelberg.St_inf → WhittakerUnfolding₂ := by
  intro hlam hk1 hk1d hnh hiw hgk hinf 𝕜 _ _ _ μ hμ r ν hν
  obtain ⟨c, hc, -, H⟩ := hinf 𝕜 μ hμ.1 r ν hν
  obtain ⟨hn1, -, hn3, -⟩ := hnh 𝕜 μ hμ.1 r
  refine ⟨c, hc, fun X A κ hX hcone heq f hf hI => ?_⟩
  obtain ⟨C, hC⟩ := hgk 𝕜 μ hμ.1 r X hX hcone
  have hin : ∀ g : GL (Fin r) 𝕜, UnipotentIntegral₂ μ (fun y => A (y * g) * f (wl r * (y * g)) * κ (y * g)) = A g * Wf μ (-1) X f g * κ g := by
    intro g
    have hfg : (fun x => f (x * g)) ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := r) X := (hk1d 𝕜 r X f f hf hf).2.2.2.2 g
    have hcont : Continuous fun x => f (x * g) := (hk1 𝕜 r _ _ hfg.1 hfg.1).1
    obtain ⟨B, hB⟩ := ((hiw 𝕜 r).1.image hcont.norm).bddAbove
    have hi0 := (hC _ hfg B fun o ho => hB ⟨o, ho, rfl⟩).1
    have hi1 : Integrable (fun x => (fun x => f (x * g)) (wl r * nN x) * ek (-((-1 : 𝕜) * sup 0 (nN x : GL (Fin r) 𝕜)))) (Measure.pi fun _ => μ) := by
      refine hi0.mul_bdd (c := 1) ?_ ?_
      · exact (continuous_addChar₅.comp ((continuous_const.mul (csup.comp hn3)).neg)).aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun x => (norm_addChar₆ _).le
    have hl := (hlam 𝕜 μ r (-1) hμ (by simp)).int X _ hfg hi1
    simp only [Wf]
    rw [hl]
    unfold UnipotentIntegral₂
    rw [mul_right_comm, ← integral_const_mul]
    congr 1; funext x
    obtain ⟨e1, e2⟩ := heq (nN x) g (hn1 x).1
    beta_reduce
    rw [e1, e2]
    simp only [neg_mul, one_mul, neg_neg, mul_assoc]
    ring
  have := H _ hI
  simp only [hin] at this
  exact ⟨this.1, this.2.symm⟩

end GeneralLinearForms.Proofs₂.ArchimedeanUnfolding
