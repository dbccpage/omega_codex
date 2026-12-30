import Gln.Functoriality.Statements.RealGroups.PrincipalSeries.FourierCoefficientsGL2
import Gln.Functoriality.Statements.RealGroups.LanglandsQuotients.AnalyticComparison
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.MeasureLemmas
open Matrix MeasureTheory Complex
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.DiscreteSeriesFourierCoeff
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.D
variable {n : ℕ} {e : Fin n → ℕ} {u : Fin n → ℂ} {x : ℝ} {f : G ℝ n → ℂ}
def cw (x : ℝ) : G ℝ n →* ℂ := charCompDet (realCharHom 0 (-(x : ℂ)))
theorem detNormTwist_apply (x : ℝ) (g : G ℝ n) : cw x g = Complex.exp (-(x : ℂ) * Real.log ‖g.val.det‖) := by
  rw [cw, cdet_apply_eq_det, realCharHom_apply, chR, ofReal_cpow_eq_exp_log (abs_pos.2 g.det_ne_zero)]; simp [mul_comm]
theorem detNormTwist_ne_zero (x : ℝ) (g : G ℝ n) : cw x g ≠ 0 := by rw [detNormTwist_apply]; exact Complex.exp_ne_zero _
theorem detNormTwist_eq_one_of_mem_compact (x : ℝ) {k : G ℝ n} (hk : k ∈ MaximalCompactGL ℝ n) : cw x k = 1 := by
  have := congrArg det (mem_unitaryMaximalCompact.1 hk)
  simp only [det_mul, det_conjTranspose, det_one, star_trivial] at this
  have h : ‖k.val.det‖ = 1 := by
    rw [Real.norm_eq_abs]
    rcases mul_self_eq_one_iff.1 this with h | h <;> simp [h]
  rw [detNormTwist_apply, h]; simp
theorem tw_mem (h : f ∈ PrincipalSeriesSubmodule₂ (ch e u)) : mulFn (cw x) f ∈ PrincipalSeriesSubmodule₂ (ch e fun i => u i - x) :=
  mem_prin_congr (fun i y hy => by rw [realCharHom_apply, chR_mul _ _ _ _ hy, zero_add, neg_add_eq_sub])
    (cdet_mul_mem_prin (contDiffOn_realCharHom 0 (-(x : ℂ))) h)
theorem un (h : ∀ a, (u a).re = x) : LocalHarmonicAnalysis.Lr.I.Un (ch e fun i => u i - x) := ⟨fun a => (qc _ _).one, fun a y hy => by
  have s : ‖((SignType.sign y : ℝ) : ℂ)‖ = 1 := by
    rcases lt_or_gt_of_ne hy with l | l <;> simp [sign_neg, sign_pos, l]
  rw [ch, chR, norm_mul, norm_pow, s, one_pow, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos (abs_pos.2 hy)]
  simp [h a]⟩
theorem pr_mul_detNormTwist (f₀ : G ℝ n → ℂ) (g) : LocalHarmonicAnalysis.Lr.pr (mulFn (cw x) f₀) (mulFn (cw x) f) g = cw x g * LocalHarmonicAnalysis.Lr.pr f₀ f g := by
  rw [LocalHarmonicAnalysis.Lr.pr, LocalHarmonicAnalysis.Lr.pr, ← integral_const_mul]
  congr 1; funext k
  simp only [mulFn, LinearMap.coe_mk, AddHom.coe_mk, map_mul, detNormTwist_eq_one_of_mem_compact x k.2]
  simp; ring
theorem lieDeriv_zero (X) : lieDerivativeAlong (MonoidHom.id _) X (0 : G ℝ n → ℂ) = 0 := funext fun g => lD_eq_of_hasDerivAt (by simpa using hasDerivAt_const (0 : ℝ) (0 : ℂ))
theorem principalSeries_simple_of_re_eq (h : ∀ a, (u a).re = x) {N : Submodule ℂ (G ℝ n → ℂ)} (le : N ≤ PrincipalSeriesSubmodule₂ (ch e u)) (gk : IsGK N) :
    N = ⊥ ∨ N = PrincipalSeriesSubmodule₂ (ch e u) := by
  by_cases c : N = PrincipalSeriesSubmodule₂ (ch e u)
  · exact .inr c
  refine .inl ?_
  obtain ⟨f₁, h₁, hn⟩ : ∃ f₁ ∈ PrincipalSeriesSubmodule₂ (ch e u), f₁ ∉ N := by
    by_contra! H
    exact c (_root_.le_antisymm le H)
  obtain ⟨f₀, h₀, z, w⟩ := (InducedModule.sepa_holds ℝ n (ch e u) (PrincipalSeriesSubmodule₂ (ch e u)) le_rfl fun k hk f hf => InducedModule.PrincipalSeriesFinGen.rt_mem_PR hf hk).1 N le
    (fun k hk f hf => (gk f hf).2.2.1 k hk) f₁ h₁ hn
  have v := InducedModule.coefficientsDeterminedByJets ℝ n (ch e u) (ch e u) (N.prod ⊥) (fun a => ⟨qc _ _, qc _ _⟩) (by
    rintro ⟨f, g⟩ ⟨hf, hg⟩
    obtain rfl : g = 0 := hg
    refine ⟨le hf, zero_mem _, fun k hk => ⟨(gk f hf).2.2.1 k hk, ?_⟩, fun X => ⟨(gk f hf).2.2.2 X, ?_⟩⟩
    · show rt k (0 : G ℝ n → ℂ) = 0
      funext x; rfl
    · exact lieDeriv_zero X) f₀ h₀ 0 (zero_mem _) (by
    rintro ⟨f, g⟩ ⟨hf, hg⟩
    obtain rfl : g = 0 := hg
    simpa [LocalHarmonicAnalysis.Lr.pr] using z f hf)
  have f₀0 : mulFn (cw x) f₀ ≠ 0 := fun y => w (by
    have : f₀ = 0 := funext fun g => by
      have := congrFun y g
      simpa [mulFn, detNormTwist_ne_zero] using this
    simp [this, LocalHarmonicAnalysis.Lr.pr])
  refine (Submodule.eq_bot_iff _).2 fun f hf => ?_
  have p₀ := tw_mem (x := x) h₀
  have p₁ := tw_mem (x := x) (le hf)
  have := LocalHarmonicAnalysis.Lr.I.gn mackeyRow (un h) ⟨mulFn (cw x) f₀, LocalHarmonicAnalysis.Lr.G.continuous_of_smoothG p₀.1, p₀.2.2⟩ ⟨mulFn (cw x) f, LocalHarmonicAnalysis.Lr.G.continuous_of_smoothG p₁.1, p₁.2.2⟩
    (funext fun g => by
      have q := congrFun (v (f, 0) ⟨hf, rfl⟩) g
      have : LocalHarmonicAnalysis.Lr.pr f₀ f g = 0 := by simpa [LocalHarmonicAnalysis.Lr.pr] using q
      show LocalHarmonicAnalysis.Lr.pr _ _ g = 0
      rw [pr_mul_detNormTwist, this, mul_zero])
  rcases this with y | y
  · exact absurd y f₀0
  · refine funext fun g => ?_
    have := congrFun y g
    simpa [mulFn, detNormTwist_ne_zero] using this
end InducedModule.DiscreteSeriesFourierCoeff
end
