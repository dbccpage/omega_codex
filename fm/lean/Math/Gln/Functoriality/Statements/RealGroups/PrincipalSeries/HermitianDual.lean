import Gln.Functoriality.Statements.RealGroups.LanglandsQuotients.AnalyticComparison
import Gln.Functoriality.Statements.RealGroups.PrincipalSeries.FinitelyGenerated
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Statement
open Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace Nat ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.CompactPictureHermitianDual
open SymplecticTransfer LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.F InducedModule.CoefficientsDeterminedByJets₂
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {χ χ' χ'' : Fin n → 𝕜 → ℂ}
theorem eqv_star_of_mem_PR (hd : ∀ a x, x ≠ 0 → conj (χ a x) = (χ' a x)⁻¹) {f} (h : f ∈ PrincipalSeriesSubmodule₂ χ) :
    Eqv (fun a x => (χ' a x)⁻¹) (star f) := fun b g hb => by
  show conj (f (b * g)) = _ * conj (f g)
  rw [(show Eqv χ f from h.2.2) b g hb, map_mul, cB, cB, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [map_mul, hd a _ (tri_ne hb a)]
  congr 1
  have : ((Module.finrank ℝ 𝕜 : ℂ) * rhoB n a) = ((Module.finrank ℝ 𝕜 * (((n : ℝ) - 1) / 2 - a) : ℝ) : ℂ) := by
    simp [rhoB]
  rw [this, ← Complex.ofReal_cpow (norm_nonneg _), Complex.conj_ofReal]
theorem exists_mem_PR_eq_on_KK_of_agree (q : ∀ a, IsQuasiCharacter₂ (χ' a)) (ag : ∀ a x, ‖x‖ = 1 → χ a x = χ' a x) {f} (h : f ∈ PrincipalSeriesSubmodule₂ χ) :
    ∃ f' ∈ PrincipalSeriesSubmodule₂ χ', ∀ k ∈ MaximalCompactGL 𝕜 n, f' k = f k := by
  obtain ⟨v, a, b, -, c⟩ := (LocalHarmonicAnalysis.Lr.ext n).2.2 χ' f q fun t ht tt k hk => by
      rw [(show Eqv χ f from h.2.2) t k tt, cB]
      congr 1
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [L.tri_K ht tt, ag a _ (L.tri_K ht tt a)]; simp
  refine ⟨v, c h.1 ?_, b⟩
  have : FiniteDimensional ℂ _ := h.2.1
  refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ ((fun k => rt k f) '' (UnitaryMaximalCompact 𝕜 (Fin n) : Set _))).map
    (LinearMap.funLeft ℂ ℂ (Subtype.val : MaximalCompactGL 𝕜 n → G 𝕜 n))) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, rfl⟩
  exact ⟨_, BadulescuRenardClassification.rightTranslate_mem_span_translates f k.2, rfl⟩
theorem flip (q : ∀ a, IsQuasiCharacter₂ (χ' a)) (hd : ∀ a x, x ≠ 0 → conj (χ a x) = (χ' a x)⁻¹) {m h} (hm' : m ∈ PrincipalSeriesSubmodule₂ χ)
    (hh : h ∈ PrincipalSeriesSubmodule₂ χ') (g) : pr m h g⁻¹ = conj (pr h m g) := by
  rw [InducedModule.PrincipalSeriesFinGen.apply_inv_eq_integral_maximalCompact q (v := star m) ⟨(L.continuous_of_smoothG₄ hm'.1).star, eqv_star_of_mem_PR hd hm', fun k _ => rfl⟩ hh, LocalHarmonicAnalysis.Lr.pr, ← integral_conj]
  simp
theorem pr_congr_on_KK {a b : G 𝕜 n → ℂ} (h : ∀ k ∈ MaximalCompactGL 𝕜 n, a k = b k) (f) : pr a f = pr b f := funext fun g => by
  simp only [LocalHarmonicAnalysis.Lr.pr]; congr 1; funext k; rw [h k k.2]
theorem pr_one_congr_right_on_KK {a b : G 𝕜 n → ℂ} (h : ∀ k ∈ MaximalCompactGL 𝕜 n, a k = b k) (f) : pr f a 1 = pr f b 1 := by
  simp only [LocalHarmonicAnalysis.Lr.pr, mul_one]; congr 1; funext k; rw [h k k.2]
theorem pr_rt_left {k0 : G 𝕜 n} (hk : k0 ∈ MaximalCompactGL 𝕜 n) (a f : G 𝕜 n → ℂ) (g) : pr (rt k0 a) f g = pr a f (k0⁻¹ * g) := by
  have := integral_mul_right_eq_self (μ := hm (MaximalCompactGL 𝕜 n)) (fun k => conj (a k) * f (k * (k0⁻¹ * g))) ⟨k0, hk⟩
  simp only [Subgroup.coe_mul, mul_assoc, mul_inv_cancel_left] at this
  exact this
theorem pr_rt_right (k : G 𝕜 n) (a f : G 𝕜 n → ℂ) (g) : pr a (rt k f) g = pr a f (g * k) := by
  simp only [LocalHarmonicAnalysis.Lr.pr, rt, mul_assoc]
theorem lie_pr_lD_eq_neg_pr_lD (q : ∀ a, IsQuasiCharacter₂ (χ' a)) (hd : ∀ a x, x ≠ 0 → conj (χ a x) = (χ' a x)⁻¹) {m h} (hm' : m ∈ PrincipalSeriesSubmodule₂ χ)
    (hh : h ∈ PrincipalSeriesSubmodule₂ χ') (X) : pr m (lD X h) 1 = - pr (lD X m) h 1 := by
  have c1 := L.continuous_of_smoothG₄ hm'.1
  have c2 := L.continuous_of_smoothG₄ hh.1
  have c3 : Continuous (lD X m) := L.continuous_of_smoothG₄ (smoothG_lieDerivative hm'.1 X)
  have c4 : Continuous (lD X h) := L.continuous_of_smoothG₄ (smoothG_lieDerivative hh.1 X)
  have e : EqD (h * star m) := by
    have := L.inDualPrincipalSeries_of_eqv_inv q (show Eqv χ' h from hh.2.2) (eqv_star_of_mem_PR hd hm') 1 1
    simp only [mul_one] at this
    exact this
  rw [eq_neg_iff_add_eq_zero, LocalHarmonicAnalysis.Lr.pr, LocalHarmonicAnalysis.Lr.pr, ← integral_add (L.integrable_of_continuous_compactSpace _ (by fun_prop)) (L.integrable_of_continuous_compactSpace _ (by fun_prop)),
    ← C.inv_lie LocalHarmonicAnalysis.Lr.inv (smoothG_mul hh.1 (smoothG_star hm'.1)) e X]
  refine integral_congr_ae (.of_forall fun k => (lD_eq_of_hasDerivAt ?_).symm)
  have := (hasDerivAt_lD_of_smoothG hh.1 X k).fun_mul (hasDerivAt_lD_of_smoothG hm'.1 X k).star
  refine HasDerivAt.congr_deriv this ?_
  simp [expG_zero]; ring
def perp (χ' : Fin n → 𝕜 → ℂ) (N : Submodule ℂ (G 𝕜 n → ℂ)) (hN : N ≤ PrincipalSeriesSubmodule₂ χ) : Submodule ℂ (G 𝕜 n → ℂ) where
  carrier := {h | h ∈ PrincipalSeriesSubmodule₂ χ' ∧ ∀ m ∈ N, pr m h 1 = 0}
  zero_mem' := ⟨zero_mem _, fun m _ => by simp [LocalHarmonicAnalysis.Lr.pr]⟩
  add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, fun m hm' => by
    have c1 := L.continuous_of_smoothG₄ (hN hm').1
    have c2 := L.continuous_of_smoothG₄ ha.1.1
    have c3 := L.continuous_of_smoothG₄ hb.1.1
    have := (integral_add (μ := hm (MaximalCompactGL 𝕜 n)) (f := fun k => conj (m k) * a (k * 1)) (g := fun k => conj (m k) * b (k * 1))
      (L.integrable_of_continuous_compactSpace _ (by fun_prop)) (L.integrable_of_continuous_compactSpace _ (by fun_prop))).trans (congrArg₂ (· + ·) (ha.2 m hm') (hb.2 m hm'))
    simpa [LocalHarmonicAnalysis.Lr.pr, mul_add] using this⟩
  smul_mem' := fun c a ha => ⟨Submodule.smul_mem _ c ha.1, fun m hm' => by
    have := ha.2 m hm'
    simp only [LocalHarmonicAnalysis.Lr.pr, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c] at this ⊢
    rw [integral_const_mul, this, mul_zero]⟩
theorem isGK_perp (q : ∀ a, IsQuasiCharacter₂ (χ' a)) (hd : ∀ a x, x ≠ 0 → conj (χ a x) = (χ' a x)⁻¹) {N} (hN : N ≤ PrincipalSeriesSubmodule₂ χ) (gN : IsGK N) :
    IsGK (perp χ' N hN) := fun h hh => by
  have g := (span_principalSeriesKFinite χ' ▸ isGK_span_prin : IsGK (PrincipalSeriesSubmodule₂ χ')) h hh.1
  refine ⟨g.1, g.2.1, fun k hk => ⟨g.2.2.1 k hk, fun m hm' => ?_⟩, fun X => ⟨g.2.2.2 X, fun m hm' => ?_⟩⟩
  · have := hh.2 _ ((gN m hm').2.2.1 k⁻¹ (inv_mem hk))
    rw [pr_rt_left (inv_mem hk), inv_inv, mul_one] at this
    rw [pr_rt_right, one_mul, this]
  · rw [lie_pr_lD_eq_neg_pr_lD q hd (hN hm') hh.1, hh.2 _ ((gN m hm').2.2.2 X), neg_zero]
theorem proj (q : ∀ a, IsQuasiCharacter₂ (χ a)) {Q N : Submodule ℂ (G 𝕜 n → ℂ)} (le : Q ≤ PrincipalSeriesSubmodule₂ χ) (gQ : IsGK Q) (hN : N ≤ Q) (gN : IsGK N)
    {h} (hh : h ∈ PrincipalSeriesSubmodule₂ χ) : ∃ f₀ ∈ Q, ∀ m ∈ N, pr h m = pr f₀ m := by
  let u : PrincipalSubmoduleCarrier (gdP χ) := ⟨h, hh⟩
  obtain ⟨m, a, b, e⟩ := inner_sum' (rK _) (rK_u _) u (rK_fin _ u)
  obtain ⟨f, k1, k2⟩ := rzP χ Q (fun k hk f hf => (gQ f hf).2.2.1 k hk) (innerₛₗ ℂ u) a (fun i f _ => ⟪b i, f⟫_ℂ)
    fun k f _ => e k f
  let Γ : Submodule ℂ (GLFunction n 𝕜 × GLFunction n 𝕜) := N.map (LinearMap.prod LinearMap.id LinearMap.id)
  have := InducedModule.coefficientsDeterminedByJets 𝕜 n χ χ Γ (fun a => ⟨q a, q a⟩) (by
    rintro _ ⟨m, hm', rfl⟩
    exact ⟨le (hN hm'), le (hN hm'), fun k hk => ⟨_, (gN m hm').2.2.1 k hk, rfl⟩,
      fun X => ⟨_, (gN m hm').2.2.2 X, rfl⟩⟩) h hh (vl _ f) (le k1) (by
    rintro _ ⟨m, hm', rfl⟩
    exact (inner_eq_pr_vl _ u ⟨m, le (hN hm')⟩).symm.trans ((k2 ⟨m, le (hN hm')⟩ (hN hm')).trans (inner_eq_pr_vl _ _ _)))
  exact ⟨vl _ f, k1, fun m hm' => this (m, m) ⟨m, hm', rfl⟩⟩
theorem eq_zero_of_pr_self_eq_zero {f} (h : f ∈ PrincipalSeriesSubmodule₂ χ) (z : pr f f 1 = 0) : f = 0 := by
  let u : PrincipalSubmoduleCarrier (gdP χ) := ⟨f, h⟩
  have : u = 0 := inner_self_eq_zero (𝕜 := ℂ).1 ((inner_eq_pr_vl (gdP χ) u u).trans z)
  exact congrArg (vl (gdP χ)) this |>.trans (map_zero _)
end InducedModule.CompactPictureHermitianDual
end
