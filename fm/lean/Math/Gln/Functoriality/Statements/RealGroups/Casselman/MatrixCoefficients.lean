import Gln.Functoriality.Statements.RealGroups.LanglandsQuotients.AnalyticComparison
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Statement
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SphericalFunctions
open Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace Nat ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.CasselmanWordLemma
open SymplecticTransfer LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.F InducedModule InducedModule.CoefficientsDeterminedByJets₂
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {χ χ' : Fin n → 𝕜 → ℂ}
theorem matrixCoeff_eq_of_eq_at_point (Γ : Submodule ℂ (GLFunction n 𝕜 × GLFunction n 𝕜)) (q : ∀ a, IsQuasiCharacter₂ (χ a) ∧ IsQuasiCharacter₂ (χ' a))
  (hΓ : ∀ p ∈ Γ, p.1 ∈ PrincipalSeriesSubmodule₂ χ ∧ p.2 ∈ PrincipalSeriesSubmodule₂ χ' ∧ (∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), (rt k p.1, rt k p.2) ∈ Γ) ∧
    ∀ X, (lieDerivativeAlong (.id _) X p.1, lieDerivativeAlong (.id _) X p.2) ∈ Γ) (f₀) (h₀ : f₀ ∈ PrincipalSeriesSubmodule₂ χ) (f₀') (h₀' : f₀' ∈ PrincipalSeriesSubmodule₂ χ') (g₀)
    (h1 : ∀ p ∈ Γ, pr f₀ p.1 g₀ = pr f₀' p.2 g₀) : ∀ p ∈ Γ, pr f₀ p.1 = pr f₀' p.2 := by
  have h := gdP χ
  have h' := gdP χ'
  let Q : G 𝕜 n → Prop := fun g => ∀ p ∈ Γ, pr f₀ p.1 g = pr f₀' p.2 g
  have key : ∀ x g, Q g → Q (g * x) := gl_gen (P := fun x => ∀ g, Q g → Q (g * x)) (fun k hk g H p hp => by
      have := H _ ((hΓ p hp).2.2.1 k hk)
      simpa only [LocalHarmonicAnalysis.Lr.pr, rt, mul_assoc] using this) (fun X g H p hp => ?_)
    fun a b p r g H => by rw [← mul_assoc]; exact r _ (p _ H)
  · exact fun p hp => funext fun g => by simpa only [mul_inv_cancel_left] using key (g₀⁻¹ * g) g₀ h1 p hp
  let f : PrincipalSubmoduleCarrier h := ⟨p.1, (hΓ p hp).1⟩
  let f' : PrincipalSubmoduleCarrier h' := ⟨p.2, (hΓ p hp).2.1⟩
  let u : PrincipalSubmoduleCarrier h := ⟨f₀, h₀⟩
  let u' : PrincipalSubmoduleCarrier h' := ⟨f₀', h₀'⟩
  obtain ⟨R, R0, hR⟩ := growth_P h X f
  obtain ⟨R', R0', hR'⟩ := growth_P h' X f'
  obtain ⟨C, C0, hC⟩ := exists_norm_pairing_le₂ h LocalHarmonicAnalysis.Lr.ext LocalHarmonicAnalysis.Lr.inv (fun i => (q i).1) u (γ := fun t => g * matrixExpGL X t)
    (continuous_const.mul (continuous_expG X))
  obtain ⟨C', C0', hC'⟩ := exists_norm_pairing_le₂ h' LocalHarmonicAnalysis.Lr.ext LocalHarmonicAnalysis.Lr.inv (fun i => (q i).2) u' (γ := fun t => g * matrixExpGL X t)
    (continuous_const.mul (continuous_expG X))
  have tm : ∀ m, (vl h ((LieAlgebraActionOnModule h X ^ m) f), vl h' ((LieAlgebraActionOnModule h' X ^ m) f')) ∈ Γ := fun m => by
    induction m with
    | zero => exact hp
    | succ m ih => rw [pow_succ', pow_succ']; exact (hΓ _ ih).2.2.2 X
  refine sub_eq_zero.1 (eq_zero_of_deriv_factorial_bound (f := fun m t => pr (vl h u) (vl h ((LieAlgebraActionOnModule h X ^ m) f)) (g * matrixExpGL X t) -
    pr (vl h' u') (vl h' ((LieAlgebraActionOnModule h' X ^ m) f')) (g * matrixExpGL X t)) (C := C * ‖f‖ + C' * ‖f'‖) (R := R + R')
    (fun m t => HasDerivAt.sub ?_ ?_) (by positivity) (fun m t ht => (norm_sub_le _ _).trans ?_) fun m => ?_)
  · rw [pow_succ']; exact hasDerivAt_pr_mul_expG (continuous_of_smooth_on_generalLinear (sm u)) (sm _) X g t
  · rw [pow_succ']; exact hasDerivAt_pr_mul_expG (continuous_of_smooth_on_generalLinear (sm u')) (sm _) X g t
  · refine (add_le_add (hC t ht _) (hC' t ht _)).trans ?_
    calc _ ≤ C * (‖f‖ * (R + R') ^ m * m !) + C' * (‖f'‖ * (R + R') ^ m * m !) := by
          gcongr
          · exact (hR m).trans (by gcongr; linarith)
          · exact (hR' m).trans (by gcongr; linarith)
      _ = _ := by ring
  · simp only [expG_zero, mul_one]; exact sub_eq_zero.2 (H _ (tm m))
theorem coefficientPairing_zero (f g : _) : pr (𝕜 := 𝕜) (n := n) f 0 g = 0 := by simp [LocalHarmonicAnalysis.Lr.pr]
theorem matrixCoeff_eq_zero_of_eq_zero_at_point (q : ∀ a, IsQuasiCharacter₂ (χ a)) {N : Submodule ℂ (GLFunction n 𝕜)} (le : N ≤ PrincipalSeriesSubmodule₂ χ) (gN : IsGK N) {f₀} (h₀ : f₀ ∈ PrincipalSeriesSubmodule₂ χ) (g₀)
    (h1 : ∀ y ∈ N, pr f₀ y g₀ = 0) : ∀ y ∈ N, ∀ g, pr f₀ y g = 0 := fun y hy g => by
  have := matrixCoeff_eq_of_eq_at_point (χ := χ) (χ' := χ) (N.prod ⊥) (fun a => ⟨q a, q a⟩) (by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    obtain rfl : b = 0 := hb
    exact ⟨le ha, zero_mem _, fun k hk => ⟨(gN a ha).2.2.1 k hk, rfl⟩, fun X => ⟨(gN a ha).2.2.2 X,
      funext fun g => by simp [lieDerivativeAlong]⟩⟩) f₀ h₀ f₀ h₀ g₀ (by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    obtain rfl : b = 0 := hb
    exact (h1 a ha).trans (coefficientPairing_zero _ _).symm) (y, 0) ⟨hy, rfl⟩
  exact (congrFun this g).trans (coefficientPairing_zero _ _)
theorem pr_conj (q : ∀ a, IsQuasiCharacter₂ (χ a) ∧ IsQuasiCharacter₂ (χ' a) ∧ ∀ x, x ≠ 0 → conj (χ' a x) * χ a x = 1) {v y} (hv : v ∈ PrincipalSeriesSubmodule₂ χ')
    (hy : y ∈ PrincipalSeriesSubmodule₂ χ) (g X) : pr (lD (Ad g X) v) y g = -pr v (lD X y) g := by
  have e : Eqv (fun a x => (χ a x)⁻¹) (star v) := fun b x hb => by
    rw [(star_mem_prin hv).2.2 b x hb, cB]
    congr 1
    refine Finset.prod_congr rfl fun a _ => ?_
    congr 1
    exact eq_inv_of_mul_eq_one_left ((q a).2.2 _ (tri_ne hb a))
  have d := L.inDualPrincipalSeries_of_eqv_inv (fun a => (q a).1) (show Eqv χ y from hy.2.2) e g 1
  simp only [mul_one] at d
  have s1 := (star_mem_prin hv).1
  have s2 := smoothG_rightTranslate hy.1 g
  have := C.inv_lie LocalHarmonicAnalysis.Lr.inv (smoothG_mul s2 s1) d (Ad g X)
  rw [eq_neg_iff_add_eq_zero, ← this, LocalHarmonicAnalysis.Lr.pr, LocalHarmonicAnalysis.Lr.pr, ← integral_add]
  · refine integral_congr_ae (.of_forall fun k => (lD_eq_of_hasDerivAt ?_).symm)
    have := (hasDerivAt_lD_of_smoothG s2 (Ad g X) k).fun_mul (hasDerivAt_lD_of_smoothG hv.1 (Ad g X) k).star
    have r := congrFun (rt_lD_eq_lD_conj (f := y) X g) k
    refine this.congr_deriv ?_
    have r' : lD (Ad g X) (rt g y) k = lD X y (k * g) := r.symm
    rw [r', expG_zero, mul_one]
    simp only [rt, RCLike.star_def]; ring
  · have := continuous_of_smooth_on_generalLinear (smoothG_lieDerivative hv.1 (Ad g X)); have := continuous_of_smooth_on_generalLinear hy.1
    exact integrable_of_continuous_of_finiteMeasure _ (by fun_prop)
  · have := continuous_of_smooth_on_generalLinear (smoothG_lieDerivative hy.1 X); have := continuous_of_smooth_on_generalLinear hv.1
    exact integrable_of_continuous_of_finiteMeasure _ (by fun_prop)
theorem ex_dual (q : ∀ a, IsQuasiCharacter₂ (χ a) ∧ IsQuasiCharacter₂ (χ' a) ∧ ∀ x, x ≠ 0 → conj (χ' a x) * χ a x = 1) {f} (hf : f ∈ PrincipalSeriesSubmodule₂ χ) :
    ∃ v ∈ PrincipalSeriesSubmodule₂ χ', pr v = pr f := by
  obtain ⟨v, a, b, -, c⟩ := (LocalHarmonicAnalysis.Lr.ext n).2.2 χ' f (fun a => (q a).2.1) fun t ht tt k hk => by
    rw [(show Eqv χ f from hf.2.2) t k tt, B.borelCharacter_of_mem_maximalCompact tt ht]
    congr 1
    refine Finset.prod_congr rfl fun a _ => ?_
    have u := (q a).2.1.un _ (B.norm_diag_eq_one_of_triangular_compact tt ht a)
    have w := (q a).2.2 _ (tri_ne tt a)
    have : χ' a (t.val a a) * conj (χ' a (t.val a a)) = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, u]; simp
    linear_combination χ' a (t.val a a) * w - χ a (t.val a a) * this
  refine ⟨v, c hf.1 ?_, funext fun y => funext fun g => ?_⟩
  · have : FiniteDimensional ℂ _ := hf.2.1
    refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ ((fun k => rt k f) '' UnitaryMaximalCompact 𝕜 (Fin n))).map
      (LinearMap.funLeft ℂ ℂ (Subtype.val : MaximalCompactGL 𝕜 n → _))) (Submodule.span_le.2 ?_)
    rintro _ ⟨k, rfl⟩
    exact ⟨_, rightTranslate_mem_span_translates f k.2, rfl⟩
  · simp only [LocalHarmonicAnalysis.Lr.pr]; congr 1; funext k; rw [b k k.2]
theorem grow (q : ∀ a, IsQuasiCharacter₂ (χ a)) (H : Mx 𝕜 n) : ∃ m : ℕ, ∀ v y : GLFunction n 𝕜, Continuous v → y ∈ PrincipalSeriesSubmodule₂ χ →
    ∃ C, 0 ≤ C ∧ ∀ t, 0 ≤ t → ‖pr v y (matrixExpGL H t)‖ ≤ C * Real.exp (m * t) := by
  obtain ⟨S, hS⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_univ (X := MaximalCompactGL 𝕜 n))).exists_bound_of_continuousOn
    (f := fun p => cB χ (B.bP (p.2 * matrixExpGL H p.1))) ((B.sm_cB_bP q).cont.comp
      ((continuous_subtype_val.comp continuous_snd).mul ((continuous_expG H).comp continuous_fst))).continuousOn
  obtain ⟨m, hm'⟩ := exists_nat_ge S
  have S1 : S ≤ Real.exp m := by linarith [Real.add_one_le_exp (m : ℝ)]
  have st : ∀ f C, Eqv χ f → (∀ k ∈ MaximalCompactGL 𝕜 n, ‖f k‖ ≤ C) → ∀ t ∈ Icc (0 : ℝ) 1, ∀ k ∈ MaximalCompactGL 𝕜 n,
      ‖f (k * matrixExpGL H t)‖ ≤ C * Real.exp m := fun f C e h t ht k hk => by
    rw [B.eq_bP_mul_kP (k * matrixExpGL H t), e _ _ (B.bP_blockTriangular _), norm_mul, mul_comm]
    exact mul_le_mul (h _ (B.kP_mem_KK _)) ((hS (t, ⟨k, hk⟩) ⟨ht, trivial⟩).trans S1) (norm_nonneg _)
      ((norm_nonneg _).trans (h 1 (one_mem _)))
  have it : ∀ (j : ℕ) f C, Eqv χ f → (∀ k ∈ MaximalCompactGL 𝕜 n, ‖f k‖ ≤ C) → ∀ t ∈ Icc (0 : ℝ) 1, ∀ k ∈ MaximalCompactGL 𝕜 n,
      ‖f (k * matrixExpGL H (t + j))‖ ≤ C * Real.exp m * Real.exp (m * j) := fun j => by
    induction j with
    | zero => intro f C e h t ht k hk; simpa using st f C e h t ht k hk
    | succ j ih =>
      intro f C e h t ht k hk
      have := ih (rt (matrixExpGL H 1) f) _ (fun b g hb => by simp only [rt, mul_assoc, e b _ hb])
        (st f C e h 1 ⟨zero_le_one, le_rfl⟩) t ht k hk
      rw [rt, mul_assoc, ← expG_add] at this
      push_cast
      rw [← add_assoc, mul_add, mul_one, Real.exp_add]
      linarith
  refine ⟨m, fun v y cv hy => ?_⟩
  obtain ⟨A, hA⟩ := (isCompact_univ (X := MaximalCompactGL 𝕜 n)).exists_bound_of_continuousOn (cv.comp continuous_subtype_val).continuousOn
  obtain ⟨C, hC⟩ := (isCompact_univ (X := MaximalCompactGL 𝕜 n)).exists_bound_of_continuousOn ((continuous_of_smooth_on_generalLinear hy.1).comp continuous_subtype_val).continuousOn
  have A0 : 0 ≤ A := (norm_nonneg _).trans (hA 1 trivial)
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 1 trivial)
  refine ⟨A * (C * Real.exp m), by positivity, fun t ht => ?_⟩
  have := norm_integral_le_of_norm_le_const (μ := hm (MaximalCompactGL 𝕜 n)) (C := A * (C * Real.exp m) * Real.exp (m * t))
    (f := fun k : MaximalCompactGL 𝕜 n => conj (v k) * y (k * matrixExpGL H t)) (.of_forall fun k => by
      have := it ⌊t⌋₊ y C hy.2.2 (fun k hk => hC ⟨k, hk⟩ trivial) (t - ⌊t⌋₊)
        ⟨by linarith [Nat.floor_le ht], by linarith [Nat.lt_floor_add_one t]⟩ k k.2
      rw [sub_add_cancel] at this
      rw [norm_mul, RCLike.norm_conj, mul_assoc]
      refine mul_le_mul (hA k trivial) (this.trans ?_) (norm_nonneg _) A0
      have := Nat.floor_le ht
      gcongr)
  simpa [LocalHarmonicAnalysis.Lr.pr] using this
end AutomorphicRepComparison.CasselmanWordLemma
end
