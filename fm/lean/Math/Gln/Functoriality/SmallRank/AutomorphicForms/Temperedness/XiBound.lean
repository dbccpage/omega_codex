import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.StandardModuleCoefficients
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.MeasureLemmas
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SmoothIwasawa
open Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace Nat ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg.StandardModuleCoefficientBound
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.F
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {χ : Fin n → 𝕜 → ℂ} {P : Submodule ℂ (G 𝕜 n → ℂ)}
theorem factorial_two_mul_le_sq (m : ℕ) : ((2 * m)! : ℝ) ≤ (2 ^ m * m !) ^ 2 := by
  have a := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
  have b := Nat.choose_le_two_pow (2 * m) m
  rw [show 2 * m - m = m by omega] at a
  have : (2 * m)! ≤ (2 ^ m * m !) ^ 2 := by
    rw [← a]
    calc _ ≤ 2 ^ (2 * m) * m ! * m ! := by gcongr
      _ = _ := by ring
  exact_mod_cast this
theorem exists_inner_eq_standardModule_pairing (h : Gd χ P) (q : ∀ i, IsQuasiCharacter₂ (χ i)) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ρ : G 𝕜 n →* Module.End ℂ E) (ρu : ∀ g a b, ⟪ρ g a, b⟫_ℂ = ⟪a, ρ g⁻¹ b⟫_ℂ) (T : PrincipalSubmoduleCarrier h →ₗ[ℂ] E)
    (tK : ∀ (k : MaximalCompactGL 𝕜 n) f, T (rK h k f) = ρ k (T f))
    (der : ∀ X a f, HasDerivAt (fun t => ⟪a, ρ (matrixExpGL X t) (T f)⟫_ℂ) ⟪a, T (LieAlgebraActionOnModule h X f)⟫_ℂ 0)
    (u : E) (hu : FiniteDimensional ℂ (Submodule.span ℂ (range fun k : MaximalCompactGL 𝕜 n => ρ k u))) :
    ∃ f₀ : PrincipalSubmoduleCarrier h, ∀ g f, ⟪u, ρ g (T f)⟫_ℂ = pr (vl h f₀) (vl h f) g := by
  have rz := fun u hu => riesz (rK h) (ρ.comp (MaximalCompactGL 𝕜 n).subtype) (rK_u h) (fun k => ρu k) (rK_fin h) (LinearMap.proj 1 ∘ₗ vl h)
    (fun f e => zero_K h f fun k hk => by simpa using (show vl h f (1 * k) = 0 from e ⟨k, hk⟩)) T tK u hu
  have mul : ∀ a b x, ρ (a * b) x = ρ a (ρ b x) := fun a b x => by rw [map_mul]; rfl
  have nm : ∀ g x, ‖ρ g x‖ = ‖x‖ := fun g x => by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), ρu, ← mul, inv_mul_cancel, map_one, norm_eq_sqrt_re_inner (𝕜 := ℂ) x]; rfl
  have sk : ∀ X a b, ⟪T (LieAlgebraActionOnModule h X a), T b⟫_ℂ = -⟪T a, T (LieAlgebraActionOnModule h X b)⟫_ℂ := fun X a b => by
    have h1 := (der X (T b) a).star
    have h2 := der X (T a) b
    rw [← neg_zero] at h2
    have h3 := h2.scomp 0 (hasDerivAt_neg (0 : ℝ))
    have := h1.unique (h3.congr_of_eventuallyEq (.of_forall fun t => by
      simp only [Function.comp, expG_neg, ← ρu]; exact inner_conj_symm _ _))
    simpa using this
  have gr : ∀ X f, ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ m, ‖T ((LieAlgebraActionOnModule h X ^ m) f)‖ ≤ C * R ^ m * m ! := fun X f => by
    obtain ⟨f₁, h1⟩ := rz (T f) (by
      have := rK_fin h f
      refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ (range fun k => rK h k f)).map T)
        (Submodule.span_le.2 ?_)
      rintro _ ⟨k, rfl⟩
      exact ⟨_, Submodule.subset_span ⟨k, rfl⟩, tK k f⟩)
    obtain ⟨R, R0, hR⟩ := growth_P h X f
    have e : ∀ m b, ‖⟪T ((LieAlgebraActionOnModule h X ^ m) f), T b⟫_ℂ‖ = ‖⟪T f, T ((LieAlgebraActionOnModule h X ^ m) b)⟫_ℂ‖ := fun m => by
      induction m with
      | zero => exact fun b => rfl
      | succ m ih => intro b; rw [pow_succ', Module.End.mul_apply, sk, norm_neg, ih, ← pow_succ', pow_succ]; rfl
    refine ⟨√(‖f₁‖ * ‖f‖), R * 2, Real.sqrt_nonneg _, by positivity, fun m => ?_⟩
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    have := e m ((LieAlgebraActionOnModule h X ^ m) f)
    rw [inner_self_eq_norm_sq_to_K, h1, ← Module.End.mul_apply, ← pow_add, ← two_mul] at this
    calc _ = ‖⟪f₁, (LieAlgebraActionOnModule h X ^ (2 * m)) f⟫_ℂ‖ := by rw [← this]; simp
      _ ≤ ‖f₁‖ * (‖f‖ * R ^ (2 * m) * (2 ^ m * m !) ^ 2) :=
        (norm_inner_le_norm _ _).trans (by gcongr; exact (hR _).trans (by gcongr; exact factorial_two_mul_le_sq m))
      _ = _ := by simp only [mul_pow]; rw [Real.sq_sqrt (by positivity)]; ring
  obtain ⟨f₀, h0⟩ := rz u hu
  let Q : G 𝕜 n → Prop := fun g => ∀ f : PrincipalSubmoduleCarrier h, ⟪u, ρ g (T f)⟫_ℂ = pr (vl h f₀) (vl h f) g
  have key : ∀ x g, Q g → Q (g * x) := gl_gen (P := fun x => ∀ g, Q g → Q (g * x)) (fun k hk g H f => by
      have := H (rK h ⟨k, hk⟩ f)
      rw [tK] at this
      rw [mul]
      exact this.trans (by simp only [Lr.pr, ← mul_assoc]; rfl)) (fun X g H f => ?_)
    fun a b p r g H => by rw [← mul_assoc]; exact r _ (p _ H)
  · refine ⟨f₀, fun g => ?_⟩
    have := key g 1 (fun f => by rw [map_one, ← inner_eq_pr_vl]; exact h0 f)
    rwa [one_mul] at this
  obtain ⟨A, R, A0, R0, hR⟩ := gr X f
  obtain ⟨R', R0', hR'⟩ := growth_P h X f
  obtain ⟨C, C0, hC⟩ := exists_norm_pairing_le₂ h ext Lr.inv q f₀ (γ := fun t => g * matrixExpGL X t) (continuous_const.mul (continuous_expG X))
  refine sub_eq_zero.1 (eq_zero_of_deriv_factorial_bound (f := fun m t => ⟪u, ρ (g * matrixExpGL X t) (T ((LieAlgebraActionOnModule h X ^ m) f))⟫_ℂ -
    pr (vl h f₀) (vl h ((LieAlgebraActionOnModule h X ^ m) f)) (g * matrixExpGL X t)) (C := ‖u‖ * A + C * ‖f‖) (R := R + R')
    (fun m t => HasDerivAt.sub ?_ ?_) (by positivity) (fun m t ht => (norm_sub_le _ _).trans ?_) fun m => ?_)
  · have := der X (ρ (g * matrixExpGL X t)⁻¹ u) ((LieAlgebraActionOnModule h X ^ m) f)
    rw [← sub_self t] at this
    have := this.comp_sub_const t t
    simp only [ρu, inv_inv, ← mul, mul_assoc, ← expG_add, add_sub_cancel] at this
    rw [pow_succ']; exact this
  · rw [pow_succ']; exact hasDerivAt_pr_mul_expG (continuous_of_smooth_on_generalLinear (sm f₀)) (sm _) X g t
  · refine (add_le_add (norm_inner_le_norm _ _) (hC t ht _)).trans ?_
    rw [nm]
    calc _ ≤ ‖u‖ * (A * (R + R') ^ m * m !) + C * (‖f‖ * (R + R') ^ m * m !) := by
          gcongr
          · exact (hR m).trans (by gcongr; linarith)
          · exact (hR' m).trans (by gcongr; linarith)
      _ = _ := by ring
  · simp only [expG_zero, mul_one]; exact sub_eq_zero.2 (H _)
theorem integral_compact_eq_integral_subgroup_average {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {S : Subgroup (G 𝕜 n)} [CompactSpace S]
    (hS : S ≤ MaximalCompactGL 𝕜 n) {Φ : G 𝕜 n → E} (h : Continuous Φ) :
    ∫ k : MaximalCompactGL 𝕜 n, Φ k ∂hm _ = ∫ k : MaximalCompactGL 𝕜 n, (∫ s : S, Φ (s.1 * k.1) ∂hm _) ∂hm _ := by
  have := hm_isHaarMeasure S; have := isProbabilityMeasure_hm S; have := hm_isHaarMeasure (MaximalCompactGL 𝕜 n); have := isProbabilityMeasure_hm (MaximalCompactGL 𝕜 n)
  rw [integral_integral_swap (integrable_of_continuous_of_finiteMeasure _ (by unfold uncurry; fun_prop))]
  have (s : S) : ∫ k : MaximalCompactGL 𝕜 n, Φ (s.1 * k.1) ∂hm _ = ∫ k : MaximalCompactGL 𝕜 n, Φ k ∂hm _ :=
    integral_mul_left_eq_self (fun k : MaximalCompactGL 𝕜 n => Φ k) ⟨s, hS s.2⟩
  simp [this]
theorem tbA {S} (A : Adm χ 0 P S) : HasSphericalPairingBound 0 P := fun f hf f₀ h0 => by
  have := A.sc
  have := isProbabilityMeasure_hm S; have := isProbabilityMeasure_hm (MaximalCompactGL 𝕜 n)
  obtain ⟨v, v1, v2, v3⟩ := ex_v ext A.qc (A.le h0)
  obtain ⟨C, hC⟩ := A.db f hf f₀ h0 v v1 v2 v3
  have cf := continuous_of_smooth_on_generalLinear (A.le hf).1
  have cp := F.continuous_ph_fun (𝕜 := 𝕜) (n := n) ext 0
  refine ⟨|C|, abs_nonneg _, fun x => ?_⟩
  have e : pr f₀ f x = ∫ k : MaximalCompactGL 𝕜 n, (fun y => f (y * x) * v y) k.1 ∂hm _ :=
    integral_congr_ae (.of_forall fun k => by simp only [v3 _ k.2, mul_comm])
  rw [e, integral_compact_eq_integral_subgroup_average A.sK (Φ := fun y => f (y * x) * v y) (by fun_prop), integral_compact_eq_integral_subgroup_average A.sK (Φ := fun y => ph 0 (y * x)) (by fun_prop), ← integral_const_mul]
  refine norm_integral_le_of_norm_le (Integrable.const_mul (integrable_of_continuous_of_finiteMeasure _ ?_) _) (.of_forall fun k => ?_)
  · simpa using continuous_parametric_integral_of_continuous (μ := hm S)
      (f := fun (k : MaximalCompactGL 𝕜 n) (s : S) => ph 0 (s.1 * k.1 * x)) (by unfold uncurry; fun_prop) isCompact_univ
  have := hC (k * x) k
  simp only [ph_eq_one_of_mem_KK ext _ (mul_mem (A.sK (Subtype.property _)) k.2), mul_one, ← mul_assoc] at this
  exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (integral_nonneg fun s => (F.zero_lt_sphericalFunction _ _).le))
end RamanujanSelberg.StandardModuleCoefficientBound
