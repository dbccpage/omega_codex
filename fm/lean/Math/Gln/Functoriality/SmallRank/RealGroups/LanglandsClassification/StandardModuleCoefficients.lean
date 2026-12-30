import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.RealStandardModules
section
open Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace Nat ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.F
open SymplecticTransfer LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.NumberFieldFlath
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {χ : Fin n → 𝕜 → ℂ} {P : Submodule ℂ (G 𝕜 n → ℂ)}
def low : Mx 𝕜 n →ₗ[ℝ] Mx 𝕜 n where
  toFun Z := Matrix.of fun a b => (if b < a then Z a b else 0) - if a < b then star (Z b a) else 0
  map_add' X Y := by ext a b; simp only [Matrix.add_apply, of_apply, star_add]; split_ifs <;> ring
  map_smul' c X := by ext a b; simp only [Matrix.smul_apply, of_apply]; split_ifs <;> simp [smul_sub]
theorem low_ap (Z : Mx 𝕜 n) (a b) : low Z a b = (if b < a then Z a b else 0) - if a < b then star (Z b a) else 0 := rfl
theorem low_sk (Z : Mx 𝕜 n) : (low Z)ᴴ = -low Z := by
  ext a b; simp only [low_ap, conjTranspose_apply, Matrix.neg_apply]; split_ifs <;> simp
theorem low_tri (Z : Mx 𝕜 n) : (Z - low Z).BlockTriangular id := fun a b (e : b < a) => by
  simp [low_ap, e, e.not_gt]
theorem sk_exp {W : Mx 𝕜 n} (h : Wᴴ = -W) : ∑ j, BB W (bb j)ᴴ • yy j = W := by
  have a := sum_traceForm_smul_basis W
  have b := congrArg conjTranspose a
  rw [h, conjTranspose_sum] at b
  simp only [conjTranspose_smul, star_trivial] at b
  simp only [yy, smul_comm _ (2⁻¹ : ℝ), ← Finset.smul_sum, smul_sub, Finset.sum_sub_distrib, a, b]
  module
theorem ex_β (χ : Fin n → 𝕜 → ℂ) : ∃ β : Mx 𝕜 n →ₗ[ℝ] ℂ, ∀ B : Mx 𝕜 n, B.BlockTriangular id → ∀ f ∈ PrincipalSeriesSubmodule₂ χ, lD B f 1 = β B * f 1 := by
  have e : ∀ B : Mx 𝕜 n, B.BlockTriangular id → ∀ f ∈ PrincipalSeriesSubmodule₂ χ, ∀ t, f (1 * matrixExpGL B t) = cB χ (matrixExpGL B t) * f 1 := fun B hB f hf t => by
    rw [one_mul, ← mul_one (matrixExpGL B t)]
    refine (hf.2.2 _ _ ?_).trans (by rw [mul_one]; rfl)
    let : Algebra ℚ 𝕜 := DivisionRing.toRatAlgebra
    exact BlockTriangular.exp fun a b h => by simp [hB h]
  by_cases h : ∃ F ∈ PrincipalSeriesSubmodule₂ χ, F 1 ≠ 0
  · obtain ⟨F, hF, h⟩ := h
    refine ⟨(F 1)⁻¹ • (LinearMap.proj 1 ∘ₗ lX hF.1), fun B hB f hf => lD_eq_of_hasDerivAt ?_⟩
    refine (((hasDerivAt_lD_of_smoothG hF.1 B 1).const_mul (F 1)⁻¹).mul_const (f 1)).congr_of_eventuallyEq (.of_forall fun t => ?_)
    simp only [e B hB _ hF, e B hB _ hf]; field_simp
  · push Not at h
    exact ⟨0, fun B hB f hf => lD_eq_of_hasDerivAt (by simpa only [e B hB _ hf, h f hf, mul_zero] using hasDerivAt_const (0 : ℝ) (0 : ℂ))⟩
theorem Ad_c {Y : Type} [TopologicalSpace Y] {g : Y → G 𝕜 n} {X : Y → Mx 𝕜 n} (hg : Continuous g) (hX : Continuous X) :
    Continuous fun y => Ad (g y) (X y) :=
  ((Units.continuous_val.comp hg).matrix_mul hX).matrix_mul (Units.continuous_val.comp hg.inv)
variable (h : Gd χ P)
theorem DP_bd (X) : ∃ R : ℝ, 0 < R ∧ ∀ N, 0 < N → ∀ u, Gr' (LieAlgebraActionOnModule h) N u → ‖LieAlgebraActionOnModule h X u‖ ≤ R * (1 + N) * ‖u‖ := by
  obtain ⟨β, hβ⟩ := ex_β χ
  have c1 : Continuous fun k : MaximalCompactGL 𝕜 n => Ad k.1 X := Ad_c continuous_subtype_val continuous_const
  have c2 := low.continuous_of_finiteDimensional.comp c1
  let b : C(MaximalCompactGL 𝕜 n, ℂ) := ⟨fun k => β (Ad k.1 X - low (Ad k.1 X)), β.continuous_of_finiteDimensional.comp (c1.sub c2)⟩
  let c : MatrixRealBasisIndex 𝕜 n → C(MaximalCompactGL 𝕜 n, ℂ) := fun j => ⟨fun k => (BB (Ad k.1⁻¹ (low (Ad k.1 X))) (bb j)ᴴ : ℝ),
    Complex.continuous_ofReal.comp (RCLike.continuous_re.comp
      ((Ad_c continuous_subtype_val.inv c2).matrix_mul continuous_const).matrix_trace)⟩
  have e : ∀ u, rs h (LieAlgebraActionOnModule h X u) = b * rs h u + ∑ j, c j * rs h (LieAlgebraActionOnModule h (yy j) u) := fun u => ContinuousMap.ext fun k => by
    have s := sm u
    have a : ∀ Y, lD Y (vl h u) k = lX (smoothG_rightTranslate s k.1) (Ad k.1 Y) 1 := fun Y =>
      (congrArg _ (one_mul _).symm).trans (congrFun (rt_lD_eq_lD_conj (f := vl h u) Y k.1) 1)
    have sk : (Ad k.1⁻¹ (low (Ad k.1 X)))ᴴ = -Ad k.1⁻¹ (low (Ad k.1 X)) := by
      have i : (k.1⁻¹).val = k.1.valᴴ := Units.inv_eq_of_mul_eq_one_left (mem_unitaryMaximalCompact.1 k.2)
      show ((k.1⁻¹).val * _ * (k.1⁻¹⁻¹).val)ᴴ = -((k.1⁻¹).val * _ * (k.1⁻¹⁻¹).val)
      rw [inv_inv, i]; simp [low_sk, mul_assoc]
    have a2 := congrFun (congrArg (lX s) (sk_exp sk)) k
    rw [map_sum] at a2
    have a3 := a (Ad k.1⁻¹ (low (Ad k.1 X)))
    rw [show Ad k.1 (Ad k.1⁻¹ (low (Ad k.1 X))) = low (Ad k.1 X) by simp [Ad, mul_assoc]] at a3
    have a4 := hβ _ (low_tri (Ad k.1 X)) _ (rightTranslate_mem_principalSeriesKFinite (h.le u.2) k.2)
    change lX (smoothG_rightTranslate s k.1) _ 1 = _ at a4
    rw [map_sub, Pi.sub_apply, ← a3, ← a] at a4
    simp only [ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.sum_apply]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, Complex.real_smul] at a2
    rw [rt, one_mul] at a4
    exact (sub_eq_iff_eq_add.1 a4).trans (congrArg₂ _ rfl a2.symm)
  refine ⟨‖b‖ + ∑ j, ‖c j‖ + 1, by positivity, fun N hN u hu => ?_⟩
  show ‖compactToLTwo (rs h _)‖ ≤ _
  rw [e, map_add, map_sum]
  have : ∑ j, ‖compactToLTwo (c j * rs h (LieAlgebraActionOnModule h (yy j) u))‖ ≤ (∑ j, ‖c j‖) * (N * ‖u‖) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => (norm_tL_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      (let ⟨C, q⟩ := hu j; skew_bd _ (DP_sk h j) hN q) (norm_nonneg _))
  refine (norm_add_le _ _).trans ((add_le_add (norm_tL_mul_le b _) ((norm_sum_le _ _).trans this)).trans ?_)
  change ‖b‖ * ‖u‖ + _ ≤ _
  have : 0 ≤ ∑ j, ‖c j‖ := by positivity
  have := norm_nonneg u; have := norm_nonneg b
  nlinarith [mul_nonneg hN.le (norm_nonneg u), mul_nonneg (norm_nonneg b) (mul_nonneg hN.le (norm_nonneg u)),
    mul_nonneg ‹0 ≤ ∑ j, ‖c j‖› (norm_nonneg u)]
theorem growth_P (X) (u : PrincipalSubmoduleCarrier h) : ∃ R, 0 < R ∧ ∀ m, ‖(LieAlgebraActionOnModule h X ^ m) u‖ ≤ ‖u‖ * R ^ m * m ! :=
  growth (LieAlgebraActionOnModule h) (fun _ _ u => Subtype.ext (lD_lD_eq_commutator_add (sm u) _ _)) (DP_sk h) (DP_fin h) X (DP_bd h X) u
theorem IsQuasiCharacter.ne {c : 𝕜 → ℂ} (h : IsQuasiCharacter₂ c) {x} (hx : x ≠ 0) : c x ≠ 0 := fun e => by
  simpa [e, hx, h.one] using h.mul x x⁻¹ hx (inv_ne_zero hx)
theorem IsQuasiCharacter.inv {c : 𝕜 → ℂ} (h : IsQuasiCharacter₂ c) : IsQuasiCharacter₂ fun x => (c x)⁻¹ :=
  ⟨by simp [h.one], fun x y a b => by rw [h.mul x y a b, mul_inv], h.sm.inv fun _ hx => IsQuasiCharacter.ne h hx, fun x e => by simp [h.un x e]⟩
omit h in
theorem ex_v (hE : Ext 𝕜) (q : ∀ i, IsQuasiCharacter₂ (χ i)) {f} (hf : f ∈ PrincipalSeriesSubmodule₂ χ) :
    ∃ v, Continuous v ∧ Eqv (fun a x => (χ a x)⁻¹) v ∧ ∀ k ∈ MaximalCompactGL 𝕜 n, v k = conj (f k) := by
  obtain ⟨v, a, b, c, -⟩ := (hE n).2.2 (fun a x => (χ a x)⁻¹) (fun g => conj (f g)) (fun a => IsQuasiCharacter.inv (q a)) fun t ht tr k hk => by
    have o : ∀ a, ‖t.val a a‖ = 1 := fun a => by
      have := (hE n).2.1 t 1 tr (one_mem _) a
      rw [mul_one, ← one_mul t, dI_mul_of_mem_maximalCompact hE _ ht, iwasawaDiag_one_eq_one hE, one_mul] at this; exact this.symm
    simp only [hf.2.2 t k tr, o, map_mul, map_prod]
    congr 1
    exact Finset.prod_congr rfl fun a _ => by simp [Complex.inv_eq_conj ((q a).un _ (o a))]
  exact ⟨v, c (Complex.continuous_conj.comp (continuous_of_smooth_on_generalLinear hf.1)), a, b⟩
omit h in
theorem eqD (q : ∀ i x, x ≠ 0 → χ i x ≠ 0) {f v : G 𝕜 n → ℂ} (hf : Eqv χ f) (hv : Eqv (fun a x => (χ a x)⁻¹) v) (x y) :
    EqD fun g => f (g * x) * v (g * y) := fun b g hb => by
  simp only [mul_assoc b, hf b _ hb, hv b _ hb, cB]
  rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [mul_mul_mul_comm, mul_inv_cancel₀ (q a _ (tri_ne hb a)), one_mul,
    ← Complex.cpow_add _ _ (by simpa using tri_ne hb a)]
  congr 1; ring
omit h in
theorem mv (hI : Inv 𝕜) (q : ∀ i x, x ≠ 0 → χ i x ≠ 0) {f v : G 𝕜 n → ℂ} (cf : Continuous f) (cv : Continuous v) (hf : Eqv χ f)
    (hv : Eqv (fun a x => (χ a x)⁻¹) v) (x y g) :
    ∫ k : MaximalCompactGL 𝕜 n, f (k * (g * x)) * v (k * (g * y)) ∂hm _ = ∫ k : MaximalCompactGL 𝕜 n, f (k * x) * v (k * y) ∂hm _ := by
  simpa only [mul_assoc] using hI n _ (by fun_prop) (eqD q hf hv x y) g
theorem exists_norm_pairing_le₂ (hE : Ext 𝕜) (hI : Inv 𝕜) (q : ∀ i, IsQuasiCharacter₂ (χ i)) (f₀ : PrincipalSubmoduleCarrier h) {γ : ℝ → G 𝕜 n} (hγ : Continuous γ) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ f : PrincipalSubmoduleCarrier h, ‖pr (vl h f₀) (vl h f) (γ t)‖ ≤ C * ‖f‖ := by
  obtain ⟨v, v1, v2, v3⟩ := ex_v hE q (h.le f₀.2)
  have c : Continuous fun p : ℝ × MaximalCompactGL 𝕜 n => v (p.2 * (γ p.1)⁻¹) := by fun_prop
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod isCompact_univ).exists_bound_of_continuousOn c.continuousOn
  have C0 := (norm_nonneg _).trans (hC (0, 1) ⟨by simp, trivial⟩)
  refine ⟨‖compactToLTwo (1 : C(MaximalCompactGL 𝕜 n, ℂ))‖ * C, by positivity, fun t ht f => ?_⟩
  let w : C(MaximalCompactGL 𝕜 n, ℂ) := ⟨_, c.comp (.prodMk_right t)⟩
  have : pr (vl h f₀) (vl h f) (γ t) = ⟪compactToLTwo 1, compactToLTwo (w * rs h f)⟫_ℂ := by
    have := mv hI (fun i _ => IsQuasiCharacter.ne (q i)) (continuous_of_smooth_on_generalLinear (sm f)) v1 (h.le f.2).2.2 v2 1 (γ t)⁻¹ (γ t)
    simp only [mul_one, mul_inv_cancel] at this
    rw [ContinuousMap.inner_toLp, pr]
    rw [integral_congr_ae (g := fun k : MaximalCompactGL 𝕜 n => vl h f (k * γ t) * v k) (.of_forall fun k => by
      simp only [v3 _ k.2, mul_comm]; rfl)]
    refine this.trans (integral_congr_ae (.of_forall fun k => ?_))
    simp only [ContinuousMap.one_apply, map_one, mul_one, ContinuousMap.mul_apply, mul_comm (w k)]; rfl
  rw [this, mul_assoc]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ((norm_tL_mul_le _ _).trans ?_) (norm_nonneg _))
  exact mul_le_mul_of_nonneg_right ((ContinuousMap.norm_le _ C0).2 fun k => hC (t, k) ⟨ht, trivial⟩) (norm_nonneg _)
omit h in
theorem standardModule_coefficients_of_ext_of_inv (hE : Ext 𝕜) (hI : Inv 𝕜) : PrincipalSeriesMatrixCoefficient 𝕜 := fun n σ a χ P T ha q le gk hT u => by
  have h : Gd χ P := ⟨le, gk⟩
  have ch : Ch (1 : G 𝕜 n → ℂ) := ⟨smoothG_const 1, by simp, by simp⟩
  have inj := matrixCoefficient_injective σ ch ha
  obtain ⟨s, hs⟩ := (cf σ 1 a).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 inj)
  let T₀ : PrincipalSubmoduleCarrier h →ₗ[ℂ] KFiniteVectorSpace σ := s ∘ₗ T ∘ₗ vl h
  have t0 : ∀ f, cf σ 1 a (T₀ f) = T (vl h f) := fun f => by
    obtain ⟨w, e⟩ := (hT _ f.2).1
    show cf σ 1 a (s (T f.1)) = T f.1
    rw [← e, show s (cf σ 1 a w) = w from DFunLike.congr_fun hs w]
  have tK : ∀ (k : MaximalCompactGL 𝕜 n) f, T₀ (rK h k f) = kV σ k.2 (T₀ f) := fun k f => inj (by
    rw [← rt_cf_eq_cf_kV σ ch, t0, t0]; exact (hT _ f.2).2.1 k k.2)
  have tD : ∀ X f, T₀ (LieAlgebraActionOnModule h X f) = DL σ X (T₀ f) := fun X f => inj (by
    have := lD_cf_eq_cf_DL_add σ ch a X (T₀ f)
    rw [show lD X (1 : G 𝕜 n → ℂ) 1 = 0 from lD_eq_of_hasDerivAt (hasDerivAt_const _ _), zero_smul, add_zero] at this
    rw [← this, t0, t0]; exact funext fun g => (lD_eq_of_hasDerivAt ((hT _ f.2).2.2 X g)).symm)
  let τ : MaximalCompactGL 𝕜 n →* Module.End ℂ σ.E :=
    { toFun := fun k => (σ.ρ k).toLinearEquiv.toLinearMap
      map_one' := LinearMap.ext fun x => (ur σ).one x
      map_mul' := fun a b => LinearMap.ext fun x => (ur σ).mul _ _ x }
  obtain ⟨f₀, h0⟩ := riesz (rK h) τ (rK_u h) (fun k => in_inv σ k) (rK_fin h) (LinearMap.proj 1 ∘ₗ vl h)
    (fun f e => zero_K h f fun k hk => by simpa using (show vl h f (1 * k) = 0 from e ⟨k, hk⟩))
    ((KFiniteVectorSpace σ).subtype ∘ₗ T₀) (fun k f => congrArg Subtype.val (tK k f)) u.1 (by
      have : FiniteDimensional ℂ (sp σ u.1) := u.2
      exact Submodule.finiteDimensional_of_le (S₂ := sp σ u.1) (Submodule.span_mono (by
        rintro _ ⟨k, rfl⟩; exact ⟨k, k.2, rfl⟩)))
  let Q : G 𝕜 n → Prop := fun g => ∀ f : PrincipalSubmoduleCarrier h, ⟪u.1, σ.ρ g (T₀ f).1⟫_ℂ = pr (vl h f₀) (vl h f) g
  have key : ∀ x g, Q g → Q (g * x) := gl_gen (P := fun x => ∀ g, Q g → Q (g * x)) (fun k hk g H f => by
      have := H (rK h ⟨k, hk⟩ f)
      rw [tK] at this
      rw [(ur σ).mul]
      exact this.trans (by simp only [pr, ← mul_assoc]; rfl)) (fun X g H f => ?_)
    fun a b p r g H => by rw [← mul_assoc]; exact r _ (p _ H)
  · refine ⟨f₀.1, f₀.2, fun f hf w e g => ?_⟩
    rw [show w = T₀ ⟨f, hf⟩ from inj (e.symm.trans (t0 ⟨f, hf⟩).symm)]
    have := key g 1 (fun f => by rw [(ur σ).one, ← inner_eq_pr_vl]; exact h0 f) ⟨f, hf⟩
    rwa [one_mul] at this
  obtain ⟨R, R0, hR⟩ := growth_σ σ X (T₀ f)
  obtain ⟨R', R0', hR'⟩ := growth_P h X f
  obtain ⟨C, C0, hC⟩ := exists_norm_pairing_le₂ h hE hI q f₀ (γ := fun t => g * matrixExpGL X t) (continuous_const.mul (continuous_expG X))
  have tm : ∀ m, T₀ ((LieAlgebraActionOnModule h X ^ m) f) = (DL σ X ^ m) (T₀ f) := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', pow_succ', Module.End.mul_apply, tD, ih]; rfl
  refine sub_eq_zero.1 (eq_zero_of_deriv_factorial_bound (f := fun m t => ⟪u.1, σ.ρ (g * matrixExpGL X t) ((DL σ X ^ m) (T₀ f)).1⟫_ℂ -
    pr (vl h f₀) (vl h ((LieAlgebraActionOnModule h X ^ m) f)) (g * matrixExpGL X t)) (C := ‖u.1‖ * ‖T₀ f‖ + C * ‖f‖) (R := R + R')
    (fun m t => HasDerivAt.sub ?_ ?_) (by positivity) (fun m t ht => (norm_sub_le _ _).trans ?_) fun m => ?_)
  · have := (hasDerivAt_const t (σ.ρ g⁻¹ u.1)).inner ℂ (hasDerivAt_rho_expG σ X ((DL σ X ^ m) (T₀ f)) t)
    simpa only [in_inv σ g⁻¹, inv_inv, ← (ur σ).mul, inner_zero_left, add_zero, pow_succ', Module.End.mul_apply] using this
  · rw [pow_succ']; exact hasDerivAt_pr_mul_expG (continuous_of_smooth_on_generalLinear (sm f₀)) (sm _) X g t
  · refine (add_le_add (norm_inner_le_norm _ _) (hC t ht _)).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    calc _ ≤ ‖u.1‖ * (‖T₀ f‖ * (R + R') ^ m * m !) + C * (‖f‖ * (R + R') ^ m * m !) := by
          gcongr
          · exact (hR m).trans (by gcongr; linarith)
          · exact (hR' m).trans (by gcongr; linarith)
      _ = _ := by ring
  · simp only [expG_zero, mul_one, ← tm]; exact sub_eq_zero.2 (H _)
end LocalHarmonicAnalysis.Lr.F
end
end
section
namespace LocalHarmonicAnalysis.Lr
theorem standardModule_coefficients {𝕜 : Type} [RCLike 𝕜] (hE : Ext 𝕜) (hI : Inv 𝕜) : PrincipalSeriesMatrixCoefficient 𝕜 := F.standardModule_coefficients_of_ext_of_inv hE hI
end LocalHarmonicAnalysis.Lr
end
section
open Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace Nat ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.F
open SymplecticTransfer LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.NumberFieldFlath
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def ee (m : ℤ) (θ : ℝ) : ℂ := Complex.exp (-(m * θ * Complex.I))
def TrigonometricPolynomials (κ : ℕ) : Submodule ℂ (ℝ → ℂ) := Submodule.span ℂ (ee '' {m | |m| ≤ κ})
def ApproxByTrigPolynomials (κ : ℕ) : Submodule ℂ (ℝ → ℂ) where
  carrier := {g | ∃ C, 0 ≤ C ∧ ∃ p ∈ TrigonometricPolynomials κ, ∀ θ, ‖g θ - p θ‖ ≤ C * |Real.sin θ| ^ κ}
  zero_mem' := ⟨0, le_rfl, 0, zero_mem _, by simp⟩
  add_mem' := fun ⟨C, c, p, a, b⟩ ⟨C', c', p', a', b'⟩ => ⟨C + C', by positivity, _, add_mem a a', fun θ => by
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm, add_mul]; exact norm_add_le_of_le (b θ) (b' θ)⟩
  smul_mem' := fun z _ ⟨C, c, p, a, b⟩ => ⟨‖z‖ * C, by positivity, _, Submodule.smul_mem _ z a, fun θ => by
    rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul, mul_assoc]; gcongr; exact b θ⟩
def sn (θ : ℝ) : ℂ := 2 * Complex.I * Real.sin θ
theorem sn_mul_ee (m : ℤ) : sn * ee m = ee (m - 1) - ee (m + 1) := funext fun θ => by
  have a : ee (m - 1) θ = ee m θ * Complex.exp (θ * Complex.I) := by
    rw [ee, ee, ← Complex.exp_add]; congr 1; push_cast; ring
  have b : ee (m + 1) θ = ee m θ * Complex.exp (-θ * Complex.I) := by
    rw [ee, ee, ← Complex.exp_add]; congr 1; push_cast; ring
  simp only [Pi.mul_apply, Pi.sub_apply, a, b, sn, Complex.ofReal_sin, Complex.sin]
  linear_combination (Complex.exp (-θ * Complex.I) - Complex.exp (θ * Complex.I)) * ee m θ * Complex.I_mul_I
theorem sn_mul_mem_AP {κ g} (h : g ∈ ApproxByTrigPolynomials κ) : sn * g ∈ ApproxByTrigPolynomials (κ + 1) := by
  obtain ⟨C, c, p, a, b⟩ := h
  refine ⟨2 * C, by positivity, sn * p, ?_, fun θ => ?_⟩
  · refine (Submodule.span_le (p := (TrigonometricPolynomials (κ + 1)).comap (LinearMap.mulLeft ℂ sn))).2 ?_ a
    rintro _ ⟨m, hm, rfl⟩
    have := abs_le.1 (show |m| ≤ κ from hm)
    show sn * ee m ∈ TrigonometricPolynomials (κ + 1)
    rw [sn_mul_ee]
    exact sub_mem (Submodule.subset_span ⟨_, show |m - 1| ≤ _ from abs_le.2 (by push_cast; omega), rfl⟩)
      (Submodule.subset_span ⟨_, show |m + 1| ≤ _ from abs_le.2 (by push_cast; omega), rfl⟩)
  · rw [Pi.mul_apply, Pi.mul_apply, ← mul_sub, norm_mul]
    have : ‖sn θ‖ = 2 * |Real.sin θ| := by simp [sn, -Complex.ofReal_sin]
    rw [this, pow_succ]; nlinarith [b θ, abs_nonneg (Real.sin θ)]
theorem ee_mem_AP (κ : ℕ) : ∀ j : ℤ, ee (2 * j + κ - 1) ∈ ApproxByTrigPolynomials κ := by
  induction κ with
  | zero => exact fun j => ⟨1, zero_le_one, 0, zero_mem _, fun θ => by simp [ee, Complex.norm_exp]⟩
  | succ κ ih =>
    have s : ∀ j : ℤ, ee (2 * j + (κ + 1 : ℕ) - 1) - ee (2 * (j + 1) + (κ + 1 : ℕ) - 1) ∈ ApproxByTrigPolynomials (κ + 1) := fun j => by
      convert sn_mul_mem_AP (ih (j + 1)) using 1
      rw [sn_mul_ee]; congr 2 <;> push_cast <;> ring
    intro j
    induction j using Int.induction_on with
    | zero => exact ⟨0, le_rfl, ee κ, Submodule.subset_span ⟨κ, by simp, rfl⟩, by simp⟩
    | succ j h => simpa using sub_mem h (s j)
    | pred j h => 
      have := s (-j - 1)
      rw [sub_add_cancel] at this
      simpa only [sub_add_cancel] using add_mem this h
open CM (rot RotationGeneratorMatrix exp_W isRot)
theorem rot_K (θ) : CM.rot θ ∈ MaximalCompactGL ℝ 2 := mem_unitaryMaximalCompact.2 (by
  rw [exp_W]; ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply] <;> nlinarith [Real.sin_sq_add_cos_sq θ])
theorem approx {χ : Fin 2 → ℝ → ℂ} {P} (h : Gd χ P) {κ : ℕ} (hκ : ∏ a, χ a (-1) = (-1) ^ (κ + 1)) (f : PrincipalSubmoduleCarrier h) :
    ∃ C, 0 ≤ C ∧ ∀ k ∈ MaximalCompactGL ℝ 2, ∃ p ∈ TrigonometricPolynomials κ, ∀ θ, ‖conj (vl h f (CM.rot θ * k)) - p θ‖ ≤ C * |Real.sin θ| ^ κ := by
  have := rK_fin h f
  set S := Submodule.span ℂ (range fun k => rK h k f)
  let T : S →ₗ[ℂ] S := Complex.I • (LieAlgebraActionOnModule h RotationGeneratorMatrix).restrict (DP_st h rot_K f)
  have hT : T.IsSymmetric := fun x y => by
    show ⟪Complex.I • LieAlgebraActionOnModule h RotationGeneratorMatrix x.1, y.1⟫_ℂ = ⟪x.1, Complex.I • LieAlgebraActionOnModule h RotationGeneratorMatrix y.1⟫_ℂ
    rw [inner_smul_left, inner_smul_right, DP_sk' h rot_K]; simp
  let b := hT.eigenvectorBasis rfl
  have A : ∀ i, (fun θ => conj (vl h (b i).1 (CM.rot θ))) ∈ ApproxByTrigPolynomials κ := fun i => by
    set μ : ℝ := hT.eigenvalues rfl i
    set w := vl h (b i).1
    have e : lD RotationGeneratorMatrix w = (-Complex.I * μ) • w := by
      have : Complex.I • lD RotationGeneratorMatrix w = (μ : ℂ) • w := congrArg (fun x : S => vl h x.1) (hT.apply_eigenvectorBasis rfl i)
      rw [mul_smul, ← this, smul_smul]; simp
    have d (s : ℝ) : HasDerivAt (fun t : ℝ => Complex.exp (t * (Complex.I * μ)) * w (1 * CM.rot t)) 0 s := by
      refine ((((hasDerivAt_id s).ofReal_comp.mul_const _).cexp).fun_mul (hasDerivAt_mul_expG (f := w) (sm _) RotationGeneratorMatrix 1 s)).congr_deriv ?_
      simp [e]; ring
    have c (θ : ℝ) : Complex.exp (θ * (Complex.I * μ)) * w (CM.rot θ) = w 1 := by
      simpa [expG_zero] using is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) θ 0
    have c' (θ : ℝ) : conj (w (CM.rot θ)) = conj (w 1) * Complex.exp (θ * (Complex.I * μ)) := by
      rw [← c θ, map_mul, ← Complex.exp_conj, mul_right_comm, ← Complex.exp_add]; simp
    by_cases z : w 1 = 0
    · simp only [c', z, map_zero, zero_mul]; exact zero_mem _
    have p := c Real.pi
    have q : CM.rot Real.pi = 1 * GeneralLinearGroup.scalar _ (-1) := Units.ext (by
      rw [exp_W]; ext i j; fin_cases i <;> fin_cases j <;> simp [GeneralLinearGroup.scalar])
    rw [q, prin_apply_mul_scalar (f := w) (h.le (b i).1.2), ← mul_assoc] at p
    have p2 := mul_right_cancel₀ z (p.trans (one_mul _).symm)
    simp only [Units.val_neg, Units.val_one, hκ] at p2
    rw [← Complex.exp_pi_mul_I, ← Complex.exp_nat_mul, ← Complex.exp_add, Complex.exp_eq_one_iff] at p2
    obtain ⟨j, hj⟩ := p2
    have m : (μ : ℂ) = -((2 * (-j + 1) + κ - 1 : ℤ) : ℂ) := by
      refine mul_left_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero) ?_
      push_cast at hj ⊢; linear_combination hj
    convert (ApproxByTrigPolynomials κ).smul_mem (conj (w 1)) (ee_mem_AP κ (-j + 1)) using 2 with θ
    rw [c', m, Pi.smul_apply, smul_eq_mul, ee]; congr 2; ring
  choose C C0 p p1 p2 using A
  refine ⟨∑ i, ‖f‖ * C i, Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (C0 i), fun k hk => ?_⟩
  let x : S := ⟨rK h ⟨k, hk⟩ f, Submodule.subset_span ⟨_, rfl⟩⟩
  have nx : ‖x‖ = ‖f‖ := by
    have := rK_u h ⟨k, hk⟩ f (rK h ⟨k, hk⟩ f)
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K] at this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by exact_mod_cast this)
  refine ⟨∑ i, conj ⟪b i, x⟫_ℂ • p i, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (p1 i), fun θ => ?_⟩
  have e := congrFun (congrArg (vl h ∘ₗ S.subtype) (b.sum_repr' x)) (CM.rot θ)
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e
  rw [show vl h f (CM.rot θ * k) = _ from e.symm]
  simp only [map_sum, map_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib, ← mul_sub,
    Finset.sum_mul]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [norm_mul, mul_assoc, RCLike.norm_conj]
  exact mul_le_mul ((norm_inner_le_norm _ _).trans_eq (by rw [b.orthonormal.1 i, one_mul, nx])) (p2 i θ) (norm_nonneg _)
    (norm_nonneg _)
end LocalHarmonicAnalysis.Lr.F
end
end
section
open Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace Nat ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.F
open SymplecticTransfer LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.NumberFieldFlath
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {χ : Fin n → 𝕜 → ℂ} {P : Submodule ℂ (G 𝕜 n → ℂ)} {μ : Fin n → ℝ}
theorem ph_eq_one_of_mem_KK (hE : Ext 𝕜) (ν) {k : G 𝕜 n} (hk : k ∈ MaximalCompactGL 𝕜 n) : ph ν k = 1 := by
  rw [← one_mul k, ph_mul_of_mem_maximalCompact hE _ _ hk, sphericalFunction_one_eq_one hE]
theorem eqv_bd (hE : Ext 𝕜) (hχ : ∀ a y, y ≠ 0 → ‖χ a y‖ = ‖y‖ ^ (dk 𝕜 * μ a)) {f : G 𝕜 n → ℂ} (c : Continuous f)
    (e : Eqv χ f) : ∃ C, 0 ≤ C ∧ ∀ g, ‖f g‖ ≤ C * ph μ g := by
  obtain ⟨C, hC⟩ := (isCompact_unitaryMaximalCompact (𝕜 := 𝕜) (ι := Fin n)).exists_bound_of_continuousOn c.continuousOn
  refine ⟨C, (norm_nonneg _).trans (hC 1 (one_mem _)), fun g => ?_⟩
  obtain ⟨b, k, hk, hb, rfl⟩ := iwasawa_decomposition₂ g
  rw [e b k hb, ph_triangular_mul_eq hE _ hb, ph_eq_one_of_mem_KK hE _ hk, mul_one, norm_mul, mul_comm, cB, norm_prod]
  refine mul_le_mul (hC k hk) (Finset.prod_congr rfl fun a _ => ?_).le (by positivity) ((norm_nonneg _).trans (hC k hk))
  have := norm_pos_iff.2 (tri_ne hb a)
  rw [norm_mul, hχ _ _ (tri_ne hb a), Complex.norm_cpow_eq_rpow_re_of_pos this, ← Real.rpow_add this]
  simp [mul_add]
def HasSphericalPairingBound (ν : Fin n → ℝ) (P : Submodule ℂ (G 𝕜 n → ℂ)) : Prop := ∀ f ∈ P, ∀ f₀ ∈ P, ∃ C, 0 ≤ C ∧ ∀ x,
  ‖pr f₀ f x‖ ≤ C * ∫ k : MaximalCompactGL 𝕜 n, ph ν (k.1 * x) ∂hm _
theorem tb1 (hE : Ext 𝕜) (hχ : ∀ a y, y ≠ 0 → ‖χ a y‖ = ‖y‖ ^ (dk 𝕜 * μ a)) (le : P ≤ PrincipalSeriesSubmodule₂ χ) : HasSphericalPairingBound μ P := fun f hf f₀ h0 => by
  obtain ⟨C, C0, hC⟩ := eqv_bd hE hχ (continuous_of_smooth_on_generalLinear (le hf).1) (le hf).2.2
  obtain ⟨D, D0, hD⟩ := eqv_bd hE hχ (continuous_of_smooth_on_generalLinear (le h0).1) (le h0).2.2
  refine ⟨D * C, by positivity, fun x => ?_⟩
  have := continuous_ph_fun (n := n) hE μ
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (integrable_of_continuous_of_finiteMeasure _ (by fun_prop)) (.of_forall fun k => ?_)
  rw [norm_mul, mul_assoc, RCLike.norm_conj]
  exact mul_le_mul (by simpa [ph_eq_one_of_mem_KK hE _ k.2] using hD k) (hC _) (norm_nonneg _) D0
theorem avg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {Φ : G ℝ 2 → E} (h : Continuous Φ) :
    (2 * Real.pi) • ∫ k : MaximalCompactGL ℝ 2, Φ k ∂hm _ = ∫ k : MaximalCompactGL ℝ 2, (∫ θ in (0 : ℝ)..2 * Real.pi, Φ (CM.rot θ * k)) ∂hm _ := by
  have c := continuous_expG CM.RotationGeneratorMatrix
  rw [← intervalIntegral_integral_swap]
  · have (θ : ℝ) : ∫ k : MaximalCompactGL ℝ 2, Φ (CM.rot θ * k) ∂hm _ = ∫ k : MaximalCompactGL ℝ 2, Φ k ∂hm _ :=
      integral_mul_left_eq_self (fun k : MaximalCompactGL ℝ 2 => Φ k) ⟨_, rot_K θ⟩
    simp [this]
  · rw [Measure.restrict_prod_eq_prod_univ]
    exact (ContinuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_univ) (Continuous.continuousOn
      (by unfold uncurry; fun_prop))).mono_set (prod_mono uIoc_subset_uIcc le_rfl)
theorem shift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (Φ : G ℝ 2 → E) (s : ℝ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, Φ (CM.rot θ * CM.rot s) = ∫ θ in (0 : ℝ)..2 * Real.pi, Φ (CM.rot θ) := by
  have : Periodic (fun θ => Φ (CM.rot θ)) (2 * Real.pi) := fun θ => congrArg Φ (Units.ext (by simp [CM.exp_W]))
  simp only [← expG_add]
  rw [intervalIntegral.integral_comp_add_right (fun θ => Φ (CM.rot θ)), add_comm (2 * Real.pi), zero_add,
    this.intervalIntegral_add_eq s 0, zero_add]
theorem exists_rotation_entry_eq_zero (g : G ℝ 2) : ∃ s j, (CM.rot s * g).val 1 j = 0 ∧ |g.val.det| ≤ (CM.rot s * g).val 0 j ^ 2 := by
  obtain ⟨j, hj⟩ : ∃ j, |g.val.det| ≤ g.val 0 j ^ 2 + g.val 1 j ^ 2 := by
    by_contra! c
    have a := c 0; have b := c 1
    rw [det_fin_two] at a b
    rcases abs_cases (g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0) with e | e <;>
      nlinarith [sq_nonneg (g.val 0 0 - g.val 1 1), sq_nonneg (g.val 0 0 + g.val 1 1), sq_nonneg (g.val 0 1 - g.val 1 0),
        sq_nonneg (g.val 0 1 + g.val 1 0)]
  obtain ⟨s, hs⟩ := CM.exists_mul_cos_add_mul_sin_eq_zero (g.val 1 j) (-g.val 0 j)
  refine ⟨s, j, ?_, hj.trans_eq ?_⟩ <;> simp [CM.exp_W, mul_apply]
  · linarith
  · linear_combination (g.val 1 j * Real.cos s - g.val 0 j * Real.sin s) * hs -
      (g.val 0 j ^ 2 + g.val 1 j ^ 2) * Real.sin_sq_add_cos_sq s
theorem dI2 (hE : Ext ℝ) (g : G ℝ 2) : dI g 0 * dI g 1 = |g.val.det| ∧ ∀ j, g.val 1 j ^ 2 ≤ dI g 1 ^ 2 := by
  obtain ⟨b, k, hk, hb, rfl⟩ := iwasawa_decomposition₂ g
  have h := mul_eq_one_comm.1 (mem_unitaryMaximalCompact.1 hk)
  have z : b.val 1 0 = 0 := hb (by decide)
  simp only [(hE 2).2.1 b k hb hk, Real.norm_eq_abs, Units.val_mul, det_mul, abs_mul]
  refine ⟨?_, fun j => ?_⟩
  · have := congrArg det h
    rw [det_mul, det_conjTranspose, det_one, star_trivial] at this
    rw [show |k.val.det| = 1 by rcases mul_self_eq_one_iff.1 this with e | e <;> simp [e], det_fin_two, z]; simp [abs_mul]
  · have := congrFun₂ h 1 1
    simp [mul_apply, z, mul_pow] at this ⊢
    refine mul_le_of_le_one_right (sq_nonneg _) ?_
    have a : k.val 1 0 ^ 2 ≤ 1 := by nlinarith [mul_self_nonneg (k.val 1 1)]
    have b : k.val 1 1 ^ 2 ≤ 1 := by nlinarith [mul_self_nonneg (k.val 1 0)]
    fin_cases j; exacts [a, b]
theorem pow_mul_ph_le_ph_const (hE : Ext ℝ) (x : ℝ) (κ : ℕ) (g : G ℝ 2) {s : ℝ} (s0 : 0 ≤ s) (h : s ^ 2 * |g.val.det| ≤ dI g 1 ^ 2) :
    s ^ κ * ph ![x + κ / 2, x - κ / 2] g ≤ ph (fun _ => x) g := by
  have a := iwasawaDiag_pos g 0; have b := iwasawaDiag_pos g 1
  have e : ph ![x + κ / 2, x - κ / 2] g = √(dI g 0 / dI g 1) ^ κ * ph (fun _ => x) g := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.div_rpow a.le b.le, div_eq_mul_inv (_ ^ _),
      ← Real.rpow_neg b.le]
    simp only [ph, Fin.prod_univ_two, cons_val_zero, cons_val_one]
    rw [mul_mul_mul_comm, ← Real.rpow_add a, ← Real.rpow_add b]
    congr 2 <;> simp <;> ring
  rw [e, ← mul_assoc, ← mul_pow]
  refine mul_le_of_le_one_left (zero_lt_sphericalFunction _ _).le (pow_le_one₀ (by positivity) ?_)
  rw [← Real.sqrt_sq s0, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_le_one, ← mul_div_assoc, div_le_one b]
  rw [← (dI2 hE g).1] at h
  nlinarith
theorem tb2 (hE : Ext ℝ) {χ : Fin 2 → ℝ → ℂ} {P} (h : Gd χ P) {κ : ℕ} (hκ : ∏ a, χ a (-1) = (-1) ^ (κ + 1)) {x : ℝ}
    (hχ : ∀ a y, y ≠ 0 → ‖χ a y‖ = ‖y‖ ^ (dk ℝ * ![x + κ / 2, x - κ / 2] a)) (hF : ∀ f ∈ P, Four 0 1 κ f) :
    HasSphericalPairingBound (fun _ => x) P := fun f hf f₀ h0 => by
  have cf := continuous_of_smooth_on_generalLinear (h.le hf).1; have c0 := continuous_of_smooth_on_generalLinear (h.le h0).1
  obtain ⟨C, C0, hC⟩ := eqv_bd hE hχ cf (h.le hf).2.2
  obtain ⟨D, D0, hD⟩ := approx h hκ ⟨f₀, h0⟩
  have cp := continuous_ph_fun (n := 2) hE fun _ => x
  have c := continuous_expG CM.RotationGeneratorMatrix
  refine ⟨D * C, by positivity, fun y => le_of_mul_le_mul_left ?_ Real.two_pi_pos⟩
  have a1 := avg (Φ := fun g => conj (f₀ g) * f (g * y)) (by fun_prop)
  have a2 := avg (Φ := fun g => ph (fun _ => x) (g * y)) (by fun_prop)
  rw [mul_left_comm, ← smul_eq_mul (2 * Real.pi) (∫ _, _ ∂_), a2, ← Real.norm_of_nonneg Real.two_pi_pos.le, ← norm_smul, pr, a1,
    Real.norm_of_nonneg Real.two_pi_pos.le, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (integrable_of_continuous_of_finiteMeasure _ (continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by unfold uncurry; fun_prop) _ _)))
    (.of_forall fun k => ?_)
  obtain ⟨s, j, s1, s2⟩ := exists_rotation_entry_eq_zero (k * y)
  rw [← shift (fun g => conj (f₀ (g * k.1)) * f (g * k.1 * y)) s, ← shift (fun g => ph (fun _ => x) (g * k.1 * y)) s]
  simp only [mul_assoc]
  set g := CM.rot s * (k * y)
  obtain ⟨p, p1, p2⟩ := hD _ (mul_mem (rot_K s) k.2)
  have z : Continuous p ∧ ∫ θ in (0 : ℝ)..2 * Real.pi, p θ * f (CM.rot θ * g) = 0 := by
    clear p2
    induction p1 using Submodule.span_induction with
    | mem _ a =>
      obtain ⟨m, a, rfl⟩ := a
      exact ⟨by unfold ee; fun_prop, by simpa only [ee, mul_comm (f _)] using hF f hf _ CM.isRot m g a⟩
    | zero => exact ⟨continuous_const, by simp⟩
    | add a b _ _ u v =>
      have := u.1; have := v.1
      exact ⟨u.1.add v.1, by
        simp only [Pi.add_apply, add_mul]
        rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _), u.2, v.2, add_zero]⟩
    | smul c a _ u => exact ⟨u.1.const_smul c, by simp [mul_assoc, u.2]⟩
  have := z.1
  rw [← sub_zero (∫ _ in _.._, _), ← z.2, ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), ← mul_assoc, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le Real.two_pi_pos.le (.of_forall fun θ _ => ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [← sub_mul, norm_mul]
  refine (mul_le_mul (p2 θ) (hC _) (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_mul_mul_comm]
  refine mul_le_mul_of_nonneg_left (pow_mul_ph_le_ph_const hE x κ _ (abs_nonneg _) (le_trans ?_ ((dI2 hE _).2 j))) (by positivity)
  have d : ∀ θ (g : G ℝ 2), (CM.rot θ * g).val.det = g.val.det := fun θ g => by
    rw [Units.val_mul, det_mul, rot_val (by decide) (CM.isRot θ), rot_det (by decide), one_mul]
  rw [d, d, sq_abs, show (CM.rot θ * g).val 1 j = -Real.sin θ * g.val 0 j by simp [CM.exp_W, mul_apply, s1], mul_pow, neg_sq]
  gcongr
end LocalHarmonicAnalysis.Lr.F
end
end
section
open Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace Nat ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.F
open SymplecticTransfer LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.NumberFieldFlath
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {β : SymplecticTransfer.Blocks n} {m : Fin β.r → ℕ} (o : ∀ i, Fin (m i) ≃o β.B i)
  {χ : Fin n → 𝕜 → ℂ} {P : Submodule ℂ (G 𝕜 n → ℂ)}
theorem eqv_ph (hE : Ext 𝕜) (ν : Fin n → ℝ) :
    Eqv (fun a (y : 𝕜) => ((‖y‖ ^ (dk 𝕜 * ν a) : ℝ) : ℂ)) fun g => (ph ν g : ℂ) := fun b g hb => by
  simp only [ph_triangular_mul_eq hE _ hb, cB, Complex.ofReal_mul, Complex.ofReal_prod]
  congr 1
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [mul_add, Real.rpow_add (norm_pos_iff.2 (tri_ne hb a)), Complex.ofReal_mul, Complex.ofReal_cpow (norm_nonneg _) (_ * (rhoB n a).re)]
  congr 2
  exact Complex.ext (by simp) (by simp [rhoB])
theorem exists_norm_integral_KK_le_ph (hE : Ext 𝕜) (hI : Inv 𝕜) (q : ∀ i, IsQuasiCharacter₂ (χ i)) (le : P ≤ PrincipalSeriesSubmodule₂ χ) {ν} (tb : HasSphericalPairingBound ν P) {f f₀} (hf : f ∈ P) (h0 : f₀ ∈ P)
    {v} (cv : Continuous v) (ev : Eqv (fun a x => (χ a x)⁻¹) v) (kv : ∀ k ∈ MaximalCompactGL 𝕜 n, v k = conj (f₀ k)) : ∃ C, 0 ≤ C ∧ ∀ x y,
    ‖∫ k : MaximalCompactGL 𝕜 n, f (k * x) * v (k * y) ∂hm _‖ ≤ C * ∫ k : MaximalCompactGL 𝕜 n, ph ν (k.1 * x) * ph (-ν) (k.1 * y) ∂hm _ := by
  obtain ⟨C, C0, h⟩ := tb f hf f₀ h0
  refine ⟨C, C0, fun x y => ?_⟩
  have a := mv hI (fun i _ => IsQuasiCharacter.ne (q i)) (continuous_of_smooth_on_generalLinear (le hf).1) cv (le hf).2.2 ev (y⁻¹ * x) 1 y
  have b := mv hI (fun i x e => by simpa using (Real.rpow_pos_of_pos (norm_pos_iff.2 e) _).ne')
    (Complex.continuous_ofReal.comp (continuous_ph_fun hE ν)) (Complex.continuous_ofReal.comp (continuous_ph_fun hE (-ν))) (eqv_ph hE ν)
    (by simpa only [Pi.neg_apply, mul_neg, Real.rpow_neg (norm_nonneg _), Complex.ofReal_inv, Function.comp_def] using eqv_ph hE (-ν)) (y⁻¹ * x) 1 y
  simp only [mul_inv_cancel_left, mul_one, Function.comp, ← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_inj,
    ph_eq_one_of_mem_KK hE _ (Subtype.prop _), kv _ (Subtype.prop _)] at a b
  rw [a, b]
  simpa only [pr, mul_comm] using h (y⁻¹ * x)
abbrev LeviMaximalCompact₂ (𝕜 : Type) [RCLike 𝕜] {r : ℕ} (m : Fin r → ℕ) := ∀ i, MaximalCompactGL 𝕜 (m i)
def iL {r : ℕ} {m : Fin r → ℕ} : LeviMaximalCompact₂ 𝕜 m →* LeviProductGL 𝕜 m where
  toFun s i := s i
  map_one' := rfl
  map_mul' _ _ := rfl
theorem continuous_iL₂ {r : ℕ} {m : Fin r → ℕ} : Continuous (iL : LeviMaximalCompact₂ 𝕜 m → _) :=
  continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
theorem lev_c : Continuous (lev (𝕜 := 𝕜) o) := val_emb.continuous_iff.2 (continuous_matrix fun a b => by
  by_cases e : β.blk a = β.blk b
  · obtain ⟨j, a, rfl⟩ := ex_o o a
    obtain ⟨j', b, rfl⟩ := ex_o o b
    obtain rfl : j = j' := by rwa [blk_o, blk_o] at e
    simp only [Function.comp, lev_same]; fun_prop
  · simp only [Function.comp, lev_ne o _ e]; fun_prop)
variable (𝕜) in
def SL : Subgroup (G 𝕜 n) := ((lev o).comp iL).range
instance : CompactSpace (SL 𝕜 o) := isCompact_iff_compactSpace.1 (isCompact_range ((lev_c o).comp continuous_iL₂))
abbrev pm (𝕜 : Type) [RCLike 𝕜] {r : ℕ} (m : Fin r → ℕ) : Measure (LeviMaximalCompact₂ 𝕜 m) := Measure.pi fun i => hm _
theorem int_S {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ : G 𝕜 n → E} (h : Continuous Φ) :
    ∫ s : SL 𝕜 o, Φ s ∂hm _ = ∫ s, Φ (lev o (iL s)) ∂pm 𝕜 m := by
  let j : LeviMaximalCompact₂ 𝕜 m →* SL 𝕜 o := ((lev o).comp iL).rangeRestrict
  have c : Continuous j := ((lev_c o).comp continuous_iL₂).subtype_mk _
  have := Measure.isHaarMeasure_map_of_isFiniteMeasure (pm 𝕜 m) j c (MonoidHom.rangeRestrict_surjective _)
  have : IsProbabilityMeasure ((pm 𝕜 m).map j) := inferInstance
  rw [Measure.isHaarMeasure_eq_of_isProbabilityMeasure (hm _) ((pm 𝕜 m).map j),
    integral_map (f := fun s : SL 𝕜 o => Φ s) c.measurable.aemeasurable (h.comp continuous_subtype_val).aestronglyMeasurable]
  rfl
theorem lev_iL_mem_KK (s : LeviMaximalCompact₂ 𝕜 m) : lev o (iL s) ∈ MaximalCompactGL 𝕜 n := lev_K fun i => (s i).2
theorem modulus_leviMaximalCompact_eq_one (s : LeviMaximalCompact₂ 𝕜 m) : dl β (iL s) = 1 := Finset.prod_eq_one fun i _ => detNormPow_eq_one_of_mem_maximalCompact _ (s i).2
def EqL (χ : Fin n → 𝕜 → ℂ) (Φ : LeviProductGL 𝕜 m → ℂ) : Prop := ∀ b : LeviProductGL 𝕜 m, (∀ i, (b i).val.BlockTriangular id) → ∀ l,
  Φ (b * l) = (∏ i, cB (fun a => χ (o i a).1) (b i)) * Φ l
theorem lift {V : G 𝕜 n → ℂ} (hV : Eqv χ V) {Φ} (hΦ : EqL o χ Φ) {k} (e : ∀ s, V (lev o (iL s) * k) = Φ (iL s)) {l p}
    (h : InP β o l p) : V (p * k) = dl β l * Φ l := by
  choose b c hc hb e' using fun j => iwasawa_decomposition₂ (l j)
  let s : LeviMaximalCompact₂ 𝕜 m := fun j => ⟨c j, hc j⟩
  obtain rfl : l = b * iL s := funext e'
  have u : InP β o b (p * lev o (iL s)⁻¹) := by simpa using h.mul (lev_P o (iL s)⁻¹)
  have := hV _ (lev o (iL s) * k) (u.tri hb)
  rw [cB_eq_prod_of_inP χ u hb, e, map_inv, mul_assoc, inv_mul_cancel_left] at this
  rw [this, hΦ b hb, leviModulus_mul, modulus_leviMaximalCompact_eq_one, Finset.prod_mul_distrib, dl]; ring
theorem eqL_prod {v : ∀ i, G 𝕜 (m i) → ℂ} (h : ∀ i, Eqv (fun a => χ (o i a).1) (v i)) : EqL o χ fun l => ∏ i, v i (l i) :=
  fun b hb l => by rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => h i _ _ (hb i)
theorem ph_mul_eq_norm_dl_mul_prod (hE : Ext 𝕜) (ν : Fin n → ℝ) {k} (hk : k ∈ MaximalCompactGL 𝕜 n) {l p} (h : InP β o l p) :
    ph ν (p * k) = ‖dl β l‖ * ∏ i, ph (fun a => ν (o i a).1) (l i) := by
  have := congrArg norm (lift o (eqv_ph hE ν) (eqL_prod o fun i => eqv_ph hE _) (k := k) (fun s => by
    rw [ph_eq_one_of_mem_KK hE _ (mul_mem (lev_iL_mem_KK o s) hk)]
    exact (Finset.prod_eq_one fun i _ => congrArg Complex.ofReal (ph_eq_one_of_mem_KK hE _ (s i).2)).symm) h)
  simpa only [norm_mul, norm_prod, Complex.norm_real, Real.norm_of_nonneg (zero_lt_sphericalFunction _ _).le] using this
def RR (ν : Fin n → ℝ) (l l' : LeviProductGL 𝕜 m) : ℝ := ∫ s, (∏ i, ph (fun a => ν (o i a).1) ((iL s * l) i)) *
  ∏ i, ph (fun a => (-ν) (o i a).1) ((iL s * l') i) ∂pm 𝕜 m
def LeviAverageBoundedFunctions (ν : Fin n → ℝ) : Submodule ℂ (LeviProductGL 𝕜 m × LeviProductGL 𝕜 m → ℂ) where
  carrier := {H | Continuous H ∧ ∃ C, 0 ≤ C ∧ ∀ l l', ‖∫ s, H (iL s * l, iL s * l') ∂pm 𝕜 m‖ ≤ C * RR o ν l l'}
  zero_mem' := ⟨continuous_const, 0, le_rfl, by simp⟩
  add_mem' := fun ⟨a, C, c, h⟩ ⟨a', C', c', h'⟩ => ⟨a.add a', C + C', by positivity, fun l l' => by
    have := continuous_iL₂ (𝕜 := 𝕜) (m := m)
    simp only [Pi.add_apply]
    rw [integral_add (integrable_of_continuous_of_finiteMeasure _ (by fun_prop)) (integrable_of_continuous_of_finiteMeasure _ (by fun_prop)), add_mul]; exact norm_add_le_of_le (h _ _) (h' _ _)⟩
  smul_mem' := fun z _ ⟨a, C, c, h⟩ => ⟨a.const_smul z, ‖z‖ * C, by positivity, fun l l' => by
    simp only [Pi.smul_apply, integral_smul, norm_smul, mul_assoc]; gcongr; exact h _ _⟩
variable {C : ∀ i, Submodule ℂ (GL (Fin (m i)) 𝕜 → ℂ)} {ν : Fin n → ℝ}
theorem dual (hE : Ext 𝕜) (hI : Inv 𝕜) (q : ∀ i, IsQuasiCharacter₂ (χ i)) (tb : ∀ i, HasSphericalPairingBound (fun a => ν (o i a).1) (dd o χ C i).2) {F₀}
    (h0 : F₀ ∈ leviTensor (dd o χ C)) : ∃ Φ, EqL o (fun a x => (χ a x)⁻¹) Φ ∧ (∀ s, Φ (iL s) = conj (F₀ (iL s))) ∧
      ∀ F ∈ leviTensor (dd o χ C), (fun p : LeviProductGL 𝕜 m × LeviProductGL 𝕜 m => F p.1 * Φ p.2) ∈ LeviAverageBoundedFunctions o ν := by
  induction h0 using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨f₀, h0, rfl⟩ := h
    choose v v1 v2 v3 using fun i => ex_v hE (fun a => q (o i a).1) (h0 i).1
    refine ⟨_, eqL_prod o (χ := fun a x => (χ a x)⁻¹) v2, fun s => by
      rw [map_prod]; exact Finset.prod_congr rfl fun i _ => v3 i _ (s i).2, fun F hF => ?_⟩
    induction hF using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨f, h, rfl⟩ := h
      choose D D0 hD using fun i => exists_norm_integral_KK_le_ph hE hI (fun a => q (o i a).1) inf_le_left (tb i) (h i) (h0 i) (v1 i) (v2 i) (v3 i)
      refine ⟨(continuous_finsetProd _ fun i _ => (continuous_of_smooth_on_generalLinear (h i).1.1).comp ((continuous_apply i).comp continuous_fst)).mul
        (continuous_finsetProd _ fun i _ => (v1 i).comp ((continuous_apply i).comp continuous_snd)), ∏ i, D i,
        Finset.prod_nonneg fun i _ => D0 i, fun l l' => ?_⟩
      simp only [RR, ← Finset.prod_mul_distrib]
      refine (congrArg norm (integral_fintype_prod_eq_prod
        fun i (k : MaximalCompactGL 𝕜 (m i)) => f i (k * l i) * v i (k * l' i))).trans_le (le_of_le_of_eq ?_ (congrArg _
        (integral_fintype_prod_eq_prod fun i (k : MaximalCompactGL 𝕜 (m i)) => ph (fun a => ν (o i a).1) (k.1 * l i) *
          ph (-fun a => ν (o i a).1) (k.1 * l' i)).symm))
      rw [norm_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hD i _ _
    | zero => simp only [Pi.zero_apply, zero_mul]; exact zero_mem _
    | add _ _ _ _ a b => simp only [Pi.add_apply, add_mul]; exact add_mem a b
    | smul c _ _ a => simp only [Pi.smul_apply, smul_mul_assoc]; exact Submodule.smul_mem _ c a
  | zero => exact ⟨0, fun _ _ _ => by simp, by simp, fun _ _ => by simp only [Pi.zero_apply, mul_zero]; exact zero_mem _⟩
  | add _ _ _ _ a b =>
    obtain ⟨Φ, a1, a2, a3⟩ := a; obtain ⟨Ψ, b1, b2, b3⟩ := b
    exact ⟨Φ + Ψ, fun b h l => by simp only [Pi.add_apply, a1 b h, b1 b h, mul_add], fun s => by simp [a2, b2],
      fun F h => by simp only [Pi.add_apply, mul_add]; exact add_mem (a3 F h) (b3 F h)⟩
  | smul c _ _ a =>
    obtain ⟨Φ, a1, a2, a3⟩ := a
    exact ⟨conj c • Φ, fun b h l => by simp only [Pi.smul_apply, a1 b h, mul_smul_comm], fun s => by simp [a2],
      fun F h => by simp only [Pi.smul_apply, mul_smul_comm]; exact Submodule.smul_mem _ _ (a3 F h)⟩
theorem dec (gk : IsGK P) (hP : ∀ f ∈ P, IsInducedSection₂ (dd o χ C) o f) {f} (hf : f ∈ P) : ∃ (T : Type) (_ : Fintype T)
    (c : T → G 𝕜 n → ℂ) (F : T → LeviProductGL 𝕜 m → ℂ) (B : ℝ), 0 ≤ B ∧ (∀ t, F t ∈ leviTensor (dd o χ C)) ∧ ∀ k ∈ MaximalCompactGL 𝕜 n,
      (∀ t, ‖c t k‖ ≤ B) ∧ ∀ l p, InP β o l p → f (p * k) = dl β l * ∑ t, c t k * F t l := by
  have : FiniteDimensional ℂ _ := (gk f hf).2.1
  obtain ⟨s, s1, s2⟩ := interp (Submodule.span ℂ ((fun k => rt k f) '' UnitaryMaximalCompact 𝕜 (Fin n)))
  have le : Submodule.span ℂ ((fun k => rt k f) '' UnitaryMaximalCompact 𝕜 (Fin n)) ≤ P :=
    Submodule.span_le.2 (by rintro _ ⟨k, a, rfl⟩; exact (gk f hf).2.2.1 k a)
  choose F F1 F2 using fun t : s => (hP _ (le (s1 t t.2))).2.2 1 (one_mem _)
  have c := continuous_of_smooth_on_generalLinear (gk f hf).1
  obtain ⟨B, hB⟩ := (isCompact_unitaryMaximalCompact (𝕜 := 𝕜) (ι := Fin n)).exists_bound_of_continuousOn
    (f := fun k (t : s) => f (t.1.1 * k)) (Continuous.continuousOn (by fun_prop))
  refine ⟨s, inferInstance, fun t k => f (t.1.1 * k), F, B, (norm_nonneg _).trans (hB 1 (one_mem _)), F1, fun k hk =>
    ⟨fun t => (norm_le_pi_norm _ t).trans (hB k hk), fun l p h => (congrFun (s2 _ (rightTranslate_mem_span_translates f hk)) p).trans ?_⟩⟩
  rw [← Finset.sum_coe_sort, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by
    rw [mul_left_comm, ← F2 t l p h, mul_one]; rfl
theorem exists_norm_integral_SL_le_ph (hE : Ext 𝕜) (hI : Inv 𝕜) (q : ∀ i, IsQuasiCharacter₂ (χ i)) (tb : ∀ i, HasSphericalPairingBound (fun a => ν (o i a).1) (dd o χ C i).2)
    (gk : IsGK P) (hP : ∀ f ∈ P, IsInducedSection₂ (dd o χ C) o f) : ∀ f ∈ P, ∀ f₀ ∈ P, ∀ v, Continuous v →
    Eqv (fun a x => (χ a x)⁻¹) v → (∀ k ∈ MaximalCompactGL 𝕜 n, v k = conj (f₀ k)) → ∃ D : ℝ, ∀ x y,
      ‖∫ s : SL 𝕜 o, f (s * x) * v (s * y) ∂hm _‖ ≤ D * ∫ s : SL 𝕜 o, ph ν (s.1 * x) * ph (-ν) (s.1 * y) ∂hm _ := by
  intro f hf f₀ h0 v cv ev kv
  obtain ⟨T, _, c, F, B, B0, F1, F2⟩ := dec o gk hP hf
  obtain ⟨T', _, c', F', B', B0', F1', F2'⟩ := dec o gk hP h0
  choose Φ a1 a2 a3 using fun t => dual o hE hI q tb (F1' t)
  choose H1 D D0 H2 using fun t t' => a3 t' _ (F1 t)
  refine ⟨∑ t, ∑ t', B * B' * D t t', fun x y => ?_⟩
  obtain ⟨b, k, hk, hb, rfl⟩ := iwasawa_decomposition₂ x
  obtain ⟨b', k', hk', hb', rfl⟩ := iwasawa_decomposition₂ y
  obtain ⟨l, pl, -⟩ := ex_P o hb
  obtain ⟨l', pl', -⟩ := ex_P o hb'
  have cf := continuous_of_smooth_on_generalLinear (gk f hf).1
  have cp := continuous_ph_fun (n := n) hE
  have ci := continuous_iL₂ (𝕜 := 𝕜) (m := m)
  rw [int_S o (Φ := fun g => f (g * (b * k)) * v (g * (b' * k'))) (by fun_prop),
    int_S o (Φ := fun g => ph ν (g * (b * k)) * ph (-ν) (g * (b' * k'))) (by fun_prop)]
  have e : ∀ l p, InP β o l p → v (p * k') = dl β l * ∑ t, conj (c' t k') * Φ t l := fun l p h =>
    lift o ev (Φ := fun l => ∑ t, conj (c' t k') * Φ t l) (fun b h l => by
      simp only [a1 _ b h, Finset.mul_sum, mul_left_comm]) (fun s => by
      rw [kv _ (mul_mem (lev_iL_mem_KK o s) hk'), (F2' k' hk').2 _ _ (lev_P o _), modulus_leviMaximalCompact_eq_one]; simp [a2]) h
  simp only [← mul_assoc, (F2 k hk).2 _ _ ((lev_P o _).mul pl), e _ _ ((lev_P o _).mul pl'),
    ph_mul_eq_norm_dl_mul_prod o hE _ hk ((lev_P o _).mul pl), ph_mul_eq_norm_dl_mul_prod o hE _ hk' ((lev_P o _).mul pl'), leviModulus_mul, modulus_leviMaximalCompact_eq_one, one_mul]
  have e1 : ∀ s : LeviMaximalCompact₂ 𝕜 m, (dl β l * ∑ t, c t k * F t (iL s * l)) * dl β l' * ∑ t, conj (c' t k') * Φ t (iL s * l') =
      dl β l * dl β l' * ∑ t, ∑ t', c t k * conj (c' t' k') * (F t (iL s * l) * Φ t' (iL s * l')) := fun s => by
    rw [mul_assoc, mul_assoc, mul_left_comm _ (dl β l'), ← mul_assoc, Finset.sum_mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _)
  have e2 : ∀ x y z w : ℝ, x * y * z * w = x * z * (y * w) := fun _ _ _ _ => by ring
  have i1 : ∀ t t', Integrable (fun s : LeviMaximalCompact₂ 𝕜 m => c t k * conj (c' t' k') * (F t (iL s * l) * Φ t' (iL s * l'))) (pm 𝕜 m) :=
    fun t t' => (integrable_of_continuous_of_finiteMeasure _ ((H1 t t').comp (f := fun s : LeviMaximalCompact₂ 𝕜 m => (iL s * l, iL s * l')) (by fun_prop))).const_mul _
  simp only [e1, e2 ‖dl β l‖, integral_const_mul]
  rw [integral_finsetSum _ fun t _ => integrable_finsetSum _ fun t' _ => i1 t t', norm_mul, norm_mul, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.sum_mul]
  refine norm_sum_le_of_le _ fun t _ => ?_
  rw [integral_finsetSum _ fun t' _ => i1 t t', Finset.sum_mul]
  refine norm_sum_le_of_le _ fun t' _ => ?_
  rw [integral_const_mul, norm_mul, norm_mul, RCLike.norm_conj, mul_assoc (B * B')]
  exact mul_le_mul (mul_le_mul ((F2 k hk).1 t) ((F2' k' hk').1 t') (norm_nonneg _) B0) (H2 t t' l l') (norm_nonneg _)
    (by positivity)
end LocalHarmonicAnalysis.Lr.F
end
end
section
open Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace Nat ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.F
open SymplecticTransfer LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.NumberFieldFlath
open SymmetricPowerDeduction (RI)
theorem norm_realCharacter (e u) {y : ℝ} (h : y ≠ 0) : ‖chR e u y‖ = ‖y‖ ^ u.re := by
  rw [chR, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (abs_pos.2 h)]
  rcases h.lt_or_gt with e | e <;> simp [e]
theorem isQuasiCharacter_realCharacter (e u) : IsQuasiCharacter₂ (chR e u) := by
  rw [← funext (realCharHom_apply e u)]
  exact ⟨map_one _, fun _ _ _ _ => map_mul _ _ _, contDiffOn_realCharHom e u, fun x h => by
    rw [realCharHom_apply, norm_realCharacter _ _ (norm_ne_zero_iff.1 (h ▸ one_ne_zero)), h, Real.one_rpow]⟩
theorem isQuasiCharacter_blockCharacter (c ε a) : IsQuasiCharacter₂ (chE c ε a) := by
  rcases c with ⟨c | c, x⟩ <;> simp only [chE] <;> try split_ifs
  all_goals exact isQuasiCharacter_realCharacter _ _
theorem norm_prod_blockCharacter (c : RI × ℝ) (ε) {t : ℝ} (h : 0 < t) :
    ‖∏ a : Fin c.1.dim, chE c ε a t‖ = t ^ ∑ _a : Fin c.1.dim, c.2 := by
  rcases c with ⟨c | c, x⟩
  · change ‖∏ a : Fin 1, _‖ = t ^ ∑ _a : Fin 1, x
    simp [chE, norm_realCharacter _ _ h.ne', abs_of_pos h]
  · change ‖∏ a : Fin 2, _‖ = t ^ ∑ _a : Fin 2, x
    simp [chE, norm_realCharacter _ _ h.ne', abs_of_pos h, ← Real.rpow_add h, two_mul]
theorem tbE (hE : Ext ℝ) (c : RI × ℝ) (ε) : HasSphericalPairingBound (fun _ : Fin c.1.dim => c.2) (PrincipalSeriesFourierSubmodule c ε c.1.dim) := by
  rcases c with ⟨c | c, x⟩
  · exact tb1 hE (fun a y h => by simp [chE, norm_realCharacter _ _ h]) inf_le_left
  · refine tb2 hE (κ := c.1) ⟨inf_le_left, fun f h => ⟨h.1.1, h.1.2.1, fun k hk => ⟨rightTranslate_mem_principalSeriesKFinite h.1 hk, (lft_FS _ f h.2).1 k⟩,
      fun X => ⟨lie_lD_mem_prin h.1 X, smoothG_lieDerivative h.1.1 X, fun a b e => four_lie h.1.1 (h.2.2 a b e) X⟩⟩⟩ ?_ (fun a y h => ?_)
      fun f h => h.2.2 0 1 (by decide)
    · simp [chE, chR, pow_add, mul_assoc, ← mul_pow]
    · fin_cases a <;> simp [chE, norm_realCharacter _ _ h]
theorem finiteUnder_mul {H : Type} [Group H] {S : Set H} {f g : H → ℂ} (a : IsRightTranslationFinite S f) (b : IsRightTranslationFinite S g) : IsRightTranslationFinite S (f * g) := by
  unfold IsRightTranslationFinite at a b
  have : FiniteDimensional ℂ _ := Module.Finite.iff_fg.2 ((Module.Finite.iff_fg.1 a).mul (Module.Finite.iff_fg.1 b))
  exact finiteUnder_of_rightTranslate_mem _ fun k hk => Submodule.mul_mem_mul (rightTranslate_mem_span_translates f hk) (rightTranslate_mem_span_translates g hk)
variable {n : ℕ} {β : SymplecticTransfer.Blocks n} (a : Fin β.r → RI × ℝ) (ε : Fin β.r → ℕ) (o : ∀ i, Fin (a i).1.dim ≃o β.B i)
theorem realInducingCharacter_block (i) (b) : realInducingCharacter β a ε (o i b).1 = chE (a i) (ε i) b := by
  have q : (∃ c, (o i b).1 < c ∧ β.blk c = i) ↔ b.val + 1 < (a i).1.dim := ⟨fun ⟨b, p, q⟩ => by
    have : _ < (o i).symm ⟨b, q⟩ := (o i).lt_symm_apply.2 p
    omega, fun h => ⟨_, (o i).strictMono (show b < ⟨_, h⟩ from Nat.lt_succ_self _), blk_o o _ _⟩⟩
  simp only [realInducingCharacter, blk_o, q]
  have := b.2
  generalize b.val = b at this
  rcases e : a i with ⟨c | c, x⟩
  · rfl
  · rw [e] at this
    exact if_congr (by change _ < 2 at this; change _ < 2 ↔ _; omega) rfl rfl
theorem std_sl {f} (hf : f ∈ realStandardModule β a ε) (i g) : sl o i g f ∈ FourierConditionSubmodule (a i).1.dim (kE (a i).1) := by
  rw [realStandardModule_eq_span] at hf
  induction hf using Submodule.span_induction with
  | mem f h =>
    refine ⟨smoothG_blockSlice o h.1.1 i g, fun c b ab r hr s x hs => ?_⟩
    have := h.2 _ _ (kE (a i).1) ((o i).strictMono ab) ⟨by rw [blk_o, blk_o], by
      rw [blk_o]
      have : 2 ≤ (a i).1.dim := by omega
      rcases e : a i with ⟨c | c, x⟩
      · rw [e] at this; change 2 ≤ 1 at this; omega
      · exact ⟨c, x, rfl, rfl⟩⟩ _ (fun θ => rot_lev o (hr θ)) s (lev o (Pi.mulSingle i x) * g) hs
    simpa only [sl, Pi.mulSingle_mul, map_mul, mul_assoc] using this
  | zero => exact zero_mem _
  | add _ _ _ _ p q => exact add_mem p q
  | smul c _ _ p => exact Submodule.smul_mem _ c p
theorem admissible_real_of_ext_of_inv (hE : Ext ℝ) (hI : Inv ℝ) : RealInducedAdmissibility := fun n β a ε hd an => by
  let o : ∀ i, Fin (a i).1.dim ≃o β.B i := fun i => monoEquivOfFin _ (hd i)
  have qc : ∀ b, IsQuasiCharacter₂ (realInducingCharacter β a ε b) := fun b => by
    obtain ⟨i, b, rfl⟩ := ex_o o b
    rw [realInducingCharacter_block]; exact isQuasiCharacter_blockCharacter _ _ _
  have gk : IsGK (realStandardModule β a ε) := realStandardModule_eq_span β a ε ▸ isLieKModule_span_standard
  have br : ∀ j, Brk (fun i => (a (β.blk i)).2) j → ∀ b c : Fin n, β.blk b = β.blk c → b.val < j → c.val < j :=
    fun j h b c e p => not_le.1 fun q => (h.2 b c p q).ne (by simp only [e])
  refine ⟨SL ℝ o, qc, CM.std_le β a ε, gk, an.comp_monotone β.mono, ?_, inferInstance, ?_, fun j h ψ p1 p2 f hf => ?_,
    fun j h t ht => ?_, exists_norm_integral_SL_le_ph o hE hI qc (C := fun i => FourierConditionSubmodule _ (kE (a i).1)) (fun i => ?_) gk fun f hf =>
      stage2 o (fun b => (qc b).one) (fun _ => lft_FS _) (CM.std_le β a ε hf) (std_sl a ε o hf)⟩
  · rintro _ ⟨s, rfl⟩; exact lev_K fun i => (s i).2
  · rintro j h _ ⟨s, rfl⟩ b c p q
    exact lev_ne o _ fun e => (br j h c b e.symm p).not_ge q
  · rw [realStandardModule_eq_span] at hf ⊢
    refine (Submodule.span_le (p := Submodule.comap (LinearMap.mulLeft ℂ ψ)
      (Submodule.span ℂ (stdS (realInducingCharacter β a ε) (Qb β a))))).2 (fun f hf => ?_) hf
    refine Submodule.subset_span ⟨⟨smoothG_mul p1.1 hf.1.1, finiteUnder_mul p1.2.1 hf.1.2.1, fun b g hb => ?_⟩,
      fun b c k bc q r hr s g hs => ?_⟩
    · show ψ _ * f _ = _ * (ψ _ * f _)
      rw [p2 b g fun x y u v => hb (show y < x from u.trans_le v), hf.1.2.2 b g hb, mul_left_comm]
    · have (θ : ℝ) : ψ (r θ * g) = ψ g := p2 _ _ fun x y u v => by
        rw [hr θ, if_neg, if_neg, if_neg (by omega)]
        · rintro ⟨rfl, rfl⟩; exact (br j h _ _ q.1 u).not_ge v
        · rintro ⟨rfl, rfl⟩; exact (br j h _ _ q.1.symm u).not_ge v
      simp only [LinearMap.mulLeft_apply, Pi.mul_apply, this, mul_assoc (ψ g), intervalIntegral.integral_const_mul,
        hf.2 b c k bc q r hr s g hs, mul_zero]
  · rw [Finset.prod_filter, Finset.sum_filter, prod_o o, sum_o o, norm_prod, dk, Module.finrank_self, Nat.cast_one, one_mul,
      Real.rpow_sum_of_pos ht]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases e : ∃ b, (o i b).1.val < j
    · obtain ⟨b, e⟩ := e
      simp only [fun c => br j h _ (o i c).1 (by rw [blk_o, blk_o]) e, if_true, realInducingCharacter_block, blk_o]
      exact norm_prod_blockCharacter _ _ ht
    · push Not at e
      simp [fun c => (e c).not_gt]
  · simp only [BadulescuRenardClassification.dd, realInducingCharacter_block, blk_o]; exact tbE hE _ _
end LocalHarmonicAnalysis.Lr.F
namespace LocalHarmonicAnalysis.Lr
theorem admissible_real (hE : Ext ℝ) (hI : Inv ℝ) : RealInducedAdmissibility := F.admissible_real_of_ext_of_inv hE hI
end LocalHarmonicAnalysis.Lr
end
end
