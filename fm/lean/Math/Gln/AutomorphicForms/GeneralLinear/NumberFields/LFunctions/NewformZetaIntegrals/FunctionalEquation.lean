import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.NewformZetaIntegrals.LaurentPolynomials

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Polynomial

noncomputable section
namespace GeneralLinearForms.Newforms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂
open GeneralLinearForms.GodementJacquet (Mx TsF)
open GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.LocalLevelBound (IsFixedByLastRowCongruence Row IR TruncatedCornerCharacter)
open GeneralLinearForms.SpinorDefinitions (kv od TranslatedInnerProduct)
namespace NewformFunctionalEquation
variable {k : Type} [Field k] [NumberField k] {m : ℕ} {v : Pl k}
variable [AdeleTopologyProperties k] {F : CuspEigenformOfRank k m} (L : Loc F v)

theorem Fb_mem_TsF (B : L.Base) {Ψ} (hΨ : Ψ ∈ TsF (kv v) (m + 1)) : ConjTransposeFourierTransform v L.μ Ψ ∈ TsF (kv v) (m + 1) :=
  haveI := L.haar
  ((s_LocalZetaFunction_St_loc2 k v (m + 1) L.μ (L.ϖ.val ^ 1) _ L.dif.2 (pow_ne_zero _ L.ϖ.ne_zero)
    (by rw [B.pow, pow_one]; exact inv_lt_one_of_one_lt₀ B.q1)).1 Ψ hΨ).2.1

theorem diag (B : L.Base) (O : L.Ops) {E l} (hE : F.Simple v E) {Ψ} (hΨ : Ψ ∈ TsF (kv v) (m + 1)) : ∃ r > (0 : ℝ), ∀ φ ∈ E, Fix v l φ → ∀ X ≠ 0,
    TranslatedInnerProduct (L.Y Ψ X φ) φ 1 = r * L.C * X ^ (-L.a - (m + 1) * L.d) * TranslatedInnerProduct φ (L.Y (ConjTransposeFourierTransform v L.μ Ψ) (refl (q v) X) φ) 1 := by
  have := L.haar
  have : TrivialFieldCondition k := ⟨trivial⟩
  have hq : q v ≠ 0 := (one_pos.trans B.q1).ne'
  have hV := (B.simple E hE).2.1
  obtain ⟨φ₀, M, hCl, hM, hSmp, rfl⟩ := hE
  obtain ⟨-, -, M₁, -, hL₁⟩ := id hCl
  obtain ⟨t, t0, t1, hBi⟩ := s_LocalZetaFunction_St_bit k v _ Ψ hΨ
  have p1 : ‖L.ϖ.val ^ l‖ ≤ 1 := by rw [B.pow]; exact inv_le_one_of_one_le₀ (one_le_pow₀ B.q1.le)
  obtain ⟨Ma, -, hMa⟩ := s_LocalZetaFunction_modulusWithGivenComponent k v (t * L.ϖ.val ^ l) (mul_ne_zero t0 (pow_ne_zero _ L.ϖ.ne_zero))
    (by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) t1.le).trans p1)
  obtain ⟨S, N, -, hMd, hN, hlt⟩ := s_LocalZetaFunction_St_mod k {v} M₁ Ma
  replace hlt := hlt v (by simp)
  have N0 : pv v N.val ≠ 0 := (N.isUnit.map (pv v)).ne_zero
  have hNv := (hN v).2
  rw [hMa, norm_mul] at hNv
  have hL := LocalLevelPolarisation.levMono hL₁ fun u => (hN u).1
  have hS : IsSimpleVector v N φ₀ := ⟨LocalLevelPolarisation.level_singleton_of_level_univ hL v, fun x hx => s_LocalLevelBound_St_irr k v F.f φ₀ M hCl hM hSmp x hx.1⟩
  obtain ⟨g, Pg, Qg, hG, hRg, heq⟩ := L.eq
  obtain ⟨i1, i2, V, hV0, hIo⟩ := congruence_indicator_is_test_function k v (m + 1) L.μ _ N0 hlt
  obtain ⟨-, c₁, c₂, hc₁, hc₂, hF0, hF1⟩ := s_LocalZetaFunction_St_loc2 k v (m + 1) L.μ _ _ L.dif.2 N0 hlt
  have c0 : ((c₂ * V : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mul_pos hc₂ hV0).ne'
  refine ⟨(c₂ * V)⁻¹, inv_pos.2 (mul_pos hc₂ hV0), fun φ hφ hf => ?_⟩
  have hv := (hV φ hφ).1
  have hF := Fb_mem_TsF L B hΨ
  simp only [fun X => ((B.herm _ φ (mem_space_of_mem_span L B hv (O.linY _ hF _ hF φ φ X 0 hv hv).1) hv).1).symm]
  by_cases h0 : φ = 0
  · subst h0; intro X _; simp [TranslatedInnerProduct, per]
  have hj : HasLevelAlong v (finitePlaceEmbedding v) (pv v N.val) φ := fun κ hκ => (B.fix_lev l φ hf).1 κ
    ⟨hκ.1, fun a b => (hκ.2 a b).trans (hNv.trans (mul_le_of_le_one_left (norm_nonneg _) t1.le))⟩
  obtain ⟨e1, e2, e3, -⟩ := translates_preserve_class k v F.f φ₀ φ N hCl hL hS ⟨hφ, (s_LocalZetaFunction_levelIffLocalLevel k v _ N φ).2 hj⟩ h0
  obtain ⟨P, Q, hR, -⟩ := s_LocalZetaFunction_matrixCoefficientSeriesRational k v L.μ F.f φ e1 Ψ hΨ
  obtain ⟨P', Q', hR', -⟩ := s_LocalZetaFunction_matrixCoefficientSeriesRational k v L.μ F.f φ e1 _ hF
  have core := (LocalFunctionalEquationCore.core numberFieldPlaces_residueCard_holds s_LocalZetaFunction_St_ball s_LocalZetaFunction_St_stR s_LocalZetaFunction_levelIffLocalLevel
    s_LocalZetaFunction_St_cau s_LocalZetaFunction_St_pi s_LocalZetaFunction_St_gjA s_LocalZetaFunction_zerosPolesFromFunctionalEquations s_LocalZetaFunction_St_shift
    v L.μ F.f g φ S N _ V c₁ c₂ L.dif.2 e1 hMd e2 hlt e3 hG i1 i2 hV0 (hIo _ _ φ hj) hc₁ hc₂ hF0 hF1 Pg Qg hRg).2 Ψ hΨ
    (hBi _ (hNv.trans (mul_le_of_le_one_right (norm_nonneg _) p1))) P Q P' Q' hR hR'
  obtain ⟨y1, y2⟩ := Y_rep L B O hΨ hv
  obtain ⟨z1, z2⟩ := Y_rep L B O hF hv
  have cr : ContinuousOn (refl (q v)) {0}ᶜ := continuous_conj.comp_continuousOn
    (continuousOn_const.div (by fun_prop) fun X hX => mul_ne_zero (by exact_mod_cast hq) hX)
  refine cancel y1 ((continuousOn_const.mul (continuousOn_id.zpow₀ _ fun X hX => .inl hX)).mul
    (continuous_conj.comp_continuousOn (z1.comp cr fun X hX => refl_ne hq hX)))
    ((Polynomial.finite_setOfPred_isRoot (mul_ne_zero hR.1 hRg.1)).union ((Polynomial.finite_setOfPred_isRoot hR'.1).image (refl (q v)))) fun X hX hn => ?_
  have n1 : Q.eval X * Qg.eval X ≠ 0 := fun h => hn (.inl (by simpa using h))
  have n2 : conj (Q'.eval (refl (q v) X)) ≠ 0 := fun h => hn (.inr ⟨_, by simpa using h, refl_refl hq X⟩)
  have a1 := y2 P Q hR X hX
  have a2 := congrArg conj (z2 P' Q' hR' _ (refl_ne hq hX))
  have a3 : _ * conj (Q'.eval (refl (q v) X)) = _ * conj (P'.eval (refl (q v) X)) := core X hX
  have a4 := heq X hX
  rw [map_mul, map_mul] at a2
  rw [ofReal_inv, mul_assoc, mul_assoc, eq_inv_mul_iff_mul_eq₀ c0]
  apply mul_left_cancel₀ (mul_ne_zero n1 n2)
  linear_combination ((c₂ * V : ℝ) * Qg.eval X * conj (Q'.eval (refl (q v) X))) * a1 + eulerFactorPolynomial L.β X * a3 + (Q.eval X * conj (P'.eval (refl (q v) X))) * a4
    - (L.C * X ^ (-L.a - (m + 1) * L.d) * Qg.eval X * Q.eval X) * a2

end NewformFunctionalEquation
open NewformFunctionalEquation in
theorem newformFunctionalEquationForAll (hb : St_base) (ho : St_ops) : NewformFunctionalEquationForAll₂ := by
  intro k _ _ _ m F v L E l hE Ψ hΨ
  have B := hb k m F v L
  have O := ho k m F v L
  obtain ⟨r, r0, h⟩ := diag L B O (l := l) hE hΨ
  refine ⟨r, r0, fun φ hφ φ' hφ' hf hf' X hX => ?_⟩
  obtain ⟨b, hb⟩ := B.inner
  obtain ⟨U, hU⟩ := B.fix_sub l
  have hF := Fb_mem_TsF L B hΨ
  have hV := fun φ hφ => ((B.simple E hE).2.1 φ hφ).1
  have yV := fun Ψ hΨ X φ hφ => mem_space_of_mem_span L B (hV φ hφ) (O.linY Ψ hΨ Ψ hΨ φ φ X 0 (hV φ hφ) (hV φ hφ)).1
  have h' := fun φ hφ hf => (hb _ _ (yV _ hΨ X φ hφ) (hV φ hφ)).trans ((h φ hφ hf X hX).trans (congrArg _ (hb _ _ (hV φ hφ) (yV _ hF _ φ hφ)).symm))
  have p := fun u : ℂ => h' (u • φ + φ') (E.add_mem (E.smul_mem u hφ) hφ') ((hU _).1 (U.add_mem (U.smul_mem u ((hU _).2 hf)) ((hU _).2 hf')))
  simp only [fun u => (O.linY _ hΨ _ hΨ φ φ' X u (hV φ hφ) (hV φ' hφ')).2.2, fun u => (O.linY _ hF _ hF φ φ' (refl (q v) X) u (hV φ hφ) (hV φ' hφ')).2.2,
    map_add, map_smul, LinearMap.map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at p
  have p1 := p 1
  have p2 := p I
  have d := h' φ hφ hf
  have d' := h' φ' hφ' hf'
  rw [← hb _ _ (yV _ hΨ X φ hφ) (hV _ hφ'), ← hb _ _ (hV φ hφ) (yV _ hF _ _ hφ')]
  simp only [map_one, conj_I] at p1 p2
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero I_ne_zero)
  linear_combination I * p1 + p2 - (I - I ^ 2) * d - (I + 1) * d'

end GeneralLinearForms.Newforms
