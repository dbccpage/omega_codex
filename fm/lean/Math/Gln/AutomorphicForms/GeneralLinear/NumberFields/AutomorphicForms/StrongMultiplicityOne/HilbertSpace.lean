import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.StrongMultiplicityOne.Steps
open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace GeneralLinearForms.MultOne
variable {k : Type} [Field k] [NumberField k] {n : ℕ}
open GeneralLinearForms.RankinSelbergDefinitions (AdelicBoundedContinuous RightTranslationOperator₂ IsCuspidalFunction₂ IsInvariantRationalUnipotentFromRow Lev IsModulus₂ AdeleTopologyProperties IsChar)
open GeneralLinearForms.ConverseTheoremPreliminaries (IsPositiveScalarInvariant mu0 cv)
open GeneralLinearForms.GodementJacquet (ip n2)
open GeneralLinearForms.ClassicalMaassForms (Good tw)
variable [AdeleTopologyProperties k]

namespace hil
theorem mul_app {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (a b : H ≃ₗᵢ[ℂ] H) (x : H) : (a * b) x = a (b x) := rfl
theorem rightTranslate_rightTranslate₁₂ (g y : G k n) (w : AdelicBoundedContinuous k n) : RightTranslationOperator₂ g (RightTranslationOperator₂ y w) = RightTranslationOperator₂ (g * y) w := by
  ext x; exact congrArg w (mul_assoc _ _ _)
theorem rightTranslate_one_apply₂ (w : AdelicBoundedContinuous k n) : RightTranslationOperator₂ 1 w = w := by
  ext x; exact congrArg w (mul_one _)

theorem strong {X H : Type} [TopologicalSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] (f : X → H) (r : ℝ) (hr : ∀ x, ‖f x‖ = r)
    (h : ∀ D, Continuous fun x => ⟪D, f x⟫_ℂ) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun x => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have c : Continuous fun y => ‖f y - f x‖ := by
    have e : ∀ y, ‖f y - f x‖ = √(r ^ 2 - 2 * RCLike.re ⟪f x, f y⟫_ℂ + r ^ 2) := fun y => by
      rw [norm_sub_rev, ← Real.sqrt_sq (norm_nonneg (f x - f y)), @norm_sub_sq ℂ, hr, hr]
    simp only [e]
    exact ((continuous_const.sub (continuous_const.mul (RCLike.continuous_re.comp (h _)))).add continuous_const).sqrt
  simpa using c.tendsto x

theorem inner_rightTranslate_rightTranslate₂ (hn : 0 < n) {w w' : AdelicBoundedContinuous k n} (h : w ∈ CentralInvariantCuspForms) (h' : w' ∈ CentralInvariantCuspForms) (y : G k n) : ip (RightTranslationOperator₂ y w) (RightTranslationOperator₂ y w') = ip w w' := by
  have := (Main.Top.slice_measure_integration k n hn).1
  exact (Main.Top.s_KernelsHeckeCharacters_St_sa2 k n w (star w') hn w.continuous h.1.1 h.2 (w.integrable _)
    (fun γ g e => congrArg star (h'.1.1 γ g e)) fun x g => congrArg star (h'.2 x g)).1 y
end hil

open hil in
theorem hil (hn : 0 < n) (hreg : St_reg k n) : HilbertSpaceRealization₂ k n := by
  intro V hV hG
  have := (Main.Top.slice_measure_integration k n hn).1
  let J0 : V →ₗ[ℂ] Lp ℂ 2 (mu0 k n) := (BoundedContinuousFunction.toLp 2 (mu0 k n) ℂ).toLinearMap ∘ₗ V.subtype
  let H : Submodule ℂ (Lp ℂ 2 (mu0 k n)) := (LinearMap.range J0).topologicalClosure
  have : CompleteSpace H := (LinearMap.range J0).isClosed_topologicalClosure.completeSpace_coe
  let J : V →ₗ[ℂ] H := J0.codRestrict H fun w => (LinearMap.range J0).le_topologicalClosure ⟨w, rfl⟩
  have hd : DenseRange J := by
    intro x
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, ← Set.range_comp]
    exact x.2
  have hi : ∀ w w' : V, ⟪J w', J w⟫_ℂ = ip w.1 w'.1 := fun w w' =>
    BoundedContinuousFunction.inner_toLp (mu0 k n) w'.1 w.1
  have hD : ∀ D : H, ∃ Λ, Reg Λ ∧ ∀ w : V, Λ w.1 = ⟪D, J w⟫_ℂ := fun D => by
    have i : Integrable (fun x => conj (D.1 x)) (mu0 k n) := Complex.conjCLE.toContinuousLinearMap.integrable_comp ((Lp.memLp D.1).integrable one_le_two)
    obtain ⟨Λ, h1, h2⟩ := hreg.1 (G k n) (mu0 k n) _ id i measurable_id
    refine ⟨Λ, h1, fun w => ?_⟩
    rw [h2]
    show _ = ⟪D.1, BoundedContinuousFunction.toLp 2 (mu0 k n) ℂ w.1⟫_ℂ
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 (mu0 k n) ℂ w.1] with x hx
    rw [hx, RCLike.inner_apply, mul_comm]
    rfl
  clear_value J
  let T : G k n → V →ₗ[ℂ] V := fun y => (RightTranslationOperator₂ y).toLinearMap.restrict fun w hw => hG.2.1 w hw y
  have hT : ∀ y (w : V), (T y w).1 = RightTranslationOperator₂ y w.1 := fun _ _ => rfl
  have TT : ∀ y y' w, T y (T y' w) = T (y * y') w := fun y y' w => Subtype.ext (rightTranslate_rightTranslate₁₂ y y' w.1)
  have T1 : ∀ w, T 1 w = w := fun w => Subtype.ext (rightTranslate_one_apply₂ w.1)
  let E : G k n → V ≃ₗ[ℂ] V := fun y => LinearEquiv.ofLinear (T y) (T y⁻¹)
    (LinearMap.ext fun w => by rw [LinearMap.comp_apply, TT, mul_inv_cancel, T1]; rfl)
    (LinearMap.ext fun w => by rw [LinearMap.comp_apply, TT, inv_mul_cancel, T1]; rfl)
  have hn' : ∀ y w, ‖J (E y w)‖ = ‖J w‖ := fun y w => by
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ _ _ _ _ (J w), hi, hi]
    exact congrArg (fun z : ℂ => √(RCLike.re z)) (inner_rightTranslate_rightTranslate₂ hn (hV w.2) (hV w.2) y)
  obtain ⟨U0, hU⟩ : ∃ U0 : G k n → H ≃ₗᵢ[ℂ] H, ∀ y w, U0 y (J w) = J (T y w) :=
    ⟨fun y => (E y).extendOfIsometry J J hd hd (hn' y), fun y w => LinearEquiv.extendOfIsometry_eq _ _ _ hd hd (hn' y) w⟩
  let U : G k n →* H ≃ₗᵢ[ℂ] H := MonoidHom.mk' U0 fun a b => LinearIsometryEquiv.ext fun x =>
    hd.induction_on x (isClosed_eq (U0 _).continuous (U0 a * U0 b).continuous) fun w => by
      rw [mul_app, hU, hU, hU, TT]
  refine ⟨H, inferInstance, inferInstance, inferInstance, U, J, hd, fun η => ?_, fun w w' => ⟨hi w w', fun y e => ?_⟩, hD⟩
  · have c : Continuous fun p : H × G k n => U0 p.2 p.1 := continuous_prod_of_dense_continuous_lipschitzWith _ 1 hd (by
      rintro _ ⟨w, rfl⟩
      refine strong _ ‖J w‖ (fun g => (U0 g).norm_map _) fun D => ?_
      obtain ⟨Λ, h1, h2⟩ := hD D
      refine (h1 w.1).1.congr fun g => ?_
      rw [hU, ← h2]
      rfl) fun g => (U0 g).lipschitz
    exact c.comp (Continuous.prodMk_right η)
  · rw [show w' = T y w from Subtype.ext e]
    exact hU y w

end GeneralLinearForms.MultOne
