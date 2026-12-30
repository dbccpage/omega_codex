import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RiemannExistence.FunctionRing.Ring
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Gluing.AbstractCount

namespace AbsoluteGrothendieck.RiemannExistenceFunctionRing.FunctionRingProperties
open Polynomial Filter Topology AbsoluteGrothendieck.RiemannExistenceFunctionRing
noncomputable section

theorem as_ring : Dom_Cut → Inv_Cut → Div_Cut → Sep_Cut → Ring_Cut := by
  intro hD hI hV hS G _ _ m a g ha hg
  have hinf : (Set.range a)ᶜ.Infinite := (Set.finite_range a).infinite_compl
  obtain ⟨u1, hu1⟩ := hinf.nonempty
  refine ⟨RowFunctionRing a g, inferInstance, inferInstance, rho a g, xx a g, ?_, ?_, fun _ => rfl, fun r hr => ?_, fun F hF => ?_,
    fun c hc => ?_⟩
  · have : Nontrivial (RowFunctionRing a g) := ⟨0, 1, fun e => zero_ne_one (α := ℂ) (congrArg (fun F : RowFunctionRing a g => F.1 ⟨u1, hu1⟩ 1) e)⟩
    have : NoZeroDivisors (RowFunctionRing a g) := ⟨fun {F F'} e => by
      obtain ⟨f, hf, e1⟩ := (mem_functionRing_iff a g).1 F.2
      obtain ⟨f', hf', e2⟩ := (mem_functionRing_iff a g).1 F'.2
      refine (hD G m a g f f' ha hg hf hf' fun u hu x => ?_).imp (fun h => ?_) (fun h => ?_)
      · rw [← e1 ⟨u, hu⟩, ← e2 ⟨u, hu⟩]
        exact congrArg (fun F : RowFunctionRing a g => F.1 ⟨u, hu⟩ x) e
      · exact Subtype.ext (funext fun u => funext fun x => (congrFun (e1 u) x).trans (h u.1 u.2 x))
      · exact Subtype.ext (funext fun u => funext fun x => (congrFun (e2 u) x).trans (h u.1 u.2 x))⟩
    exact NoZeroDivisors.to_isDomain _
  · rw [injective_iff_map_eq_one]
    intro δ hδ
    by_contra hne
    obtain ⟨f, u, x, hf, hu, hx⟩ := hS G m a g δ ha hne
    let F : RowFunctionRing a g := ⟨fun u => f u.1, (mem_functionRing_iff a g).2 ⟨f, hf, fun _ => rfl⟩⟩
    exact hx (congrArg (fun e : RowFunctionRing a g ≃ₐ[ℂ] RowFunctionRing a g => (e F).1 ⟨u, hu⟩ x) hδ)
  · refine Polynomial.eq_zero_of_infinite_isRoot r (hinf.mono fun u hu => ?_)
    have := aeval_coordinate_apply a g r ⟨u, hu⟩ 1
    rw [hr] at this
    exact this.symm
  · obtain ⟨f, hf, e1⟩ := (mem_functionRing_iff a g).1 F.2
    have h1 : ∀ u : ℂ, u ∉ Set.range a → ∀ x : G, f u x = f u 1 := fun u hu x => by
      have := congrArg (fun F : RowFunctionRing a g => F.1 ⟨u, hu⟩ 1) (hF x)
      rw [← e1 ⟨u, hu⟩, ← this]
      exact congrArg (F.1 ⟨u, hu⟩) (one_mul x).symm
    obtain ⟨r, hr⟩ := hI G m a g f hf fun u hu x y => (h1 u hu x).trans (h1 u hu y).symm
    exact ⟨r, Subtype.ext (funext fun u => funext fun x => by rw [aeval_coordinate_apply, e1 u, hr u.1 u.2])⟩
  · rintro F ⟨n, hn⟩
    obtain ⟨W, hW⟩ := Ideal.mem_span_singleton.1 hn
    obtain ⟨f, hf, e1⟩ := (mem_functionRing_iff a g).1 F.2
    obtain ⟨f1, hf1, e⟩ := hV G m a g f c hf hc fun x => by
      have := congrArg (rowEval a g ⟨c, hc⟩ x) hW
      rw [map_pow, map_mul, map_sub, AlgHom.commutes] at this
      have e0 : rowEval a g ⟨c, hc⟩ x (xx a g) - algebraMap ℂ ℂ c = 0 := sub_self c
      rw [e0, zero_mul] at this
      rw [← e1 ⟨c, hc⟩]
      exact eq_zero_of_pow_eq_zero this
    refine Ideal.mem_span_singleton.2 ⟨⟨fun u => f1 u.1, (mem_functionRing_iff a g).2 ⟨f1, hf1, fun _ => rfl⟩⟩, ?_⟩
    exact Subtype.ext (funext fun u => funext fun x => (congrFun (e1 u) x).trans (e u.1 u.2 x))

theorem as_rot : Ring_Cut → Rot_Cut := by
  intro hR G _ _ m a g ha hg
  classical
  obtain ⟨c, hc, hre⟩ := CurveFundamentalGroupGenerators.GeneratorGluing.exists_re_inj (Finset.univ.image a)
  have hinj : Function.Injective fun i : Fin m => (c * a i).re := fun i j h =>
    ha (hre _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)) h)
  set σ := Tuple.sort fun i : Fin m => (c * a i).re with hσ
  have hm : StrictMono fun i : Fin m => (c * a (σ i)).re :=
    (Tuple.monotone_sort fun i : Fin m => (c * a i).re).strictMono_of_injective (hinj.comp σ.injective)
  obtain ⟨R, i1, i2, ρ, x, h⟩ := hR G m (fun i => c * a (σ i)) (g ∘ σ) hm (by rw [σ.surjective.range_comp]; exact hg)
  have e1 : ∀ r : ℂ[X], aeval (c⁻¹ • x) r = aeval x (r.comp (C c⁻¹ * X)) := fun r => by
    rw [aeval_comp, map_mul, aeval_C, aeval_X, ← Algebra.smul_def]
  have e2 : ∀ r : ℂ[X], (r.comp (C c * X)).comp (C c⁻¹ * X) = r := fun r => by
    rw [comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul, comp_X]
  have e3 : ∀ r : ℂ[X], (r.comp (C c⁻¹ * X)).comp (C c * X) = r := fun r => by
    rw [comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul, comp_X]
  refine ⟨R, i1, i2, ρ, c⁻¹ • x, h.dom, h.inj, fun δ => by rw [map_smul, h.fix], fun r hr => ?_, fun f hf => ?_,
    fun d hd => ?_⟩
  · rw [e1] at hr
    rw [← e3 r, h.tr _ hr, zero_comp]
  · obtain ⟨r, hr⟩ := h.inv f hf
    exact ⟨r.comp (C c * X), by rw [e1, e2, hr]⟩
  · have h1 := h.rad (c * d) fun ⟨i, hi⟩ => hd ⟨σ i, mul_left_cancel₀ hc hi⟩
    have e : c⁻¹ • x - algebraMap ℂ R d = algebraMap ℂ R c⁻¹ * (x - algebraMap ℂ R (c * d)) := by
      rw [mul_sub, ← map_mul, inv_mul_cancel_left₀ hc, Algebra.smul_def]
    rw [e, Ideal.span_singleton_mul_left_unit ((IsUnit.mk0 _ (inv_ne_zero hc)).map (algebraMap ℂ R))]
    exact h1

end
end AbsoluteGrothendieck.RiemannExistenceFunctionRing.FunctionRingProperties
