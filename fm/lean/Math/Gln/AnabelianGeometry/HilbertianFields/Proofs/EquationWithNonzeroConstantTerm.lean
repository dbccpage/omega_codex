import Gln.AnabelianGeometry.HilbertianFields.AbsoluteValueStatements
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs
open Polynomial Filter
namespace EquationsAlongUltrafilter
variable {I K : Type} [Field K]

noncomputable def polynomialValuesAlong (t : I → K) : K[X] →+* (I → K) where
  toFun q := fun j => q.eval (t j)
  map_one' := funext fun _ => eval_one
  map_mul' _ _ := funext fun _ => eval_mul
  map_zero' := funext fun _ => eval_zero
  map_add' _ _ := funext fun _ => eval_add

theorem eval_polynomialValuesAlong_apply (t ξ : I → K) (h : K[X][X]) (j : I) : h.eval₂ (polynomialValuesAlong t) ξ j = h.evalEval (t j) (ξ j) := by
  have e := hom_eval₂ h (polynomialValuesAlong t) (Pi.evalRingHom (fun _ : I => K) j) ξ
  have e' : (Pi.evalRingHom (fun _ : I => K) j).comp (polynomialValuesAlong t) = evalRingHom (t j) := RingHom.ext fun _ => rfl
  rw [e', eval₂_evalRingHom] at e
  exact e

theorem isIntegralElem_germ_iff (l : Filter I) (t ξ : I → K) :
    ((Germ.coeRingHom l).comp (polynomialValuesAlong t)).IsIntegralElem (Germ.coeRingHom l ξ) ↔
      ∃ h : K[X][X], h.Monic ∧ ∀ᶠ j in l, h.evalEval (t j) (ξ j) = 0 := by
  refine exists_congr fun h => and_congr_right fun _ => ?_
  rw [← hom_eval₂]
  refine (Germ.coe_eq (l := l) (f := h.eval₂ (polynomialValuesAlong t) ξ) (g := 0)).trans ?_
  refine eventually_congr (Eventually.of_forall fun j => ?_)
  rw [eval_polynomialValuesAlong_apply]
  rfl

theorem exists_monic_eventually_root_of_mem_span (U : Ultrafilter I) (t : I → K) (g : ℕ) {Δ : I → K} (h : Δ ∈ Submodule.span K (MonicRootsAlongUltrafilter U t g)) :
    ∃ h : K[X][X], h.Monic ∧ ∀ᶠ j in U, h.evalEval (t j) (Δ j) = 0 := by
  refine (isIntegralElem_germ_iff (U : Filter I) t Δ).1 ?_
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h, m, -, e⟩ := hx
    exact (isIntegralElem_germ_iff _ t x).2 ⟨h, m, e⟩
  | zero =>
    rw [map_zero]
    exact RingHom.isIntegralElem_zero _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact RingHom.IsIntegralElem.add _ hx hy
  | smul a x _ hx =>
    have e : a • x = polynomialValuesAlong t (C a) * x := funext fun j => by
      show a * x j = (C a).eval (t j) * x j
      rw [eval_C]
    rw [e, map_mul]
    exact RingHom.IsIntegralElem.mul _ (RingHom.isIntegralElem_map _ (x := C a)) hx

theorem exists_common_denominator_finset (R : Subring K) (hR : ∀ z : K, ∃ a ∈ R, ∃ b ∈ R, z = a / b) (S : Finset K) :
    ∃ d ∈ R, d ≠ 0 ∧ ∀ z ∈ S, d * z ∈ R := by
  classical
  refine Finset.induction_on S ⟨1, one_mem _, one_ne_zero, fun _ h => absurd h (by simp)⟩ ?_
  rintro z S - ⟨d, hd, d0, h⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := hR z
  by_cases b0 : b = 0
  · refine ⟨d, hd, d0, fun y hy => ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · rw [b0, div_zero, mul_zero]
      exact zero_mem _
    · exact h y hy
  · refine ⟨d * b, mul_mem hd hb, mul_ne_zero d0 b0, fun y hy => ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · rw [mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ b0]
      exact mul_mem hd ha
    · rw [mul_right_comm]
      exact mul_mem (h y hy) hb
end EquationsAlongUltrafilter
open EquationsAlongUltrafilter

theorem equation_with_nonzero_constant_term : HilbertianFields.EquationWithNonzeroConstantTerm := by
  classical
  intro I K _ R U t Δ g n hR t0 hΔ ne
  obtain ⟨h, m, e⟩ := exists_monic_eventually_root_of_mem_span U t g hΔ
  obtain ⟨q, hq, nd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd h m.ne_zero 0
  rw [C_0, sub_zero, X_dvd_iff] at nd
  obtain ⟨p, hp⟩ : ∃ p, p = q.comp (C (X ^ n) * X) := ⟨_, rfl⟩
  have p0 : p.coeff 0 ≠ 0 := by
    rw [hp, coeff_zero_eq_eval_zero, eval_comp, eval_mul, eval_X, mul_zero, ← coeff_zero_eq_eval_zero]
    exact nd
  obtain ⟨d, -, d0, hd⟩ := exists_common_denominator_finset R hR (p.support.biUnion fun i => (p.coeff i).support.image fun j => (p.coeff i).coeff j)
  refine ⟨C (C d) * p, ?_, fun i j => ?_, ?_⟩
  · rw [coeff_C_mul]
    exact mul_ne_zero (C_ne_zero.2 d0) p0
  · rw [coeff_C_mul, coeff_C_mul]
    by_cases z : (p.coeff i).coeff j = 0
    · rw [z, mul_zero]
      exact zero_mem _
    · refine hd _ (Finset.mem_biUnion.2 ⟨i, mem_support_iff.2 fun z' => z ?_,
        Finset.mem_image.2 ⟨j, mem_support_iff.2 z, rfl⟩⟩)
      rw [z', coeff_zero]
  · filter_upwards [e, ne] with j e ne
    rw [hq, ← eval₂_evalRingHom, eval₂_mul, eval₂_pow, C_0, sub_zero, eval₂_X] at e
    have e' := (mul_eq_zero.1 e).resolve_left (pow_ne_zero _ ne)
    rw [← eval₂_evalRingHom, eval₂_mul, hp, eval₂_comp, eval₂_mul, eval₂_C, eval₂_C, eval₂_X, map_pow, coe_evalRingHom, eval_X,
      ← mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero _ (t0 j)), e', mul_zero]
end HilbertianFields.HilbertianProofs
