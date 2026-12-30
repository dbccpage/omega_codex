import Mathlib
set_option autoImplicit false

namespace HilbertianFields.HilbertianProofs.LiouvilleBound
open Polynomial Filter Topology
variable {K : Type} [Field K]

theorem map_compRingHom_map_evalRingHom (h : K[X][X]) (q : K[X]) (y : K) : (h.map (compRingHom q)).map (evalRingHom y) = h.map (evalRingHom (q.eval y)) := by
  rw [Polynomial.map_map]
  congr 1
  exact RingHom.ext fun p => by simp [eval_comp]

theorem evalEval_map_compRingHom₂ (h : K[X][X]) (q : K[X]) (y x : K) : (h.map (compRingHom q)).evalEval y x = h.evalEval (q.eval y) x := by
  rw [← map_evalRingHom_eval, map_compRingHom_map_evalRingHom, map_evalRingHom_eval]

theorem isRoot_comp_X_sub_C_of_isRoot_shift (h : K[X][X]) (a : K) (P : K[X]) (r : (h.map (compRingHom (X + C a))).IsRoot P) : h.IsRoot (P.comp (X - C a)) := by
  have e : (compRingHom (X - C a)).comp (compRingHom (X + C a)) = RingHom.id K[X] :=
    RingHom.ext fun p => by simp [comp_assoc]
  have t := r.map (f := compRingHom (X - C a))
  rwa [Polynomial.map_map, e, Polynomial.map_id] at t

theorem separable_map_evalRingHom_of_bezout {h a b : K[X][X]} {d : K[X]} (e : a * h + b * derivative h = C d) {y : K} (n : d.eval y ≠ 0) :
    (h.map (evalRingHom y)).Separable := by
  have t := congrArg (Polynomial.map (evalRingHom y)) e
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← derivative_map, map_C, coe_evalRingHom] at t
  refine ⟨C (d.eval y)⁻¹ * a.map (evalRingHom y), C (d.eval y)⁻¹ * b.map (evalRingHom y), ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, t, ← C_mul, inv_mul_cancel₀ n, C_1]

theorem exists_uniform_natDegree_bound_affine_substitution (h : K[X][X]) : ∃ g : ℕ, ∀ (c a : K) i, ((h.map (compRingHom (C c * X + C a))).coeff i).natDegree ≤ g := by
  refine ⟨h.support.sup fun i => (h.coeff i).natDegree, fun c a i => ?_⟩
  rw [coeff_map, coe_compRingHom_apply]
  refine natDegree_comp_le.trans ((Nat.mul_le_mul_left _ natDegree_linear_le).trans ?_)
  rw [mul_one]
  by_cases m : i ∈ h.support
  · exact Finset.le_sup (f := fun i => (h.coeff i).natDegree) m
  · rw [notMem_support_iff.1 m, natDegree_zero]
    exact Nat.zero_le _

theorem aevalAeval_map_map {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) (x y : A) (p : K[X][X]) :
    aevalAeval (f x) (f y) p = f (aevalAeval x y p) := by
  induction p using Polynomial.induction_on' with
  | add p q a b => rw [map_add, map_add, map_add, a, b]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, aevalAeval_C, aevalAeval_Y, aeval_algHom_apply]

theorem aevalAeval_pi_apply {I : Type} (x y : I → K) (p : K[X][X]) (j : I) : aevalAeval x y p j = p.evalEval (x j) (y j) :=
  (aevalAeval_map_map (Pi.evalAlgHom K (fun _ : I => K) j) x y p).symm.trans (congrFun (coe_aevalAeval_eq_evalEval _ _) p)

theorem infinite_of_nontrivial_absoluteValue (v : AbsoluteValue K ℝ) {s : K} (s0 : s ≠ 0) (s1 : v s < 1) : Infinite K :=
  Infinite.of_injective (fun n : ℕ => s ^ n) fun m n e => (pow_right_strictAnti₀ (v.pos s0) s1).injective (by
    have := congrArg v e
    simpa only [map_pow] using this)

theorem eventually_eval_ne_zero_of_tendsto {I : Type} {l : Filter I} (v : AbsoluteValue K ℝ) {t : I → K} (ht : Tendsto (fun j => v (t j)) l (𝓝 0)) {g : K[X]} {a : K}
    (n : g.eval a ≠ 0) (c : K) : ∀ᶠ j in l, g.eval (c * t j + a) ≠ 0 := by
  classical
  have g0 : g ≠ 0 := fun z => n (by rw [z, eval_zero])
  have e : ∀ᶠ j in l, ∀ r ∈ g.roots.toFinset, v c * v (t j) < v (r - a) := (eventually_all_finset _).2 fun r m => by
    have m : g.eval r = 0 := (mem_roots g0).1 (Multiset.mem_toFinset.1 m)
    have p : v c * 0 < v (r - a) := by
      rw [mul_zero]
      exact v.pos (sub_ne_zero.2 fun z => n (z ▸ m))
    exact (ht.const_mul (v c)).eventually_lt_const p
  refine e.mono fun j h z => ?_
  have := h _ (Multiset.mem_toFinset.2 ((mem_roots g0).2 z))
  rw [add_sub_cancel_right, map_mul] at this
  exact lt_irrefl _ this

theorem exists_infinite_slopes_eventually_root {I : Type} [Infinite K] (U : Ultrafilter I) (H : Finset K[X][X]) (y : K → I → K)
    (e : ∀ c, ∀ᶠ j in U, ∃ h ∈ H, ∃ x, h.evalEval (y c j) x = 0) :
    ∃ h ∈ H, ∃ (S : Set K) (x : K → I → K), S.Infinite ∧ ∀ c ∈ S, ∀ᶠ j in U, h.evalEval (y c j) (x c j) = 0 := by
  choose f f1 f2 using fun c => (Ultrafilter.eventually_exists_mem_iff H.finite_toSet).1 (e c)
  choose x hx using fun c => (f2 c).choice
  obtain ⟨h, i⟩ := Finite.exists_infinite_fiber fun c => (⟨f c, f1 c⟩ : H)
  exact ⟨h.1, h.2, _, x, Set.infinite_coe_iff.1 i, fun c m => (congrArg Subtype.val m : f c = h.1) ▸ hx c⟩

theorem exists_eval_ne_zero_forall_mem [Infinite K] (H : Finset K[X][X]) (d : K[X][X] → K[X]) (g : K[X]) (g0 : g ≠ 0) (d0 : ∀ h ∈ H, d h ≠ 0) :
    ∃ a, g.eval a ≠ 0 ∧ ∀ h ∈ H, (d h).eval a ≠ 0 := by
  obtain ⟨a, n⟩ : ∃ a, (g * ∏ h ∈ H, d h).eval a ≠ 0 := by
    by_contra! z
    exact mul_ne_zero g0 (Finset.prod_ne_zero_iff.2 d0) (Polynomial.funext fun r => by rw [z r, eval_zero])
  rw [eval_mul, eval_prod] at n
  exact ⟨a, left_ne_zero_of_mul n, Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul n)⟩

theorem not_eventually_inv_le_of_tendsto_zero {I : Type} {l : Filter I} [l.NeBot] (v : AbsoluteValue K ℝ) {t : I → K} (t0 : ∀ j, t j ≠ 0)
    (ht : Tendsto (fun j => v (t j)) l (𝓝 0)) (B : ℝ) : ¬ ∀ᶠ j in l, v (t j)⁻¹ ≤ B := fun h => by
  have p : 0 * B < 1 := by simp
  obtain ⟨j, a, b⟩ := (h.and ((ht.mul_const B).eventually_lt_const p)).exists
  have := mul_le_mul_of_nonneg_left a (v.nonneg (t j))
  rw [← map_mul, mul_inv_cancel₀ (t0 j), map_one] at this
  exact absurd b (not_lt.2 this)
end HilbertianFields.HilbertianProofs.LiouvilleBound
