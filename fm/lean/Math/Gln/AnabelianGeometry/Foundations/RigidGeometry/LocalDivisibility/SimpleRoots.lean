import Mathlib
noncomputable section
namespace PadicSections.G.LocalCurveModels
namespace GeneratorRootEvaluation
variable {B A : Type} [Field B] [CommRing A] [Algebra B A] (ev : A →ₐ[B] B) (T : A)

def Gd (h : A) : Prop := ∃ S a : A, ev S ≠ 0 ∧ S * (h - algebraMap B A (ev h)) = (T - algebraMap B A (ev T)) * a

theorem good_algebraMap (c : B) : Gd ev T (algebraMap B A c) := ⟨1, 0, by simp, by simp⟩

theorem good_parameter : Gd ev T T := ⟨1, 1, by simp, by simp⟩

theorem good_add₃ {h h' : A} (H : Gd ev T h) (H' : Gd ev T h') : Gd ev T (h + h') := by
  obtain ⟨S, a, hS, e⟩ := H
  obtain ⟨S', a', hS', e'⟩ := H'
  refine ⟨S * S', S' * a + S * a', by simp [hS, hS'], ?_⟩
  rw [map_add, map_add]
  linear_combination S' * e + S * e'

theorem good_mul₂ {h h' : A} (H : Gd ev T h) (H' : Gd ev T h') : Gd ev T (h * h') := by
  obtain ⟨S, a, hS, e⟩ := H
  obtain ⟨S', a', hS', e'⟩ := H'
  refine ⟨S * S', S' * h' * a + algebraMap B A (ev h) * S * a', by simp [hS, hS'], ?_⟩
  rw [map_mul, map_mul]
  linear_combination (S' * h') * e + (algebraMap B A (ev h) * S) * e'

def GoodSubalgebra : Subalgebra B A where
  carrier := {h | Gd ev T h}
  mul_mem' := fun ha hb => good_mul₂ ev T ha hb
  add_mem' := fun ha hb => good_add₃ ev T ha hb
  algebraMap_mem' := fun c => good_algebraMap ev T c

theorem mem_goodSubalgebra {h : A} : h ∈ GoodSubalgebra ev T ↔ Gd ev T h := Iff.rfl

theorem ev_eval (P : Polynomial A) (x : A) : ev (P.eval x) = (P.map (ev : A →+* B)).eval (ev x) := by
  have := Polynomial.eval_map_apply (p := P) (ev : A →+* B) x
  simpa using this.symm

theorem good_polynomial_eval (P : Polynomial A) (hP : ∀ n, Gd ev T (P.coeff n)) {x : A} (hx : Gd ev T x) : Gd ev T (P.eval x) := by
  rw [← mem_goodSubalgebra, Polynomial.eval_eq_sum_range]
  exact Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (hP i) (Subalgebra.pow_mem _ hx _)

theorem good_of_simple_root (P : Polynomial A) (hP : ∀ n, Gd ev T (P.coeff n)) (u : A) (h0 : P.eval u = 0)
    (hd : ev ((Polynomial.derivative P).eval u) ≠ 0) : Gd ev T u := by
  set c := algebraMap B A (ev u) with hc
  have hevc : ev c = ev u := by simp [hc]
  obtain ⟨S0, a0, hS0, e0⟩ := good_polynomial_eval ev T P hP (good_algebraMap ev T (ev u))
  have hY : ev (P.eval c) = 0 := by rw [ev_eval, hevc, ← ev_eval, h0, map_zero]
  rw [hY, map_zero, sub_zero] at e0
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion P c (u - c)
  rw [add_sub_cancel, h0] at hk
  refine ⟨S0 * ((Polynomial.derivative P).eval c + k * (u - c)), -a0, ?_, ?_⟩
  · have h1 : ev ((Polynomial.derivative P).eval c) = ev ((Polynomial.derivative P).eval u) := by
      rw [ev_eval, hevc, ← ev_eval]
    rw [map_mul, map_add, map_mul, map_sub, hevc, sub_self, mul_zero, add_zero, h1]
    exact mul_ne_zero hS0 hd
  · rw [← hc]
    linear_combination (-S0) * hk - e0
end GeneratorRootEvaluation
end PadicSections.G.LocalCurveModels
