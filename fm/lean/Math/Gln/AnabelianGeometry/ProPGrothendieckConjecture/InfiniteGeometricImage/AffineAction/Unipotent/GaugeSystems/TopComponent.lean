import Mathlib

namespace ProPGrothendieck.SO.A.U
theorem exists_top_component_solution {R : Type} [CommRing R] {r m : ℕ} (o : Fin r → ℕ) (N N' : Matrix (Fin r) (Fin r) R) (d : Fin r → R) (h1 : ∀ a b, o b < o a → N a b = 0) (h2 : ∀ a b, o a = o b → N a b = N' a b + if a = b then d a else 0) (h3 : ∀ a b, o a ≠ o b → N' a b = 0)
    (L : (Fin m → Fin r) → R → R) (L0 : ∀ I, L I 0 = 0) (t : R) (v : (Fin m → Fin r) → R) (I₁ : Fin m → Fin r) (n1 : v I₁ ≠ 0)
    (e : ∀ I, L I (v I) = ∑ a, ∑ c, N (I a) c * v (Function.update I a c) - t * v I) :
    ∃ v' : (Fin m → Fin r) → R, (∃ I, v' I ≠ 0) ∧ (∀ I, v' I ≠ 0 → v' I = v I) ∧ ∀ I, L I (v' I) = ∑ a, ∑ c, N' (I a) c * v' (Function.update I a c) + (∑ a, d (I a) - t) * v' I := by
  obtain ⟨l, u⟩ : ∃ l : (Fin m → Fin r) → ℕ, ∀ I a c, l (Function.update I a c) + o (I a) = l I + o c := ⟨fun I => ∑ a, o (I a), fun I a c => by
    simp only [Function.apply_update fun _ => o]
    rw [Finset.sum_update_of_mem (Finset.mem_univ a), ← Finset.add_sum_erase _ (fun a => o (I a)) (Finset.mem_univ a), Finset.sdiff_singleton_eq_erase]; ring⟩
  obtain ⟨J, j, x⟩ := Set.exists_max_image {I | v I ≠ 0} l (Set.toFinite _) ⟨I₁, n1⟩
  refine ⟨fun I => if l I = l J then v I else 0, ⟨J, by simpa using j⟩, fun I n => if_pos (by_contra fun q => n (if_neg q)), fun I => (em (l I = l J)).elim (fun q => ?_) fun q => ?_⟩ <;> beta_reduce
  · rw [if_pos q, e, sub_mul, add_sub, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine congrArg (· - _) (Finset.sum_congr rfl fun a _ => ?_)
    rw [show d (I a) * v I = ∑ c, (if I a = c then d (I a) else 0) * v (Function.update I a c) by simp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have := u I a c
    obtain w | w | w := lt_trichotomy (o c) (o (I a))
    · rw [h1 _ _ w, h3 _ _ w.ne', if_neg (mt (congrArg o) w.ne')]; simp
    · rw [h2 _ _ w.symm, if_pos (show l _ = l J by omega), add_mul]
    simp [show v (Function.update I a c) = 0 from by_contra fun n => by have := x _ n; omega]
  rw [if_neg q, L0, mul_zero, add_zero]
  exact (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ => (em (o (I a) = o c)).elim (fun w => mul_eq_zero_of_right _ (if_neg (by have := u I a c; omega))) fun w => mul_eq_zero_of_left (h3 _ _ w) _).symm
end ProPGrothendieck.SO.A.U
