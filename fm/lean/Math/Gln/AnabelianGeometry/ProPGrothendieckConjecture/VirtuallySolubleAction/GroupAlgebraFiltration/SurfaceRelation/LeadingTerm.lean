import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Statement

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Submodule
variable {R A S : Type} [CommRing R] [Ring A] [Algebra R A] {J : Submodule R A} {y : S → A}
theorem submodule_pow_le_pow_of_mul_le (h : J * J ≤ J) {k n : ℕ} (o : k ≠ 0) (l : k ≤ n) : J ^ n ≤ J ^ k := by
  induction n, l using Nat.le_induction with
  | base => rfl
  | succ n l i =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 (o.bot_lt.trans_le l)
    exact le_trans (by rw [pow_succ, pow_succ, mul_assoc]; exact mul_le_mul' le_rfl h) i
theorem mul_mem_pow_of_one_sup_eq_top (h : J * J ≤ J) (t : 1 ⊔ J = ⊤) {k : ℕ} (o : k ≠ 0) (u : A) {x} (m : x ∈ J ^ k) : u * x ∈ J ^ k ∧ x * u ∈ J ^ k := by
  obtain ⟨a, a1, b, b1, rfl⟩ := mem_sup.1 (t.ge (mem_top (x := u)))
  obtain ⟨r, rfl⟩ := mem_one.1 a1
  rw [add_mul, mul_add, ← Algebra.commutes, ← Algebra.smul_def]
  exact ⟨add_mem (smul_mem _ r m) (submodule_pow_le_pow_of_mul_le h o k.le_succ (pow_succ' J k ▸ mul_mem_mul b1 m)), add_mem (smul_mem _ r m) (submodule_pow_le_pow_of_mul_le h o k.le_succ (pow_succ J k ▸ mul_mem_mul m b1))⟩
theorem list_prod_map_mem_pow_length (m : ∀ s, y s ∈ J) (w : List S) : (w.map y).prod ∈ J ^ w.length := by
  induction w with
  | nil => exact one_le.1 (pow_zero J).ge
  | cons s w i => rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']; exact mul_mem_mul (m s) i
theorem pow_le_span_words_sup_pow_succ (m : ∀ s, y s ∈ J) (g : J ≤ span R (Set.range y) ⊔ J ^ 2) (k : ℕ) : J ^ k ≤ span R ((fun w : List S => (w.map y).prod) '' {w | w.length = k}) ⊔ J ^ (k + 1) := by
  induction k with
  | zero => exact le_sup_of_le_left ((pow_zero J).le.trans (one_le.2 (subset_span ⟨[], rfl, rfl⟩)))
  | succ k i =>
    refine (pow_succ' J k).le.trans ((mul_le_mul' g le_rfl).trans ((Submodule.sup_mul _ _ _).le.trans (sup_le ((mul_le_mul' le_rfl i).trans ((Submodule.mul_sup _ _ _).le.trans (sup_le_sup ?_ ?_))) (le_sup_of_le_right (by rw [← pow_add, add_comm])))))
    · rw [span_mul_span]
      exact span_mono (by rintro _ ⟨_, ⟨s, rfl⟩, _, ⟨w, e, rfl⟩, rfl⟩; exact ⟨s :: w, congrArg (· + 1) e, rfl⟩)
    exact (mul_le_mul' (span_le.2 (Set.range_subset_iff.2 m)) le_rfl).trans (pow_succ' J _).ge
theorem pow_le_span_words_avoiding_pair [Fintype S] (m : ∀ s, y s ∈ J) (g : J ≤ span R (Set.range y) ⊔ J ^ 2) {c : ℕ} (z : J ^ c = ⊥) {a b : S} (n : a ≠ b) (μ : S × S → R) (m1 : μ (a, b) = 1) (m0 : μ (b, b) = 0) (r : ∑ s, μ s • (y s.1 * y s.2) ∈ J ^ 3) {k : ℕ} (l : k ≤ c) :
    J ^ k ≤ span R ((fun w : List S => (w.map y).prod) '' {w | k ≤ w.length ∧ w.length < c ∧ ¬ [a, b] <:+: w}) := by
  classical
  induction l using Nat.decreasingInduction with
  | self => exact z.le.trans bot_le
  | of_succ k l i =>
    replace i := i.trans (span_mono (Set.image_mono (t := {w | k ≤ w.length ∧ w.length < c ∧ ¬ [a, b] <:+: w}) fun w o => ⟨k.le_succ.trans o.1, o.2⟩))
    refine (pow_le_span_words_sup_pow_succ m g k).trans (sup_le (span_le.2 ?_) i)
    rintro _ ⟨w, e, rfl⟩
    let f : S → ℕ := fun s => if s = b then 2 else if s = a then 1 else 0
    induction h : Nat.ofDigits 3 (w.map f) using Nat.strong_induction_on generalizing w with
    | _ N ih =>
    refine (em _).elim ?_ fun o => subset_span ⟨w, ⟨e.ge, e.trans_lt l, o⟩, rfl⟩
    rintro ⟨u, v, rfl⟩
    have e' : u.length + 2 + v.length = k := by simpa [add_assoc, add_comm, add_left_comm] using e
    have t := mul_mem_mul (mul_mem_mul (list_prod_map_mem_pow_length m u) r) (list_prod_map_mem_pow_length m v)
    rw [← pow_add, ← pow_add, show u.length + 3 + v.length = k + 1 by omega, ← Finset.add_sum_erase _ _ (Finset.mem_univ (a, b)), m1, one_smul, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul] at t
    refine Set.mem_of_eq_of_mem (by simp [mul_assoc]) ((Submodule.add_mem_iff_left _ (sum_mem fun s q => ?_)).1 (i t))
    rw [mul_smul_comm, smul_mul_assoc]
    by_cases o : s = (b, b)
    · rw [o, m0, zero_smul]; exact zero_mem _
    refine smul_mem _ _ (Set.mem_of_eq_of_mem (by simp [mul_assoc]) (ih _ ?_ (u ++ [s.1, s.2] ++ v) (by simpa using e) rfl))
    have : f s.1 + 3 * f s.2 < f a + 3 * f b := by
      have := (Finset.mem_erase.1 q).1
      simp only [f, ne_eq, Prod.ext_iff, n] at this o ⊢
      split_ifs <;> simp_all
    rw [← h]
    simp only [List.map_append, List.append_assoc, Nat.ofDigits_append, List.map_cons, List.cons_append, Nat.ofDigits_cons, List.length_map, List.map_nil, List.nil_append]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)) _
theorem surfaceRelation_sub_leading_term_mem_cube {G : Type} [Group G] (ι : G →* A) (m : ∀ q, ι q - 1 ∈ J) {g : ℕ} (a b : Fin g → G) : ι (rel a b) - 1 - ∑ i, ((ι (a i) - 1) * (ι (b i) - 1) - (ι (b i) - 1) * (ι (a i) - 1)) ∈ J ^ 3 := by
  induction g with
  | zero => simp [rel]
  | succ g i =>
    have d : (ι (a 0) - 1) * (ι (b 0) - 1) - (ι (b 0) - 1) * (ι (a 0) - 1) ∈ J ^ 2 := sq J ▸ sub_mem (mul_mem_mul (m _) (m _)) (mul_mem_mul (m _) (m _))
    have e : ι (rel a b) = ι (rel (a ∘ .succ) (b ∘ .succ)) + ((ι (a 0) - 1) * (ι (b 0) - 1) - (ι (b 0) - 1) * (ι (a 0) - 1)) * ι ((a 0)⁻¹ * (b 0)⁻¹ * rel (a ∘ .succ) (b ∘ .succ)) := by
      rw [show (ι (a 0) - 1) * (ι (b 0) - 1) - (ι (b 0) - 1) * (ι (a 0) - 1) = ι (a 0 * b 0) - ι (b 0 * a 0) by simp only [map_mul]; noncomm_ring, sub_mul, ← map_mul, ← map_mul]
      simp [rel, List.ofFn_succ, mul_assoc, -map_mul]
    refine Set.mem_of_eq_of_mem ?_ (add_mem (i (a ∘ .succ) (b ∘ .succ)) (pow_succ J 2 ▸ mul_mem_mul d (m ((a 0)⁻¹ * (b 0)⁻¹ * rel (a ∘ .succ) (b ∘ .succ)))))
    rw [e, Fin.sum_univ_succ, mul_sub (_ * _ - _) _ 1, mul_one]
    simp only [Function.comp_apply]; abel
end ProPGrothendieck.VirtuallySolubleAction
