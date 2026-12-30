import Mathlib

namespace MumfordTateTateForms

variable {α ι F : Type} [Fintype ι] [NormedField F]

theorem two_sided_bound_of_finite_range_of_pow_four (f : α → ℝ) (δ : α → α) {A : ℝ} (hA : 1 ≤ A) (fin : (Set.range f).Finite)
    (pos : ∀ x, 0 < f x) (h : ∀ x, f x ^ 4 ≤ A * f (δ x) ∧ f (δ x) ≤ A * f x ^ 4) (x : α) :
    f x ≤ A ∧ 1 ≤ A * f x := by
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Set.exists_max_image _ id fin ⟨_, x, rfl⟩
  obtain ⟨_, ⟨b, rfl⟩, hb⟩ := Set.exists_min_image _ id fin ⟨_, x, rfl⟩
  have a1 : f x ≤ f a := ha _ ⟨x, rfl⟩
  have a2 : f (δ a) ≤ f a := ha _ ⟨_, rfl⟩
  have b1 : f b ≤ f x := hb _ ⟨x, rfl⟩
  have b2 : f b ≤ f (δ b) := hb _ ⟨_, rfl⟩
  have pa := pos a
  have pb := pos b
  have a3 : f a ^ 3 ≤ A := le_of_mul_le_mul_right (by nlinarith [(h a).1]) pa
  have b3 : 1 ≤ A * f b ^ 3 := le_of_mul_le_mul_right (by nlinarith [(h b).2]) pb
  constructor
  · rcases le_total (f a) 1 with k | k
    · linarith
    · have := le_self_pow₀ k (n := 3) (by norm_num); linarith
  · rcases le_total (f b) 1 with k | k
    · have := pow_le_of_le_one pb.le k (n := 3) (by norm_num); nlinarith
    · nlinarith

theorem exists_pi_norm_eq_norm_apply [Nonempty ι] (y : ι → F) : ∃ j, ‖y‖ = ‖y j‖ := by
  obtain ⟨j, hj⟩ := Finite.exists_max fun i => ‖y i‖
  exact ⟨j, le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hj) (norm_le_pi_norm y j)⟩

theorem exists_duplication_norm_comparison (y : α → ι → F) (δ : α → α) (Nu : ι → ι → F) (B : ι → ι → ι → ι → ι → F)
    (h₁ : ∀ x i, y x i ^ 4 = ∑ q, Nu i q * y (δ x) q)
    (h₂ : ∀ x i, y (δ x) i = ∑ a, ∑ b, ∑ c, ∑ d, B i a b c d * (y x a * y x b * (y x c * y x d))) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ x, ‖y x‖ ^ 4 ≤ A * ‖y (δ x)‖ ∧ ‖y (δ x)‖ ≤ A * ‖y x‖ ^ 4 := by
  obtain ⟨D, hD⟩ := (Set.finite_range fun i => ∑ q, ‖Nu i q‖).bddAbove
  obtain ⟨E, hE⟩ := (Set.finite_range fun i => ∑ a, ∑ b, ∑ c, ∑ d, ‖B i a b c d‖).bddAbove
  have h1 : (1 : ℝ) ≤ max 1 (max D E) := le_max_left _ _
  refine ⟨max 1 (max D E), h1, fun x => ⟨?_, ?_⟩⟩
  · rcases isEmpty_or_nonempty ι with k | k
    · rw [Subsingleton.elim (y x) 0, norm_zero, zero_pow (by norm_num)]; positivity
    obtain ⟨j, hj⟩ := exists_pi_norm_eq_norm_apply (y x)
    rw [hj, ← norm_pow, h₁]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      ((hD ⟨j, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))) (norm_nonneg _))
    rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun q _ => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ q) (norm_nonneg _)
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [h₂]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      ((hE ⟨i, rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))) (by positivity))
    simp only [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun a _ => norm_sum_le_of_le _ fun b _ =>
      norm_sum_le_of_le _ fun c _ => norm_sum_le_of_le _ fun d _ => ?_
    rw [show ‖y x‖ ^ 4 = ‖y x‖ * ‖y x‖ * (‖y x‖ * ‖y x‖) by ring]
    simp only [norm_mul]
    gcongr <;> exact norm_le_pi_norm _ _

def BoundednessCondition (f : α → F) : Prop := ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C

theorem BoundednessCondition.add {f f' : α → F} (h : BoundednessCondition f) (h' : BoundednessCondition f') : BoundednessCondition fun x => f x + f' x := by
  obtain ⟨C, h⟩ := h
  obtain ⟨C', h'⟩ := h'
  exact ⟨C + C', fun x => (norm_add_le _ _).trans (add_le_add (h x) (h' x))⟩

theorem BoundednessCondition.mul {f f' : α → F} (h : BoundednessCondition f) (h' : BoundednessCondition f') : BoundednessCondition fun x => f x * f' x := by
  obtain ⟨C, h⟩ := h
  obtain ⟨C', h'⟩ := h'
  exact ⟨C * C', fun x => (norm_mul _ _).le.trans
    (mul_le_mul (h x) (h' x) (norm_nonneg _) ((norm_nonneg _).trans (h x)))⟩

theorem BoundednessCondition.sum {f : ι → α → F} (h : ∀ i, BoundednessCondition (f i)) : BoundednessCondition fun x => ∑ i, f i x := by
  choose C h using h
  exact ⟨∑ i, C i, fun x => norm_sum_le_of_le _ fun i _ => h i x⟩

theorem BoundednessCondition.fin (c : ι → ι → F) (u v : α → ι) : BoundednessCondition fun x => c (u x) (v x) :=
  ⟨‖c‖, fun x => (norm_le_pi_norm (c (u x)) _).trans (norm_le_pi_norm c _)⟩

theorem exists_quasi_additive_logDerivative [Nonempty ι] [CharZero F] [AddCommGroup α] (y d : α → ι → F)
    (W : ι → ι → ι → ι → F) (B : ι → ι → ι → ι → ι → ι → F) {A : ℝ}
    (hA : ∀ x, ‖y x‖ ≤ A ∧ 1 ≤ A * ‖y x‖)
    (wr : ∀ x i j, d x i * y x j - y x i * d x j = ∑ a, ∑ b, W i j a b * (y x a * y x b))
    (fe : ∀ x x' i j, y (x + x') i * y (x - x') j
      = ∑ a, ∑ b, ∑ r, ∑ s, B i j a b r s * (y x a * y x b * (y x' r * y x' s)))
    (fd : ∀ x x' i j, 2 * d (x + x') i * y (x - x') j = ∑ a, ∑ b, ∑ r, ∑ s, B i j a b r s *
      ((d x a * y x b + y x a * d x b) * (y x' r * y x' s)
        + y x a * y x b * (d x' r * y x' s + y x' r * d x' s))) :
    ∃ (z : α → F) (C : ℝ), (∀ x x', ‖z (x + x') - z x - z x'‖ ≤ C) ∧
      ∀ x i, ‖d x i - z x * y x i‖ ≤ C := by
  choose j hj using fun x => exists_pi_norm_eq_norm_apply (y x)
  have ne : ∀ x, y x (j x) ≠ 0 := fun x e => by
    have := (hA x).2
    rw [hj, e, norm_zero, mul_zero] at this
    linarith
  have by_ : ∀ {β : Type} (u : β → α) (i : ι), BoundednessCondition fun s => y (u s) i := fun u i =>
    ⟨A, fun s => (norm_le_pi_norm _ i).trans (hA _).1⟩
  have bi : ∀ {β : Type} (u : β → α), BoundednessCondition fun s => (y (u s) (j (u s)))⁻¹ := fun u =>
    ⟨A, fun s => by
      have := (hA (u s)).2
      rw [hj] at this
      rw [norm_inv, inv_eq_one_div, div_le_iff₀ (norm_pos_iff.2 (ne _))]
      exact this⟩
  obtain ⟨z, hz⟩ : ∃ z : α → F, ∀ x, z x = d x (j x) / y x (j x) := ⟨_, fun _ => rfl⟩
  obtain ⟨e, he⟩ : ∃ e : α → ι → F, ∀ x i, e x i = d x i - z x * y x i := ⟨_, fun _ _ => rfl⟩
  obtain ⟨C, hC⟩ : BoundednessCondition fun s : α × ι => e s.1 s.2 := by
    have := (BoundednessCondition.sum fun a => BoundednessCondition.sum fun b =>
      (BoundednessCondition.fin (fun i k => W i k a b) (fun s : α × ι => s.2) fun s => j s.1).mul
        ((by_ Prod.fst a).mul (by_ Prod.fst b))).mul (bi Prod.fst)
    convert this using 2 with s
    rw [← wr, he, hz]
    have := ne s.1
    field_simp
  have be : ∀ {β : Type} (u : β → α) (i : ι), BoundednessCondition fun s => e (u s) i := fun u i =>
    ⟨C, fun s => hC (u s, i)⟩
  obtain ⟨C', hC'⟩ : BoundednessCondition fun s : α × α => z (s.1 + s.2) - z s.1 - z s.2 := by
    have := (((BoundednessCondition.sum fun a => BoundednessCondition.sum fun b => BoundednessCondition.sum fun r => BoundednessCondition.sum fun t =>
      (BoundednessCondition.fin (fun i k => B i k a b r t) (fun s : α × α => j (s.1 + s.2))
        fun s => j (s.1 - s.2)).mul
        (((((be Prod.fst a).mul (by_ Prod.fst b)).add ((by_ Prod.fst a).mul (be Prod.fst b))).mul
          ((by_ Prod.snd r).mul (by_ Prod.snd t))).add
          (((by_ Prod.fst a).mul (by_ Prod.fst b)).mul (((be Prod.snd r).mul (by_ Prod.snd t)).add
            ((by_ Prod.snd r).mul (be Prod.snd t)))))).mul (bi fun s => s.1 + s.2)).mul
      (bi fun s => s.1 - s.2)).mul (f' := fun _ => (2 : F)⁻¹) ⟨_, fun _ => le_rfl⟩
    convert this using 2 with s
    obtain ⟨x, x'⟩ := s
    have k : ∑ a, ∑ b, ∑ r, ∑ t, B (j (x + x')) (j (x - x')) a b r t *
        ((e x a * y x b + y x a * e x b) * (y x' r * y x' t)
          + y x a * y x b * (e x' r * y x' t + y x' r * e x' t))
        = 2 * d (x + x') (j (x + x')) * y (x - x') (j (x - x'))
          - (2 * z x + 2 * z x') * (y (x + x') (j (x + x')) * y (x - x') (j (x - x'))) := by
      rw [fd, fe]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, he]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_
      ring
    dsimp only
    rw [k, hz (x + x')]
    have := ne (x + x')
    have := ne (x - x')
    field_simp
    ring
  exact ⟨z, max C C', fun x x' => (hC' (x, x')).trans (le_max_right _ _),
    fun x i => by rw [← he]; exact (hC (x, i)).trans (le_max_left _ _)⟩

end MumfordTateTateForms
