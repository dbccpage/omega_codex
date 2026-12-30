import Mathlib
namespace ArtinSoluble.D.Polar
variable {G R R' : Type} [Group G] [CommRing R] [CommRing R'] {H : Subgroup G} {σ : G} {ζ ζ' : R}

structure Eig (H : Subgroup G) (σ : G) (ζ : R) (F : G → R) : Prop where
  mul : ∀ a ∈ H, ∀ b ∈ H, F (a * b) = F a + F b - F 1
  conj : ∀ a ∈ H, F (σ * a * σ⁻¹) = F 1 + ζ * (F a - F 1)

theorem Eig.map {F : G → R} (h : Eig H σ ζ F) (f : R →+* R') : Eig H σ (f ζ) fun g => f (F g) :=
  ⟨fun a ha b hb => by simp [h.mul a ha b hb], fun a ha => by simp [h.conj a ha]⟩

theorem Eig.const_mul {F : G → R} (h : Eig H σ ζ F) (c : R) : Eig H σ ζ fun g => c * F g :=
  ⟨fun a ha b hb => by rw [h.mul a ha b hb]; ring, fun a ha => by rw [h.conj a ha]; ring⟩

theorem Eig.inv {F : G → R} (h : Eig H σ ζ F) {a : G} (ha : a ∈ H) : F a⁻¹ = 2 * F 1 - F a := by
  have := h.mul a ha a⁻¹ (H.inv_mem ha)
  rw [mul_inv_cancel] at this
  linear_combination -this

theorem polar [hH : H.Normal] (hζ : IsUnit (ζ - ζ')) {ι : Type} [Fintype ι] {X Y : ι → G → R}
    (hX : ∀ i, Eig H σ ζ (X i)) (hY : ∀ i, Eig H σ ζ' (Y i)) (h : ∀ a ∈ H, ∑ i, X i a * Y i a = 0)
    {a b : G} (ha : a ∈ H) (hb : b ∈ H) : ∑ i, (X i a - X i 1) * (Y i b - Y i 1) = 0 := by
  have hc := hH.conj_mem a ha σ
  let Q := fun a => ∑ i, X i a * Y i a
  have : (ζ - ζ') * ∑ i, (X i a - X i 1) * (Y i b - Y i 1) =
      (Q (σ * a * σ⁻¹ * b) - Q (σ * a * σ⁻¹) - Q b + Q 1) - ζ' * (Q (a * b) - Q a - Q b + Q 1) := by
    simp only [Q, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hX i).mul _ hc b hb, (hY i).mul _ hc b hb, (hX i).mul _ ha b hb, (hY i).mul _ ha b hb,
      (hX i).conj a ha, (hY i).conj a ha]
    ring
  simp only [Q, h _ (H.mul_mem hc hb), h _ hc, h _ hb, h _ H.one_mem, h _ (H.mul_mem ha hb), h _ ha] at this
  exact hζ.mul_right_eq_zero.1 (by simpa using this)

variable {κ : Type} [Field κ] {z : κ}

def Poly (H : Subgroup G) (σ : G) (z : κ) : Subalgebra κ (G → κ) :=
  Algebra.adjoin κ {F | Eig H σ z F ∨ Eig H σ z⁻¹ F}

theorem Eig.mem_poly {F : G → κ} (h : Eig H σ z F) : F ∈ Poly H σ z := Algebra.subset_adjoin (.inl h)
theorem Eig.mem_poly' {F : G → κ} (h : Eig H σ z⁻¹ F) : F ∈ Poly H σ z := Algebra.subset_adjoin (.inr h)

theorem Eig.pow [hH : H.Normal] {F : G → R} (h : Eig H σ ζ F) (n : ℕ) : Eig H (σ ^ n) (ζ ^ n) F := by
  refine ⟨h.mul, ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    intro a ha
    have := ih _ (hH.conj_mem a ha σ)
    rw [h.conj a ha] at this
    rw [show σ ^ (n + 1) * a * (σ ^ (n + 1))⁻¹ = σ ^ n * (σ * a * σ⁻¹) * (σ ^ n)⁻¹ by
      simp [pow_succ, mul_assoc], this]
    ring

theorem Eig.line [hH : H.Normal] {F : G → κ} (h : Eig H σ z F) (hz : z ≠ 0) {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    F (a * ((σ * (a⁻¹ * b) * σ⁻¹) * (σ⁻¹ * (a⁻¹ * b) * σ))) = F a + (z + z⁻¹) * (F b - F a) := by
  have hc := H.mul_mem (H.inv_mem ha) hb
  have h1 := hH.conj_mem _ hc σ
  have h2 := hH.conj_mem' _ hc σ
  have e := h.conj _ h2
  rw [show σ * (σ⁻¹ * (a⁻¹ * b) * σ) * σ⁻¹ = a⁻¹ * b by group] at e
  rw [h.mul _ ha _ (H.mul_mem h1 h2), h.mul _ h1 _ h2, h.conj _ hc]
  rw [h.mul _ (H.inv_mem ha) _ hb, h.inv ha] at e ⊢
  field_simp
  linear_combination -e

theorem trace_injective (hz : z ≠ 0) (hf : ¬ IsOfFinOrder z) :
    Function.Injective fun n : ℕ => z ^ n + (z ^ n)⁻¹ := by
  have h1 : ∀ n, z ^ n = 1 → n = 0 := fun n h => by
    by_contra hn
    exact hf (isOfFinOrder_iff_pow_eq_one.2 ⟨n, by omega, h⟩)
  intro m n h
  wlog hmn : m ≤ n generalizing m n
  · exact (this h.symm (by omega)).symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have : (z ^ k - 1) * (z ^ (m + m + k) - 1) = 0 := by
    simp only [pow_add] at h ⊢
    field_simp at h
    linear_combination -h
  rcases mul_eq_zero.1 this with h | h <;> have := h1 _ (sub_eq_zero.1 h) <;> omega

open Polynomial in
theorem exists_mul_ne_zero [hH : H.Normal] (hz : z ≠ 0) (hf : ¬ IsOfFinOrder z) {P Q : G → κ}
    (hP : P ∈ Poly H σ z) (hQ : Q ∈ Poly H σ z) (h1 : ∃ a ∈ H, P a ≠ 0) (h2 : ∃ a ∈ H, Q a ≠ 0) :
    ∃ a ∈ H, P a * Q a ≠ 0 := by
  obtain ⟨a, ha, h1⟩ := h1
  obtain ⟨b, hb, h2⟩ := h2
  have hc := H.mul_mem (H.inv_mem ha) hb
  let c (n : ℕ) := a * ((σ ^ n * (a⁻¹ * b) * (σ ^ n)⁻¹) * ((σ ^ n)⁻¹ * (a⁻¹ * b) * σ ^ n))
  have key : ∀ P ∈ Poly H σ z, ∃ f : κ[X], f.eval 0 = P a ∧ f.eval 1 = P b ∧
      ∀ n, f.eval (z ^ n + (z ^ n)⁻¹) = P (c n) := by
    intro P hP
    induction hP using Algebra.adjoin_induction with
    | mem F h =>
      refine ⟨C (F a) + X * C (F b - F a), by simp, by simp, fun n => ?_⟩
      rcases h with h | h
      · rw [(h.pow n).line (by simp [hz]) ha hb]; simp
      · rw [(h.pow n).line (by simp [hz]) ha hb]; simp [add_comm]
    | algebraMap r => exact ⟨C r, by simp⟩
    | add _ _ _ _ h k =>
      obtain ⟨f, h⟩ := h; obtain ⟨g, k⟩ := k
      exact ⟨f + g, by simp [h, k]⟩
    | mul _ _ _ _ h k =>
      obtain ⟨f, h⟩ := h; obtain ⟨g, k⟩ := k
      exact ⟨f * g, by simp [h, k]⟩
  obtain ⟨f, f0, -, fn⟩ := key P hP
  obtain ⟨g, -, g1, gn⟩ := key Q hQ
  by_contra! h
  have : f * g = 0 := eq_zero_of_infinite_isRoot _ <|
    Set.infinite_of_injective_forall_mem (trace_injective hz hf) fun n => by
      show eval _ _ = 0
      rw [eval_mul, fn, gn]
      exact h _ (H.mul_mem ha (H.mul_mem (hH.conj_mem _ hc _) (hH.conj_mem' _ hc _)))
  rcases mul_eq_zero.1 this with rfl | rfl
  · exact h1 (by simpa using f0.symm)
  · exact h2 (by simpa using g1.symm)

theorem exists_forall_ne_zero [H.Normal] (hz : z ≠ 0) (hf : ¬ IsOfFinOrder z) {ι : Type} (s : Finset ι)
    {P : ι → G → κ} (hP : ∀ i ∈ s, P i ∈ Poly H σ z) (h : ∀ i ∈ s, ∃ a ∈ H, P i a ≠ 0) :
    ∃ a ∈ H, ∀ i ∈ s, P i a ≠ 0 := by
  have := Finset.prod_induction (s := s) P (fun P => P ∈ Poly H σ z ∧ ∃ a ∈ H, P a ≠ 0)
    (fun P Q h k => ⟨mul_mem h.1 k.1, exists_mul_ne_zero hz hf h.1 k.1 h.2 k.2⟩)
    ⟨one_mem _, 1, H.one_mem, by simp⟩ fun i hi => ⟨hP i hi, h i hi⟩
  simpa only [Finset.prod_apply, Finset.prod_ne_zero_iff] using this.2

end ArtinSoluble.D.Polar
