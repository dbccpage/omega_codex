import Mathlib

namespace PadicSections.G.IdealColonSeparation

variable {A : Type} [CommRing A]

theorem step (p T : A) (n : ℕ) (x : A) (hx : x ∈ Ideal.span {p, T} ^ (n + 1)) :
    ∃ y ∈ Ideal.span {p, T} ^ n, ∃ c : A, x = p * y + c * T ^ (n + 1) := by
  induction n generalizing x with
  | zero =>
    rw [zero_add, pow_one] at hx
    obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hx
    exact ⟨a, by simp, b, by ring⟩
  | succ n ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro u hu v hv
      obtain ⟨c', d', rfl⟩ := Ideal.mem_span_pair.mp hv
      obtain ⟨y0, hy0, c0, rfl⟩ := ih _ hu
      refine ⟨(p * y0 + c0 * T ^ (n + 1)) * c' + y0 * d' * T, ?_, c0 * d', by ring⟩
      refine add_mem (Ideal.mul_mem_right _ _ hu) ?_
      rw [pow_succ]
      exact Ideal.mul_mem_mul (Ideal.mul_mem_right _ _ hy0) (Ideal.subset_span (by simp))
    · rintro x y ⟨y1, hy1, c1, rfl⟩ ⟨y2, hy2, c2, rfl⟩
      exact ⟨y1 + y2, add_mem hy1 hy2, c1 + c2, by ring⟩

theorem p_mem (p T : A) (n : ℕ) (y : A) (hy : y ∈ Ideal.span {p, T} ^ n) :
    p * y ∈ Ideal.span {p, T} ^ (n + 1) := by
  rw [pow_succ, mul_comm p]
  exact Ideal.mul_mem_mul hy (Ideal.subset_span (by simp))

theorem T_mem (p T : A) (n : ℕ) (c : A) : c * T ^ (n + 1) ∈ Ideal.span {p, T} ^ n := by
  apply Ideal.mul_mem_left
  rw [pow_succ]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) n)

theorem T_mem' (p T : A) (n : ℕ) (c : A) : c * T ^ n ∈ Ideal.span {p, T} ^ n :=
  Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) n)

variable {O : Type} [CommRing O] [IsDomain O]

theorem colon_p (pr : A →+* O) (p T : A) (hker : ∀ a, pr a = 0 ↔ p ∣ a) (hnzd : ∀ a, p * a = 0 → a = 0)
    (hT : pr T ≠ 0) (n : ℕ) (a : A) (h : p * a ∈ Ideal.span {p, T} ^ (n + 1)) : a ∈ Ideal.span {p, T} ^ n := by
  obtain ⟨y, hy, c, he⟩ := step p T n _ h
  have hp0 : pr p = 0 := (hker p).mpr dvd_rfl
  have hc : pr c = 0 := by
    have := congrArg pr he
    simp only [map_mul, map_add, map_pow, hp0, zero_mul, zero_add] at this
    exact (mul_eq_zero.mp this.symm).resolve_right (pow_ne_zero _ hT)
  obtain ⟨d, rfl⟩ := (hker c).mp hc
  have : a = y + d * T ^ (n + 1) := by
    have h2 := hnzd (a - (y + d * T ^ (n + 1))) (by rw [mul_sub, he]; ring)
    exact sub_eq_zero.mp h2
  rw [this]
  exact add_mem hy (T_mem p T n d)

theorem colon_T (pr : A →+* O) (p T : A) (hker : ∀ a, pr a = 0 ↔ p ∣ a) (hnzd : ∀ a, p * a = 0 → a = 0)
    (hT : pr T ≠ 0) (n : ℕ) : ∀ a : A, T * a ∈ Ideal.span {p, T} ^ (n + 1) → a ∈ Ideal.span {p, T} ^ n := by
  have hp0 : pr p = 0 := (hker p).mpr dvd_rfl
  induction n with
  | zero => intro a _; simp
  | succ n ih =>
    intro a h
    obtain ⟨y, hy, c, he⟩ := step p T (n + 1) _ h
    have h1 : pr (a - c * T ^ (n + 1)) = 0 := by
      have := congrArg pr he
      simp only [map_mul, map_add, map_pow, hp0, zero_mul, zero_add] at this
      have h3 : pr T * pr (a - c * T ^ (n + 1)) = 0 := by
        simp only [map_sub, map_mul, map_pow]; rw [mul_sub, this]; ring
      exact (mul_eq_zero.mp h3).resolve_left hT
    obtain ⟨w, hw⟩ := (hker _).mp h1
    have hyw : y = T * w := by
      have h2 := hnzd (y - T * w) (by
        have : a = p * w + c * T ^ (n + 1) := by rw [← hw]; ring
        rw [this] at he
        rw [mul_sub]; linear_combination -he)
      exact sub_eq_zero.mp h2
    have hwn := ih w (hyw ▸ hy)
    have : a = p * w + c * T ^ (n + 1) := by rw [← hw]; ring
    rw [this]
    exact add_mem (p_mem p T n w hwn) (T_mem' p T (n + 1) c)

theorem sep (pr : A →+* O) (p T : A) (hker : ∀ a, pr a = 0 ↔ p ∣ a) (hnzd : ∀ a, p * a = 0 → a = 0)
    (hT : pr T ≠ 0) (hA : ∀ a, (∀ n, p ^ n ∣ a) → a = 0) (hO : ∀ b, (∀ n, pr T ^ n ∣ b) → b = 0) :
    ⨅ n, Ideal.span {p, T} ^ n = ⊥ := by
  have hp0 : pr p = 0 := (hker p).mpr dvd_rfl
  have key : ∀ m : ℕ, ∀ a : A, (∀ n, a ∈ Ideal.span {p, T} ^ n) → p ^ m ∣ a := by
    intro m
    induction m with
    | zero => intro a _; simp
    | succ m ih =>
      intro a ha
      have hpa : pr a = 0 := by
        apply hO
        intro n
        obtain ⟨y, _, c, he⟩ := step p T n a (ha (n + 1))
        have : pr a = pr c * pr T ^ (n + 1) := by
          rw [he]; simp [hp0]
        rw [this]
        exact Dvd.dvd.mul_left (pow_dvd_pow _ (Nat.le_succ n)) _
      obtain ⟨b, rfl⟩ := (hker a).mp hpa
      have hb : ∀ n, b ∈ Ideal.span {p, T} ^ n := fun n =>
        colon_p pr p T hker hnzd hT n b (ha (n + 1))
      obtain ⟨e, rfl⟩ := ih b hb
      exact ⟨e, by ring⟩
  rw [eq_bot_iff]
  intro a ha
  rw [Submodule.mem_iInf] at ha
  exact (Ideal.mem_bot).mpr (hA a fun m => key m a ha)

end PadicSections.G.IdealColonSeparation
