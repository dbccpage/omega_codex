import Mathlib

namespace PadicSections.G.RamifiedWittVectors.WittTeichmullerReduction

theorem isAdicComplete_span_singleton_iff₂ {R : Type} [CommRing R] (t : R) : IsAdicComplete (Ideal.span {t}) R ↔
    ((∀ x : R, (∀ n : ℕ, t ^ n ∣ x) → x = 0) ∧
     (∀ f : ℕ → R, (∀ m n, m ≤ n → t ^ m ∣ f n - f m) → ∃ L, ∀ n, t ^ n ∣ f n - L)) := by
  have key : ∀ (n : ℕ) (a b : R),
      (a ≡ b [SMOD ((Ideal.span {t}) ^ n • ⊤ : Submodule R R)]) ↔ t ^ n ∣ a - b := by
    intro n a b
    simp only [Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top, SModEq.sub_mem,
      Ideal.mem_span_singleton]
  rw [isAdicComplete_iff]
  constructor
  · rintro ⟨⟨h1⟩, ⟨h2⟩⟩
    refine ⟨fun x hx => h1 x fun n => (key n x 0).2 (by simpa using hx n), fun f hf => ?_⟩
    obtain ⟨L, hL⟩ := h2 f (fun {m n} hmn => (key m _ _).2 (dvd_sub_comm.1 (hf m n hmn)))
    exact ⟨L, fun n => (key n _ _).1 (hL n)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun x hx => h1 x fun n => by simpa using (key n x 0).1 (hx n)⟩,
      ⟨fun f hf => by
        obtain ⟨L, hL⟩ := h2 f (fun m n hmn => dvd_sub_comm.1 ((key m _ _).1 (hf hmn)))
        exact ⟨L, fun n => (key n _ _).2 (hL n)⟩⟩⟩

theorem isAdicComplete_of_pow_eq_mul_unit {R : Type} [CommRing R] (s t : R) (e : ℕ) (he : 1 ≤ e) (v : Rˣ)
    (hv : t ^ e = s * v) (hs : IsAdicComplete (Ideal.span {s}) R) :
    IsAdicComplete (Ideal.span {t}) R := by
  obtain ⟨h1, h2⟩ := (isAdicComplete_span_singleton_iff₂ s).1 hs
  have d1 : ∀ n, s ^ n ∣ t ^ (e * n) := fun n => ⟨(v : R) ^ n, by rw [pow_mul, hv, mul_pow]⟩
  have d2 : ∀ n, t ^ n ∣ s ^ n := fun n => by
    have : s ^ n = t ^ (e * n) * ((v⁻¹ : Rˣ) : R) ^ n := by
      rw [pow_mul, hv, mul_pow, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]
    rw [this]
    exact dvd_mul_of_dvd_left (pow_dvd_pow t (Nat.le_mul_of_pos_left n he)) _
  have le : ∀ n, n ≤ e * n := fun n => Nat.le_mul_of_pos_left n he
  refine (isAdicComplete_span_singleton_iff₂ t).2 ⟨fun x hx => h1 x fun n => (d1 n).trans (hx _), fun f hf => ?_⟩
  obtain ⟨L, hL⟩ := h2 (fun m => f (e * m)) (fun m n hmn =>
    (d1 m).trans (hf _ _ (Nat.mul_le_mul_left e hmn)))
  refine ⟨L, fun n => ?_⟩
  have := dvd_add (dvd_sub_comm.1 (hf n (e * n) (le n))) ((d2 n).trans (hL n))
  rwa [sub_add_sub_cancel] at this

end PadicSections.G.RamifiedWittVectors.WittTeichmullerReduction
