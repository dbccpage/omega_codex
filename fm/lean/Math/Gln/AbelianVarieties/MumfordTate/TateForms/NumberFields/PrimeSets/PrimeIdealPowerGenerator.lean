import Mathlib

open NumberField

namespace MumfordTateTateForms.N

theorem exists_generator_prime_ideal_pow {L : Type} [Field L] [NumberField L] (p : ℕ) (hp : p.Prime) (I : Ideal (𝓞 L)) (hI : I.IsMaximal)
    (h₁ : (p : 𝓞 L) ∈ I) (h₂ : (p : 𝓞 L) ∉ I ^ 2) : ∃ (a a' u' π π' u : 𝓞 L) (h : ℕ), 0 < h ∧ a ∈ I ∧ (∀ x ∈ I, (p : 𝓞 L) ∣ a' * x) ∧
    a * a' = p * u' ∧ IsCoprime u' p ∧ a ^ h = π * u ∧ IsCoprime u p ∧ π * π' = (p : 𝓞 L) ^ h ∧
    |Algebra.norm ℚ (π : L)| = (Nat.card (𝓞 L ⧸ I) : ℚ) ^ h := by
  classical
  have hp0 : (p : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpp : (p : 𝓞 L) ∈ Ideal.span {(p : 𝓞 L)} := Ideal.mem_span_singleton_self _
  obtain ⟨J, hIJ⟩ := dvd_def.mp
    (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem I).mpr h₁) : I ∣ Ideal.span {(p : 𝓞 L)})
  rw [hIJ] at hpp
  have hpJ : (p : 𝓞 L) ∈ J := Ideal.mul_le_right hpp
  have hIJtop : I ⊔ J = ⊤ := by
    by_contra hne
    have hJI : J ≤ I := le_sup_right.trans (hI.eq_of_le hne le_sup_left).ge
    apply h₂
    rw [pow_two]
    exact Ideal.mul_mono_right hJI hpp
  obtain ⟨e', he', e, he, hee⟩ : ∃ e' ∈ I, ∃ e ∈ J, e' + e = 1 :=
    Submodule.mem_sup.mp (by rw [hIJtop]; exact Submodule.mem_top)
  obtain ⟨w, hw⟩ := dvd_def.mp (show (p : 𝓞 L) ∣ e' * e by
    rw [← Ideal.mem_span_singleton, hIJ]
    exact Ideal.mul_mem_mul he' he)
  have haI : (p : 𝓞 L) + e' ^ 2 ∈ I := I.add_mem h₁ (by rw [pow_two]; exact I.mul_mem_left _ he')
  have haI2 : (p : 𝓞 L) + e' ^ 2 ∉ I ^ 2 := by
    intro h
    apply h₂
    simpa using (I ^ 2).sub_mem h (Ideal.pow_mem_pow he' 2)
  have ha'J : (p : 𝓞 L) + e ^ 2 ∈ J := J.add_mem hpJ (by rw [pow_two]; exact J.mul_mem_left _ he)
  have hJa : 1 - ((p : 𝓞 L) + e' ^ 2) ∈ J := by
    have h1 : 1 - ((p : 𝓞 L) + e' ^ 2) = e * (1 + e') - p := by
      linear_combination (-(e' + 1)) * hee
    rw [h1]
    exact J.sub_mem (J.mul_mem_right _ he) hpJ
  have hdiv : ∀ x ∈ I, (p : 𝓞 L) ∣ ((p : 𝓞 L) + e ^ 2) * x := by
    intro x hx
    rw [← Ideal.mem_span_singleton, hIJ]
    have h1 := Ideal.mul_mem_mul hx ha'J
    rwa [mul_comm x] at h1
  have hprod : ((p : 𝓞 L) + e' ^ 2) * ((p : 𝓞 L) + e ^ 2) = p * (1 + p * (1 - w) ^ 2) := by
    linear_combination (↑p * (e' + e + 1)) * hee + (e' * e + ↑p * w - 2 * ↑p) * hw
  have hn : 0 < Fintype.card (ClassGroup (𝓞 L)) := Fintype.card_pos
  have hI0 : I ≠ 0 := by
    intro h
    rw [h] at h₁
    exact hp0 (by simpa using h₁)
  have hI0' : I ∈ nonZeroDivisors (Ideal (𝓞 L)) := mem_nonZeroDivisors_of_ne_zero hI0
  have hprin : (I ^ Fintype.card (ClassGroup (𝓞 L))).IsPrincipal := by
    have h1 : ClassGroup.mk0 ⟨I, hI0'⟩ ^ Fintype.card (ClassGroup (𝓞 L)) = 1 := pow_card_eq_one
    rw [← map_pow, SubmonoidClass.mk_pow] at h1
    exact (ClassGroup.mk0_eq_one_iff _).mp h1
  obtain ⟨π, hπ⟩ : ∃ π : 𝓞 L, Ideal.span {π} = I ^ Fintype.card (ClassGroup (𝓞 L)) :=
    ⟨_, Submodule.IsPrincipal.span_singleton_generator _⟩
  generalize Fintype.card (ClassGroup (𝓞 L)) = n at hn hπ
  obtain ⟨K, hIK⟩ := dvd_def.mp
    (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem I).mpr haI) : I ∣ Ideal.span {(p : 𝓞 L) + e' ^ 2})
  have haa := Ideal.mem_span_singleton_self ((p : 𝓞 L) + e' ^ 2)
  rw [hIK] at haa
  have haK : (p : 𝓞 L) + e' ^ 2 ∈ K := Ideal.mul_le_right haa
  have hKI : IsCoprime K I := by
    rw [Ideal.isCoprime_iff_sup_eq, sup_comm]
    by_contra hne
    apply haI2
    have hKle : K ≤ I := le_sup_right.trans (hI.eq_of_le hne le_sup_left).ge
    rw [pow_two]
    exact Ideal.mul_mono_right hKle haa
  have hKJ : IsCoprime K J := by
    rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
    simpa using Submodule.add_mem_sup haK hJa
  have hspan : Ideal.span {((p : 𝓞 L) + e' ^ 2) ^ n} = Ideal.span {π} * K ^ n := by
    rw [← Ideal.span_singleton_pow, hIK, mul_pow, hπ]
  obtain ⟨u, hu⟩ := dvd_def.mp (show π ∣ ((p : 𝓞 L) + e' ^ 2) ^ n by
    rw [← Ideal.mem_span_singleton]
    have h1 := Ideal.mem_span_singleton_self (((p : 𝓞 L) + e' ^ 2) ^ n)
    rw [hspan] at h1
    exact Ideal.mul_le_left h1)
  have hπ0 : Ideal.span {π} ≠ 0 := by
    rw [hπ]
    exact pow_ne_zero _ hI0
  have huK : Ideal.span {u} = K ^ n := by
    apply mul_left_cancel₀ hπ0
    rw [← hspan, hu, Ideal.span_singleton_mul_span_singleton]
  have hup : IsCoprime u (p : 𝓞 L) := by
    rw [← Ideal.isCoprime_span_singleton_iff, huK, hIJ]
    exact (hKI.mul_right hKJ).pow_left
  obtain ⟨π', hπ'⟩ := dvd_def.mp (show π ∣ (p : 𝓞 L) ^ n by
    rw [← Ideal.mem_span_singleton, hπ]
    exact Ideal.pow_mem_pow h₁ n)
  have hnorm : |Algebra.norm ℚ (π : L)| = (Nat.card (𝓞 L ⧸ I) : ℚ) ^ n := by
    have h1 := congrArg Ideal.absNorm hπ
    rw [Ideal.absNorm_span_singleton, map_pow, Ideal.absNorm_apply, Submodule.cardQuot_apply] at h1
    have h2 : ((Algebra.norm ℤ π).natAbs : ℚ) = (Nat.card (𝓞 L ⧸ I) : ℚ) ^ n := by
      exact_mod_cast h1
    rw [Nat.cast_natAbs, Int.cast_abs, Algebra.coe_norm_int] at h2
    exact h2
  exact ⟨(p : 𝓞 L) + e' ^ 2, (p : 𝓞 L) + e ^ 2, 1 + (p : 𝓞 L) * (1 - w) ^ 2, π, π', u, n, hn,
    haI, hdiv, hprod, ⟨1, -(1 - w) ^ 2, by ring⟩, hu, hup, hπ'.symm, hnorm⟩

end MumfordTateTateForms.N
