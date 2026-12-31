import Mathlib

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality.TorsionPointZeros

theorem exists_prime_pow_weights_unique_min (p : ℕ) (hp : 1 < p) : ∀ (d : ℕ) (S : Set (Fin d → ℕ)), S.Nonempty →
    ∃ ms ∈ S, ∃ e : Fin d → ℕ,
      (∀ m ∈ S, m ≠ ms → ∑ i : Fin d, p ^ e i * ms i < ∑ i : Fin d, p ^ e i * m i) ∧
      (d ≠ 0 → ∃ i0 : Fin d, e i0 = 0) := by
  intro d
  induction d with
  | zero =>
    intro S hS
    obtain ⟨ms, hms⟩ := hS
    exact ⟨ms, hms, fun _ => 0, fun m _ hm => absurd (Subsingleton.elim m ms) hm, fun h => absurd rfl h⟩
  | succ d ih =>
    intro S hS
    classical
    have hex : ∃ n : ℕ, ∃ m ∈ S, m 0 = n := by
      obtain ⟨m, hm⟩ := hS; exact ⟨m 0, m, hm, rfl⟩
    set μ := Nat.find hex with hμ
    obtain ⟨m1, hm1, hm1μ⟩ := Nat.find_spec hex
    have hmin : ∀ m ∈ S, μ ≤ m 0 := fun m hm => Nat.find_min' hex ⟨m, hm, rfl⟩
    set S' : Set (Fin d → ℕ) := {t | (Fin.cons μ t : Fin (d + 1) → ℕ) ∈ S}
    have hS' : S'.Nonempty := by
      refine ⟨Fin.tail m1, ?_⟩
      show (Fin.cons μ (Fin.tail m1) : Fin (d + 1) → ℕ) ∈ S
      rw [show μ = m1 0 from hm1μ.symm, Fin.cons_self_tail]; exact hm1
    obtain ⟨ms', hms', e', he', hi0⟩ := ih S' hS'
    set E := ∑ i : Fin d, p ^ e' i * ms' i
    have hE : E < p ^ E := Nat.lt_pow_self hp
    refine ⟨Fin.cons μ ms', hms', Fin.cons E e', fun m hm hne => ?_, fun _ => ?_⟩
    · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have hm0 := hmin m hm
      have hW : ∑ i : Fin d, p ^ e' i * ms' i = E := rfl
      rw [hW]
      rcases Nat.eq_or_lt_of_le hm0 with h | h
      · have ht : Fin.tail m ∈ S' := by
          show (Fin.cons μ (Fin.tail m) : Fin (d + 1) → ℕ) ∈ S
          rw [h, Fin.cons_self_tail]; exact hm
        have hne' : Fin.tail m ≠ ms' := by
          intro h2; apply hne; rw [← Fin.cons_self_tail m, ← h, h2]
        have := he' (Fin.tail m) ht hne'
        simp only [Fin.tail] at this
        rw [← h]; omega
      · have h1 : p ^ E * (μ + 1) ≤ p ^ E * m 0 := Nat.mul_le_mul_left _ h
        rw [Nat.mul_succ] at h1
        omega
    · rcases Nat.eq_zero_or_pos d with hd | hd
      · subst hd; exact ⟨0, by simp [E]⟩
      · obtain ⟨i0, hi⟩ := hi0 (by omega)
        exact ⟨i0.succ, by simp [hi]⟩

end AbsoluteGrothendieck.ProPSurfaceGroupDuality.TorsionPointZeros
