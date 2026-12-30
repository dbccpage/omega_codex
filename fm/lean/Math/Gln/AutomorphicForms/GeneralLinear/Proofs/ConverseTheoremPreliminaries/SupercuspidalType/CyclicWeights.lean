import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.SimpleSupercuspidalTypes

namespace GeneralLinearForms.Proofs₂.TypeCuspidality

theorem step (p : ℕ → Prop) (n0 n1 : ℕ) (h01 : n0 < n1) (h0 : p n0) (h1 : ¬ p n1) :
    ∃ n, n0 ≤ n ∧ n < n1 ∧ p n ∧ ¬ p (n + 1) := by
  by_contra hc
  have key : ∀ n, n0 ≤ n → n ≤ n1 → p n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => intro _; exact h0
    | succ n hn ih =>
      intro h
      by_contra hp
      exact hc ⟨n, hn, by omega, ih (by omega), hp⟩
  exact h1 (key n1 h01.le le_rfl)

theorem succ_ex {m : ℕ} (I : Finset (Fin m)) (h0 : 0 < I.card) (h1 : I.card < m) :
    ∃ a ∈ I, ∃ b ∉ I, (a.val + 1 = b.val ∨ (a.val + 1 = m ∧ b.val = 0)) := by
  obtain ⟨a0, ha0⟩ := Finset.card_pos.1 h0
  obtain ⟨b0, hb0⟩ : ∃ b, b ∉ I := by
    by_contra hc
    have : I = Finset.univ := Finset.eq_univ_iff_forall.2 fun b => by
      by_contra hb; exact hc ⟨b, hb⟩
    rw [this, Finset.card_univ, Fintype.card_fin] at h1; omega
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) a0.2
  by_cases hz : (⟨0, hm⟩ : Fin m) ∈ I
  · have hb : 0 < b0.val := Nat.pos_of_ne_zero fun h => hb0 (by
      have : b0 = ⟨0, hm⟩ := Fin.ext h
      rw [this]; exact hz)
    obtain ⟨n, _, hn1, ⟨hn, hnI⟩, hn'⟩ := step (fun n => ∃ h : n < m, (⟨n, h⟩ : Fin m) ∈ I) 0 b0.val hb
      ⟨hm, hz⟩ (fun ⟨_, h⟩ => hb0 h)
    have hlt : n + 1 < m := lt_of_le_of_lt hn1 b0.2
    exact ⟨⟨n, hn⟩, hnI, ⟨n + 1, hlt⟩, fun h => hn' ⟨_, h⟩, Or.inl rfl⟩
  · obtain ⟨n, _, hn1, ⟨hn, hnI⟩, hn'⟩ := step (fun n => ∃ h : n < m, (⟨n, h⟩ : Fin m) ∈ I) a0.val m a0.2
      ⟨a0.2, ha0⟩ (fun ⟨h, _⟩ => lt_irrefl _ h)
    by_cases hl : n + 1 < m
    · exact ⟨⟨n, hn⟩, hnI, ⟨n + 1, hl⟩, fun h => hn' ⟨_, h⟩, Or.inl rfl⟩
    · exact ⟨⟨n, hn⟩, hnI, ⟨0, hm⟩, hz, Or.inr ⟨by show n + 1 = m; omega, rfl⟩⟩

theorem sep {Q ρ d A B : ℝ} {m : ℕ} (hρ : 1 < ρ) (hQ : ρ ^ m = Q) {n j j' : ℤ} (hd : d = Q ^ n)
    (hA : A = Q ^ j) (hB : B = Q ^ j') {a b : ℕ} (ha : a < m) (hb : b < m)
    (h : A * (d * ρ) ^ a = B * (d * ρ) ^ b) : a = b := by
  have h0 : 0 < ρ := by linarith
  have eQ : ∀ s : ℤ, Q ^ s = ρ ^ ((m : ℤ) * s) := by
    intro s; rw [zpow_mul, zpow_natCast, hQ]
  have eD : ∀ c : ℕ, (d * ρ) ^ c = ρ ^ (((m : ℤ) * n + 1) * c) := by
    intro c
    rw [zpow_mul, zpow_natCast, zpow_add₀ h0.ne', zpow_one, ← eQ, ← hd]
  rw [hA, hB, eQ, eQ, eD, eD, ← zpow_add₀ h0.ne', ← zpow_add₀ h0.ne'] at h
  have h2 := zpow_right_injective₀ h0 hρ.ne' h
  have h3 : (m : ℤ) ∣ ((a : ℤ) - b) := ⟨j' - j + n * ((b : ℤ) - a), by linarith⟩
  have h4 : ((a : ℤ) - b) = 0 := Int.eq_zero_of_abs_lt_dvd h3 (by rw [abs_lt]; constructor <;> omega)
  omega

theorem conv {d ρ : ℝ} (hd : 0 < d) (hρ : 0 < ρ) (c e : ℕ) :
    d ^ ((e : ℤ) - c) * ρ ^ ((e : ℤ) - c - 1) = (d * ρ) ^ e / ((d * ρ) ^ c * ρ) := by
  rw [zpow_sub₀ hd.ne', zpow_sub₀ hρ.ne', zpow_sub₀ hρ.ne', zpow_natCast, zpow_natCast, zpow_natCast,
    zpow_natCast, zpow_one, mul_pow, mul_pow]
  field_simp

theorem star {T xc ye wa wb wc we ρ : ℝ} (hT0 : 0 < T) (hρ : 0 < ρ) (hwb : 0 < wb) (hwe : 0 < we)
    (hT : T * wa * ρ ≤ wb) (h1 : (xc * wc) * (ye * wb) < wa * we) : T * xc * ye * wc * ρ < we := by
  have h2 : (T * ρ) * ((xc * wc) * (ye * wb)) < (T * ρ) * (wa * we) :=
    mul_lt_mul_of_pos_left h1 (by positivity)
  have h3 : (T * ρ) * (wa * we) ≤ wb * we := by
    calc (T * ρ) * (wa * we) = (T * wa * ρ) * we := by ring
      _ ≤ wb * we := mul_le_mul_of_nonneg_right hT hwe.le
  have h4 : (T * xc * ye * wc * ρ) * wb < we * wb := by
    calc (T * xc * ye * wc * ρ) * wb = (T * ρ) * ((xc * wc) * (ye * wb)) := by ring
      _ < wb * we := lt_of_lt_of_le h2 h3
      _ = we * wb := by ring
  exact lt_of_mul_lt_mul_right h4 hwb.le

theorem disc {Q d r : ℝ} (hQ : 1 < Q) {n : ℤ} (hd : d = Q ^ n) (hr : r = 0 ∨ ∃ j : ℤ, r = Q ^ j) (s : ℤ)
    (h : r < d ^ s * Q) : r ≤ d ^ s := by
  have h0 : 0 < Q := by linarith
  rcases hr with hr | ⟨j, hj⟩
  · rw [hr, hd]; positivity
  · rw [hd, ← zpow_mul, ← zpow_add_one₀ h0.ne', hj, zpow_lt_zpow_iff_right₀ hQ] at h
    rw [hd, ← zpow_mul, hj]
    exact zpow_le_zpow_right₀ hQ.le (by omega)

end GeneralLinearForms.Proofs₂.TypeCuspidality
