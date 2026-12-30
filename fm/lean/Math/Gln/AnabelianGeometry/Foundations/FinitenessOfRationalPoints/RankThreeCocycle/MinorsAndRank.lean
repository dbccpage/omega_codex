import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.RankThreeCocycle.LeadingClassDigitStatements

namespace PadicSections
namespace B
namespace NormalFormDeepening

theorem cl3_minor : WedgeMinorAnnihilates := by
  intro q E t a b ha hb e e' e₀
  have h1 := hb e₀ e'
  have h2 := ha e' e
  have h3 := hb e e₀
  have : (a e * b e' - a e' * b e) * t e₀ = a e * (t e₀ * b e' - t e' * b e₀) +
      b e₀ * (t e' * a e - t e * a e') + a e' * (t e * b e₀ - t e₀ * b e) := by ring
  rw [this]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _))
    (dvd_mul_of_dvd_right h3 _)

theorem inv_mod (p : ℕ) [Fact p.Prime] (R : ℕ) (a : ℤ) (ha : ¬ (p : ℤ) ∣ a) :
    ∃ s : ℤ, (p : ℤ) ^ R ∣ s * a - 1 := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (Fact.out)
  obtain ⟨x, y, h⟩ : IsCoprime ((p : ℤ) ^ R) a :=
    ((hpz.irreducible.coprime_iff_not_dvd).2 ha).pow_left
  exact ⟨y, ⟨-x, by linear_combination h⟩⟩

theorem factor_p (p : ℕ) (n : ℕ) (a : ℤ) (ha : ¬ (p : ℤ) ^ (n + 1) ∣ a) :
    ∃ β, β ≤ n ∧ ∃ a', a = (p : ℤ) ^ β * a' ∧ ¬ (p : ℤ) ∣ a' := by
  classical
  have hex : ∃ m, ¬ (p : ℤ) ^ (m + 1) ∣ a := ⟨n, ha⟩
  refine ⟨Nat.find hex, Nat.find_min' hex ha, ?_⟩
  have hdvd : (p : ℤ) ^ Nat.find hex ∣ a := by
    rcases h : Nat.find hex with _ | m
    · simp
    · have := Nat.find_min hex (show m < Nat.find hex by omega)
      simpa using this
  obtain ⟨a', ha'⟩ := hdvd
  refine ⟨a', ha', fun hp => ?_⟩
  obtain ⟨a'', rfl⟩ := hp
  apply Nat.find_spec hex
  exact ⟨a'', by linear_combination ha'⟩

theorem comb_p (p : ℕ) [Fact p.Prime] (i R : ℕ) (a b : ℤ) (ha : ¬ (p : ℤ) ^ (i + 1) ∣ a) :
    ∃ c₀ c₁ : ℤ, (¬ (p : ℤ) ∣ c₀ ∨ ¬ (p : ℤ) ∣ c₁) ∧ (p : ℤ) ^ R ∣ c₀ * a + c₁ * b := by
  obtain ⟨β, hβ, a', rfl, ha'⟩ := factor_p p i a ha
  have hp1 : ¬ (p : ℤ) ∣ 1 := by
    have := (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).not_isUnit
    exact fun h => this (isUnit_of_dvd_one h)
  obtain ⟨s, hs⟩ := inv_mod p R a' ha'
  by_cases hb : (p : ℤ) ^ β ∣ b
  · obtain ⟨b', rfl⟩ := hb
    refine ⟨-(s * b'), 1, Or.inr hp1, ?_⟩
    have : -(s * b') * ((p : ℤ) ^ β * a') + 1 * ((p : ℤ) ^ β * b') =
        -((p : ℤ) ^ β * b') * (s * a' - 1) := by ring
    rw [this]; exact dvd_mul_of_dvd_right hs _
  · obtain ⟨β', rfl⟩ : ∃ β', β = β' + 1 := ⟨β - 1, by
      rcases Nat.eq_zero_or_pos β with h | h
      · subst h; simp at hb
      · omega⟩
    obtain ⟨γ, hγ, b', rfl, hb'⟩ := factor_p p β' b hb
    obtain ⟨s', hs'⟩ := inv_mod p R b' hb'
    refine ⟨1, -(s' * (p : ℤ) ^ (β' + 1 - γ) * a'), Or.inl hp1, ?_⟩
    have e : (p : ℤ) ^ (β' + 1) = (p : ℤ) ^ (β' + 1 - γ) * (p : ℤ) ^ γ := by
      rw [← pow_add]; congr 1; omega
    have : 1 * ((p : ℤ) ^ (β' + 1) * a') + -(s' * (p : ℤ) ^ (β' + 1 - γ) * a') *
        ((p : ℤ) ^ γ * b') = -((p : ℤ) ^ (β' + 1) * a') * (s' * b' - 1) := by
      rw [e]; ring
    rw [this]; exact dvd_mul_of_dvd_right hs' _

end NormalFormDeepening
end B
end PadicSections

namespace PadicSections
namespace B
namespace NormalFormDeepening

theorem not_dvd_two_of_three_le (p : ℕ) (hp : 3 ≤ p) : ¬ (p : ℤ) ∣ 2 := by
  intro h
  have := Int.le_of_dvd (by norm_num) h
  omega

theorem pair_p (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (R : ℕ) {E : Type} (A B W : E → ℤ)
    (h1 : ∀ e e', (p : ℤ) ^ R ∣ (A e + B e) * W e' - (A e' + B e') * W e)
    (h2 : ∀ e e', (p : ℤ) ^ R ∣
      (A e + B e + B e) * (W e' + W e') - (A e' + B e' + B e') * (W e + W e)) :
    (∀ e e', (p : ℤ) ^ R ∣ A e * W e' - A e' * W e) ∧
    (∀ e e', (p : ℤ) ^ R ∣ B e * W e' - B e' * W e) := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (Fact.out)
  have h3 : ∀ e e', (p : ℤ) ^ R ∣ (A e + B e + B e) * W e' - (A e' + B e' + B e') * W e := by
    intro e e'
    refine hpz.pow_dvd_of_dvd_mul_left R (not_dvd_two_of_three_le p hp) ?_
    have := h2 e e'
    have e1 : (A e + B e + B e) * (W e' + W e') - (A e' + B e' + B e') * (W e + W e) =
      2 * ((A e + B e + B e) * W e' - (A e' + B e' + B e') * W e) := by ring
    rwa [e1] at this
  constructor
  · intro e e'
    have := dvd_sub (dvd_mul_of_dvd_right (h1 e e') 2) (h3 e e')
    have e1 : 2 * ((A e + B e) * W e' - (A e' + B e') * W e) -
      ((A e + B e + B e) * W e' - (A e' + B e' + B e') * W e) = A e * W e' - A e' * W e := by ring
    rwa [e1] at this
  · intro e e'
    have := dvd_sub (h3 e e') (h1 e e')
    have e1 : (A e + B e + B e) * W e' - (A e' + B e' + B e') * W e -
      ((A e + B e) * W e' - (A e' + B e') * W e) = B e * W e' - B e' * W e := by ring
    rwa [e1] at this

theorem rank_p (p : ℕ) [Fact p.Prime] (i R : ℕ) (hR : i + 1 ≤ R) {E : Type} (T : E → ℤ)
    (V : (Fin 3 → ℤ) → E → ℤ) (hlin : ∀ u e, V u e = ∑ l, u l * V (Pi.single l 1) e)
    (hW : ∀ u e e', (p : ℤ) ^ R ∣ T e * V u e' - T e' * V u e)
    (hsmall : ∀ u, Prim p u → ∃ e, ¬ (p : ℤ) ^ (i + 1) ∣ V u e) : ∀ e, (p : ℤ) ∣ T e := by
  by_contra hne
  obtain ⟨e₀, he₀⟩ := not_forall.1 hne
  have hp1 : ¬ (p : ℤ) ∣ 1 := by
    have := (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).not_isUnit
    exact fun h => this (isUnit_of_dvd_one h)
  obtain ⟨s, m, hs⟩ := inv_mod p R (T e₀) he₀
  have hiR : (p : ℤ) ^ (i + 1) ∣ (p : ℤ) ^ R := pow_dvd_pow _ hR
  have hl : ∀ k e, (p : ℤ) ^ R ∣ V (Pi.single k 1) e - s * V (Pi.single k 1) e₀ * T e := by
    intro k e
    obtain ⟨m', hm'⟩ := hW (Pi.single k 1) e₀ e
    refine ⟨V (Pi.single k 1) e * (-m) + s * m', ?_⟩
    linear_combination (-(V (Pi.single k 1) e)) * hs + s * hm'
  have hlam : ¬ (p : ℤ) ^ (i + 1) ∣ s * V (Pi.single 0 1) e₀ := by
    intro h
    obtain ⟨e, he⟩ := hsmall (Pi.single 0 1) ⟨0, by simpa using hp1⟩
    apply he
    have := dvd_add (hiR.trans (hl 0 e)) (dvd_mul_of_dvd_left h (T e))
    simpa using this
  obtain ⟨c₀, c₁, hc, hcd⟩ := comb_p p i R _ (s * V (Pi.single 1 1) e₀) hlam
  obtain ⟨e, he⟩ := hsmall ![c₀, c₁, 0] (by
    rcases hc with hc | hc
    · exact ⟨0, by simpa using hc⟩
    · exact ⟨1, by simpa using hc⟩)
  apply he
  refine hiR.trans ?_
  rw [hlin, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, zero_mul, add_zero]
  have := dvd_add (dvd_add (dvd_mul_of_dvd_right (hl 0 e) c₀) (dvd_mul_of_dvd_right (hl 1 e) c₁))
    (dvd_mul_of_dvd_left hcd (T e))
  have e1 : c₀ * (V (Pi.single 0 1) e - s * V (Pi.single 0 1) e₀ * T e) +
      c₁ * (V (Pi.single 1 1) e - s * V (Pi.single 1 1) e₀ * T e) +
      (c₀ * (s * V (Pi.single 0 1) e₀) + c₁ * (s * V (Pi.single 1 1) e₀)) * T e =
      c₀ * V (Pi.single 0 1) e + c₁ * V (Pi.single 1 1) e := by ring
  rwa [e1] at this

end NormalFormDeepening
end B
end PadicSections
