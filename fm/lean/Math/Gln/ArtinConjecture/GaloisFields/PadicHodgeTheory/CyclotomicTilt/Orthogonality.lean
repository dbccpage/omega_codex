import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicTilt.NormValues
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent ArtinSoluble.L.Blk ArtinSoluble.L.Blk.Tilt Polynomial
namespace ArtinGaloisProofs.CyclotomicTiltInjectivity
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {z : Fl p}

theorem zetaRoot_pow (z : Fl p) (J : ℕ) : zr z J ^ p ^ J = z := by
  rw [ArtinGaloisProofs.CyclotomicTiltDivisibility.zetaRoot_eq_root, tiltRoot_pow₂]

theorem w_pow (z : Fl p) (J : ℕ) : (zr z J - 1) ^ p ^ J = piT z := by
  rw [sub_pow_char_pow, zetaRoot_pow, one_pow, piT]

theorem ortho_w (hz : IsZeta z) (J N : ℕ) (d : ℕ → Fl p) (hd : ∀ k < p ^ J, InClosureIntPolynomials z (d k))
    (h : piT z ^ N ∣ ∑ k ∈ Finset.range (p ^ J), (zr z J - 1) ^ k * d k) : ∀ k < p ^ J, piT z ^ N ∣ d k := by
  classical
  set P := p ^ J with hP
  have hP0 : 0 < P := pow_pos hp.out.pos J
  set w := zr z J - 1 with hw
  have hwP : w ^ P = piT z := w_pow z J
  set ρ := nF w with hρ
  have hρP : ρ ^ P = rho p := by rw [hρ, ← tiltNorm_pow₃, hwP, ArtinGaloisProofs.CyclotomicTiltDivisibility.tiltNorm_pi_eq_rho hz]
  have hρ0 : 0 ≤ ρ := tiltNorm_nonneg₄ _
  have hρpos : 0 < ρ := by
    rcases hρ0.lt_or_eq with h1 | h1
    · exact h1
    · have := hρP; rw [← h1, zero_pow hP0.ne'] at this; exact absurd this.symm rho_pos.ne'
  have hρ1 : ρ < 1 := by
    have : ρ ^ P < 1 := by rw [hρP]; exact rho_lt
    exact (pow_lt_one_iff_of_nonneg hρ0 hP0.ne').1 this
  have hrN : ∀ n : ℕ, rho p ^ n = ρ ^ (P * n) := fun n => by rw [pow_mul, hρP]
  by_contra hne
  push Not at hne
  obtain ⟨kb, hkbP, hkb⟩ := hne
  set B := (Finset.range P).filter (fun k => ¬ piT z ^ N ∣ d k) with hB
  have hBne : B.Nonempty := ⟨kb, by simp [hB, hkbP, hkb]⟩
  have hex : ∀ k ∈ B, ∃ n, n < N ∧ nF (d k) = rho p ^ n := by
    intro k hk
    simp only [hB, Finset.mem_filter, Finset.mem_range] at hk
    have h0 : d k ≠ 0 := by rintro e; exact hk.2 (by rw [e]; exact dvd_zero _)
    obtain ⟨n, hn⟩ := exists_tiltNorm_eq_rho_pow hz (hd k hk.1) h0
    refine ⟨n, ?_, hn⟩
    by_contra hnN
    exact hk.2 ((dvd_iff hz N _).2 (hn ▸ pow_le_pow_of_le_one rho_pos.le rho_lt.le (not_lt.1 hnN)))
  choose! nk hnk using hex
  set E : ℕ → ℕ := fun k => k + P * nk k with hE
  obtain ⟨k0, hk0B, hmin⟩ := B.exists_min_image E hBne
  have hk0 : k0 < P ∧ ¬ piT z ^ N ∣ d k0 := by simpa [hB] using hk0B
  have hterm : ∀ k ∈ B, nF (w ^ k * d k) = ρ ^ E k := by
    intro k hk
    rw [tiltNorm_mul₂, tiltNorm_pow₃, (hnk k hk).2, hrN, ← pow_add]
  have hE0 : E k0 < P * N := by
    have := (hnk k0 hk0B).1
    have h1 : P * (nk k0 + 1) ≤ P * N := Nat.mul_le_mul_left _ this
    simp only [hE]; nlinarith [hk0.1]
  have jumpPattern_of_ne : ∀ k ∈ (Finset.range P).erase k0, nF (w ^ k * d k) < ρ ^ E k0 := by
    intro k hk
    obtain ⟨hkk0, hkP⟩ := Finset.mem_erase.1 hk
    rw [Finset.mem_range] at hkP
    by_cases hkB : k ∈ B
    · rw [hterm k hkB]
      refine pow_lt_pow_right_of_lt_one₀ hρpos hρ1 (lt_of_le_of_ne (hmin k hkB) fun e => hkk0 ?_)
      have e1 : E k % P = k := by simp only [hE]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hkP]
      have e2 : E k0 % P = k0 := by simp only [hE]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk0.1]
      rw [← e1, ← e2, e]
    · have hdk : piT z ^ N ∣ d k := by
        by_contra hc; exact hkB (by simp [hB, hkP, hc])
      have h1 := (dvd_iff hz N _).1 hdk
      rw [tiltNorm_mul₂, tiltNorm_pow₃]
      calc ρ ^ k * nF (d k) ≤ 1 * ρ ^ (P * N) := by
            rw [← hrN]; exact mul_le_mul (pow_le_one₀ hρ0 hρ1.le) h1 (tiltNorm_nonneg₄ _) zero_le_one
        _ < ρ ^ E k0 := by rw [one_mul]; exact pow_lt_pow_right_of_lt_one₀ hρpos hρ1 hE0
  have hsum : nF (∑ k ∈ Finset.range P, w ^ k * d k) = ρ ^ E k0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 hk0.1), tiltNorm_add_eq_left, hterm k0 hk0B]
    rw [hterm k0 hk0B]; exact tiltNorm_sum_lt _ _ (pow_pos hρpos _) jumpPattern_of_ne
  have h2 := (dvd_iff hz N _).1 h
  rw [hsum, hrN] at h2
  exact absurd h2 (not_le.2 (pow_lt_pow_right_of_lt_one₀ hρpos hρ1 hE0))

theorem t_pow_eq (J : ℕ) {i : ℕ} (hi : i < p ^ J) :
    zr z J ^ i = ∑ k ∈ Finset.range (p ^ J), (zr z J - 1) ^ k * ((i.choose k : ℕ) : Fl p) := by
  have e : zr z J = (zr z J - 1) + 1 := by ring
  conv_lhs => rw [e, add_pow]
  simp only [one_pow, mul_one]
  refine Finset.sum_subset (fun k hk => ?_) (fun k _ hk => ?_)
  · simp only [Finset.mem_range] at hk ⊢; omega
  · simp only [Finset.mem_range, not_lt] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]

theorem ortho (hz : IsZeta z) (J N : ℕ) (c : ℕ → Fl p) (hc : ∀ i < p ^ J, InClosureIntPolynomials z (c i))
    (h : piT z ^ N ∣ ∑ i ∈ Finset.range (p ^ J), zr z J ^ i * c i) : ∀ i < p ^ J, piT z ^ N ∣ c i := by
  classical
  set P := p ^ J with hP
  set d : ℕ → Fl p := fun k => ∑ i ∈ Finset.range P, ((i.choose k : ℕ) : Fl p) * c i with hd
  have hid : ∑ i ∈ Finset.range P, zr z J ^ i * c i = ∑ k ∈ Finset.range P, (zr z J - 1) ^ k * d k := by
    rw [Finset.sum_congr rfl fun i hi => by rw [t_pow_eq J (Finset.mem_range.1 hi), Finset.sum_mul]]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hdV : ∀ k < P, InClosureIntPolynomials z (d k) := by
    intro k _
    refine InClosureIntPolynomials.sum _ _ fun i hi => InClosureIntPolynomials.mul ?_ (hc i (Finset.mem_range.1 hi))
    have := InClosureIntPolynomials.int (z := z) ((i.choose k : ℕ) : ℤ)
    simpa using this
  have hdd := ortho_w hz J N d hdV (hid ▸ h)
  have key : ∀ n, ∀ i < P, P - i ≤ n → piT z ^ N ∣ c i := by
    intro n
    induction n with
    | zero => intro i hi h0; omega
    | succ n ih =>
      intro i hi hn
      have e : d i = c i + ∑ k ∈ Finset.range P, (if i < k then ((k.choose i : ℕ) : Fl p) * c k else 0) := by
        have e2 : ∀ k ∈ Finset.range P, ((k.choose i : ℕ) : Fl p) * c k =
            (if k = i then c i else 0) + (if i < k then ((k.choose i : ℕ) : Fl p) * c k else 0) := by
          intro k _
          rcases lt_trichotomy k i with h1 | h1 | h1
          · rw [Nat.choose_eq_zero_of_lt h1, if_neg h1.ne, if_neg (by omega)]; simp
          · subst h1; simp
          · rw [if_neg h1.ne', if_pos h1, zero_add]
        rw [hd]; dsimp only
        rw [Finset.sum_congr rfl e2, Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range P) i,
          if_pos (Finset.mem_range.2 hi)]
      have h2 : piT z ^ N ∣ ∑ k ∈ Finset.range P, (if i < k then ((k.choose i : ℕ) : Fl p) * c k else 0) := by
        refine Finset.dvd_sum fun k hk => ?_
        split_ifs with hik
        · exact dvd_mul_of_dvd_right (ih k (Finset.mem_range.1 hk) (by omega)) _
        · exact dvd_zero _
      have h3 := hdd i hi
      rw [e] at h3
      simpa using dvd_sub h3 h2
  exact fun i hi => key (P - i) i hi le_rfl

end
end ArtinGaloisProofs.CyclotomicTiltInjectivity
