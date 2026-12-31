import Gln.ArtinConjecture.GaloisFields.LFunctions.VerticalStripBounds.ArithmeticPart
set_option autoImplicit false
open Complex
noncomputable section
namespace ArtinGaloisProofs.a13

lemma inv_gamma_rec (z : ℂ) : (Complex.Gamma z)⁻¹ = z * (Complex.Gamma (z + 1))⁻¹ := by
  by_cases hz : z = 0
  · subst hz; simp [Complex.Gamma_zero]
  · rw [Complex.Gamma_add_one z hz, mul_inv, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]

lemma inv_gamma_shift (w : ℂ) (n : ℕ) :
    (Complex.Gamma w)⁻¹ = (∏ j ∈ Finset.range n, (w + j)) * (Complex.Gamma (w + n))⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, inv_gamma_rec (w + n), Finset.prod_range_succ,
      show w + ((n + 1 : ℕ) : ℂ) = (w + n) + 1 by push_cast; ring]
    ring

def complexGammaFactor₃ (u m : ℂ) : ℂ := 2 * (2 * Real.pi : ℂ) ^ (-(1 / 2 + u + m)) * Complex.Gamma (1 / 2 + u + m)

lemma gammaProduct_eq_prod_complexGammaFactor (μ : Multiset ℂ) (u : ℂ) : ArtinGalois.TwistedNonvanishingTowers₂.ComplexGammaProduct μ u = (μ.map fun m => complexGammaFactor₃ u m).prod := rfl

lemma two_pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
  have := Real.pi_pos
  exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)

lemma complexGammaFactor₃_inv_shift (u m : ℂ) (M : ℕ) :
    (complexGammaFactor₃ u m)⁻¹ = (complexGammaFactor₃ (u + (2 * M : ℕ)) m)⁻¹ *
      ((2 * Real.pi : ℂ) ^ (-((2 * M : ℕ) : ℂ)) * ∏ j ∈ Finset.range (2 * M), (1 / 2 + u + m + j)) := by
  unfold complexGammaFactor₃
  set w : ℂ := 1 / 2 + u + m with hw
  set b : ℂ := (2 * Real.pi : ℂ) ^ (-((2 * M : ℕ) : ℂ)) with hb
  have hb0 : b ≠ 0 := by
    rw [hb, Ne, Complex.cpow_eq_zero_iff]; exact fun h => two_pi_ne h.1
  have e1 : 1 / 2 + (u + ((2 * M : ℕ) : ℂ)) + m = w + ((2 * M : ℕ) : ℂ) := by rw [hw]; ring
  rw [e1, show -(w + ((2 * M : ℕ) : ℂ)) = -w + -((2 * M : ℕ) : ℂ) by ring,
    Complex.cpow_add _ _ two_pi_ne, ← hb]
  have hP : ∏ j ∈ Finset.range (2 * M), (1 / 2 + u + m + (j : ℂ)) = ∏ j ∈ Finset.range (2 * M), (w + (j : ℂ)) := by
    rw [hw]
  rw [hP]
  simp only [mul_inv]
  rw [inv_gamma_shift w (2 * M)]
  have hbb : b⁻¹ * b = 1 := inv_mul_cancel₀ hb0
  calc 2⁻¹ * ((2 * Real.pi : ℂ) ^ (-w))⁻¹ * ((∏ j ∈ Finset.range (2 * M), (w + (j : ℂ))) *
        (Complex.Gamma (w + ((2 * M : ℕ) : ℂ)))⁻¹)
      = 2⁻¹ * ((2 * Real.pi : ℂ) ^ (-w))⁻¹ * (b⁻¹ * b) * (Complex.Gamma (w + ((2 * M : ℕ) : ℂ)))⁻¹ *
        ∏ j ∈ Finset.range (2 * M), (w + (j : ℂ)) := by rw [hbb]; ring
    _ = _ := by ring

lemma gammaProduct_inv_eq_shift (μ : Multiset ℂ) (u : ℂ) (M : ℕ) :
    (ArtinGalois.TwistedNonvanishingTowers₂.ComplexGammaProduct μ u)⁻¹ = (ArtinGalois.TwistedNonvanishingTowers₂.ComplexGammaProduct μ (u + (2 * M : ℕ)))⁻¹ * (μ.map fun m =>
      (2 * Real.pi : ℂ) ^ (-((2 * M : ℕ) : ℂ)) * ∏ j ∈ Finset.range (2 * M), (1 / 2 + u + m + j)).prod := by
  rw [gammaProduct_eq_prod_complexGammaFactor, gammaProduct_eq_prod_complexGammaFactor, ← Multiset.prod_map_inv, ← Multiset.prod_map_inv, ← Multiset.prod_map_mul]
  congr 1
  exact Multiset.map_congr rfl fun m _ => complexGammaFactor₃_inv_shift u m M

lemma gammaProduct_ne_zero_of_re_nonneg (μ : Multiset ℂ) (u : ℂ) (hu : 0 ≤ u.re) (hμ : ∀ m ∈ μ, -(1 / 2 : ℝ) < m.re) :
    ArtinGalois.TwistedNonvanishingTowers₂.ComplexGammaProduct μ u ≠ 0 := by
  rw [gammaProduct_eq_prod_complexGammaFactor]
  apply Multiset.prod_ne_zero
  intro h
  obtain ⟨m, hm, h0⟩ := Multiset.mem_map.mp h
  have hG : Complex.Gamma (1 / 2 + u + m) ≠ 0 := by
    apply Complex.Gamma_ne_zero_of_re_pos
    have := hμ m hm
    simp; linarith
  unfold complexGammaFactor₃ at h0
  have h2 : (2 * Real.pi : ℂ) ^ (-(1 / 2 + u + m)) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => two_pi_ne h.1
  exact mul_ne_zero (mul_ne_zero two_ne_zero h2) hG h0

lemma norm_prod_map_le (s : Multiset ℂ) (f : ℂ → ℂ) (B : ℝ) (hB : 0 ≤ B) (h : ∀ m ∈ s, ‖f m‖ ≤ B) :
    ‖(s.map f).prod‖ ≤ B ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ]
    have h1 := h a (Multiset.mem_cons_self a s)
    have h2 := ih (fun m hm => h m (Multiset.mem_cons_of_mem hm))
    calc ‖f a‖ * ‖(s.map f).prod‖ ≤ B * B ^ s.card :=
          mul_le_mul h1 h2 (norm_nonneg _) hB
      _ = B ^ s.card * B := by ring

end ArtinGaloisProofs.a13
