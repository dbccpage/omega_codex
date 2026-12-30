import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.WeightedBounds.Assembly

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.W
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem P_sum {κ : Type*} (s : Finset κ) (a : κ → ℝ) :
    ∏ l ∈ s, P p (a l) = P p (∑ l ∈ s, a l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [P_zero]
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, P_add]

theorem rho_sub {e : ℕ} (he : 1 ≤ e) : rho p e - rho p (e + 1) = 1 / (p : ℝ) ^ e := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
  unfold rho
  rw [Nat.totient_prime_pow hp (by omega), Nat.totient_prime_pow hp (by omega)]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  simp only [show d + 1 - 1 = d by omega, show d + 1 + 1 - 1 = d + 1 by omega]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hp.one_le, Nat.cast_one]
  have : (p : ℝ) - 1 ≠ 0 := by linarith
  have : (p : ℝ) ≠ 0 := by linarith
  field_simp
  ring

theorem binomialBoundDescent_of_reduction (hb : WeightedMassBoundLevelMono p) (hc : BinomialDualWeightedBoundIff p) (hd : Wd_Cut p)
    (hprim : ∀ e : ℕ, ∃ ζ : ℂ_[p], IsPrimitiveRoot ζ (p ^ e)) : BinomialBoundDescent p := by
  intro ι _ μ e t hFT he ht hB
  obtain ⟨ζ, hζ⟩ := hprim e
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hρ1 : rho p (e + 1) ≤ rho p e := rho_anti p (by omega)
  have h1 : BB p μ e (rho p (e + 1)) ((p : ℝ) ^ t) :=
    hb ι μ e (e + 1) _ _ (by omega) (by omega) (rho_nonneg p _) hρ1 hB
  have h2 := (hc ι μ e ζ _ _ (by omega) hζ (rho_nonneg p _) hρ1).1 h1
  have h3 := hd ι μ e ζ he hζ hFT
  refine (hc ι μ e ζ _ _ (by omega) hζ (rho_nonneg p _) le_rfl).2 ?_
  intro K hK f hf
  have g2 := h2 K hK f hf
  have g3 := h3 K hK f hf
  rw [P_sum] at g2 g3 ⊢
  set s : ℝ := ∑ l, (K l : ℝ) with hs
  have e2 : ∑ l, (K l : ℝ) * rho p (e + 1) = s * rho p (e + 1) := by rw [hs, Finset.sum_mul]
  have e3 : ∑ l, ((K l : ℝ) * rho p e + ((e : ℝ) - 1) * (K l : ℝ) / (p : ℝ) ^ e) =
      s * rho p e + ((e : ℝ) - 1) * s / (p : ℝ) ^ e := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum]
  have e1 : ∑ l, (K l : ℝ) * rho p e = s * rho p e := by rw [hs, Finset.sum_mul]
  rw [e2] at g2; rw [e3] at g3; rw [e1]
  rcases (norm_nonneg (μ f)).lt_or_eq with hN | hN
  swap
  · rw [← hN, zero_mul]; exact (Real.rpow_pos_of_pos hp0 _).le
  set L := Real.logb p ‖μ f‖ with hL
  have hNL : ‖μ f‖ = (p : ℝ) ^ L := (Real.rpow_logb hp0 hp1.ne' hN).symm
  rw [hNL, P, ← Real.rpow_add hp0] at g2 g3 ⊢
  rw [Real.rpow_le_rpow_left_iff hp1] at g2 ⊢
  have g3' : L + -(s * rho p e + ((e : ℝ) - 1) * s / (p : ℝ) ^ e) ≤ 0 := by
    have g4 : (p : ℝ) ^ (L + -(s * rho p e + ((e : ℝ) - 1) * s / (p : ℝ) ^ e)) ≤ (p : ℝ) ^ (0 : ℝ) := by
      rwa [Real.rpow_zero]
    rwa [Real.rpow_le_rpow_left_iff hp1] at g4
  have hsub := rho_sub p (show 1 ≤ e by omega)
  set k : ℝ := s / (p : ℝ) ^ e with hk
  have hks : s * rho p (e + 1) = s * rho p e - k := by
    rw [hk, show rho p (e + 1) = rho p e - 1 / (p : ℝ) ^ e by linarith]; ring
  have hk2 : ((e : ℝ) - 1) * s / (p : ℝ) ^ e = ((e : ℝ) - 1) * k := by rw [hk]; ring
  rw [hks] at g2
  rw [hk2] at g3'
  have he1 : (1 : ℝ) ≤ (e : ℝ) - 1 := by
    have : (2 : ℝ) ≤ e := by exact_mod_cast he
    linarith
  have hepos : (0 : ℝ) < e := by linarith
  rw [le_div_iff₀ hepos]
  nlinarith

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.W
