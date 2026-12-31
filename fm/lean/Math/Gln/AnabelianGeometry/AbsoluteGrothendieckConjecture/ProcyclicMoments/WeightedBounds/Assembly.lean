import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.WeightedBounds.PolynomialBounds
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.W
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem rho_nonneg (e : ℕ) : 0 ≤ rho p e := one_div_nonneg.mpr (Nat.cast_nonneg _)

theorem rho_anti {e e' : ℕ} (he : e ≤ e') : rho p e' ≤ rho p e := by
  unfold rho
  have hp := (Fact.out : p.Prime).pos
  have h1 : 0 < (p ^ e).totient := Nat.totient_pos.mpr (pow_pos hp _)
  have h2 : (p ^ e).totient ≤ (p ^ e').totient :=
    Nat.le_of_dvd (Nat.totient_pos.mpr (pow_pos hp _)) (Nat.totient_dvd_of_dvd (pow_dvd_pow p he))
  exact one_div_le_one_div_of_le (by exact_mod_cast h1) (by exact_mod_cast h2)

theorem rho_mul {n : ℕ} (hn : 1 ≤ n) : ((p : ℝ) - 1) * rho p n = (p : ℝ) ^ ((1 : ℝ) - n) := by
  have hp := (Fact.out : p.Prime)
  unfold rho
  rw [Nat.totient_prime_pow hp (by omega)]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have e1 : (((p ^ (n - 1) * (p - 1) : ℕ)) : ℝ) = (p : ℝ) ^ (n - 1) * ((p : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_le, Nat.cast_one]
  have e2 : (1 : ℝ) - n = -((n - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hn]; push_cast; ring
  rw [e1, e2, Real.rpow_neg (by linarith), Real.rpow_natCast]
  have : (p : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (by linarith)
  have : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp

theorem BB_mono_exponent {ι : Type} [Fintype ι] {μ : Dist p (Lat p ι)} {e : ℕ} {ρ ρ' c : ℝ} (h : ρ ≤ ρ')
    (hB : BB p μ e ρ c) : BB p μ e ρ' c := by
  intro K hK f hf
  refine le_trans ?_ (hB K hK f hf)
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => (P_pos p _).le)
    (fun l _ => P_anti p (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)))) (norm_nonneg _)

theorem w_of_cuts (hini : BinomialBoundInitial p) (hstep : BinomialBoundDescent p) (hb : WeightedMassBoundLevelMono p) (hfin : BinomialBoundLevelOne p) :
    WeightedBoundLemma p := by
  intro ι _ μ n m x hn hnm hx hFT hcell a f hf
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast (hn.trans hnm)
    linarith
  have hmρ : BB p μ m (rho p m) ((p : ℝ) ^ x) :=
    BB_mono_exponent p (rho_nonneg p m) (hini ι μ m x hx hcell)
  have hdesc : ∀ d, d ≤ m - n → BB p μ (m - d) (rho p (m - d))
      ((p : ℝ) ^ (x * (((m - d : ℕ) : ℝ) - 1) / ((m : ℝ) - 1))) := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      rwa [mul_div_assoc, div_self hm1.ne', mul_one]
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have he : m - d = (m - (d + 1)) + 1 := by omega
      rw [he] at h1
      have ht : 0 ≤ x * ((((m - (d + 1)) + 1 : ℕ) : ℝ) - 1) / ((m : ℝ) - 1) := by
        refine div_nonneg (mul_nonneg hx ?_) hm1.le
        push_cast
        have := Nat.cast_nonneg (α := ℝ) (m - (d + 1))
        linarith
      have h2 := hstep ι μ (m - (d + 1)) _ hFT (by omega) ht h1
      have hepos : (0 : ℝ) < ((m - (d + 1) : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < m - (d + 1) by omega)
      have hE : x * ((((m - (d + 1)) + 1 : ℕ) : ℝ) - 1) / ((m : ℝ) - 1) *
          (((m - (d + 1) : ℕ) : ℝ) - 1) / ((m - (d + 1) : ℕ) : ℝ) =
          x * (((m - (d + 1) : ℕ) : ℝ) - 1) / ((m : ℝ) - 1) := by
        push_cast
        field_simp
        ring
      rw [hE] at h2
      exact h2
  have hN := hdesc (m - n) le_rfl
  rw [Nat.sub_sub_self hnm] at hN
  have h1 := hb ι μ 1 n (rho p n) _ le_rfl (by omega) (rho_nonneg p n) (rho_anti p (by omega)) hN
  have h2 := hfin ι μ (rho p n) _ (rho_nonneg p n) h1 a f hf
  rwa [mul_assoc, rho_mul p (by omega)] at h2

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.W
