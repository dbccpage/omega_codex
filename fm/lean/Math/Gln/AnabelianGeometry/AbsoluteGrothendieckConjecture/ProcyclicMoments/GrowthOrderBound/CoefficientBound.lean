import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthOrderBound.CoefficientsModulo

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.O
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ScaledProcyclicMoments.W
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem o2_rho {e v : ℕ} (hv : v < e) :
    rho p (e - v) = (p : ℝ) ^ v / ((p : ℝ) ^ (e - 1) * ((p : ℝ) - 1)) := by
  unfold rho; exact AbsoluteGrothendieck.ScaledProcyclicMoments.RootsOfUnityNorms.one_div_totient_pow_sub p hv

theorem o2_shift (F m : ℕ → ℝ) (n : ℕ) (h0 : m 0 = F (n + 1)) (hpos : ∀ a, a ≠ 0 → m a = F a) :
    ∑ a ∈ Finset.range (n + 1), m a = ∑ b ∈ Finset.Icc 1 (n + 1), F b := by
  rw [Finset.sum_range_succ', o2_Icc, Finset.sum_range_succ, h0]
  congr 1
  exact Finset.sum_congr rfl fun i _ => hpos _ (by omega)

theorem o2_small {e : ℕ} {ζ : ℂ_[p]} (he : 2 ≤ e) (hζ : IsPrimitiveRoot ζ (p ^ e)) {k : ℕ}
    (hk : k < p) (i : ℕ) :
    ‖((CyclotomicNewtonPolynomial p ζ k) %ₘ ((1 + X) ^ p - 1)).coeff i‖ ≤ P p (wk p e k - 2 * k / (p : ℝ) ^ e) := by
  have hp := (Fact.out : p.Prime)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hkq : k < p ^ e := lt_of_lt_of_le hk (by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos (by omega))
  have hr1 : 0 ≤ rho p 1 := by unfold rho; positivity
  have hm : ∀ a < k, ‖ζ ^ a - 1‖ ≤ P p ((fun _ => (0 : ℝ)) a) ∧ (fun _ => (0 : ℝ)) a ≤ 0 := by
    intro a ha
    refine ⟨?_, le_rfl⟩
    show ‖ζ ^ a - 1‖ ≤ P p 0
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · subst h0; simp [P_zero]
    · rw [o2_root p hζ h0 (by omega)]
      exact P_anti p (by unfold rho; positivity)
  have h := o2_bound p he hζ le_rfl hr1 k (fun _ => 0) hm i
  simp only [Finset.sum_const_zero, mul_zero, sub_zero] at h
  refine h.trans (P_anti p ?_)
  have hD : (0 : ℝ) < (p : ℝ) ^ (e - 1) := pow_pos (by linarith) _
  have hterm : ∀ b ∈ Finset.Icc 1 k, rho p (e - padicValNat p b) ≤ 2 / (p : ℝ) ^ e := by
    intro b hb
    rw [Finset.mem_Icc] at hb
    have hv : padicValNat p b = 0 :=
      padicValNat.eq_zero_of_not_dvd (fun hd => absurd (Nat.le_of_dvd (by omega) hd) (by omega))
    rw [hv, o2_rho p (by omega : 0 < e), pow_zero]
    have hq : (p : ℝ) ^ e = (p : ℝ) ^ (e - 1) * p := by rw [← pow_succ]; congr 1; omega
    rw [hq, div_le_div_iff₀ (mul_pos hD (by linarith)) (mul_pos hD (by linarith))]
    nlinarith [mul_nonneg hD.le (sub_nonneg.2 hp2)]
  rw [sub_nonpos]
  unfold wk
  calc ∑ b ∈ Finset.Icc 1 k, rho p (e - padicValNat p b)
        ≤ ∑ b ∈ Finset.Icc 1 k, 2 / (p : ℝ) ^ e := Finset.sum_le_sum hterm
    _ = 2 * k / (p : ℝ) ^ e := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring

theorem o2_large {e : ℕ} {ζ : ℂ_[p]} (he : 2 ≤ e) (hζ : IsPrimitiveRoot ζ (p ^ e)) {k g : ℕ}
    (hg1 : 1 ≤ g) (hgk : p ^ g ≤ k) (hkg : k < p ^ (g + 1)) (hk : k < p ^ e) (i : ℕ) :
    ‖((CyclotomicNewtonPolynomial p ζ k) %ₘ ((1 + X) ^ p - 1)).coeff i‖ ≤ P p (wk p e k - 2 * k / (p : ℝ) ^ e) := by
  have hp := (Fact.out : p.Prime)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hp00 : (p : ℝ) ≠ 0 := hp0.ne'
  have hp10 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hge : g < e := (Nat.pow_lt_pow_iff_right hp.one_lt).1 (lt_of_le_of_lt hgk hk)
  have hpg : (p : ℝ) ^ g = (p : ℝ) ^ (g - 1) * p := by rw [← pow_succ]; congr 1; omega
  have hpe : (p : ℝ) ^ e = (p : ℝ) ^ (e - 1) * p := by rw [← pow_succ]; congr 1; omega
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = (p : ℝ) ^ (e - 1) * ((p : ℝ) - 1) := ⟨_, rfl⟩
  have hDpos : 0 < D := by rw [hDdef]; exact mul_pos (pow_pos hp0 _) (by linarith)
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = (p : ℝ) ^ (g - 1) / D := ⟨_, rfl⟩
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = (p : ℝ) ^ g / (p : ℝ) ^ e := ⟨_, rfl⟩
  have hrho : ∀ v, v < e → rho p (e - v) = (p : ℝ) ^ v / D := fun v hv => by
    rw [hDdef]; exact o2_rho p hv
  have hρ0 : 0 ≤ ρ := by rw [hρdef]; exact div_nonneg (pow_nonneg hp0.le _) hDpos.le
  have hρ1 : ρ ≤ rho p 1 := by
    have h1 : rho p 1 = (p : ℝ) ^ (e - 1) / D := by
      rw [← hrho (e - 1) (by omega)]; congr 1; omega
    rw [h1, hρdef]
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hp1.le (by omega)) hDpos.le
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ, F = fun b => min ρ (rho p (e - padicValNat p b)) := ⟨_, rfl⟩
  have hFle : ∀ b, F b ≤ ρ := fun b => by rw [hF]; exact min_le_left _ _
  have hFr : ∀ b, F b ≤ rho p (e - padicValNat p b) := fun b => by rw [hF]; exact min_le_right _ _
  obtain ⟨m, hmd⟩ : ∃ m : ℕ → ℝ, m = fun a => if a = 0 then F k else F a := ⟨_, rfl⟩
  have hm0 : m 0 = F k := by rw [hmd]; simp
  have hmpos : ∀ a, a ≠ 0 → m a = F a := fun a ha => by rw [hmd]; simp [ha]
  have hm : ∀ a < k, ‖ζ ^ a - 1‖ ≤ P p (m a) ∧ m a ≤ ρ := by
    intro a ha
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · subst h0
      rw [hm0]
      exact ⟨by simp [(P_pos p _).le], hFle k⟩
    · rw [hmpos a (by omega)]
      refine ⟨?_, hFle a⟩
      rw [o2_root p hζ h0 (by omega)]
      exact P_anti p (hFr a)
  have hk1 : k = (k - 1) + 1 := by
    have : 1 ≤ p ^ g := Nat.one_le_pow _ _ hp.pos
    omega
  have hsum : ∑ a ∈ Finset.range k, m a = ∑ b ∈ Finset.Icc 1 k, F b := by
    have h := o2_shift F m (k - 1) (by rw [← hk1]; exact hm0) hmpos
    rwa [← hk1] at h
  have hA : ∀ b ∈ Finset.Icc 1 k,
      rho p (e - padicValNat p b) - F b ≤ if p ^ g ∣ b then t else 0 := by
    intro b hb
    rw [Finset.mem_Icc] at hb
    have hb0 : b ≠ 0 := by omega
    have hvb : padicValNat p b < e := AbsoluteGrothendieck.ScaledProcyclicMoments.RootsOfUnityNorms.padicValNat_lt_of_lt_pow p hb0 (by omega)
    rw [hF]
    dsimp only
    rw [hrho _ hvb]
    split_ifs with hd
    · have hv1 : g ≤ padicValNat p b := (padicValNat_dvd_iff_le hb0).1 hd
      have hv2 : padicValNat p b < g + 1 := (Nat.pow_lt_pow_iff_right hp.one_lt).1
        (lt_of_le_of_lt (Nat.le_of_dvd (by omega) pow_padicValNat_dvd) (lt_of_le_of_lt hb.2 hkg))
      have hv : padicValNat p b = g := by omega
      rw [hv]
      have hle : ρ ≤ (p : ℝ) ^ g / D := by
        rw [hρdef]
        exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hp1.le (by omega)) hDpos.le
      rw [min_eq_left hle]
      apply le_of_eq
      rw [hρdef, htdef, hDdef, hpg, hpe]
      field_simp
    · have hv : padicValNat p b < g := by
        by_contra hc
        exact hd ((padicValNat_dvd_iff_le hb0).2 (by omega))
      have hle : (p : ℝ) ^ padicValNat p b / D ≤ ρ := by
        rw [hρdef]
        exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hp1.le (by omega)) hDpos.le
      rw [min_eq_right hle, sub_self]
  have hB : ∑ b ∈ Finset.Icc 1 k, (if p ^ g ∣ b then t else 0) ≤ k / (p : ℝ) ^ e := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, AbsoluteGrothendieck.ScaledProcyclicMoments.RootsOfUnityNorms.card_filter_pow_dvd_Icc p k g, htdef,
      mul_div_assoc']
    have h1 : ((k / p ^ g : ℕ) : ℝ) * (p : ℝ) ^ g ≤ k := by
      exact_mod_cast Nat.div_mul_le_self k (p ^ g)
    exact div_le_div_of_nonneg_right h1 (pow_pos hp0 _).le
  have hC : ((p : ℝ) - 1) * ρ = t := by
    rw [hρdef, hDdef, htdef, hpg, hpe]
    field_simp
  have hC2 : t ≤ k / (p : ℝ) ^ e := by
    rw [htdef]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hgk) (pow_pos hp0 _).le
  have hfin := o2_bound p he hζ hρ0 hρ1 k m hm i
  refine hfin.trans (P_anti p ?_)
  rw [hsum]
  have hw : wk p e k - ∑ b ∈ Finset.Icc 1 k, F b ≤ k / (p : ℝ) ^ e := by
    unfold wk
    rw [← Finset.sum_sub_distrib]
    exact (Finset.sum_le_sum hA).trans hB
  have e2 : 2 * (k : ℝ) / (p : ℝ) ^ e = 2 * ((k : ℝ) / (p : ℝ) ^ e) := by ring
  rw [e2]
  linarith

theorem o2_main : CoeffModCyclotomicShiftBound p := by
  intro e ζ he hζ k i hk
  have hp := (Fact.out : p.Prime)
  by_cases hkp : k < p
  · exact o2_small p he hζ hkp i
  · have hkp' : p ≤ k := not_lt.mp hkp
    have hk0 : k ≠ 0 := by have := hp.pos; omega
    have hlt := Nat.lt_pow_succ_log_self hp.one_lt k
    have hg1 : 1 ≤ Nat.log p k := by
      rcases Nat.eq_zero_or_pos (Nat.log p k) with h | h
      · rw [h] at hlt; simp at hlt; omega
      · exact h
    exact o2_large p he hζ hg1 (Nat.pow_log_le_self p hk0) hlt hk i

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.O
