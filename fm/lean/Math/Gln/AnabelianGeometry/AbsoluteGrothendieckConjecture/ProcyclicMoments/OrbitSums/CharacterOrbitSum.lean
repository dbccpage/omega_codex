import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.PadicFourierExpansion.FourierExpansion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.PadicAlgebra.BinomialEstimate

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.CharacterOrbitSums
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem norm_sum_character_orbit_le {e : ℚ_[p] → ℂ_[p]} (he : IsAddCharWithIntegerKernel p e) (k N : ℕ) (hk : 2 ≤ k) (hkN : k ≤ N)
    (w : ℤ_[p]) (hw : ‖w - 1‖ = (p : ℝ) ^ (-(k : ℤ))) (j : ℤ) :
    ‖∑ β ∈ Finset.range (p ^ (N - k)),
        e (((w ^ β : ℤ_[p]) : ℚ_[p]) * (j : ℚ_[p]) / (p : ℚ_[p]) ^ N)‖ ≤
      (p : ℝ) ^ (-((N - k : ℕ) : ℤ)) := by
  classical
  have hp := (Fact.out : p.Prime)
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have : NeZero (p ^ (N - k)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hwk : ‖w - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ) := by
    rw [hw]; exact zpow_le_zpow_right₀ hp1.le (by omega)
  have hw1 : ‖w‖ = 1 := by
    have h1 : ‖w - 1‖ < 1 :=
      (lt_of_le_of_lt hwk (AbsoluteGrothendieck.SecondMomentModules.Pure.prime_zpow_neg_two_lt_inv_lt_one p).1).trans (AbsoluteGrothendieck.SecondMomentModules.Pure.prime_zpow_neg_two_lt_inv_lt_one p).2.1
    have := AbsoluteGrothendieck.SecondMomentModules.Pure.padicInt_norm_eq_of_norm_sub_lt p (a := w) (b := 1) (by rw [norm_one]; exact h1)
    rwa [norm_one] at this
  have hs : ∀ β : ℕ, ∃ s : ℤ_[p], w ^ β - 1 = (p : ℤ_[p]) ^ k * s := by
    intro β
    have h := (AbsoluteGrothendieck.SecondMomentModules.Pure.padicInt_norm_pow_sub_one_le₃ p w β).trans hw.le
    exact Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ k).1 h)
  choose s hs using hs
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℕ, ∀ β, r β = (PadicInt.toZModPow (N - k) (s β)).val :=
    ⟨_, fun _ => rfl⟩
  set y : ℚ_[p] := (j : ℚ_[p]) / (p : ℚ_[p]) ^ (N - k) with hy
  set x : ℚ_[p] := (j : ℚ_[p]) / (p : ℚ_[p]) ^ N with hx
  have hpow : (p : ℚ_[p]) ^ N = (p : ℚ_[p]) ^ (N - k) * (p : ℚ_[p]) ^ k := by
    rw [← pow_add]; congr 1; omega
  have hpowZ : (p : ℤ_[p]) ^ N = (p : ℤ_[p]) ^ k * (p : ℤ_[p]) ^ (N - k) := by
    rw [← pow_add]; congr 1; omega
  have he1 : ∀ t : ℤ_[p], e ((t : ℚ_[p]) * (j : ℚ_[p])) = 1 := by
    intro t
    apply (he.2 _).2
    rw [norm_mul]
    have h1 : ‖(t : ℚ_[p])‖ ≤ 1 := by
      rw [PadicInt.padic_norm_e_of_padicInt]; exact PadicInt.norm_le_one t
    exact mul_le_one₀ h1 (norm_nonneg _) (Padic.norm_int_le_one j)
  have hsr : ∀ β, ∃ t : ℤ_[p], s β = ((r β : ℕ) : ℤ_[p]) + (p : ℤ_[p]) ^ (N - k) * t := by
    intro β
    have h : PadicInt.toZModPow (N - k) (s β - ((r β : ℕ) : ℤ_[p])) = 0 := by
      rw [map_sub, map_natCast, hr β]; simp
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow] at h
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 h
    exact ⟨t, by rw [← ht]; ring⟩
  have hterm : ∀ β, e (((w ^ β : ℤ_[p]) : ℚ_[p]) * (j : ℚ_[p]) / (p : ℚ_[p]) ^ N) =
      e x * e (((r β : ℕ) : ℚ_[p]) * y) := by
    intro β
    obtain ⟨t, ht⟩ := hsr β
    have hwb : w ^ β = 1 + (p : ℤ_[p]) ^ k * (((r β : ℕ) : ℤ_[p]) + (p : ℤ_[p]) ^ (N - k) * t) := by
      rw [← ht, ← hs β]; ring
    have hq' : ((w ^ β : ℤ_[p]) : ℚ_[p]) * (j : ℚ_[p]) / (p : ℚ_[p]) ^ N =
        x + (((r β : ℕ) : ℚ_[p]) * y + (t : ℚ_[p]) * (j : ℚ_[p])) := by
      rw [hwb]; push_cast
      rw [hx, hy, hpow]
      field_simp
    rw [hq', he.1, he.1, he1, mul_one]
  rw [Finset.sum_congr rfl (fun β _ => hterm β), ← Finset.mul_sum, norm_mul,
    AbsoluteGrothendieck.SecondMomentDistributions.D.d_e_norm he, one_mul]
  have hinj1 : ∀ β β', β' ≤ β → β < p ^ (N - k) → r β = r β' → β = β' := by
    intro β β' hle hlt hrr
    obtain ⟨t, ht⟩ := hsr β
    obtain ⟨t', ht'⟩ := hsr β'
    have hdiff : w ^ β' * (w ^ (β - β') - 1) = (p : ℤ_[p]) ^ N * (t - t') := by
      have e1 : w ^ β' * (w ^ (β - β') - 1) = (w ^ β - 1) - (w ^ β' - 1) := by
        rw [mul_sub, ← pow_add, Nat.add_sub_cancel' hle]; ring
      rw [e1, hs β, hs β', ht, ht', hrr, hpowZ]; ring
    have hn1 : ‖w ^ (β - β') - 1‖ ≤ (p : ℝ) ^ (-(N : ℤ)) := by
      have h2 := congrArg norm hdiff
      rw [norm_mul, norm_pow, hw1, one_pow, one_mul, norm_mul, norm_pow, PadicInt.norm_p] at h2
      rw [h2]
      calc ((p : ℝ)⁻¹) ^ N * ‖t - t'‖ ≤ ((p : ℝ)⁻¹) ^ N * 1 :=
            mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (by positivity)
        _ = (p : ℝ) ^ (-(N : ℤ)) := by rw [mul_one, zpow_neg, zpow_natCast, inv_pow]
    rw [AbsoluteGrothendieck.SecondMomentModules.Pure.padicInt_norm_pow_sub_one_eq_mul p (β - β') w hwk, hw] at hn1
    have hsplit : (p : ℝ) ^ (-(N : ℤ)) =
        (p : ℝ) ^ (-((N - k : ℕ) : ℤ)) * (p : ℝ) ^ (-(k : ℤ)) := by
      rw [← zpow_add₀ hpR.ne']; congr 1; push_cast [Nat.cast_sub hkN]; ring
    rw [hsplit] at hn1
    have hpk : (0 : ℝ) < (p : ℝ) ^ (-(k : ℤ)) := zpow_pos hpR _
    have hd : ‖(((β - β' : ℕ) : ℤ) : ℤ_[p])‖ ≤ (p : ℝ) ^ (-((N - k : ℕ) : ℤ)) := by
      rw [Int.cast_natCast]
      exact le_of_mul_le_mul_right hn1 hpk
    have hdvd := (PadicInt.norm_int_le_pow_iff_dvd).1 hd
    have hdvd' : p ^ (N - k) ∣ β - β' := by exact_mod_cast hdvd
    have hlt' : β - β' < p ^ (N - k) := by omega
    have := Nat.eq_zero_of_dvd_of_lt hdvd' hlt'
    omega
  have hinj : ∀ β ∈ Finset.range (p ^ (N - k)), ∀ β' ∈ Finset.range (p ^ (N - k)),
      r β = r β' → β = β' := by
    intro β hβ β' hβ' h
    rw [Finset.mem_range] at hβ hβ'
    rcases le_total β' β with hle | hle
    · exact hinj1 β β' hle hβ h
    · exact (hinj1 β' β hle hβ' h.symm).symm
  have himg : (Finset.range (p ^ (N - k))).image r = Finset.range (p ^ (N - k)) := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      rw [Finset.mem_image] at hi
      obtain ⟨β, -, rfl⟩ := hi
      rw [Finset.mem_range, hr β]; exact ZMod.val_lt _
    · rw [Finset.card_image_of_injOn (fun a ha b hb h => hinj a ha b hb h)]
  have hsum : ∑ β ∈ Finset.range (p ^ (N - k)), e (((r β : ℕ) : ℚ_[p]) * y) =
      ∑ i ∈ Finset.range (p ^ (N - k)), e ((i : ℚ_[p]) * y) := by
    have h3 := Finset.sum_image (f := fun i : ℕ => e ((i : ℚ_[p]) * y))
      (fun a ha b hb h => hinj a ha b hb h)
    rw [himg] at h3
    exact h3.symm
  have hpy : (p : ℚ_[p]) ^ (N - k) * y = (j : ℚ_[p]) := by
    rw [hy]; field_simp
  have hD := (AbsoluteGrothendieck.SecondMomentDistributions.D.addCharIntegerKernelFacts_holds (p := p) e he).2.2.2.2 (N - k) y
    (by rw [hpy]; exact Padic.norm_int_le_one j)
  rw [hsum, hD]
  split_ifs
  · rw [Nat.cast_pow, norm_pow, AbsoluteGrothendieck.SecondMomentDistributions.D.d_norm_p_C, zpow_neg, zpow_natCast, inv_pow]
  · rw [norm_zero]; positivity

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.CharacterOrbitSums
