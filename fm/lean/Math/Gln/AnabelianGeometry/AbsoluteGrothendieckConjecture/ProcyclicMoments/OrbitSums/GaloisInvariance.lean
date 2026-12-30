import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.PadicFourierExpansion.FourierExpansion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.PadicAlgebra.CyclotomicIrreducibility

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.CharacterOrbitSums
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable {p : ℕ} [Fact p.Prime] {e : ℚ_[p] → ℂ_[p]}

theorem wd_e_congr (he : IsAddCharWithIntegerKernel p e) {x y : ℚ_[p]} (h : ‖x - y‖ ≤ 1) : e x = e y := by
  have : e x = e y * e (x - y) := by rw [← he.1]; congr 1; ring
  rw [this, (he.2 _).2 h, mul_one]

theorem wd_e_nat_pow (he : IsAddCharWithIntegerKernel p e) (N r : ℕ) :
    e ((r : ℚ_[p]) / (p : ℚ_[p]) ^ N) = e (1 / (p : ℚ_[p]) ^ N) ^ r := by
  rw [← AbsoluteGrothendieck.SecondMomentDistributions.D.d_e_nat he r]; congr 1; ring

theorem wd_prim (he : IsAddCharWithIntegerKernel p e) (N : ℕ) :
    IsPrimitiveRoot (e (1 / (p : ℚ_[p]) ^ N)) (p ^ N) := by
  have hp := (Fact.out : p.Prime)
  have hp0 : (p : ℚ_[p]) ^ N ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  refine ⟨?_, ?_⟩
  · rw [← wd_e_nat_pow he]
    push_cast
    rw [div_self hp0]
    exact (he.2 1).2 (by simp)
  · intro l hl
    rw [← wd_e_nat_pow he, he.2] at hl
    rw [norm_div, Padic.norm_p_pow] at hl
    have hpos : (0 : ℝ) < (p : ℝ) ^ (-(N : ℤ)) := zpow_pos (by exact_mod_cast hp.pos) _
    have h1 : ‖((l : ℤ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(N : ℤ)) := by
      rw [div_le_one hpos] at hl; exact_mod_cast hl
    have h2 := (Padic.norm_int_le_pow_iff_dvd (p := p) (l : ℤ) N).1 h1
    exact_mod_cast h2

theorem sum_character_unit_mul_eq_zero (he : IsAddCharWithIntegerKernel p e) (N : ℕ) {T : Type} (s : Finset T) (z : T → ℚ_[p]) (n : T → ℤ)
    (h0 : ∑ t ∈ s, algebraMap ℚ_[p] ℂ_[p] (z t) * e ((n t : ℚ_[p]) / (p : ℚ_[p]) ^ N) = 0)
    (w : ℤ_[p]) (hw : ‖w‖ = 1) :
    ∑ t ∈ s, algebraMap ℚ_[p] ℂ_[p] (z t) * e ((w : ℚ_[p]) * (n t : ℚ_[p]) / (p : ℚ_[p]) ^ N)
      = 0 := by
  have hp := (Fact.out : p.Prime)
  have hp0 : (p : ℚ_[p]) ^ N ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have hqpos : (0 : ℤ) < (p : ℤ) ^ N := pow_pos (by exact_mod_cast hp.pos) _
  set q : ℤ := (p : ℤ) ^ N with hq
  set r : T → ℕ := fun t => (n t % q).toNat with hrdef
  have hr : ∀ t, ((r t : ℕ) : ℤ) = n t % q := fun t => Int.toNat_of_nonneg (Int.emod_nonneg _ hqpos.ne')
  have hnr : ∀ t, (n t : ℚ_[p]) = (r t : ℚ_[p]) + (p : ℚ_[p]) ^ N * ((n t / q : ℤ) : ℚ_[p]) := by
    intro t
    have h := Int.mul_ediv_add_emod (n t) q
    rw [← hr t] at h
    have h' := congrArg (fun x : ℤ => (x : ℚ_[p])) h
    simp only [hq] at h'
    push_cast at h'
    linear_combination -h'
  set c : ℕ := PadicInt.appr w N with hcdef
  obtain ⟨d, hd⟩ : (p : ℤ_[p]) ^ N ∣ w - (c : ℤ_[p]) :=
    Ideal.mem_span_singleton.1 (PadicInt.appr_spec N w)
  have hwc : (w : ℚ_[p]) = (c : ℚ_[p]) + (p : ℚ_[p]) ^ N * (d : ℚ_[p]) := by
    have := congrArg (fun x : ℤ_[p] => (x : ℚ_[p])) hd
    push_cast at this
    linear_combination this
  set ζ := e (1 / (p : ℚ_[p]) ^ N) with hζ
  have key1 : ∀ t, e ((n t : ℚ_[p]) / (p : ℚ_[p]) ^ N) = ζ ^ r t := by
    intro t
    rw [← wd_e_nat_pow he]
    apply wd_e_congr he
    rw [hnr t, ← sub_div, add_sub_cancel_left, mul_div_cancel_left₀ _ hp0]
    exact Padic.norm_int_le_one _
  have key2 : ∀ t, e ((w : ℚ_[p]) * (n t : ℚ_[p]) / (p : ℚ_[p]) ^ N) = (ζ ^ c) ^ r t := by
    intro t
    rw [← pow_mul, ← wd_e_nat_pow he]
    apply wd_e_congr he
    have hx : (w : ℚ_[p]) * (n t : ℚ_[p]) / (p : ℚ_[p]) ^ N - ((c * r t : ℕ) : ℚ_[p]) / (p : ℚ_[p]) ^ N
        = (((c : ℤ_[p]) * ((n t / q : ℤ) : ℤ_[p]) + d * (r t : ℤ_[p]) +
            (p : ℤ_[p]) ^ N * d * ((n t / q : ℤ) : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) := by
      rw [hwc, hnr t]
      push_cast
      field_simp
      ring
    rw [hx, PadicInt.padic_norm_e_of_padicInt]
    exact PadicInt.norm_le_one _
  set Q : ℚ_[p][X] := ∑ t ∈ s, C (z t) * X ^ r t with hQdef
  have hQ : ∀ x : ℂ_[p], aeval x Q = ∑ t ∈ s, algebraMap ℚ_[p] ℂ_[p] (z t) * x ^ r t := by
    intro x
    simp [hQdef, map_sum, aeval_C, aeval_X_pow]
  simp_rw [key2]
  rw [← hQ]
  simp_rw [key1] at h0
  rw [← hQ] at h0
  rcases Nat.eq_zero_or_pos N with hN | hN
  · have hz : ζ = 1 := by
      rw [hζ, hN, pow_zero, div_one]; exact (he.2 1).2 (by simp)
    rw [hz, one_pow]; rw [hz] at h0; exact h0
  · obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    have hprim := wd_prim he (k + 1)
    have hpos : 0 < p ^ (k + 1) := pow_pos hp.pos _
    have hcop : ¬ p ∣ c := by
      intro hpc
      have h1 : ‖(c : ℤ_[p])‖ < 1 := by
        rw [PadicInt.norm_lt_one_iff_dvd]; exact Nat.cast_dvd_cast hpc
      have h2 : ‖w - (c : ℤ_[p])‖ < 1 := by
        rw [hd, norm_mul, PadicInt.norm_p_pow]
        calc (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * ‖d‖ ≤ (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * 1 :=
              mul_le_mul_of_nonneg_left (PadicInt.norm_le_one d) (zpow_nonneg (by positivity) _)
          _ < 1 := by
              rw [mul_one]
              apply zpow_lt_one_of_neg₀ (by exact_mod_cast hp.one_lt)
              omega
      have h3 : ‖w‖ < 1 := by
        have := PadicInt.nonarchimedean (w - (c : ℤ_[p])) (c : ℤ_[p])
        rw [sub_add_cancel] at this
        exact lt_of_le_of_lt this (max_lt h2 h1)
      rw [hw] at h3; exact lt_irrefl _ h3
    have hprimc : IsPrimitiveRoot (ζ ^ c) (p ^ (k + 1)) :=
      hprim.pow_of_coprime c (Nat.Coprime.pow_right _ ((Nat.coprime_comm).1
        ((Nat.Prime.coprime_iff_not_dvd hp).2 hcop)))
    have hroot : ∀ x : ℂ_[p], IsPrimitiveRoot x (p ^ (k + 1)) →
        aeval x (cyclotomic (p ^ (k + 1)) ℚ_[p]) = 0 := by
      intro x hx
      rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
      exact hx.isRoot_cyclotomic hpos
    have hmin : cyclotomic (p ^ (k + 1)) ℚ_[p] = minpoly ℚ_[p] ζ :=
      minpoly.eq_of_irreducible_of_monic (AbsoluteGrothendieck.SecondMomentModules.Pure.cyc_irred p k) (hroot ζ hprim)
        (cyclotomic.monic _ _)
    have hdvd : minpoly ℚ_[p] ζ ∣ Q := minpoly.dvd _ _ h0
    rw [← hmin] at hdvd
    obtain ⟨R, hR⟩ := hdvd
    rw [hR, map_mul, hroot _ hprimc, zero_mul]

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.CharacterOrbitSums
