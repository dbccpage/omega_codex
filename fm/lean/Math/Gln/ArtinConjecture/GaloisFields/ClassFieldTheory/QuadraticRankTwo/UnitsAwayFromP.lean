import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.QuadraticRankTwo.Defs
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.Completions

set_option autoImplicit false

open scoped NumberField
open IsDedekindDomain NumberField WithZero WeilDeligneTheory.F

noncomputable section
namespace ArtinGaloisProofs.b1_rank2

section off
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}

theorem le_exp_neg_one {a : ℤᵐ⁰} (h : a < 1) : a ≤ exp (-1) := by
  rcases eq_or_ne a 0 with rfl | h0
  · exact zero_le
  rw [← exp_log h0] at h ⊢
  rw [← exp_zero, exp_lt_exp] at h
  exact exp_le_exp.2 (by omega)

theorem exists_m (p : ℕ) [hp : Fact p.Prime] (hpv : (p : 𝓞 K) ∉ v.asIdeal) :
    ∃ m : ℕ, (m : 𝓞 K) ∈ v.asIdeal ∧ ¬ p ∣ m := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  obtain ⟨e, m, hm, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd h0 p hp.out.one_lt.ne'
  refine ⟨m, ?_, hm⟩
  have := Ideal.absNorm_mem v.asIdeal
  rw [he, Nat.cast_mul, Nat.cast_pow] at this
  exact (v.isPrime.mem_or_mem this).resolve_left fun h => hpv (v.isPrime.mem_of_pow_mem _ h)

theorem val_m {m : ℕ} (hm : (m : 𝓞 K) ∈ v.asIdeal) : Valued.v (m : FinitePlaceCompletion v) ≤ exp (-1) := by
  apply le_exp_neg_one
  have e := val_alg v (m : K)
  rw [map_natCast] at e
  rw [e]
  have := (v.valuation_lt_one_iff_mem (K := K) (m : 𝓞 K)).2 hm
  convert this using 2
  simp

theorem pow_mem_principalUnits_sub_one {m : ℕ} (hm : Valued.v (m : FinitePlaceCompletion v) ≤ exp (-1)) {k : ℤ} (hk : k ≤ -1) {x : (FinitePlaceCompletion v)ˣ}
    (hx : x ∈ PrincipalUnits₅ v k) : x ^ m ∈ PrincipalUnits₅ v (k - 1) := by
  refine ⟨by simp [hx.1], ?_⟩
  have e : ((x ^ m : (FinitePlaceCompletion v)ˣ) : FinitePlaceCompletion v) - 1 = ((x : FinitePlaceCompletion v) - 1) *
      ((∑ i ∈ Finset.range m, (((x ^ i : (FinitePlaceCompletion v)ˣ) : FinitePlaceCompletion v) - 1)) + (m : FinitePlaceCompletion v)) := by
    rw [Finset.sum_sub_distrib]
    simp only [Units.val_pow_eq_pow_val, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [sub_add_cancel, mul_comm, geom_sum_mul]
  rw [e, map_mul]
  have hs : Valued.v ((∑ i ∈ Finset.range m, (((x ^ i : (FinitePlaceCompletion v)ˣ) : FinitePlaceCompletion v) - 1)) + (m : FinitePlaceCompletion v)) ≤ exp (-1) := by
    refine Valuation.map_add_le _ (Valuation.map_sum_le _ fun i _ => ?_) hm
    exact ((pow_mem hx i).2).trans (exp_le_exp.2 hk)
  calc Valued.v ((x : FinitePlaceCompletion v) - 1) * _ ≤ exp k * exp (-1) := mul_le_mul' hx.2 hs
    _ = exp (k - 1) := by rw [← exp_add]; ring_nf

theorem pow_pow_mem_principalUnits {m : ℕ} (hm : Valued.v (m : FinitePlaceCompletion v) ≤ exp (-1)) {x : (FinitePlaceCompletion v)ˣ} (hx : x ∈ PrincipalUnits₅ v (-1)) (n : ℕ) :
    x ^ (m ^ n) ∈ PrincipalUnits₅ v (-1 - n) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ, pow_mul]
    have := pow_mem_principalUnits_sub_one hm (by omega) ih
    convert this using 2; push_cast; ring

theorem norm_m (p : ℕ) [Fact p.Prime] {m : ℕ} (h : ¬ p ∣ m) : ‖(m : ℚ_[p])‖ = 1 := by
  have h1 : ‖((m : ℤ) : ℤ_[p])‖ = 1 := by
    rcases (PadicInt.norm_le_one ((m : ℤ) : ℤ_[p])).lt_or_eq with h2 | h2
    · exact absurd (Int.natCast_dvd_natCast.1 ((PadicInt.norm_int_lt_one_iff_dvd _).1 h2)) h
    · exact h2
  rw [← PadicInt.padic_norm_e_of_padicInt] at h1
  simpa using h1

end off

theorem unitsOff : UnitsOff := by
  intro K _ _ p _ v hpv f hadd hc x hx
  obtain ⟨m, hmv, hpm⟩ := exists_m p hpv
  have hm := val_m (v := v) hmv
  have f1 : f 1 = 0 := by
    have := hadd 1 1
    rw [one_mul] at this
    simpa using this
  have fpow : ∀ (y : (FinitePlaceCompletion v)ˣ) (k : ℕ), f (y ^ k) = k * f y := by
    intro y k
    induction k with
    | zero => simp [f1]
    | succ k ih => rw [pow_succ, hadd, ih]; push_cast; ring
  have key : ∀ y ∈ PrincipalUnits₅ v (-1), f y = 0 := by
    intro y hy
    by_contra hne
    have hpos : 0 < ‖f y‖ := norm_pos_iff.2 hne
    have hs : f ⁻¹' Metric.ball 0 ‖f y‖ ∈ nhds (1 : (FinitePlaceCompletion v)ˣ) :=
      hc.continuousAt.preimage_mem_nhds (by rw [f1]; exact Metric.ball_mem_nhds 0 hpos)
    obtain ⟨N, hN⟩ := exists_principalUnits_subset hs
    have hmem : y ^ (m ^ (-N).toNat) ∈ PrincipalUnits₅ v N := by
      have h1 := pow_pow_mem_principalUnits hm hy (-N).toNat
      exact ⟨h1.1, h1.2.trans (exp_le_exp.2 (by omega))⟩
    have := hN hmem
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, fpow] at this
    rw [norm_mul, Nat.cast_pow, norm_pow, norm_m p hpm, one_pow, one_mul] at this
    exact lt_irrefl _ this
  obtain ⟨U, hU, hfi, hUV⟩ := exists_isOpen_finiteIndex_inf_units_le (isOpen_principalUnits₃ v (-1))
  have h1 : x ^ U.index ∈ U := Subgroup.pow_index_mem U x
  have h2 : x ^ U.index ∈ CompletionUnits v := pow_mem (mem_completionUnits_iff_valued.2 hx) _
  have := key _ (hUV _ h1 h2)
  rw [fpow] at this
  exact (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero)

end ArtinGaloisProofs.b1_rank2
