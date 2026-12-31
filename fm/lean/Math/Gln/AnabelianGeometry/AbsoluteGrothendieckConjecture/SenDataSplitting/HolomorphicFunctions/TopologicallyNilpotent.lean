import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.HolomorphicFunctions.SumsAndProducts

namespace AbsoluteGrothendieck.W71.Fn
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {io : ℂ_[p] →+* CC} {h : ℕ} {β : (Fin h → ℤ_[p]) → CC} {r c : ℝ} {Ξ : Finset (Fin h → ℤ_[p])}

def fn_Y (β : (Fin h → ℤ_[p]) → CC) (i : Fin h) : PowerSeries CC := es (β (Pi.single i 1)) - 1
def fn_M (β : (Fin h → ℤ_[p]) → CC) (d : Fin h →₀ ℕ) : PowerSeries CC := d.prod fun i e => fn_Y β i ^ e

theorem es_pow_eq_es_natCast_mul (y : CC) (n : ℕ) : es y ^ n = es ((n : CC) * y) := by
  induction n with
  | zero => simp [expSeries_zero₅]
  | succ n ih => rw [pow_succ, ih, ← expSeries_add₅]; push_cast; ring_nf

theorem hasBoundedRep_one (S : fn_Set io β r Ξ) : hasBoundedRep β r Ξ (1 : PowerSeries CC) 1 := by
  have := hasBoundedRep_es S 0
  rwa [(AbsoluteGrothendieck.W71.Ch.pointMap_padicInt_linear S.hβ).1, expSeries_zero₅] at this

theorem hasBoundedRep_generator (S : fn_Set io β r Ξ) (i : Fin h) : hasBoundedRep β r Ξ (fn_Y β i) 1 := by
  have h1 := boundedRepresentation_C_mul S (-1) (hasBoundedRep_one S)
  rw [norm_neg, norm_one, one_mul, mul_one] at h1
  have := hasBoundedRep_add S (hasBoundedRep_es S (Pi.single i 1)) h1
  simpa [fn_Y, sub_eq_add_neg] using this

theorem hasBoundedRep_prod_one (S : fn_Set io β r Ξ) {ι : Type*} (s : Finset ι) (u : ι → PowerSeries CC)
    (h1 : ∀ i ∈ s, hasBoundedRep β r Ξ (u i) 1) : hasBoundedRep β r Ξ (∏ i ∈ s, u i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasBoundedRep_one S
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    simpa using hasBoundedRep_mul S zero_le_one zero_le_one (h1 i (Finset.mem_insert_self i s))
      (ih fun j hj => h1 j (Finset.mem_insert_of_mem hj))

theorem fn_norm_choose (hL : extendsPadicNorm CC p) (l m : ℕ) (h0 : m ≠ 0) (h1 : m ≠ p ^ l) :
    ‖(((p ^ l).choose m : ℕ) : CC)‖ ≤ 1 / 2 := by
  obtain ⟨q, hq⟩ := hp.out.dvd_choose_pow h0 h1
  rw [hq, Nat.cast_mul, norm_mul, norm_prime_of_extendsPadicNorm hL]
  have := norm_natCast_le_one_of_extendsPadicNorm hL q
  have h2 : (p : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hp.out.two_le)
  calc (p : ℝ)⁻¹ * ‖(q : CC)‖ ≤ (p : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left this (by positivity)
    _ ≤ 1 / 2 := by rw [mul_one]; exact h2

theorem exists_pow_boundedRepresentation_half (S : fn_Set io β r Ξ) : ∃ L : ℕ, 0 < L ∧ ∀ i, hasBoundedRep β r Ξ (fn_Y β i ^ L) (1 / 2) := by
  have hl := AbsoluteGrothendieck.W71.Ch.pointMap_padicInt_linear S.hβ
  have hom : 0 < expConvergenceRadius p := padicExpRadius_pos
  set M := ∑ i, ‖β (Pi.single i 1)‖ + 1 with hM
  have hM0 : 0 < M := by positivity
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  obtain ⟨l, hlt⟩ := exists_pow_lt_of_lt_one (show 0 < expConvergenceRadius p / (2 * r * M) by have := S.hr; positivity) hp1
  refine ⟨p ^ l, pow_pos hp.out.pos l, fun i => ?_⟩
  obtain ⟨N', hN'⟩ : ∃ N', p ^ l = N' + 1 := ⟨p ^ l - 1, by have := pow_pos hp.out.pos l; omega⟩
  set t : Fin h → ℤ_[p] := ((p : ℤ_[p]) ^ l) • Pi.single i 1 with ht
  have hbt : β t = (((p ^ l : ℕ)) : CC) * β (Pi.single i 1) := by
    rw [ht, hl.2.2.2]; simp [map_pow]
  have hnp : ‖(((p ^ l : ℕ)) : CC)‖ = ((p : ℝ)⁻¹) ^ l := by
    rw [Nat.cast_pow, norm_pow, norm_prime_of_extendsPadicNorm S.hL]
  have hle : ‖β (Pi.single i 1)‖ ≤ M := by
    rw [hM]
    have := Finset.single_le_sum (f := fun j => ‖β (Pi.single j 1)‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
    linarith
  have hsmall : r * ‖β t‖ ≤ expConvergenceRadius p / 2 := by
    rw [hbt, norm_mul, hnp]
    rw [lt_div_iff₀ (by have := S.hr; positivity)] at hlt
    have h1 : r * (((p : ℝ)⁻¹) ^ l * ‖β (Pi.single i 1)‖) ≤ r * (((p : ℝ)⁻¹) ^ l * M) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity)) S.hr.le
    nlinarith
  have hsm := hasBoundedRep_es_sub_one S t (by linarith)
  have hsm' : hasBoundedRep β r Ξ (es (β t) - 1) (1 / 2) := hasBoundedRep_mono hsm (by
    rw [div_le_iff₀ hom]; linarith)
  have hY1 : fn_Y β i + 1 = es (β (Pi.single i 1)) := by simp [fn_Y]
  have hpow : (fn_Y β i + 1) ^ (p ^ l) = es (β t) := by rw [hY1, es_pow_eq_es_natCast_mul, hbt]
  have key : fn_Y β i ^ (p ^ l) = (es (β t) - 1) + PowerSeries.C (-1) *
      ∑ m ∈ Finset.range N', PowerSeries.C ((((p ^ l).choose (m + 1) : ℕ) : CC)) * fn_Y β i ^ (m + 1) := by
    have e := add_pow (fn_Y β i) 1 (p ^ l)
    rw [hpow, Finset.sum_range_succ, show Finset.range (p ^ l) = Finset.range (N' + 1) by rw [hN'],
      Finset.sum_range_succ'] at e
    simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, map_natCast,
      map_neg, map_one] at e ⊢
    have hs : ∑ m ∈ Finset.range N', (((p ^ l).choose (m + 1) : ℕ) : PowerSeries CC) * fn_Y β i ^ (m + 1) =
        ∑ m ∈ Finset.range N', fn_Y β i ^ (m + 1) * (((p ^ l).choose (m + 1) : ℕ) : PowerSeries CC) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hs, e]; ring
  rw [key]
  refine hasBoundedRep_add S hsm' ?_
  have hsum : hasBoundedRep β r Ξ (∑ m ∈ Finset.range N', PowerSeries.C ((((p ^ l).choose (m + 1) : ℕ) : CC)) *
      fn_Y β i ^ (m + 1)) (1 / 2) := by
    refine hasBoundedRep_sum S _ _ (by norm_num) fun m hm => ?_
    have hm' := Finset.mem_range.mp hm
    have hb := boundedRepresentation_C_mul S ((((p ^ l).choose (m + 1) : ℕ) : CC)) (hasBoundedRep_pow S zero_le_one (hasBoundedRep_generator S i) (m + 1))
    refine hasBoundedRep_mono hb ?_
    rw [one_pow, mul_one]
    exact fn_norm_choose S.hL l (m + 1) (by omega) (by omega)
  have := boundedRepresentation_C_mul S (-1) hsum
  rwa [norm_neg, norm_one, one_mul] at this
end
end AbsoluteGrothendieck.W71.Fn
