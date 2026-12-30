import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.SmallCharacters.PowersNearOne
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.SmallCharacters.Logarithm

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.SmallCharacters

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.ComponentTranslation Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]

open Classical in
def padicPowerFun (ι : ℤ_[p] →+* Cp) (y L : Cp) (K : ℕ) (x : ℚ_[p]) : Cp :=
  if h : ∃ r : ℤ, ‖x - r‖ ≤ (p : ℝ) ^ (-(K : ℤ)) then
    y ^ h.choose * normedFieldExpSeries (unitBallEmbeddingExtend ι ((x - h.choose) / (p : ℚ_[p]) ^ K) * L)
  else 1

theorem div_norm {x : ℚ_[p]} {K : ℕ} (hx : ‖x‖ ≤ (p : ℝ) ^ (-(K : ℤ))) :
    ‖x / (p : ℚ_[p]) ^ K‖ ≤ 1 := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  rw [norm_div, Padic.norm_p_pow, div_le_one (zpow_pos hp0 _)]
  exact hx

theorem exists_int_norm_sub_le_prime_zpow_neg (K : ℕ) {x : ℚ_[p]} (hx : ‖x‖ ≤ 1) :
    ∃ r : ℤ, ‖x - r‖ ≤ (p : ℝ) ^ (-(K : ℤ)) := by
  let z : ℤ_[p] := ⟨x, hx⟩
  refine ⟨(z.appr K : ℤ), ?_⟩
  have h := (PadicInt.norm_le_pow_iff_mem_span_pow _ K).2 (PadicInt.appr_spec K z)
  rw [PadicInt.norm_def] at h
  have e : ((z - (z.appr K : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) = x - (((z.appr K : ℕ) : ℤ) : ℚ_[p]) := by
    rw [PadicInt.coe_sub, PadicInt.coe_natCast, Int.cast_natCast]
  rwa [e] at h

theorem unitBallEmbeddingExtend_mul_le (ι : ℤ_[p] →+* Cp) (hι : Continuous ι) (x : ℚ_[p]) {L : Cp}
    (hL : ‖L‖ ≤ invPrimeCubeRadius p) : ‖unitBallEmbeddingExtend ι x * L‖ ≤ invPrimeCubeRadius p := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (unitBallEmbeddingExtend_norm ι hι x)).trans hL

theorem padicPowerFun_eq (hpC : ‖(p : Cp)‖ = (p : ℝ)⁻¹) (ι : ℤ_[p] →+* Cp) (hι : Continuous ι)
    {y L : Cp} {K : ℕ} (hy : y ≠ 0) (hL : ‖L‖ ≤ invPrimeCubeRadius p) (hLw : normedFieldExpSeries L = y ^ (p ^ K))
    {x : ℚ_[p]} (r0 : ℤ) (hr : ‖x - r0‖ ≤ (p : ℝ) ^ (-(K : ℤ))) :
    padicPowerFun ι y L K x = y ^ r0 * normedFieldExpSeries (unitBallEmbeddingExtend ι ((x - r0) / (p : ℚ_[p]) ^ K) * L) := by
  have hex : ∃ r : ℤ, ‖x - r‖ ≤ (p : ℝ) ^ (-(K : ℤ)) := ⟨r0, hr⟩
  unfold padicPowerFun
  rw [dif_pos hex]
  have hr' := hex.choose_spec
  set r' := hex.choose with hr'd
  have hd : ‖((r0 - r' : ℤ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(K : ℤ)) := by
    have e : ((r0 - r' : ℤ) : ℚ_[p]) = (x - r') + -(x - r0) := by push_cast; ring
    rw [e]
    refine (Padic.nonarchimedean _ _).trans (max_le hr' ?_)
    rwa [norm_neg]
  obtain ⟨s, hs⟩ := (Padic.norm_int_le_pow_iff_dvd _ _).1 hd
  have hpK : (p : ℚ_[p]) ^ K ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hsq : ((r0 : ℚ_[p]) - r') = (p : ℚ_[p]) ^ K * s := by exact_mod_cast hs
  have hq : (x - r') / (p : ℚ_[p]) ^ K = (x - r0) / (p : ℚ_[p]) ^ K + (s : ℚ_[p]) := by
    rw [← sub_eq_iff_eq_add', ← sub_div, show (x - r') - (x - r0) = (r0 : ℚ_[p]) - r' by ring, hsq,
      mul_div_cancel_left₀ _ hpK]
  have hA : ‖(x - r0) / (p : ℚ_[p]) ^ K‖ ≤ 1 := div_norm hr
  have hs1 : ‖(s : ℚ_[p])‖ ≤ 1 := Padic.norm_int_le_one s
  rw [hq, unitBallEmbeddingExtend_add ι hA hs1, unitBallEmbeddingExtend_int, add_mul]
  set A := unitBallEmbeddingExtend ι ((x - r0) / (p : ℚ_[p]) ^ K) with hAd
  have hAL : ‖A * L‖ ≤ invPrimeCubeRadius p := unitBallEmbeddingExtend_mul_le ι hι _ hL
  have hsL : ‖(s : Cp) * L‖ ≤ invPrimeCubeRadius p := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one Cp s)).trans hL
  rw [normedFieldExpSeries_add hpC (norm_lt_expConvergenceRadius_of_le hAL) (norm_lt_expConvergenceRadius_of_le hsL), normedFieldExpSeries_intCast_mul hpC hL, hLw]
  have he : r' + ((p ^ K : ℕ) : ℤ) * s = r0 := by push_cast; linarith
  calc y ^ r' * (normedFieldExpSeries (A * L) * (y ^ p ^ K) ^ s)
      = (y ^ r' * (y ^ p ^ K) ^ s) * normedFieldExpSeries (A * L) := by ring
    _ = y ^ r0 * normedFieldExpSeries (A * L) := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hy, he]

theorem padicPowerFun_mul (hpC : ‖(p : Cp)‖ = (p : ℝ)⁻¹) (ι : ℤ_[p] →+* Cp) (hι : Continuous ι)
    {y L : Cp} {K : ℕ} (hy : y ≠ 0) (hL : ‖L‖ ≤ invPrimeCubeRadius p) (hLw : normedFieldExpSeries L = y ^ (p ^ K))
    {x x' : ℚ_[p]} (hx : ‖x‖ ≤ 1) (hx' : ‖x'‖ ≤ 1) :
    padicPowerFun ι y L K (x + x') = padicPowerFun ι y L K x * padicPowerFun ι y L K x' := by
  obtain ⟨r, hr⟩ := exists_int_norm_sub_le_prime_zpow_neg K hx
  obtain ⟨r', hr'⟩ := exists_int_norm_sub_le_prime_zpow_neg K hx'
  have hrr : ‖(x + x') - ((r + r' : ℤ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(K : ℤ)) := by
    rw [show (x + x') - ((r + r' : ℤ) : ℚ_[p]) = (x - r) + (x' - r') by push_cast; ring]
    exact (Padic.nonarchimedean _ _).trans (max_le hr hr')
  rw [padicPowerFun_eq hpC ι hι hy hL hLw (r + r') hrr, padicPowerFun_eq hpC ι hι hy hL hLw r hr,
    padicPowerFun_eq hpC ι hι hy hL hLw r' hr']
  rw [show ((x + x') - ((r + r' : ℤ) : ℚ_[p])) / (p : ℚ_[p]) ^ K =
    (x - r) / (p : ℚ_[p]) ^ K + (x' - r') / (p : ℚ_[p]) ^ K by push_cast; ring]
  rw [unitBallEmbeddingExtend_add ι (div_norm hr) (div_norm hr'), add_mul,
    normedFieldExpSeries_add hpC (norm_lt_expConvergenceRadius_of_le (unitBallEmbeddingExtend_mul_le ι hι _ hL))
      (norm_lt_expConvergenceRadius_of_le (unitBallEmbeddingExtend_mul_le ι hι _ hL)), zpow_add₀ hy]
  ring

theorem unitBallEmbeddingExtend_zero (ι : ℤ_[p] →+* Cp) : unitBallEmbeddingExtend ι (0 : ℚ_[p]) = 0 := by
  simpa using unitBallEmbeddingExtend_int ι 0

theorem padicPowerFun_int (hpC : ‖(p : Cp)‖ = (p : ℝ)⁻¹) (ι : ℤ_[p] →+* Cp) (hι : Continuous ι)
    {y L : Cp} {K : ℕ} (hy : y ≠ 0) (hL : ‖L‖ ≤ invPrimeCubeRadius p) (hLw : normedFieldExpSeries L = y ^ (p ^ K))
    (m : ℤ) : padicPowerFun ι y L K (m : ℚ_[p]) = y ^ m := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  rw [padicPowerFun_eq hpC ι hι hy hL hLw m (by rw [sub_self, norm_zero]; exact (zpow_pos hp0 _).le),
    sub_self, zero_div, unitBallEmbeddingExtend_zero, zero_mul, normedFieldExpSeries_zero, mul_one]

theorem padicPowerFun_small (hpC : ‖(p : Cp)‖ = (p : ℝ)⁻¹) (ι : ℤ_[p] →+* Cp) (hι : Continuous ι)
    {y L : Cp} {K : ℕ} (hy : y ≠ 0) (hL : ‖L‖ ≤ invPrimeCubeRadius p) (hLw : normedFieldExpSeries L = y ^ (p ^ K))
    {x : ℚ_[p]} (hx : ‖x‖ ≤ (p : ℝ) ^ (-(K : ℤ))) :
    padicPowerFun ι y L K x = normedFieldExpSeries (unitBallEmbeddingExtend ι (x / (p : ℚ_[p]) ^ K) * L) := by
  rw [padicPowerFun_eq hpC ι hι hy hL hLw 0 (by rwa [Int.cast_zero, sub_zero]), zpow_zero, one_mul,
    Int.cast_zero, sub_zero]

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.SmallCharacters
