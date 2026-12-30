import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.FormalLogarithm.BoundedEvaluation
import Gln.AnabelianGeometry.Foundations.RigidGeometry.FormalLogarithm.SlopeBound
import Gln.AnabelianGeometry.Foundations.RigidGeometry.FormalLogarithm.Coefficients
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ] {P : HeightTwoPeriodRing k ρ f R}
  {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {S : Sv P r} {S' : Sv P r'}

theorem norm_natCast_eq_one_of_not_dvd₆ (u : ℕ) (hu : ¬ l ∣ u) : ‖(u : ℂ_[l])‖ = 1 := by
  have h := PadicComplex.norm_extends' (p := l) (u : ℚ_[l])
  rw [Padic.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hu)] at h
  rw [← h]; congr 1; simp

theorem norm_two_eq_one_of_ne_two₂ (hl : l ≠ 2) : ‖(2 : ℂ_[l])‖ = 1 := by
  have := norm_natCast_eq_one_of_not_dvd₆ (l := l) 2 fun h => hl ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h)
  simpa using this

theorem norm_inv_natCast_succ_le (n : ℕ) : ‖((n + 1 : ℕ) : ℂ_[l])⁻¹‖ ≤ (n + 1 : ℝ) := by
  obtain ⟨e, u, hu, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n + 1 ≠ 0) l (Fact.out : l.Prime).one_lt.ne'
  have hu1 : ‖(u : ℂ_[l])‖ = 1 := norm_natCast_eq_one_of_not_dvd₆ u hu
  have hle : l ^ e ≤ n + 1 := by
    rw [he]; refine Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero ?_)
    rintro rfl; simp at he
  rw [he, norm_inv, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, norm_prime_padicComplex₁₅, hu1, mul_one, inv_pow, inv_inv]
  exact_mod_cast hle

theorem bundledCover_splitting_padic_condition (h3 : L3) (S' : Sv P r') : S'.C.toCe.IsScaledPrimeInvertible l := by
  have hL3 := h3 r' (IntegerSubring₃ k) ℂ_[l] S'.K S'.D S'.C
  refine ⟨Fact.out, ⟨S'.C.c (l : ℂ_[l])⁻¹, (hL3.2.1 _ 1).1, (hL3.2.1 _ 1).2.1, ?_⟩, fun x => ?_⟩
  · rw [show (l : S'.K) = S'.C.c (l : ℂ_[l]) by simp, ← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero), map_one]
  · rw [norm_prime_mul_cover, div_eq_inv_mul]

theorem norm_point_y_coeff_zero_eq_one (T : Tm E S S') (j : Fin (r + 1)) : ‖S.C.co (T.p 1).2 j 0‖ = 1 := by
  obtain ⟨w, hwB, hw, hw1⟩ := T.sh.2.2.2.2.1
  have e0 := congrArg (fun u => S.C.co u j ((0 : ℕ) : ℤ)) hw
  rw [coeff_mul_eq_sum_antidiagonal T.sh.2.2.2.2.2.1 hwB j 0, co_one_apply_eq_ite] at e0
  simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, Nat.cast_zero, ↓reduceIte] at e0
  have h1 := (norm_co_le_norm S.C.toLr _ j 0).trans (T.on 1).2.1.1
  have h2 := (norm_co_le_norm S.C.toLr w j 0).trans hw1
  have h3 := congrArg norm e0
  rw [norm_mul, norm_one] at h3
  nlinarith [norm_nonneg (S.C.co (T.p 1).2 j 0), norm_nonneg (S.C.co w j 0)]

def DiscRestrictionSeries (x : S.K) (j : Fin (r + 1)) : PowerSeries ℂ_[l] := PowerSeries.mk fun n => S.C.co x j n

theorem map_discRestrictionSeries (S' : Sv P r') (x : S.K) (j : Fin (r + 1)) :
    PowerSeries.map S'.C.c (DiscRestrictionSeries x j) = DiscPowerSeries₂ S' x j := by
  ext n; simp [DiscRestrictionSeries, DiscPowerSeries₂, PowerSeries.coeff_map]

theorem isUnitBounded_discRestrictionSeries {x : S.K} (hx : ‖x‖ ≤ 1) (j : Fin (r + 1)) : IsUnitBounded (DiscRestrictionSeries x j) := fun n => by
  rw [DiscRestrictionSeries, PowerSeries.coeff_mk]; exact (norm_co_le_norm S.C.toLr x j n).trans hx

theorem constantCoeff_discRestrictionSeries (x : S.K) (j : Fin (r + 1)) : PowerSeries.constantCoeff (DiscRestrictionSeries x j) = S.C.co x j 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [DiscRestrictionSeries]

theorem eval_discRestrictionSeries (x : S.K) (j : Fin (r + 1)) (z : ℂ_[l]) : PowerSeriesValue₂ (DiscRestrictionSeries x j) z = S.C.ev x j z := by
  simp [PowerSeriesValue₂, Lr.ev, DiscRestrictionSeries]

theorem ringInverse_powerSeries_C {A : Type} [CommRing A] (u : A) : Ring.inverse (PowerSeries.C u) = PowerSeries.C (Ring.inverse u) := by
  by_cases hu : IsUnit u
  · exact ringInverse_eq_right_inv (by rw [← map_mul, Ring.mul_inverse_cancel u hu, map_one])
  · have : ¬ IsUnit (PowerSeries.C u) := by rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_C]; exact hu
    rw [Ring.inverse_non_unit _ this, Ring.inverse_non_unit _ hu, map_zero]

def ChordDenominatorSeries (T : Tm E S S') (j : Fin (r + 1)) : PowerSeries ℂ_[l] :=
  DiscRestrictionSeries (T.p 1).2 j + PowerSeries.C (S.C.ev (T.p 1).2 j 0)

def ChordQuotientSeries (T : Tm E S S') (j : Fin (r + 1)) : PowerSeries ℂ_[l] :=
  (DiscRestrictionSeries (T.p 1).1 j - PowerSeries.C (S.C.ev (T.p 1).1 j 0)) * (ChordDenominatorSeries T j)⁻¹

def CentreSlopeFunction (T : Tm E S S') (j : Fin (r + 1)) : S'.K :=
  (T.y + S'.C.c (S.C.ev (T.p 1).2 j 0)) * Ring.inverse (T.x - S'.C.c (S.C.ev (T.p 1).1 j 0))

theorem constantCoeff_chordDenominatorSeries_ne_zero (T : Tm E S S') (j : Fin (r + 1)) : PowerSeries.constantCoeff (ChordDenominatorSeries T j) ≠ 0 ∧
    ‖(PowerSeries.constantCoeff (ChordDenominatorSeries T j))⁻¹‖ ≤ 1 := by
  have h : PowerSeries.constantCoeff (ChordDenominatorSeries T j) = 2 * S.C.co (T.p 1).2 j 0 := by
    rw [ChordDenominatorSeries, map_add, constantCoeff_discRestrictionSeries, PowerSeries.constantCoeff_C, cover_eval_zero_eq_coeff_zero]; ring
  have hn : ‖2 * S.C.co (T.p 1).2 j 0‖ = 1 := by rw [norm_mul, norm_two_eq_one_of_ne_two₂ E.ok.1, norm_point_y_coeff_zero_eq_one, one_mul]
  rw [h]
  exact ⟨fun h0 => by rw [h0, norm_zero] at hn; exact zero_ne_one hn, by rw [norm_inv, hn, inv_one]⟩

theorem norm_point_eval_zero_le_one (T : Tm E S S') (j : Fin (r + 1)) (i : Fin 2) :
    ‖S.C.ev (if i = 0 then (T.p 1).1 else (T.p 1).2) j 0‖ ≤ 1 := by
  rw [cover_eval_zero_eq_coeff_zero]
  refine (norm_co_le_norm S.C.toLr _ j 0).trans ?_
  split_ifs
  · exact (T.on 1).1.1
  · exact (T.on 1).2.1.1

theorem isUnitBounded_chordDenominatorSeries (T : Tm E S S') (j : Fin (r + 1)) : IsUnitBounded (ChordDenominatorSeries T j) :=
  isUnitBounded_add (isUnitBounded_discRestrictionSeries (T.on 1).2.1.1 j) (isUnitBounded_C (by simpa using norm_point_eval_zero_le_one T j 1))

theorem isUnitBounded_chord_numerator (T : Tm E S S') (j : Fin (r + 1)) :
    IsUnitBounded (DiscRestrictionSeries (T.p 1).1 j - PowerSeries.C (S.C.ev (T.p 1).1 j 0)) :=
  isUnitBounded_sub (isUnitBounded_discRestrictionSeries (T.on 1).1.1 j) (isUnitBounded_C (by simpa using norm_point_eval_zero_le_one T j 0))

theorem isUnitBounded_chordQuotientSeries (T : Tm E S S') (j : Fin (r + 1)) :
    IsUnitBounded (ChordQuotientSeries T j) ∧ PowerSeries.constantCoeff (ChordQuotientSeries T j) = 0 := by
  refine ⟨isUnitBounded_mul (isUnitBounded_chord_numerator T j) (isUnitBounded_inv (isUnitBounded_chordDenominatorSeries T j) (constantCoeff_chordDenominatorSeries_ne_zero T j).2), ?_⟩
  rw [ChordQuotientSeries, map_mul PowerSeries.constantCoeff, map_sub PowerSeries.constantCoeff, constantCoeff_discRestrictionSeries,
    PowerSeries.constantCoeff_C, cover_eval_zero_eq_coeff_zero, sub_self, zero_mul]

theorem eval_chordQuotientSeries (T : Tm E S S') (j : Fin (r + 1)) {z : ℂ_[l]} (hz : ‖z‖ < 1) : PowerSeriesValue₂ (ChordQuotientSeries T j) z =
    (S.C.ev (T.p 1).1 j z - S.C.ev (T.p 1).1 j 0) / (S.C.ev (T.p 1).2 j z + S.C.ev (T.p 1).2 j 0) := by
  have hD := constantCoeff_chordDenominatorSeries_ne_zero T j
  have hDb := isUnitBounded_chordDenominatorSeries T j
  have hDib := isUnitBounded_inv hDb hD.2
  have hev1 : PowerSeriesValue₂ (ChordDenominatorSeries T j) z * PowerSeriesValue₂ (ChordDenominatorSeries T j)⁻¹ z = 1 := by
    rw [← powerSeriesValue_mul hDb hDib hz, PowerSeries.mul_inv_cancel _ hD.1, ← map_one PowerSeries.C, powerSeriesValue_C]
  have hevD : PowerSeriesValue₂ (ChordDenominatorSeries T j) z = S.C.ev (T.p 1).2 j z + S.C.ev (T.p 1).2 j 0 := by
    rw [ChordDenominatorSeries, powerSeriesValue_add (isUnitBounded_discRestrictionSeries (T.on 1).2.1.1 j)
      (isUnitBounded_C (by simpa using norm_point_eval_zero_le_one T j 1)) hz, eval_discRestrictionSeries, powerSeriesValue_C]
  rw [ChordQuotientSeries, powerSeriesValue_mul (isUnitBounded_chord_numerator T j) hDib hz, powerSeriesValue_sub (isUnitBounded_discRestrictionSeries (T.on 1).1.1 j)
    (isUnitBounded_C (by simpa using norm_point_eval_zero_le_one T j 0)) hz, eval_discRestrictionSeries, powerSeriesValue_C,
    eq_inv_of_mul_eq_one_right hev1, hevD, div_eq_mul_inv]

theorem chordPowerSeries_eq_one_sub (T : Tm E S S') (j : Fin (r + 1)) :
    ChordPowerSeries T j = 1 - PowerSeries.map S'.C.c (ChordQuotientSeries T j) * PowerSeries.C (CentreSlopeFunction T j) := by
  have hD := constantCoeff_chordDenominatorSeries_ne_zero T j
  have hmD : PowerSeries.map S'.C.c (ChordDenominatorSeries T j)⁻¹ =
      Ring.inverse (DiscPowerSeries₂ S' (T.p 1).2 j + PowerSeries.C (S'.C.c (S.C.ev (T.p 1).2 j 0))) := by
    refine (ringInverse_eq_right_inv ?_).symm
    rw [← map_discRestrictionSeries, ← PowerSeries.map_C, ← map_add (PowerSeries.map S'.C.c),
      show DiscRestrictionSeries (T.p 1).2 j + PowerSeries.C (S.C.ev (T.p 1).2 j 0) = ChordDenominatorSeries T j from rfl,
      ← map_mul (PowerSeries.map S'.C.c), PowerSeries.mul_inv_cancel _ hD.1, map_one]
  rw [ChordPowerSeries, ChordQuotientSeries, CentreSlopeFunction, map_mul (PowerSeries.map S'.C.c), hmD, map_sub (PowerSeries.map S'.C.c),
    map_discRestrictionSeries, PowerSeries.map_C, map_mul PowerSeries.C, ← ringInverse_powerSeries_C, map_sub PowerSeries.C, map_add PowerSeries.C]
  ring

theorem chordFormalLogarithmCoeff_eq_sum (T : Tm E S S') (j : Fin (r + 1)) (N : ℕ) : ChordFormalLogarithmCoeff T j N =
    ∑ m ∈ Finset.range N, -S'.C.c ((m + 1 : ℕ) : ℂ_[l])⁻¹ *
      (S'.C.c (PowerSeries.coeff N (ChordQuotientSeries T j ^ (m + 1))) * CentreSlopeFunction T j ^ (m + 1)) := by
  cases N with
  | zero => simp [ChordFormalLogarithmCoeff]
  | succ n =>
    have hP : PowerSeries.constantCoeff (PowerSeries.map S'.C.c (ChordQuotientSeries T j) * PowerSeries.C (CentreSlopeFunction T j)) = 0 := by
      rw [map_mul PowerSeries.constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, (isUnitBounded_chordQuotientSeries T j).2, map_zero, zero_mul]
    simp only [ChordFormalLogarithmCoeff]
    rw [chordPowerSeries_eq_one_sub, formal_logarithm_one_sub_coeff S'.C.c _ hP n]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_pow, ← map_pow, ← map_pow, PowerSeries.coeff_mul_C, PowerSeries.coeff_map]

theorem coeff_chordQuotientSeries_pow_eq_zero (T : Tm E S S') (j : Fin (r + 1)) {N m : ℕ} (h : N ≤ m) :
    PowerSeries.coeff N (ChordQuotientSeries T j ^ (m + 1)) = 0 := by
  have hX : PowerSeries.X ∣ ChordQuotientSeries T j := PowerSeries.X_dvd_iff.mpr (isUnitBounded_chordQuotientSeries T j).2
  exact (PowerSeries.X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hX (m + 1))) N (by omega)
end
end PadicSections.G.LocalCurveModels
