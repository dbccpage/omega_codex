import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.Defs
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.LaurentUnitCriterion
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem ultrametric_norm_add_le_of_le₁₁ {K : Type} [NormedCommRing K] [IsUltrametricDist K] {a b : K} {c : ℝ}
    (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ c) : ‖a + b‖ ≤ c :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)

theorem ultrametric_norm_sub_le_of_le₈ {K : Type} [NormedCommRing K] [IsUltrametricDist K] {a b : K} {c : ℝ}
    (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ c) : ‖a - b‖ ≤ c := by
  rw [sub_eq_add_neg]; exact ultrametric_norm_add_le_of_le₁₁ ha (by rwa [norm_neg])

theorem norm_mul_le_of_le_one_of_le₄ {K : Type} [NormedCommRing K] {a b : K} {c : ℝ}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ c) : ‖a * b‖ ≤ c :=
  (norm_mul_le _ _).trans (by nlinarith [norm_nonneg a, norm_nonneg b])

theorem ringInverse_eq_of_mul_eq_one₃ {R : Type} [CommRing R] {x v : R} (h : x * v = 1) : Ring.inverse x = v := by
  have hu : IsUnit x := ⟨⟨x, v, h, by rw [mul_comm]; exact h⟩, rfl⟩
  calc Ring.inverse x = Ring.inverse x * (x * v) := by rw [h, mul_one]
    _ = v := by rw [← mul_assoc, Ring.inverse_mul_cancel x hu, one_mul]

theorem norm_laurent_const_le {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K) (s : S) :
    ‖L.c s‖ ≤ ‖s‖ := by
  refine (L.nr (L.c s) ‖s‖ (norm_nonneg _)).2 fun j i => ?_
  rw [L.cs]
  split_ifs <;> simp

theorem isCompleteUltrametricRing_of_ce {K : Type} [NormedCommRing K] (C : Ce K) : IsCompleteUltrametricRing K := ⟨C.um.1, C.um.2.1, C.um.2.2.1⟩

theorem norm_two_padicComplex_eq_one {l : ℕ} [Fact l.Prime] (hl : l ≠ 2) : ‖(2 : ℂ_[l])‖ = 1 := by
  have h := PadicComplex.norm_extends' (p := l) ((2 : ℕ) : ℚ_[l])
  have h2 : ‖((2 : ℕ) : ℚ_[l])‖ = 1 := by
    rw [Padic.norm_natCast_eq_one_iff]
    exact (Nat.coprime_primes (Fact.out) Nat.prime_two).2 hl
  have h3 : ((((2 : ℕ) : ℚ_[l])) : ℂ_[l]) = 2 := by
    have := PadicComplex.coe_natCast (p := l) 2
    simp only [Nat.cast_ofNat] at this ⊢
    rw [map_ofNat]
    exact this
  rw [h3, h2] at h
  exact h

theorem sub_mul_chord_curve_defect_eq_zero {R : Type} [CommRing R] (x1 y1 x2 y2 m la xc : R)
    (e1 : y1 ^ 2 = x1 * (x1 - 1) * (x1 - la)) (e2 : y2 ^ 2 = x2 * (x2 - 1) * (x2 - la))
    (hm : m * (x1 - x2) = y1 - y2) (hxc : xc = m ^ 2 + 1 + la - x1 - x2) :
    (x1 - x2) * ((-(m * (xc - x2) + y2)) ^ 2 - xc * (xc - 1) * (xc - la)) = 0 := by
  subst hxc
  linear_combination (m ^ 2 + 1 + la - x1 - x2 - x2) * e1
    + (m ^ 2 + 1 + la - x1 - x2 - x2) * (m * (x1 - x2) + y1 + y2) * hm
    - (m ^ 2 + 1 + la - x1 - x2 - x1) * e2

section D
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ]
  {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {S : Sv P r} {S' : Sv P r'}
  (T : Tm E S S')

theorem heightTwoPeriodRing_radius_nonneg (P : HeightTwoPeriodRing k ρ f R) : 0 ≤ ρ :=
  le_trans (by positivity) P.ul.2.2.1

theorem norm_le_radius_of_lt_one (P : HeightTwoPeriodRing k ρ f R) {c : ℂ_[l]} (hc : c ∈ k.1) (h : ‖c‖ < 1) : ‖c‖ ≤ ρ :=
  (P.cs ⟨c, hc⟩).2.2.2.1 h

theorem norm_chord_slope_le_one : ‖T.m‖ ≤ 1 := by
  haveI := S.C.um.1
  obtain ⟨z, -, hz, hzn⟩ := T.ch.1
  have : T.m = ((T.p 1).2 - (T.p 2).2) * z := by
    rw [← T.ch.2.1]
    linear_combination (-T.m) * hz
  rw [this]
  refine (norm_mul_le _ _).trans ?_
  have h1 : ‖(T.p 1).2 - (T.p 2).2‖ ≤ 1 := ultrametric_norm_sub_le_of_le₈ (T.on 1).2.1.1 (T.on 2).2.1.1
  nlinarith [norm_nonneg ((T.p 1).2 - (T.p 2).2), norm_nonneg z]

theorem norm_chordSumX_sub_le_radius : ‖ChordSumX T - (T.p 0).1‖ ≤ ρ := T.ch.2.2.1

theorem norm_chordSumY_sub_le_radius : ‖ChordSumY T - (T.p 0).2‖ ≤ ρ := by
  haveI := S.C.um.1
  have e : ChordSumY T - (T.p 0).2 = -(T.m * ((T.p 0).1 - (T.p 2).1) + (T.p 2).2 + (T.p 0).2) -
      T.m * (ChordSumX T - (T.p 0).1) := by
    unfold ChordSumY; ring
  rw [e]
  exact ultrametric_norm_sub_le_of_le₈ (by rw [norm_neg]; exact T.ch.2.2.2) (norm_mul_le_of_le_one_of_le₄ (norm_chord_slope_le_one T) (norm_chordSumX_sub_le_radius T))

theorem chordSum_on_curve : ChordSumY T ^ 2 = ChordSumX T * (ChordSumX T - 1) * (ChordSumX T - S.C.c E.la.1) := by
  obtain ⟨z, -, hz, -⟩ := T.ch.1
  have h := sub_mul_chord_curve_defect_eq_zero (T.p 1).1 (T.p 1).2 (T.p 2).1 (T.p 2).2 T.m (S.C.c E.la.1) (ChordSumX T)
    (T.on 1).2.2.1 (T.on 2).2.2.1 T.ch.2.1 rfl
  have h2 : ChordSumY T = -(T.m * (ChordSumX T - (T.p 2).1) + (T.p 2).2) := rfl
  rw [h2]
  have h3 := congrArg (· * z) h
  simp only [zero_mul] at h3
  linear_combination h3 - ((-(T.m * (ChordSumX T - (T.p 2).1) + (T.p 2).2)) ^ 2 -
    ChordSumX T * (ChordSumX T - 1) * (ChordSumX T - S.C.c E.la.1)) * hz

theorem exists_inverse_add_yc_norm_le_one : ∃ v, ((T.p 0).2 + ChordSumY T) * v = 1 ∧ ‖v‖ ≤ 1 := by
  haveI := S.C.um.1
  have hl : l ≠ 2 := E.ok.1
  obtain ⟨y0i, -, hy0, hy0n⟩ := (T.on 0).2.2.2.1
  set z : S.K := S.C.c (2⁻¹) * y0i
  have hz : ‖z‖ ≤ 1 := by
    refine norm_mul_le_of_le_one_of_le₄ ((norm_laurent_const_le S.C.toLr _).trans ?_) hy0n
    rw [norm_inv, norm_two_padicComplex_eq_one hl, inv_one]
  have h2 : (2 : S.K) * S.C.c (2⁻¹) = 1 := by
    rw [← map_ofNat S.C.c 2, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]
  set t := (ChordSumY T - (T.p 0).2) * z
  have ht : ‖t‖ < 1 := lt_of_le_of_lt (by
    have := norm_chordSumY_sub_le_radius T
    exact (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (ChordSumY T - (T.p 0).2), norm_nonneg z]))
    P.ul.2.2.2.1
  obtain ⟨w, hw, hwn⟩ := exists_inv_one_add_norm_le_one (isCompleteUltrametricRing_of_ce S.C.toCe) t ht
  refine ⟨z * w, ?_, norm_mul_le_of_le_one_of_le₄ hz hwn⟩
  have e : ((T.p 0).2 + ChordSumY T) * z = 1 + t := by
    simp only [t, z]
    linear_combination 2 * S.C.c 2⁻¹ * hy0 + h2
  rw [← mul_assoc, e, hw]

theorem norm_chordShiftCoeff_le_radius : ‖ChordShiftCoeff T‖ ≤ ρ := by
  haveI := S.C.um.1
  obtain ⟨v, hv, hvn⟩ := exists_inverse_add_yc_norm_le_one T
  unfold ChordShiftCoeff
  rw [ringInverse_eq_of_mul_eq_one₃ hv, mul_comm]
  refine norm_mul_le_of_le_one_of_le₄ hvn ?_
  rw [norm_neg, norm_sub_rev]
  exact norm_chordSumX_sub_le_radius T
end D

end PadicSections.G.LocalCurveModels
