import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.ConstantCoefficients
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.CoordinateDifferenceUnit
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.ChordFactorization
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.Part01
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem coeff_const_mul_chord {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K) (s : S) (Z : K)
    (j : Fin (r + 1)) (i : ℤ) : L.co (L.c s * Z) j i = s * L.co Z j i := by
  have h2 : HasSum (fun i' => L.co (L.c s) j i' * L.co Z j (i - i')) (s * L.co Z j i) := by
    have := hasSum_single (f := fun i' => L.co (L.c s) j i' * L.co Z j (i - i')) 0
      (fun i' hi' => by show L.co (L.c s) j i' * L.co Z j (i - i') = 0; rw [L.cs, if_neg hi', zero_mul])
    simpa [L.cs] using this
  exact (L.mu (L.c s) Z j i).unique h2

theorem mem_field_of_mem_integerSubring {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {c : ℂ_[l]} (hc : c ∈ IntegerSubring₃ k) : c ∈ k.1 :=
  (Subring.closure_le (t := k.1.toSubfield.toSubring)).2 (fun x hx => hx.1) hc

section D
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ]
  {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {S : Sv P r} {S' : Sv P r'}
  (T : Tm E S S') (W : DoubleSeries S S')

def RationalDoubleSeriesSubring : Subring W.K := CoeffSubringSeries W.C (RationalSeriesSubring S) (isClosed_rationalSeriesSubring S)

theorem point_mem_rationalSeriesSubring (i : Fin 3) : (T.p i).1 ∈ RationalSeriesSubring S ∧ (T.p i).2 ∈ RationalSeriesSubring S :=
  ⟨(T.on i).1.2, (T.on i).2.1.2⟩

theorem inv_mem_rationalSeriesSubring {s v : S.K} (hs : s ∈ RationalSeriesSubring S) (hsn : ‖s‖ ≤ 1) (hv : s * v = 1) (hvn : ‖v‖ ≤ 1) :
    v ∈ RationalSeriesSubring S := inverse_mem_Ph S hs hsn hv hvn

theorem slope_mem_rationalSeriesSubring : T.m ∈ RationalSeriesSubring S := by
  haveI := S.C.um.1
  obtain ⟨z, -, hz, hzn⟩ := T.ch.1
  have hz' : z ∈ RationalSeriesSubring S := inv_mem_rationalSeriesSubring (Subring.sub_mem _ (point_mem_rationalSeriesSubring T 1).1 (point_mem_rationalSeriesSubring T 2).1)
    (ultrametric_norm_sub_le_of_le₈ (T.on 1).1.1 (T.on 2).1.1) hz hzn
  have : T.m = ((T.p 1).2 - (T.p 2).2) * z := by
    rw [← T.ch.2.1]; linear_combination (-T.m) * hz
  rw [this]
  exact Subring.mul_mem _ (Subring.sub_mem _ (point_mem_rationalSeriesSubring T 1).2 (point_mem_rationalSeriesSubring T 2).2) hz'

theorem legendre_parameter_mem_rationalSeriesSubring : S.C.c E.la.1 ∈ RationalSeriesSubring S := const_mem_rationalSeriesSubring S (mem_field_of_mem_integerSubring E.la.2)

theorem chordSumX_mem_rationalSeriesSubring : ChordSumX T ∈ RationalSeriesSubring S := by
  unfold ChordSumX
  have hm := slope_mem_rationalSeriesSubring T
  exact Subring.sub_mem _ (Subring.sub_mem _ (Subring.add_mem _ (Subring.add_mem _ (Subring.pow_mem _ hm 2)
    (Subring.one_mem _)) (legendre_parameter_mem_rationalSeriesSubring (E := E))) (point_mem_rationalSeriesSubring T 1).1) (point_mem_rationalSeriesSubring T 2).1

theorem chordSumY_mem_rationalSeriesSubring : ChordSumY T ∈ RationalSeriesSubring S := by
  unfold ChordSumY
  exact Subring.neg_mem _ (Subring.add_mem _ (Subring.mul_mem _ (slope_mem_rationalSeriesSubring T)
    (Subring.sub_mem _ (chordSumX_mem_rationalSeriesSubring T) (point_mem_rationalSeriesSubring T 2).1)) (point_mem_rationalSeriesSubring T 2).2)

theorem const_mem_rationalDoubleSeriesSubring {s : S.K} (hs : s ∈ RationalSeriesSubring S) : W.C.c s ∈ RationalDoubleSeriesSubring W := fun j n => by
  show W.C.co (W.C.c s) j n ∈ RationalSeriesSubring S
  rw [W.C.cs]; split_ifs
  · exact hs
  · exact Subring.zero_mem _

theorem psi_mem_rationalDoubleSeriesSubring {z : S'.K} (hz : ∀ j n, S'.C.co z j n ∈ k.1) : W.ψ z ∈ RationalDoubleSeriesSubring W := fun j n => by
  show W.C.co (W.ψ z) j n ∈ RationalSeriesSubring S
  rw [coeff_psi_eq_const_coeff]
  exact const_mem_rationalSeriesSubring S (hz j n)

theorem psi_x_mem_rationalDoubleSeriesSubring : W.ψ T.x ∈ RationalDoubleSeriesSubring W := psi_mem_rationalDoubleSeriesSubring W fun j n => ((T.sh.1.2.2.2.2.2 j).1 n).1
theorem psi_y_mem_rationalDoubleSeriesSubring : W.ψ T.y ∈ RationalDoubleSeriesSubring W := psi_mem_rationalDoubleSeriesSubring W fun j n => ((T.sh.1.2.2.2.2.2 j).1 n).2.1

theorem psi_x_sub_const_leading_coeff_bounds (s : S.K) (hsP : s ∈ RationalSeriesSubring S) (hs : ‖s‖ ≤ 1)
    (hs0 : ∀ j, T.e j = 0 → ∃ v, (s - S.C.c (S'.C.co T.x j 0)) * v = 1 ∧ ‖v‖ ≤ 1) :
    (∀ j, ∃ v ∈ RationalSeriesSubring S, W.C.co (W.ψ T.x - W.C.c s) j (-(2 * (T.e j : ℤ))) * v = 1 ∧ ‖v‖ ≤ 1) ∧
    (∀ j i, ‖W.C.co (W.ψ T.x - W.C.c s) j i‖ ≤ 1) ∧
    (∀ j i, i < -(2 * (T.e j : ℤ)) → ‖W.C.co (W.ψ T.x - W.C.c s) j i‖ ≤ ρ) := by
  haveI := S.C.um.1
  obtain ⟨-, -, hx1, -, -, hj⟩ := T.sh.1
  have hco' : ∀ j i, W.C.co (W.ψ T.x - W.C.c s) j i = S.C.c (S'.C.co T.x j i) - (if i = 0 then s else 0) := by
    intro j i
    rw [map_sub, Pi.sub_apply, Pi.sub_apply, coeff_psi_eq_const_coeff, W.C.cs]
  have hxle : ∀ j i, ‖S.C.c (S'.C.co T.x j i)‖ ≤ 1 := fun j i =>
    (norm_laurent_const_le S.C.toLr _).trans (((S'.C.nr T.x ‖T.x‖ (norm_nonneg _)).1 le_rfl j i).trans hx1)
  refine ⟨fun j => ?_, fun j i => ?_, fun j i hi => ?_⟩
  · rw [hco']
    by_cases he : 0 < T.e j
    · rw [if_neg (by omega), sub_zero]
      have h1 := (hj j).2 he
      have hne : S'.C.co T.x j (-(2 * (T.e j : ℤ))) ≠ 0 := by
        intro h0; rw [h0, norm_zero] at h1; exact zero_ne_one h1
      refine ⟨S.C.c (S'.C.co T.x j (-(2 * (T.e j : ℤ))))⁻¹, const_mem_rationalSeriesSubring S (k.1.inv_mem ((hj j).1 _).1), ?_, ?_⟩
      · rw [← map_mul, mul_inv_cancel₀ hne, map_one]
      · refine (norm_laurent_const_le S.C.toLr _).trans ?_
        rw [norm_inv, h1, inv_one]
    · have he0 : T.e j = 0 := by omega
      have hidx : -(2 * (T.e j : ℤ)) = 0 := by simp [he0]
      rw [hidx, if_pos rfl]
      obtain ⟨v, hv, hvn⟩ := hs0 j he0
      have hvP : v ∈ RationalSeriesSubring S := inv_mem_rationalSeriesSubring (Subring.sub_mem _ hsP (const_mem_rationalSeriesSubring S ((hj j).1 0).1))
        (ultrametric_norm_sub_le_of_le₈ hs (hxle j 0)) hv hvn
      exact ⟨-v, Subring.neg_mem _ hvP, by linear_combination hv, by rw [norm_neg]; exact hvn⟩
  · rw [hco']
    refine ultrametric_norm_sub_le_of_le₈ (hxle j i) ?_
    split_ifs
    · exact hs
    · simp
  · rw [hco']
    have hi0 : i ≠ 0 := by omega
    rw [if_neg hi0, sub_zero]
    refine (norm_laurent_const_le S.C.toLr _).trans ?_
    exact norm_le_radius_of_lt_one P (((hj j).1 i).1) (((hj j).1 i).2.2.1 hi)

theorem exists_inv_one_add_mem_rationalSeriesSubring {t : S.K} (ht : t ∈ RationalSeriesSubring S) (htn : ‖t‖ < 1) :
    ∃ y ∈ RationalSeriesSubring S, (1 + t) * y = 1 ∧ ‖y‖ ≤ 1 := by
  obtain ⟨y, hy, hyn⟩ := exists_inv_one_add_norm_le_one (isCompleteUltrametricRing_subring_series S.C (BaseFieldSubring k) (isClosed_baseFieldSubring k))
    (⟨t, ht⟩ : RationalSeriesSubring S) htn
  exact ⟨y.1, y.2, congrArg Subtype.val hy, hyn⟩

theorem chord_line_leading_coeff_bounds :
    (∀ j, ∃ v ∈ RationalSeriesSubring S, W.C.co (W.ψ T.y - W.C.c T.m * (W.ψ T.x - W.C.c (T.p 2).1) - W.C.c (T.p 2).2) j
      (-(3 * (T.e j : ℤ))) * v = 1 ∧ ‖v‖ ≤ 1) ∧
    (∀ j i, ‖W.C.co (W.ψ T.y - W.C.c T.m * (W.ψ T.x - W.C.c (T.p 2).1) - W.C.c (T.p 2).2) j i‖ ≤ 1) ∧
    (∀ j i, i < -(3 * (T.e j : ℤ)) →
      ‖W.C.co (W.ψ T.y - W.C.c T.m * (W.ψ T.x - W.C.c (T.p 2).1) - W.C.c (T.p 2).2) j i‖ ≤ ρ) := by
  haveI := S.C.um.1
  obtain ⟨-, -, hx1, hy1, -, hj⟩ := T.sh.1
  have hm := norm_chord_slope_le_one T
  have hρ0 := heightTwoPeriodRing_radius_nonneg P
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  have hco : ∀ j i, W.C.co (W.ψ T.y - W.C.c T.m * (W.ψ T.x - W.C.c (T.p 2).1) - W.C.c (T.p 2).2) j i =
      S.C.c (S'.C.co T.y j i) - T.m * (S.C.c (S'.C.co T.x j i) - (if i = 0 then (T.p 2).1 else 0)) -
        (if i = 0 then (T.p 2).2 else 0) := by
    intro j i
    rw [map_sub, map_sub]
    simp only [Pi.sub_apply]
    rw [coeff_const_mul_chord W.C.toLr, map_sub]
    simp only [Pi.sub_apply, coeff_psi_eq_const_coeff, W.C.cs]
  have hxle : ∀ j i, ‖S.C.c (S'.C.co T.x j i)‖ ≤ 1 := fun j i =>
    (norm_laurent_const_le S.C.toLr _).trans (((S'.C.nr T.x ‖T.x‖ (norm_nonneg _)).1 le_rfl j i).trans hx1)
  have hyle : ∀ j i, ‖S.C.c (S'.C.co T.y j i)‖ ≤ 1 := fun j i =>
    (norm_laurent_const_le S.C.toLr _).trans (((S'.C.nr T.y ‖T.y‖ (norm_nonneg _)).1 le_rfl j i).trans hy1)
  refine ⟨fun j => ?_, fun j i => ?_, fun j i hi => ?_⟩
  · rw [hco]
    by_cases he : 0 < T.e j
    · rw [if_neg (by omega), if_neg (by omega), sub_zero, sub_zero]
      have hy := norm_leading_coeff_y_eq_one T j he
      have hne : S'.C.co T.y j (-(3 * (T.e j : ℤ))) ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hy; exact zero_ne_one hy
      set q := S.C.c (S'.C.co T.y j (-(3 * (T.e j : ℤ))))⁻¹
      have hqP : q ∈ RationalSeriesSubring S := const_mem_rationalSeriesSubring S (k.1.inv_mem ((hj j).1 _).2.1)
      have hqn : ‖q‖ ≤ 1 := (norm_laurent_const_le S.C.toLr _).trans (by rw [norm_inv, hy, inv_one])
      have hxs : ‖S.C.c (S'.C.co T.x j (-(3 * (T.e j : ℤ))))‖ ≤ ρ := (norm_laurent_const_le S.C.toLr _).trans
        (norm_le_radius_of_lt_one P ((hj j).1 _).1 (((hj j).1 _).2.2.1 (by omega)))
      have htP : -(T.m * S.C.c (S'.C.co T.x j (-(3 * (T.e j : ℤ)))) * q) ∈ RationalSeriesSubring S := Subring.neg_mem _ (Subring.mul_mem _ (Subring.mul_mem _ (slope_mem_rationalSeriesSubring T)
        (const_mem_rationalSeriesSubring S ((hj j).1 _).1)) hqP)
      have htn : ‖-(T.m * S.C.c (S'.C.co T.x j (-(3 * (T.e j : ℤ)))) * q)‖ ≤ ρ := by
        rw [norm_neg, mul_comm]; exact norm_mul_le_of_le_one_of_le₄ hqn (norm_mul_le_of_le_one_of_le₄ hm hxs)
      obtain ⟨w, hwP, hw, hwn⟩ := exists_inv_one_add_mem_rationalSeriesSubring htP (lt_of_le_of_lt htn hρ1)
      have hq1 : S.C.c (S'.C.co T.y j (-(3 * (T.e j : ℤ)))) * q = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hne, map_one]
      refine ⟨q * w, Subring.mul_mem _ hqP hwP, ?_, norm_mul_le_of_le_one_of_le₄ hqn hwn⟩
      linear_combination w * hq1 + hw
    · have he0 : T.e j = 0 := by omega
      have hidx : -(3 * (T.e j : ℤ)) = 0 := by simp [he0]
      rw [hidx, if_pos rfl, if_pos rfl]
      set X0 := S.C.c (S'.C.co T.x j 0)
      set Y0 := S.C.c (S'.C.co T.y j 0)
      have hX0P : X0 ∈ RationalSeriesSubring S := const_mem_rationalSeriesSubring S ((hj j).1 0).1
      have hY0P : Y0 ∈ RationalSeriesSubring S := const_mem_rationalSeriesSubring S ((hj j).1 0).2.1
      have hunit : ∀ i : Fin 3, i ≠ 0 → ∃ v ∈ RationalSeriesSubring S, ((T.p i).1 - X0) * v = 1 ∧ ‖v‖ ≤ 1 := by
        intro i _
        obtain ⟨v, -, hv, hvn⟩ := (T.on i).2.2.2.2 j he0
        exact ⟨v, inv_mem_rationalSeriesSubring (Subring.sub_mem _ (point_mem_rationalSeriesSubring T i).1 hX0P)
          (ultrametric_norm_sub_le_of_le₈ (T.on i).1.1 (hxle j 0)) hv hvn, hv, hvn⟩
      obtain ⟨v1, hv1P, hv1, hv1n⟩ := hunit 1 (by decide)
      obtain ⟨v2, hv2P, hv2, hv2n⟩ := hunit 2 (by decide)
      obtain ⟨vc, hvc, hvcn⟩ := exists_inv_chordSumX_sub_const_coeff T j he0
      have hvcP : vc ∈ RationalSeriesSubring S := inv_mem_rationalSeriesSubring (Subring.sub_mem _ (chordSumX_mem_rationalSeriesSubring T) hX0P)
        (ultrametric_norm_sub_le_of_le₈ (norm_chordSumX_le_one T) (hxle j 0)) hvc hvcn
      set la := S.C.c E.la.1
      obtain ⟨z, -, hz, -⟩ := T.ch.1
      have hchord := legendre_cubic_sub_line_sq_eq_prod X0 (T.p 1).1 (T.p 1).2 (T.p 2).1 (T.p 2).2 T.m la (ChordSumX T) z
        (T.on 1).2.2.1 (T.on 2).2.2.1 T.ch.2.1 hz rfl
      have hδ : X0 * (X0 - 1) * (X0 - la) - Y0 ^ 2 = S.C.c (S'.C.co T.x j 0 * (S'.C.co T.x j 0 - 1) * (S'.C.co T.x j 0 - E.la.1) - S'.C.co T.y j 0 ^ 2) := by
        simp only [X0, Y0, la, map_sub, map_mul, map_pow, map_one]
      have hδn : ‖X0 * (X0 - 1) * (X0 - la) - Y0 ^ 2‖ ≤ ρ := by
        rw [hδ]; refine (norm_laurent_const_le S.C.toLr _).trans ?_
        rw [norm_sub_rev]; exact norm_constant_coeff_curve_defect_le T j he0
      have hδP : X0 * (X0 - 1) * (X0 - la) - Y0 ^ 2 ∈ RationalSeriesSubring S := Subring.sub_mem _ (Subring.mul_mem _ (Subring.mul_mem _ hX0P
        (Subring.sub_mem _ hX0P (Subring.one_mem _))) (Subring.sub_mem _ hX0P (legendre_parameter_mem_rationalSeriesSubring (E := E))))
        (Subring.pow_mem _ hY0P 2)
      have hUiP : -(v1 * v2 * vc) ∈ RationalSeriesSubring S := Subring.neg_mem _ (Subring.mul_mem _ (Subring.mul_mem _ hv1P hv2P) hvcP)
      have hUin : ‖-(v1 * v2 * vc)‖ ≤ 1 := by
        rw [norm_neg]; exact norm_mul_le_of_le_one_of_le₄ (norm_mul_le_of_le_one_of_le₄ hv1n hv2n) hvcn
      have hU : (X0 - (T.p 1).1) * (X0 - (T.p 2).1) * (X0 - ChordSumX T) * -(v1 * v2 * vc) = 1 := by
        linear_combination ((T.p 2).1 - X0) * v2 * ((ChordSumX T - X0) * vc) * hv1
          + (ChordSumX T - X0) * vc * hv2 + hvc
      have htP : -((X0 * (X0 - 1) * (X0 - la) - Y0 ^ 2) * -(v1 * v2 * vc)) ∈ RationalSeriesSubring S :=
        Subring.neg_mem _ (Subring.mul_mem _ hδP hUiP)
      have htn : ‖-((X0 * (X0 - 1) * (X0 - la) - Y0 ^ 2) * -(v1 * v2 * vc))‖ ≤ ρ := by
        rw [norm_neg, mul_comm]; exact norm_mul_le_of_le_one_of_le₄ hUin hδn
      obtain ⟨w, hwP, hw, hwn⟩ := exists_inv_one_add_mem_rationalSeriesSubring htP (lt_of_le_of_lt htn hρ1)
      have hLn : ‖Y0 + (T.m * (X0 - (T.p 2).1) + (T.p 2).2)‖ ≤ 1 := ultrametric_norm_add_le_of_le₁₁ (hyle j 0)
        (ultrametric_norm_add_le_of_le₁₁ (norm_mul_le_of_le_one_of_le₄ hm (ultrametric_norm_sub_le_of_le₈ (hxle j 0) (T.on 2).1.1)) (T.on 2).2.1.1)
      have hLP : Y0 + (T.m * (X0 - (T.p 2).1) + (T.p 2).2) ∈ RationalSeriesSubring S := Subring.add_mem _ hY0P (Subring.add_mem _ (Subring.mul_mem _
        (slope_mem_rationalSeriesSubring T) (Subring.sub_mem _ hX0P (point_mem_rationalSeriesSubring T 2).1)) (point_mem_rationalSeriesSubring T 2).2)
      refine ⟨(Y0 + (T.m * (X0 - (T.p 2).1) + (T.p 2).2)) * -(v1 * v2 * vc) * w,
        Subring.mul_mem _ (Subring.mul_mem _ hLP hUiP) hwP, ?_, norm_mul_le_of_le_one_of_le₄ (norm_mul_le_of_le_one_of_le₄ hLn hUin) hwn⟩
      linear_combination (-(v1 * v2 * vc)) * w * hchord + w * hU + hw
  · rw [hco]
    refine ultrametric_norm_sub_le_of_le₈ (ultrametric_norm_sub_le_of_le₈ (hyle j i) (norm_mul_le_of_le_one_of_le₄ hm (ultrametric_norm_sub_le_of_le₈ (hxle j i) ?_))) ?_
    · split_ifs
      · exact (T.on 2).1.1
      · simp
    · split_ifs
      · exact (T.on 2).2.1.1
      · simp
  · rw [hco]
    have hi0 : i ≠ 0 := by omega
    rw [if_neg hi0, if_neg hi0, sub_zero, sub_zero]
    refine ultrametric_norm_sub_le_of_le₈ ((norm_laurent_const_le S.C.toLr _).trans
      (norm_le_radius_of_lt_one P ((hj j).1 i).2.1 (((hj j).1 i).2.2.2 hi)))
      (norm_mul_le_of_le_one_of_le₄ hm ((norm_laurent_const_le S.C.toLr _).trans
      (norm_le_radius_of_lt_one P ((hj j).1 i).1 (((hj j).1 i).2.2.1 (by omega)))))
end D

end PadicSections.G.LocalCurveModels
