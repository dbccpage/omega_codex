import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.RationalInverse
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem norm_le_one_of_mem_integerSubring {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {c : ℂ_[l]} (hc : c ∈ IntegerSubring₃ k) : ‖c‖ ≤ 1 := by
  induction hc using Subring.closure_induction with
  | mem x hx => exact hx.2
  | zero => simp
  | one => simp
  | add x y _ _ hx hy => exact ultrametric_norm_add_le_of_le₁₁ hx hy
  | neg x _ hx => rwa [norm_neg]
  | mul x y _ _ hx hy => rw [norm_mul]; nlinarith [norm_nonneg x, norm_nonneg y]

section D
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ]
  {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {S : Sv P r} {S' : Sv P r'}
  (T : Tm E S S')

theorem cover_coeff_sub_const (z : S'.K) (s : ℂ_[l]) (j : Fin (r' + 1)) (i : ℤ) :
    S'.C.co (z - S'.C.c s) j i = S'.C.co z j i - if i = 0 then s else 0 := by
  rw [map_sub, Pi.sub_apply, Pi.sub_apply, S'.C.cs]

theorem norm_cover_coeff_le_one {z : S'.K} (hz : ‖z‖ ≤ 1) (j : Fin (r' + 1)) (i : ℤ) : ‖S'.C.co z j i‖ ≤ 1 :=
  (S'.C.nr z 1 zero_le_one).1 hz j i

theorem norm_leading_coeff_curve_defect_le (j : Fin (r' + 1)) :
    ‖S'.C.co T.y j (-(3 * (T.e j : ℤ))) ^ 2 -
      S'.C.co T.x j (-(2 * (T.e j : ℤ))) * (S'.C.co T.x j (-(2 * (T.e j : ℤ))) - if -(2 * (T.e j : ℤ)) = 0 then 1 else 0) *
        (S'.C.co T.x j (-(2 * (T.e j : ℤ))) - if -(2 * (T.e j : ℤ)) = 0 then E.la.1 else 0)‖ ≤ ρ := by
  haveI := S'.C.um.1
  obtain ⟨-, -, hx1, hy1, hcur, hj⟩ := T.sh.1
  have hρ0 := heightTwoPeriodRing_radius_nonneg P
  set N : ℤ := -(2 * (T.e j : ℤ)) with hN
  set M : ℤ := -(3 * (T.e j : ℤ)) with hM
  have hxl : ∀ i < N, ‖S'.C.co T.x j i‖ ≤ ρ := fun i hi => norm_le_radius_of_lt_one P ((hj j).1 i).1 (((hj j).1 i).2.2.1 hi)
  have hyl : ∀ i < M, ‖S'.C.co T.y j i‖ ≤ ρ := fun i hi => norm_le_radius_of_lt_one P ((hj j).1 i).2.1 (((hj j).1 i).2.2.2 hi)
  have hN0 : N ≤ 0 := by omega
  have hla : ‖E.la.1‖ ≤ 1 := norm_le_one_of_mem_integerSubring E.la.2
  have hsn : ∀ s : ℂ_[l], ‖s‖ ≤ 1 → ‖T.x - S'.C.c s‖ ≤ 1 := fun s hs =>
    ultrametric_norm_sub_le_of_le₈ hx1 ((norm_laurent_const_le S'.C.toLr s).trans hs)
  have hsl : ∀ s : ℂ_[l], ∀ i < N, ‖S'.C.co (T.x - S'.C.c s) j i‖ ≤ ρ := by
    intro s i hi
    rw [cover_coeff_sub_const, if_neg (by omega), sub_zero]
    exact hxl i hi
  have hP1 := norm_coeff_mul_le_and_leading_sub_le S'.C.toLr T.x (T.x - S'.C.c 1) (norm_cover_coeff_le_one hx1) (norm_cover_coeff_le_one (hsn 1 (by simp)))
    j N N ρ hρ0 hxl (hsl 1)
  have hP1n : ‖T.x * (T.x - S'.C.c 1)‖ ≤ 1 := norm_mul_le_of_le_one_of_le₄ hx1 (hsn 1 (by simp))
  have hP2 := norm_coeff_mul_le_and_leading_sub_le S'.C.toLr (T.x * (T.x - S'.C.c 1)) (T.x - S'.C.c E.la.1) (norm_cover_coeff_le_one hP1n)
    (norm_cover_coeff_le_one (hsn _ hla)) j (N + N) N ρ hρ0 hP1.1 (hsl _)
  have hY := norm_coeff_mul_le_and_leading_sub_le S'.C.toLr T.y T.y (norm_cover_coeff_le_one hy1) (norm_cover_coeff_le_one hy1) j M M ρ hρ0 hyl hyl
  have heq : T.y * T.y = T.x * (T.x - S'.C.c 1) * (T.x - S'.C.c E.la.1) := by
    rw [map_one, ← pow_two]; exact hcur
  have hidx : M + M = N + N + N := by omega
  rw [heq, hidx] at hY
  have h2 := hY.2
  have h3 := hP2.2
  have h4 := hP1.2
  rw [cover_coeff_sub_const] at h4
  rw [cover_coeff_sub_const] at h3
  have hxN := norm_cover_coeff_le_one hx1 j N
  have hxlam : ‖S'.C.co T.x j N - (if N = 0 then E.la.1 else 0)‖ ≤ 1 := by
    refine ultrametric_norm_sub_le_of_le₈ hxN ?_
    split_ifs
    · exact hla
    · simp
  have e : S'.C.co T.y j M ^ 2 - S'.C.co T.x j N * (S'.C.co T.x j N - if N = 0 then 1 else 0) * (S'.C.co T.x j N - if N = 0 then E.la.1 else 0) =
      -(S'.C.co (T.x * (T.x - S'.C.c 1) * (T.x - S'.C.c E.la.1)) j (N + N + N) - S'.C.co T.y j M * S'.C.co T.y j M) + (S'.C.co (T.x * (T.x - S'.C.c 1) * (T.x - S'.C.c E.la.1)) j (N + N + N) - S'.C.co (T.x * (T.x - S'.C.c 1)) j (N + N) * (S'.C.co T.x j N - if N = 0 then E.la.1 else 0)) +
        (S'.C.co (T.x * (T.x - S'.C.c 1)) j (N + N) - S'.C.co T.x j N * (S'.C.co T.x j N - if N = 0 then 1 else 0)) * (S'.C.co T.x j N - if N = 0 then E.la.1 else 0) := by ring
  rw [e]
  refine ultrametric_norm_add_le_of_le₁₁ (ultrametric_norm_add_le_of_le₁₁ (by rw [norm_neg]; exact h2) h3) ?_
  rw [mul_comm]
  exact norm_mul_le_of_le_one_of_le₄ hxlam h4

theorem norm_leading_coeff_y_eq_one (j : Fin (r' + 1)) (he : 0 < T.e j) : ‖S'.C.co T.y j (-(3 * (T.e j : ℤ)))‖ = 1 := by
  have h := norm_leading_coeff_curve_defect_le T j
  have hne : -(2 * (T.e j : ℤ)) ≠ 0 := by omega
  simp only [if_neg hne, sub_zero] at h
  have hx := (T.sh.1.2.2.2.2.2 j).2 he
  set x0 := S'.C.co T.x j (-(2 * (T.e j : ℤ)))
  set y0 := S'.C.co T.y j (-(3 * (T.e j : ℤ)))
  have hx3 : ‖x0 * x0 * x0‖ = 1 := by rw [norm_mul, norm_mul, hx]; norm_num
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  have hy2 : ‖y0 ^ 2‖ = 1 := by
    apply le_antisymm
    · have : y0 ^ 2 = (y0 ^ 2 - x0 * x0 * x0) + x0 * x0 * x0 := by ring
      rw [this]
      exact ultrametric_norm_add_le_of_le₁₁ (h.trans hρ1.le) hx3.le
    · by_contra hlt
      push_neg at hlt
      have : x0 * x0 * x0 = y0 ^ 2 - (y0 ^ 2 - x0 * x0 * x0) := by ring
      have h5 : ‖x0 * x0 * x0‖ ≤ max ‖y0 ^ 2‖ ρ := by
        rw [this]
        refine ultrametric_norm_sub_le_of_le₈ (le_max_left _ _) (h.trans (le_max_right _ _))
      rw [hx3] at h5
      rcases le_max_iff.mp h5 with h6 | h6 <;> linarith
  rw [norm_pow] at hy2
  nlinarith [norm_nonneg y0, sq_nonneg (‖y0‖ - 1)]

theorem norm_constant_coeff_curve_defect_le (j : Fin (r' + 1)) (he : T.e j = 0) :
    ‖S'.C.co T.y j 0 ^ 2 - S'.C.co T.x j 0 * (S'.C.co T.x j 0 - 1) * (S'.C.co T.x j 0 - E.la.1)‖ ≤ ρ := by
  have h := norm_leading_coeff_curve_defect_le T j
  simp only [he, Nat.cast_zero, mul_zero, neg_zero, if_pos rfl] at h
  exact h
end D

end PadicSections.G.LocalCurveModels
