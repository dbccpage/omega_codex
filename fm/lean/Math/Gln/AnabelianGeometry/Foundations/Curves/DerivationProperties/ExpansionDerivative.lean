import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part01
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main
import Gln.AnabelianGeometry.Foundations.Curves.DerivationProperties.RemainderBound

noncomputable section

open Classical

namespace PadicSections.G
namespace ExpansionDerivativeCoeff

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem coeff_eq_of_isExp {C : Cv K Ω} {V : C.CurvePlace₂} {t f : C.F} (hu : ∃! a, C.IsExp V t f a) {a : ℤ → Ω}
    (ha : C.IsExp V t f a) (j : ℤ) : C.cf V t j f = a j := by
  have hx : ∃ a, C.IsExp V t f a := ⟨a, ha⟩
  unfold Cv.cf
  rw [dif_pos hx, hu.unique (Classical.choose_spec hx) ha]

theorem isExp_coeff {C : Cv K Ω} {V : C.CurvePlace₂} {t f : C.F} (hu : ∃! a, C.IsExp V t f a) :
    C.IsExp V t f (fun j => C.cf V t j f) := by
  obtain ⟨a, ha, -⟩ := id hu
  have : (fun j => C.cf V t j f) = a := funext (coeff_eq_of_isExp ⟨a, ha, fun b hb => (hu.unique hb ha)⟩ ha)
  rw [this]; exact ha


theorem dS {C : Cv K Ω} (τ : C.F) (dr : Derivation Ω C.F C.F) (a : ℤ → Ω) (s : Finset ℤ) :
    dr (∑ i ∈ s, algebraMap Ω C.F (a i) * τ ^ (-i)) =
      (∑ i ∈ s, algebraMap Ω C.F (a i) * (((-i : ℤ)) : C.F) * τ ^ (-i - 1)) * dr τ := by
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, Derivation.map_algebraMap, Derivation.leibniz_zpow]
  simp only [smul_eq_mul, zsmul_eq_mul, mul_zero, add_zero]
  ring

theorem reidx {C : Cv K Ω} (τ : C.F) (a : ℤ → Ω) (N : ℕ) (M : ℤ) :
    ∑ i ∈ Finset.Icc (-(N : ℤ)) (M + 1),
        algebraMap Ω C.F (-(((i - 1 : ℤ)) : Ω) * a (i - 1)) * τ ^ (-i) =
      ∑ i ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) M,
        algebraMap Ω C.F (a i) * (((-i : ℤ)) : C.F) * τ ^ (-i - 1) := by
  have hI : Finset.Icc (-(N : ℤ)) (M + 1) =
      (Finset.Icc (-((N + 1 : ℕ) : ℤ)) M).map (addRightEmbedding 1) := by
    rw [Finset.map_add_right_Icc]
    congr 1
    push_cast; ring
  rw [hI, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [addRightEmbedding_apply, add_sub_cancel_right, map_mul, map_neg, map_intCast,
    Int.cast_neg]
  have : -(i + 1) = -i - 1 := by ring
  rw [this]
  ring

theorem exp_der {C : Cv K Ω} {V : C.CurvePlace₂} {τ f : C.F} {a : ℤ → Ω} (ha : C.IsExp V τ f a)
    (dr : Derivation Ω C.F C.F) (hτ : B.IsUnif V τ) (hne : dr τ ≠ 0)
    (hreg : ∀ u ∈ V.1, dr u / dr τ ∈ V.1) :
    C.IsExp V τ (dr f / dr τ) (fun i => -(((i - 1 : ℤ)) : Ω) * a (i - 1)) := by
  obtain ⟨M, hM0, hN⟩ := ha
  refine ⟨M + 1, fun i hi => by show -(((i - 1 : ℤ)) : Ω) * a (i - 1) = 0; rw [hM0 (i - 1) (by omega), mul_zero], fun N => ?_⟩
  have hr := hN (N + 1)
  set S := ∑ i ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) M, algebraMap Ω C.F (a i) * τ ^ (-i) with hS
  have key : dr f / dr τ - ∑ i ∈ Finset.Icc (-(N : ℤ)) (M + 1),
      algebraMap Ω C.F (-(((i - 1 : ℤ)) : Ω) * a (i - 1)) * τ ^ (-i) = dr (f - S) / dr τ := by
    rw [reidx, map_sub, hS, dS, sub_div, mul_div_assoc, div_self hne, mul_one]
  rw [key]
  have hr' : V.1.valuation (f - S) ≤ V.1.valuation τ ^ (N + 1 + 1) := by
    have e : ((N + 1 : ℕ) : ℤ) + 1 = ((N + 1 + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e, zpow_natCast] at hr
    exact hr
  have := ExpansionRemainder.rem V hτ dr hne hreg (N + 1) (f - S) hr'
  have e2 : (N : ℤ) + 1 = ((N + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e2, zpow_natCast]
  exact this

end ExpansionDerivativeCoeff
end PadicSections.G
