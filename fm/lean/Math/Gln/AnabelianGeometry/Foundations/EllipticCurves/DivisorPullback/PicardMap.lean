import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DivisorPullback.ChordDivisor
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val IsPrincipalDivisorOf)
namespace LtL_E3_F
open ValuationOrderLemmas (ord ord_spec ord_eq_of ord_mul ord_inv exU)
open LtL_E2_A LtL_E3_A LtL_E3_B LtL_E3_C LtL_E3_D LtL_E3_E WeierstrassCurve.Affine
variable {K L : Type} [Field K] [Field L] [Algebra K L] (a : K) (hF : IsFunField K L) [IsAlgClosed K]
include hF

theorem dv1 (hE1 : E1) (ha : IsLegendreParameter a) {x y : L} (h : (LegendreAffineCurve (algebraMap K L a)).Nonsingular x y) (hu : IsNonconstantPoint a (.some x y h : PtL a L))
    {x0 y0 : K} (hP : (LegendreAffineCurve a).Nonsingular x0 y0) :
    IsPrincipalDivisorOf (x - algebraMap K L x0) (FibreDivisor₂ a (.some x y h : PtL a L) (.some x0 y0 hP) + FibreDivisor₂ a (.some x y h : PtL a L) (-(.some x0 y0 hP)) -
      2 • FibreDivisor₂ a (.some x y h : PtL a L) 0) := by
  have hxnc := coord_not_mem_range_of_nonconstant a hF ha hu ⟨h, rfl⟩
  have hf : x - algebraMap K L x0 ≠ 0 := fun e => hxnc ⟨x0, (sub_eq_zero.1 e).symm⟩
  refine ⟨hf, (isDivOf_iff hF hf _).2 fun Q => ?_⟩
  rw [c1 a hF hE1 ha h hu hP Q, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul]
  push_cast; ring

theorem dv2 (hE1 : E1) (ha : IsLegendreParameter a) {x y : L} (h : (LegendreAffineCurve (algebraMap K L a)).Nonsingular x y) (hu : IsNonconstantPoint a (.some x y h : PtL a L))
    (xs ys : Fin 3 → K) (hs : ∀ i, (LegendreAffineCurve a).Nonsingular (xs i) (ys i)) (m c : K) (hl : ∀ i, ys i = m * xs i + c)
    (hprod : ∏ i, (X - C (xs i)) = X * (X - 1) * (X - C a) - (C m * X + C c) ^ 2) :
    IsPrincipalDivisorOf (y - algebraMap K L m * x - algebraMap K L c) (FibreDivisor₂ a (.some x y h : PtL a L) (.some (xs 0) (ys 0) (hs 0)) +
      FibreDivisor₂ a (.some x y h : PtL a L) (.some (xs 1) (ys 1) (hs 1)) + FibreDivisor₂ a (.some x y h : PtL a L) (.some (xs 2) (ys 2) (hs 2)) -
      3 • FibreDivisor₂ a (.some x y h : PtL a L) 0) := by
  obtain ⟨Q0⟩ : Nonempty (HPlace K L) := @Infinite.nonempty _ (PadicSections.V.CBaseT_base K L hF).2.2.2.2.1
  have hf := (c2 a hF hE1 ha h hu xs ys hs m c hl hprod Q0).1
  refine ⟨hf, (isDivOf_iff hF hf _).2 fun Q => ?_⟩
  rw [(c2 a hF hE1 ha h hu xs ys hs m c hl hprod Q).2]
  rw [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul]
  push_cast; ring

end LtL_E3_F
end PadicSections.G.LocalCurveModels

namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val IsPrincipalDivisorOf)
namespace LtL_E3_F
open ValuationOrderLemmas (ord ord_spec ord_eq_of ord_mul ord_inv exU)
open LtL_E2_A LtL_E3_A LtL_E3_B LtL_E3_C LtL_E3_D LtL_E3_E WeierstrassCurve.Affine
variable {K L : Type} [Field K] [Field L] [Algebra K L] (a : K) (hF : IsFunField K L) [IsAlgClosed K]
include hF

theorem key_divisor_add_sub_mem_principal (hCl : H.CollinearPoints) (hE1 : E1) (ha : IsLegendreParameter a) {x y : L} (h : (LegendreAffineCurve (algebraMap K L a)).Nonsingular x y)
    (hu : IsNonconstantPoint a (.some x y h : PtL a L)) (R R' : Pt a) :
    FibreDivisor₂ a (.some x y h : PtL a L) R + FibreDivisor₂ a (.some x y h : PtL a L) R' - FibreDivisor₂ a (.some x y h : PtL a L) (R + R') -
      FibreDivisor₂ a (.some x y h : PtL a L) 0 ∈ Prin K L := by
  by_cases hR : R = 0
  · subst hR
    have e : FibreDivisor₂ a (.some x y h : PtL a L) 0 + FibreDivisor₂ a (.some x y h : PtL a L) R' - FibreDivisor₂ a (.some x y h : PtL a L) (0 + R') -
        FibreDivisor₂ a (.some x y h : PtL a L) 0 = 0 := by rw [zero_add]; abel
    rw [e]; exact zero_mem _
  by_cases hR' : R' = 0
  · subst hR'
    have e : FibreDivisor₂ a (.some x y h : PtL a L) R + FibreDivisor₂ a (.some x y h : PtL a L) 0 - FibreDivisor₂ a (.some x y h : PtL a L) (R + 0) -
        FibreDivisor₂ a (.some x y h : PtL a L) 0 = 0 := by rw [add_zero]; abel
    rw [e]; exact zero_mem _
  rcases R with _ | ⟨x0, y0, hP⟩
  · exact absurd rfl hR
  rcases R' with _ | ⟨x1, y1, hP1⟩
  · exact absurd rfl hR'
  by_cases hs : (Point.some x0 y0 hP : Pt a) + Point.some x1 y1 hP1 = 0
  · have hneg : (Point.some x1 y1 hP1 : Pt a) = -(Point.some x0 y0 hP) := eq_neg_of_add_eq_zero_right hs
    rw [hs, hneg]
    obtain ⟨hf, hd⟩ := dv1 a hF hE1 ha h hu hP
    have e : FibreDivisor₂ a (.some x y h : PtL a L) (.some x0 y0 hP) + FibreDivisor₂ a (.some x y h : PtL a L) (-(.some x0 y0 hP)) -
        FibreDivisor₂ a (.some x y h : PtL a L) 0 - FibreDivisor₂ a (.some x y h : PtL a L) 0 =
        FibreDivisor₂ a (.some x y h : PtL a L) (.some x0 y0 hP) + FibreDivisor₂ a (.some x y h : PtL a L) (-(.some x0 y0 hP)) -
        2 • FibreDivisor₂ a (.some x y h : PtL a L) 0 := by rw [two_nsmul]; abel
    rw [e]; exact ⟨_, hf, hd⟩
  have hS0 : -((Point.some x0 y0 hP : Pt a) + Point.some x1 y1 hP1) ≠ 0 := neg_ne_zero.2 hs
  obtain ⟨x2, y2, hP2, hSe⟩ : ∃ (x2 y2 : K) (hP2 : (LegendreAffineCurve a).Nonsingular x2 y2),
      -((Point.some x0 y0 hP : Pt a) + Point.some x1 y1 hP1) = .some x2 y2 hP2 := by
    rcases hS : -((Point.some x0 y0 hP : Pt a) + Point.some x1 y1 hP1) with _ | ⟨x2, y2, hP2⟩
    · exact absurd hS hS0
    · exact ⟨x2, y2, hP2, rfl⟩
  let xs : Fin 3 → K := ![x0, x1, x2]
  let ys : Fin 3 → K := ![y0, y1, y2]
  have hs' : ∀ i, (LegendreAffineCurve a).Nonsingular (xs i) (ys i) := by
    intro i; fin_cases i
    · exact hP
    · exact hP1
    · exact hP2
  have hp0 : (Point.some (xs 0) (ys 0) (hs' 0) : Pt a) = .some x0 y0 hP := LegendreNegation.some_eq _ _ rfl rfl
  have hp1 : (Point.some (xs 1) (ys 1) (hs' 1) : Pt a) = .some x1 y1 hP1 := LegendreNegation.some_eq _ _ rfl rfl
  have hp2 : (Point.some (xs 2) (ys 2) (hs' 2) : Pt a) = .some x2 y2 hP2 := LegendreNegation.some_eq _ _ rfl rfl
  have hsum : ∑ i, (Point.some (xs i) (ys i) (hs' i) : Pt a) = 0 := by
    rw [Fin.sum_univ_three, hp0, hp1, hp2, ← hSe]; abel
  obtain ⟨m, c, hl, hprod⟩ := ((hCl K a (fun i => .some (xs i) (ys i) (hs' i)) xs ys ha (fun i => ⟨hs' i, rfl⟩)).2).1 hsum
  obtain ⟨hf2, hd2⟩ := dv2 a hF hE1 ha h hu xs ys hs' m c hl hprod
  rw [hp0, hp1, hp2] at hd2
  obtain ⟨hT, hTe⟩ := neg_pt a hP2
  have hRR : (Point.some x0 y0 hP : Pt a) + Point.some x1 y1 hP1 = .some x2 (-y2) hT := by rw [← hTe, ← hSe, neg_neg]
  obtain ⟨hf1, hd1⟩ := dv1 a hF hE1 ha h hu hT
  have hnT : -(Point.some x2 (-y2) hT : Pt a) = .some x2 y2 hP2 := by rw [← hTe, neg_neg]
  rw [hnT] at hd1
  rw [hRR]
  have e : FibreDivisor₂ a (.some x y h : PtL a L) (.some x0 y0 hP) + FibreDivisor₂ a (.some x y h : PtL a L) (.some x1 y1 hP1) -
      FibreDivisor₂ a (.some x y h : PtL a L) (.some x2 (-y2) hT) - FibreDivisor₂ a (.some x y h : PtL a L) 0 =
      (FibreDivisor₂ a (.some x y h : PtL a L) (.some x0 y0 hP) + FibreDivisor₂ a (.some x y h : PtL a L) (.some x1 y1 hP1) +
        FibreDivisor₂ a (.some x y h : PtL a L) (.some x2 y2 hP2) - 3 • FibreDivisor₂ a (.some x y h : PtL a L) 0) -
      (FibreDivisor₂ a (.some x y h : PtL a L) (.some x2 (-y2) hT) + FibreDivisor₂ a (.some x y h : PtL a L) (.some x2 y2 hP2) -
        2 • FibreDivisor₂ a (.some x y h : PtL a L) 0) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul, one_nsmul]; abel
  rw [e]
  exact sub_mem ⟨_, hf2, hd2⟩ ⟨_, hf1, hd1⟩

def psi (hCl : H.CollinearPoints) (hE1 : E1) (ha : IsLegendreParameter a) {x y : L} (h : (LegendreAffineCurve (algebraMap K L a)).Nonsingular x y)
    (hu : IsNonconstantPoint a (.some x y h : PtL a L)) : Pt a →+ Pic K L where
  toFun R := QuotientAddGroup.mk (FibreDivisor₂ a (.some x y h : PtL a L) R - FibreDivisor₂ a (.some x y h : PtL a L) 0)
  map_zero' := by rw [sub_self]; rfl
  map_add' R R' := by
    rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq]
    have e : -(FibreDivisor₂ a (.some x y h : PtL a L) (R + R') - FibreDivisor₂ a (.some x y h : PtL a L) 0) +
        (FibreDivisor₂ a (.some x y h : PtL a L) R - FibreDivisor₂ a (.some x y h : PtL a L) 0 +
          (FibreDivisor₂ a (.some x y h : PtL a L) R' - FibreDivisor₂ a (.some x y h : PtL a L) 0)) =
        FibreDivisor₂ a (.some x y h : PtL a L) R + FibreDivisor₂ a (.some x y h : PtL a L) R' - FibreDivisor₂ a (.some x y h : PtL a L) (R + R') -
          FibreDivisor₂ a (.some x y h : PtL a L) 0 := by abel
    rw [e]; exact key_divisor_add_sub_mem_principal a hF hCl hE1 ha h hu R R'

theorem picardPullback_spec (hCl : H.CollinearPoints) (hE1 : E1) (ha : IsLegendreParameter a) {x y : L} (h : (LegendreAffineCurve (algebraMap K L a)).Nonsingular x y)
    (hu : IsNonconstantPoint a (.some x y h : PtL a L)) : IsPicardPullbackMap a (.some x y h : PtL a L) (pl a (.some x y h : PtL a L)) := by
  have hψ : IsPicardPullbackMap a (.some x y h : PtL a L) (psi a hF hCl hE1 ha h hu) := by
    intro P E E' hE hE'
    rw [eq_fibreDivisor_of_isPointPullback a hF ha hu P hE, eq_fibreDivisor_of_isPointPullback a hF ha hu 0 hE']
    rfl
  exact Classical.epsilon_spec ⟨_, hψ⟩

theorem picardPullback_eq_mk_sub (hCl : H.CollinearPoints) (hE1 : E1) (ha : IsLegendreParameter a) {x y : L} (h : (LegendreAffineCurve (algebraMap K L a)).Nonsingular x y)
    (hu : IsNonconstantPoint a (.some x y h : PtL a L)) (R : Pt a) :
    pl a (.some x y h : PtL a L) R = QuotientAddGroup.mk (FibreDivisor₂ a (.some x y h : PtL a L) R - FibreDivisor₂ a (.some x y h : PtL a L) 0) :=
  picardPullback_spec a hF hCl hE1 ha h hu R _ _ (isPointPullback_fibreDivisor a hF ha hu R) (isPointPullback_fibreDivisor a hF ha hu 0)

end LtL_E3_F
end PadicSections.G.LocalCurveModels
