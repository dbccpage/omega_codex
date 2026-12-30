import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DivisorPullback.ExistenceOfPole
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val IsPrincipalDivisorOf)
namespace LtL_E3_H
open ValuationOrderLemmas (ord ord_spec ord_eq_of ord_mul ord_inv exU)
open LtL_E2_A LtL_E2_B LtL_E3_A LtL_E3_B LtL_E3_C LtL_E3_D LtL_E3_E LtL_E3_F LtL_E3_G WeierstrassCurve.Affine
variable {K L : Type} [Field K] [Field L] [Algebra K L] (a : K) (hF : IsFunField K L) [IsAlgClosed K]
include hF

theorem deg_const (hCl : H.CollinearPoints) (hE1 : E1) (ha : IsLegendreParameter a) {x y : L} (h : (LegendreAffineCurve (algebraMap K L a)).Nonsingular x y)
    (hu : IsNonconstantPoint a (.some x y h : PtL a L)) (R : Pt a) :
    HDiv.deg (FibreDivisor₂ a (.some x y h : PtL a L) R) = HDiv.deg (FibreDivisor₂ a (.some x y h : PtL a L) 0) := by
  have hdeg := (PadicSections.V.CBaseT_base K L hF).2.2.2.2.2.1
  let f : Pt a →+ ℤ :=
    { toFun := fun R => HDiv.deg (FibreDivisor₂ a (.some x y h : PtL a L) R) - HDiv.deg (FibreDivisor₂ a (.some x y h : PtL a L) 0)
      map_zero' := sub_self _
      map_add' := fun R R' => by
        have h0 := ZarhinThetaJacobians.principalDivisorDegreeZero_holds₃ K L hF _ (key_divisor_add_sub_mem_principal a hF hCl hE1 ha h hu R R')
        have e : HDiv.deg (FibreDivisor₂ a (.some x y h : PtL a L) R + FibreDivisor₂ a (.some x y h : PtL a L) R' -
            FibreDivisor₂ a (.some x y h : PtL a L) (R + R') - FibreDivisor₂ a (.some x y h : PtL a L) 0) =
            degHom K L (FibreDivisor₂ a (.some x y h : PtL a L) R) + degHom K L (FibreDivisor₂ a (.some x y h : PtL a L) R') -
            degHom K L (FibreDivisor₂ a (.some x y h : PtL a L) (R + R')) - degHom K L (FibreDivisor₂ a (.some x y h : PtL a L) 0) := by
          rw [← map_add, ← map_sub, ← map_sub]; rfl
        rw [e] at h0
        change HDiv.deg _ - HDiv.deg _ = (HDiv.deg _ - HDiv.deg _) + (HDiv.deg _ - HDiv.deg _)
        have : ∀ D : HDiv K L, degHom K L D = HDiv.deg D := fun _ => rfl
        simp only [this] at h0
        linarith }
  have hb : ∀ n : ℤ, -HDiv.deg (FibreDivisor₂ a (.some x y h : PtL a L) 0) ≤ n * f R := by
    intro n
    rw [← smul_eq_mul, ← map_zsmul]
    show _ ≤ HDiv.deg _ - HDiv.deg _
    have := deg_nonneg hdeg (EP_nonneg a hF hE1 ha hu (n • R))
    linarith
  have hd0 : 0 ≤ HDiv.deg (FibreDivisor₂ a (.some x y h : PtL a L) 0) := deg_nonneg hdeg (EP_nonneg a hF hE1 ha hu 0)
  have h1 := hb (HDiv.deg (FibreDivisor₂ a (.some x y h : PtL a L) 0) + 1)
  have h2 := hb (-(HDiv.deg (FibreDivisor₂ a (.some x y h : PtL a L) 0) + 1))
  have hk : f R = 0 := by
    rcases lt_trichotomy (f R) 0 with hk | hk | hk
    · nlinarith
    · exact hk
    · nlinarith
  have : HDiv.deg (FibreDivisor₂ a (.some x y h : PtL a L) R) - HDiv.deg (FibreDivisor₂ a (.some x y h : PtL a L) 0) = 0 := hk
  linarith

end LtL_E3_H
end PadicSections.G.LocalCurveModels

namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val IsPrincipalDivisorOf)
open LtL_E2_A LtL_E2_B LtL_E3_A LtL_E3_B LtL_E3_C LtL_E3_D LtL_E3_E LtL_E3_F LtL_E3_G LtL_E3_H WeierstrassCurve.Affine

theorem divisorPullback_holds (hCl : H.CollinearPoints) (hE1 : E1) (hE2 : E2) : E3 := by
  intro K L _ _ _ _ a hF ha u hu
  have hPu := (hE2 K L a hF ha u).1
  have hB := PadicSections.V.CBaseT_base K L hF
  have hdeg := hB.2.2.2.2.2.1
  obtain ⟨Q0⟩ : Nonempty (HPlace K L) := @Infinite.nonempty _ hB.2.2.2.2.1
  rcases u with _ | ⟨x, y, h⟩
  · exact absurd rfl (ne_zero_of_nonconstant a hu)
  obtain ⟨Qp, hQp⟩ := exists_pole hF (coord_not_mem_range_of_nonconstant a hF ha hu ⟨h, rfl⟩)
  have hq0 : vp a (.some x y h : PtL a L) Qp = 0 := (pointValue_eq_zero_iff_pole hF ha h Qp).2 hQp
  have hd0 : 0 < HDiv.deg (FibreDivisor₂ a (.some x y h : PtL a L) 0) :=
    deg_pos hdeg (EP_nonneg a hF hE1 ha hu 0) (fibreDivisor_pos_of_pointValue_eq a hF hE1 ha hu hq0)
  have hon : ∀ (P : Pt a) (Q : HPlace K L), FibreDivisor₂ a (.some x y h : PtL a L) P Q ≠ 0 → vp a (.some x y h : PtL a L) Q = P := by
    intro P Q hQ; by_contra hc; exact hQ (EP_eq_zero_of_vp_ne a hF ha hu hc)
  refine ⟨fun P => ⟨FibreDivisor₂ a _ P, isPointPullback_fibreDivisor a hF ha hu P, fun E hE => eq_fibreDivisor_of_isPointPullback a hF ha hu P hE⟩, picardPullback_spec a hF hCl hE1 ha h hu,
    ⟨(HDiv.deg (FibreDivisor₂ a (.some x y h : PtL a L) 0)).toNat, by omega, fun P => ⟨?_, ?_⟩⟩, ?_⟩
  · rw [picardPullback_eq_mk_sub a hF hCl hE1 ha h hu]
    apply mem_P0 hdeg Q0
    rw [show HDiv.deg (FibreDivisor₂ a (.some x y h : PtL a L) P - FibreDivisor₂ a (.some x y h : PtL a L) 0) =
      degHom K L (FibreDivisor₂ a (.some x y h : PtL a L) P - FibreDivisor₂ a (.some x y h : PtL a L) 0) from rfl, map_sub]
    show HDiv.deg _ - HDiv.deg _ = 0
    rw [deg_const a hF hCl hE1 ha h hu P, sub_self]
  · rw [picardPullback_eq_mk_sub a hF hCl hE1 ha h hu, LtL_E3_G.picardPushforward_mk a _ hPu, map_sub, sv_eq_deg_smul a hdeg _ P _ (hon P), sv_eq_deg_smul a hdeg _ 0 _ (hon 0),
      smul_zero, sub_zero, deg_const a hF hCl hE1 ha h hu P, ← natCast_zsmul, Int.toNat_of_nonneg hd0.le]
  · intro x' y' m c P P' E E' E'' E₀ hco hE hE' hE'' hE0 x₀ y₀ x₁ y₁ hP0 hP1
    obtain ⟨rfl, rfl⟩ := LtL_E3_B.co_eq a hco ⟨h, rfl⟩
    obtain rfl := eq_fibreDivisor_of_isPointPullback a hF ha hu P hE
    obtain rfl := eq_fibreDivisor_of_isPointPullback a hF ha hu P' hE'
    obtain rfl := eq_fibreDivisor_of_isPointPullback a hF ha hu _ hE''
    obtain rfl := eq_fibreDivisor_of_isPointPullback a hF ha hu _ hE0
    obtain ⟨hp0, rfl⟩ := hP0
    obtain ⟨hp1, rfl⟩ := hP1
    constructor
    · intro hneg
      rw [hneg]
      exact dv1 a hF hE1 ha h hu hp0
    · intro hx hy0 hy1
      have hs : (Point.some x₀ y₀ hp0 : Pt a) + Point.some x₁ y₁ hp1 ≠ 0 := by
        intro e
        have e2 : (Point.some x₁ y₁ hp1 : Pt a) = -(Point.some x₀ y₀ hp0) := eq_neg_of_add_eq_zero_right e
        obtain ⟨hn, hne⟩ := neg_pt a hp0
        rw [hne] at e2
        simp only [Point.some.injEq] at e2
        exact hx e2.1.symm
      have hS0 : -((Point.some x₀ y₀ hp0 : Pt a) + Point.some x₁ y₁ hp1) ≠ 0 := neg_ne_zero.2 hs
      obtain ⟨x2, y2, hp2, hSe⟩ : ∃ (x2 y2 : K) (hP2 : (LegendreAffineCurve a).Nonsingular x2 y2),
          -((Point.some x₀ y₀ hp0 : Pt a) + Point.some x₁ y₁ hp1) = .some x2 y2 hP2 := by
        rcases hS : -((Point.some x₀ y₀ hp0 : Pt a) + Point.some x₁ y₁ hp1) with _ | ⟨x2, y2, hP2⟩
        · exact absurd hS hS0
        · exact ⟨x2, y2, hP2, rfl⟩
      let xs : Fin 3 → K := ![x₀, x₁, x2]
      let ys : Fin 3 → K := ![y₀, y₁, y2]
      have hs' : ∀ i, (LegendreAffineCurve a).Nonsingular (xs i) (ys i) := by
        intro i; fin_cases i
        · exact hp0
        · exact hp1
        · exact hp2
      have hq0' : (Point.some (xs 0) (ys 0) (hs' 0) : Pt a) = .some x₀ y₀ hp0 := LegendreNegation.some_eq _ _ rfl rfl
      have hq1' : (Point.some (xs 1) (ys 1) (hs' 1) : Pt a) = .some x₁ y₁ hp1 := LegendreNegation.some_eq _ _ rfl rfl
      have hq2' : (Point.some (xs 2) (ys 2) (hs' 2) : Pt a) = -((Point.some x₀ y₀ hp0 : Pt a) + Point.some x₁ y₁ hp1) := by
        rw [hSe]; exact LegendreNegation.some_eq _ _ rfl rfl
      have hsum : ∑ i, (Point.some (xs i) (ys i) (hs' i) : Pt a) = 0 := by
        rw [Fin.sum_univ_three, hq0', hq1', hq2']; abel
      obtain ⟨m', c', hl, hprod⟩ := ((hCl K a (fun i => .some (xs i) (ys i) (hs' i)) xs ys ha (fun i => ⟨hs' i, rfl⟩)).2).1 hsum
      have hl0 : y₀ = m' * x₀ + c' := hl 0
      have hl1 : y₁ = m' * x₁ + c' := hl 1
      have hm : m' = m := by
        have : (m' - m) * (x₀ - x₁) = 0 := by linear_combination -hl0 + hl1 + hy0 - hy1
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hx))
      have hc : c' = c := by rw [hm] at hl0; linear_combination hy0 - hl0
      have hd := dv2 a hF hE1 ha h hu xs ys hs' m' c' hl hprod
      rw [hq0', hq1', hq2', hm, hc] at hd
      exact hd

end PadicSections.G.LocalCurveModels
