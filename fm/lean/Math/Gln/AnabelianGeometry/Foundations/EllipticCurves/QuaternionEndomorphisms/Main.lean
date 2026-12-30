import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.QuaternionEndomorphisms.ConstantFieldMaps
noncomputable section
open Classical
namespace PadicSections.G.LtL_T2_J
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.ArtinSchreierPicard
open WeierstrassCurve.Affine

theorem odd_smul {κ : Type} [Field κ] {b : κ} {l : ℕ} (hl : Odd l) (r : ℕ) (P : Pt b) (hP : 2 • P = 0) :
    l ^ r • P = P := by
  obtain ⟨m, hm⟩ := hl.pow (n := r)
  rw [hm, add_smul, one_smul, mul_comm, mul_smul, hP, smul_zero, zero_add]

theorem half_norm : ‖(1 / 2 : ℚ_[2])‖ = 2 := by
  have h := Padic.norm_p (p := 2)
  rw [norm_div, norm_one]
  simp only [Nat.cast_ofNat] at h
  rw [h]; norm_num

theorem exists_noncommuting_pair_of (hKE : H.GenericPointStatement₄) (hE2 : E2) (hE3 : E3) (hDeg : PadicSections.V.PrincipalDivisorDegreeZero₄.{0}) (hZE : H.FrobeniusPointsStatement) (hTB : ArtinSchreierPicard.PicardTorsionBasisExists)
    (hT1 : PadicSections.G.LocalCurveModels.T1) (hX0 : X0) (hX1 : X1) : LtL_T2_F.NCp := by
  intro l κ K _ _ _ a ε hl hch hκ hfb hK hS
  have ha : IsLegendreParameter a := hS.1
  obtain ⟨⟨F, _, _, u0, hGn⟩, hKE2⟩ := hKE κ a ha
  obtain ⟨hNc, hv, hPb, hU⟩ := hKE2 F u0 hGn
  obtain ⟨hF, x, y, hxy, hadj⟩ := hGn
  obtain ⟨hpupl, hplpu⟩ := LtL_T2_G.tor_facts hE2 hE3 hDeg hF ha hNc hv hPb
  have h2κ : ((2 : ℕ) : κ) ≠ 0 := by exact_mod_cast ha.1
  obtain ⟨T⟩ := hTB 2 κ F (Or.inr hfb) hF h2κ
  have hl2 : l ≠ 2 := by
    intro h; apply ha.1
    have : ((l : ℕ) : κ) = 0 := CharP.cast_eq_zero κ l
    rw [h] at this; exact_mod_cast this
  have hlo : Odd l := hl.odd_of_ne_two hl2
  have n0 : (LegendreAffineCurve a).Nonsingular 0 0 := PadicSections.G.LegendreReduction.legendre_nonsingular_of_equation₄ ha (by ring)
  have n1 : (LegendreAffineCurve a).Nonsingular 1 0 := PadicSections.G.LegendreReduction.legendre_nonsingular_of_equation₄ ha (by ring)
  have tw : ∀ (x0 : κ) (h : (LegendreAffineCurve a).Nonsingular x0 0), 2 • (Point.some x0 0 h : Pt a) = 0 := by
    intro x0 h
    rw [two_nsmul, add_eq_zero_iff_eq_neg, Point.neg_some]
    congr 1; simp [WeierstrassCurve.Affine.negY, LegendreAffineCurve]
  have hw := LtL_T2_G.w_two T (pu a u0) (pl a u0) hpupl (.some 0 0 n0) (.some 1 0 n1) (tw 0 n0) (tw 1 n1)
    (by simp) (by simp) (by simp)
  let i0 : Fin T.w := ⟨0, by omega⟩
  let i1 : Fin T.w := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hU' : ∀ w : PtL a F, IsNonconstantPoint a w → ∃ e : F →ₐ[κ] F, H.mp a e u0 = w := fun w hw' => hU F w hw'
  obtain ⟨u01, hu01⟩ := LtL_T2_H.kappa_side hZE hE2 hE3 hDeg hl hfb hF hS hNc hv hPb hU' hxy hadj T i0 i1
  obtain ⟨u10, hu10⟩ := LtL_T2_H.kappa_side hZE hE2 hE3 hDeg hl hfb hF hS hNc hv hPb hU' hxy hadj T i1 i0
  obtain ⟨L, _, _, _, hXt⟩ := hX0 l κ F K hl hch hκ hfb hK hF
  obtain ⟨r1, δ01, hR01, hδ01⟩ := LtL_T2_I.k_side hE2 hE3 hT1 hX1 hXt hS hNc u01
  obtain ⟨r2, δ10, hR10, hδ10⟩ := LtL_T2_I.k_side hE2 hE3 hT1 hX1 hXt hS hNc u10
  refine ⟨δ01, δ10, hR01, hR10, ?_⟩
  have hb2 : ∀ i : Fin T.w, 2 • T.b (Pi.single i (1 / 2 : ℚ_[2])) = 0 := by
    intro i
    rw [← map_nsmul]
    apply (T.ker _).mpr
    intro k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  let Pv : Fin T.w → Pt a := fun i => pu a u0 (T.b (Pi.single i (1 / 2 : ℚ_[2])))
  have hPl : ∀ i, pl a u0 (Pv i) = T.b (Pi.single i (1 / 2 : ℚ_[2])) := fun i => hplpu _ ⟨2, two_ne_zero, hb2 i⟩
  have hP2 : ∀ i, 2 • Pv i = 0 := fun i => by
    show 2 • pu a u0 _ = 0
    rw [← map_nsmul, hb2, map_zero]
  let ctH : Pt a →+ Pt (algebraMap κ K a) := AddMonoidHom.mk' (fun P => (ct a P : PtL a K)) (fun P Q => ct_add₂ P Q)
  have hct : ∀ (r : ℕ) (P : Pt a), 2 • P = 0 → l ^ r • (ct a P : PtL a K) = ct a P := by
    intro r P hP
    have : l ^ r • ctH P = ctH P := by rw [← map_nsmul, odd_smul hlo r P hP]
    exact this
  have hA : δ10 (ct a (Pv i0)) = ct a (Pv i1) := by
    rw [hδ10, hPl, hu10 _ (hb2 i0), LtL_T2_G.matrixUnit_apply_eq_single, Pi.single_eq_same]
    exact hct r2 _ (hP2 i1)
  have hC : δ01 (ct a (Pv i0)) = 0 := by
    rw [hδ01, hPl, hu01 _ (hb2 i0), LtL_T2_G.matrixUnit_apply_eq_single, Pi.single_eq_of_ne hi01.symm, Pi.single_zero, map_zero,
      map_zero]
    show l ^ r1 • (ct a (0 : Pt a) : PtL a K) = 0
    rw [ct_zero₂, smul_zero]
  intro h
  have h' := DFunLike.congr_fun h (ct a (Pv i0))
  change δ01 (δ10 (ct a (Pv i0))) = δ10 (δ01 (ct a (Pv i0))) at h'
  rw [hC, map_zero, hA] at h'
  have hB : δ01 (ct a (Pv i1)) = ct a (Pv i0) := by
    rw [hδ01, hPl, hu01 _ (hb2 i1), LtL_T2_G.matrixUnit_apply_eq_single, Pi.single_eq_same]
    exact hct r1 _ (hP2 i0)
  rw [hB] at h'
  have h0 : Pv i0 = 0 := by
    have e0 : (ct a (0 : Pt a) : PtL a K) = 0 := ct_zero₂
    exact ConstantExtensionPoints.point_image_injective (algebraMap κ K) rfl (h'.trans e0.symm)
  have hb0 : T.b (Pi.single i0 (1 / 2 : ℚ_[2])) = 0 := by rw [← hPl, h0, map_zero]
  have := (T.ker _).mp hb0 i0
  rw [Pi.single_eq_same, half_norm] at this
  norm_num at this

end PadicSections.G.LtL_T2_J

namespace PadicSections.G.LocalCurveModels

theorem T2_of (hQA : H.QuadraticDegreeAlgebra) (hPG : H.DegreeParallelogramLaw) (hT0 : T0) (hT1 : T1) (hKE : H.GenericPointStatement₄) (hIz : H.PointMapFibreStatement) (hE1 : E1) (hE2 : E2)
    (hE3 : E3) (hX0 : X0) (hX1 : X1) (hZE : H.FrobeniusPointsStatement) (hTB : PadicSections.G.ArtinSchreierPicard.PicardTorsionBasisExists) (hDeg : PadicSections.V.PrincipalDivisorDegreeZero₄.{0}) : T2 :=
  PadicSections.G.LtL_T2_F.quaternion_endomorphisms_of_noncommuting_pair hQA hPG hT0 hT1 hKE hIz hE1 hE2 hE3 hX0
    (PadicSections.G.LtL_T2_J.exists_noncommuting_pair_of hKE hE2 hE3 hDeg hZE hTB hT1 hX0 hX1)

end PadicSections.G.LocalCurveModels
