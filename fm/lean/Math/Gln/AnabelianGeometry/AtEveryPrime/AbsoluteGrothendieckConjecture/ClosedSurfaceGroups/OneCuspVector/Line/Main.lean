import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.Line.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.Line.TorsionPointBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.Line.LowCoefficients

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Line
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Matrix

noncomputable section

theorem lineBoundsAtOrigin_of_almostOrthonormalBasis_atEveryPrime (p : ℕ) [Fact p.Prime] : Gfx_Cut → TateAlgebraModuleAlmostOrthonormalBasisLattice → originAndTorsionPointBoundsAtEveryPrime p := by
  classical
  intro hGfx hLat h R D CE C ψ hψT
  obtain ⟨n0, hn0⟩ := val_res0_eq_co_torsionTranslation_atEveryPrime D.toPBAtEveryPrime hψT
  have hκ : 0 < ‖D.cr‖ := norm_pos_iff.2 D.planeConstantNeZero
  obtain ⟨CL, -, hCL⟩ := hLat p D.m Fact.out
  obtain ⟨K1, i1, i2, i3, φ, t, hφ, ht, hG⟩ := hGfx D.K ‖D.cr‖⁻¹ (inv_pos.2 hκ)
  haveI : CharZero K1 := (RingHom.charZero_iff φ.injective).1 inferInstance
  rw [← ht] at hG
  obtain ⟨CY, hCY, hW⟩ := eigensection_co_zero_eq_sum_atEveryPrime D
  let T0 : Matrix (Fin R) (Fin R) D.K := D.T.map fun f => val D.β ψ (restrictYZero f)
  obtain ⟨N, hN⟩ := (Set.finite_range (fun x : Fin R × Fin R => ‖(1 - T0.map φ) x.1 x.2‖)).bddAbove
  have hN' : ∀ i k, ‖(1 - T0.map φ) i k‖ ≤ |N| := fun i k => (hN ⟨(i, k), rfl⟩).trans (le_abs_self N)
  let M : ℝ := CY / ‖D.cr‖ * |C| * (|CL| ^ 2 * |C|)
  have hM : 0 ≤ M := by positivity
  have hb1 : 0 ≤ M * (CY / ‖D.cr‖ * |C|) := by positivity
  have hb2 : 0 ≤ |N| * (M * (|C| / ‖D.cr‖)) := by positivity
  refine ⟨M * (CY / ‖D.cr‖ * |C|) + |N| * (M * (|C| / ‖D.cr‖)), n0, ?_⟩
  intro n hn n' e g V q hF hT Y g0 hY hg0
  obtain ⟨hH, -, hg, -, -⟩ := hF
  obtain ⟨hV, hq, hq0, hd, hVe, hGr⟩ := hT
  have hr := D.r_pos n
  have hρ := D.ρ_pos n
  have hP : (0 : ℝ) < (p : ℝ) ^ n := hρ
  have hrP : D.r n = (p : ℝ) ^ n * ‖D.cr‖ := rfl
  obtain ⟨c, -, hc0, hcr, hne⟩ := D.r_val n
  obtain ⟨Ξ, hΞ0, hΞ1, -, -, hI⟩ := (D.hInd D.K D.io h D.β D.io_norm D.β_lin).2 (D.r n) hr ⟨c, hcr⟩ hne
  have hΞ : D.IsLevelTransversal n Ξ := ⟨hΞ0, hΞ1⟩
  choose f hf using fun k r => D.A_rep le_rfl hΞ ((hH k).1.1 r)
  obtain ⟨W, hW1, hW2⟩ := hW n Ξ hΞ
  have hp1 : ‖(p : K1)‖ = (p : ℝ)⁻¹ := by rw [← map_natCast φ, hφ, D.norm_p]
  obtain ⟨G0, G1, H0, hH0, hinv, hu⟩ := exists_origin_matrices_key hφ hG hr hρ
    (by rw [ht, hrP]; change (p : ℝ) ^ n = _; field_simp)
    (fun N' => hCL K1 (φ c) (D.r n) N' hp1 ((map_ne_zero φ).2 hc0) ((hφ c).trans hcr))
    (fun i k => (hV i k).1) hq.1 hq0 hd hg (A := |C| * (p : ℝ) ^ n) (by positivity) rfl
    (fun i k => (hGr _ rfl i k).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self C) hP.le) (g2_nonneg hr hρ _))) hg0
  obtain ⟨S, hS⟩ := T2_ring (K := D.K) hr hρ
  obtain ⟨S', hS'⟩ := exists_subring_coeffs_mem_subfield D.F
  have hu' := fun r ξ (hξ : ξ ∈ Ξ) => hu (fun k => f k r ξ) |C| (abs_nonneg C) (fun k => ((hf k r).2 ξ hξ).1)
    (fun l => (hVe l r Ξ (fun a => ∑ i, V i l * f i r a) ⟨by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [(hf i r).1, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring,
      fun a ha => ⟨(hS _).1 (S.sum_mem fun i _ => S.mul_mem ((hS _).2 (hV i l).1) ((hS _).2 ((hf i r).2 a ha).1)),
        (hS' _).1 (S'.sum_mem fun i _ => S'.mul_mem ((hS' _).2 (hV i l).2) ((hS' _).2 ((hf i r).2 a ha).2))⟩⟩
      (D.Xi_sep hΞ) ξ hξ).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (g2_nonneg hr hρ _)))
  have hgi : (g0⁻¹).map φ = G0 * H0 * G0ᵀ := by
    have h1 : IsUnit g0.det := by
      have h2 := congrArg Matrix.det hinv
      rw [Matrix.det_mul, Matrix.det_one, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at h2
      exact isUnit_iff_ne_zero.2 fun h0 => by simp [h0] at h2
    have h3 : g0.map φ * (g0⁻¹).map φ = 1 := by
      rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ h1, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [← Matrix.one_mul ((g0⁻¹).map φ), ← hinv, Matrix.mul_assoc, h3, Matrix.mul_one]
  obtain ⟨hμ, hY2⟩ := norm_transpose_mul_gram_apply_le Ξ (Y := Y.map φ) (G0 := G0) (H0 := H0) (W := fun r r' ξ => φ (W r r' ξ))
    (a := fun k r ξ => φ (co (f k r ξ) 0 0)) (ω := CY / D.r n) (by positivity) (by positivity) (abs_nonneg C)
    (fun k r => by
      rw [Matrix.map_apply, hY, hW2 (e k) (f k) (hf k) (hH k).1.2.1 (hH k).1.2.2 r]
      simp only [map_sum, map_mul])
    (fun r r' ξ => by rw [hφ, le_div_iff₀ hr]; exact hW1 r r' ξ) hH0 (fun j r ξ hξ => (hu' r ξ hξ j).1)
  have hMe : CY / D.r n * |C| * (|CL| ^ 2 * (|C| * (p : ℝ) ^ n)) = M := by
    simp only [M, hrP]; field_simp
  rw [hMe] at hμ hY2
  refine ⟨fun r r' => ?_, fun r0 v c0 hv hvH hvX hvc k r => ?_⟩
  · have h1 := hY2 r r'
    rw [← hgi, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, Matrix.map_apply, hφ] at h1
    refine (mul_le_mul_of_nonneg_right h1 hP.le).trans ((le_of_eq ?_).trans (le_add_of_nonneg_right hb2))
    rw [hrP]; field_simp
  · have h1 := line_bound_at_torsion_point_atEveryPrime D hΞ (fun f g hfg => (hI f g hfg).1) hψT (hn0 n hn).1 (hn0 n hn).2 hφ (t := t)
      (fun i => (hH i).1) hV (q := q) (abs_nonneg C) hM (abs_nonneg N)
      (fun k r u hu a ha => (hVe k r Ξ u hu (D.Xi_sep hΞ) a ha).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C) (g2_nonneg hr hρ _)))
      (fun u h1 h2 j => (hu u |C| (abs_nonneg C) h1 h2 j).2) (μ := fun j => ((Y.map φ)ᵀ * G0 * H0) r0 j)
      (la := fun k => (Yᵀ * g0⁻¹) r0 k)
      (fun k => by
        have h2 : (Yᵀ * g0⁻¹).map φ = (Y.map φ)ᵀ * G0 * H0 * G0ᵀ := by
          rw [Matrix.map_mul, hgi, Matrix.transpose_map]
          simp only [Matrix.mul_assoc]
        exact congrFun (congrFun h2 r0) k)
      (hμ r0) hN' hv hvH hvX hvc k r
    refine (mul_le_mul_of_nonneg_right h1 hP.le).trans ((le_of_eq ?_).trans (le_add_of_nonneg_left hb1))
    rw [hrP]; field_simp

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
