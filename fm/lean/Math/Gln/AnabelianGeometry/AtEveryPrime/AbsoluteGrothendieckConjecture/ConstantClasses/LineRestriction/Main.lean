import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.LineRestriction.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.StepStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.LevelRing
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LineRestriction.LowCoefficients
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LineRestriction.DivisibleCombination

namespace AbsoluteGrothendieck.ConstantClassPlane.Line
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Matrix

noncomputable section

theorem lineBounds_of_almostOrthonormalBasis_atEveryPrime (p : ℕ) [Fact p.Prime] : Gfx_Cut → TateAlgebraModuleAlmostOrthonormalBasisLattice → Line_Cut_atEveryPrime p := by
  classical
  intro hGfx hLat h R D CE C
  have hκ : 0 < ‖D.cr‖ := norm_pos_iff.2 D.planeConstantNeZero
  obtain ⟨CL, -, hCL⟩ := hLat p D.m Fact.out
  obtain ⟨K1, i1, i2, i3, φ, t, hφ, ht, hG⟩ := hGfx D.K ‖D.cr‖⁻¹ (inv_pos.2 hκ)
  haveI : CharZero K1 := (RingHom.charZero_iff φ.injective).1 inferInstance
  rw [← ht] at hG
  obtain ⟨CY, hCY, hW⟩ := exists_cycle_origin_eq_sum_components_atEveryPrime D
  let T0 : Matrix (Fin R) (Fin R) D.K := D.T.map fun f => co f 0 0
  obtain ⟨N, hN⟩ := (Set.finite_range (fun x : Fin R × Fin R => ‖(1 - T0.map φ) x.1 x.2‖)).bddAbove
  have hN' : ∀ i k, ‖(1 - T0.map φ) i k‖ ≤ |N| := fun i k => (hN ⟨(i, k), rfl⟩).trans (le_abs_self N)
  let M : ℝ := CY / ‖D.cr‖ * |C| * (|CL| ^ 2 * |C|)
  have hM : 0 ≤ M := by positivity
  have hb1 : 0 ≤ M * (CY / ‖D.cr‖ * |C|) := by positivity
  have hb2 : 0 ≤ |N| * (M * (|C| / ‖D.cr‖)) := by positivity
  refine ⟨M * (CY / ‖D.cr‖ * |C|) + |N| * (M * (|C| / ‖D.cr‖)), ?_⟩
  intro n n' e g V q hF hT Y g0 hY hg0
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
  refine ⟨fun r r' => ?_, fun r0 v hv hvX r => ?_⟩
  · have h1 := hY2 r r'
    rw [← hgi, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, Matrix.map_apply, hφ] at h1
    refine (mul_le_mul_of_nonneg_right h1 hP.le).trans ((le_of_eq ?_).trans (le_add_of_nonneg_right hb2))
    rw [hrP]; field_simp
  · let la : Fin D.m → D.K := fun k => (Yᵀ * g0⁻¹) r0 k
    have hvan := fun r => combination_low_coeff_eq_sum_components_atEveryPrime D.toPBAtEveryPrime (fun f g hfg => (hI f g hfg).1) (fun k => hf k r) la (hv r ▸ hvX r)
    have heig := eigen_low_coeff_combination (fun k => (hH k).1.2.1) la fun r => (hvan r).1
    have hmv : ∀ x y : Fin R → D.K, (∀ i, ∑ j, co (D.T i j) 0 0 * x j = y i) →
        T0.map φ *ᵥ (fun j => φ (x j)) = fun j => φ (y j) := fun x y hxy => funext fun i => by
      rw [← hxy i, map_sum]
      simp only [map_mul]
      rfl
    have h1 := norm_le_of_mulVec_eq_zero Ξ (G0 := G0) (G1 := G1) (T := T0.map φ) (a0 := fun k r ξ => φ (co (f k r ξ) 0 0))
      (a1 := fun k r ξ => φ (co (f k r ξ) 1 0)) (a2 := fun k r ξ => φ (co (f k r ξ) 0 1)) (t := t)
      (μ := fun j => ((Y.map φ)ᵀ * G0 * H0) r0 j) (la := fun k => φ (la k))
      (c1 := fun r => φ (∑ k, la k * co (e k r) 1 0)) (c2 := fun r => φ (∑ k, la k * co (e k r) 0 1))
      (Y := fun k r => φ (co (e k r) 0 0)) (B := |C| / D.r n) hM (abs_nonneg N) (by positivity)
      (fun k => by
        have h2 : (Yᵀ * g0⁻¹).map φ = (Y.map φ)ᵀ * G0 * H0 * G0ᵀ := by
          rw [Matrix.map_mul, hgi, Matrix.transpose_map]
          simp only [Matrix.mul_assoc]
        exact congrFun (congrFun h2 r0) k)
      (hμ r0) hN' (fun j r ξ hξ => (le_div_iff₀ hr).2 (hu' r ξ hξ j).2)
      (fun r => by rw [(hvan r).2.1]; simp only [map_sum, map_mul])
      (fun r => by rw [(hvan r).2.2]; simp only [map_sum, map_mul])
      (fun k r => by rw [(low_order_coeffs_of_combination_atEveryPrime D.toPBAtEveryPrime (hf k r)).1, map_sum])
      ((hmv _ 0 fun i => (heig i).1).trans (funext fun j => map_zero φ))
      (hmv _ _ fun i => (heig i).2) (fun k => hmv _ _ fun i => (eigensection_first_order_coeff (hH k).1.2.1 i).1) r
    have h3 : PowerSeries.coeff 1 (v r) = ∑ k, la k * co (e k r) 1 0 := by
      rw [hv r]
      simp only [map_sum, PowerSeries.coeff_C_mul, coeff_restrictYZero, la]
    rw [hφ, ← h3] at h1
    refine (mul_le_mul_of_nonneg_right h1 hP.le).trans ((le_of_eq ?_).trans (le_add_of_nonneg_left hb1))
    rw [hrP]; field_simp

end

end AbsoluteGrothendieck.ConstantClassPlane.Line
