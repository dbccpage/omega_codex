import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.OriginBounds.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Frames
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.OriginBounds.SecondCoefficient
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.OriginBounds.WeightOneRelations

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Line Matrix

noncomputable section

section
variable {p : ℕ} [Fact p.Prime] {h R m : ℕ}

theorem sum_mul_co_origin_eq_zero_atEveryPrime (D : PBAtEveryPrime p h) {n : ℕ} {Ξ : Finset (Fin h → ℤ_[p])}
    (hI : ∀ f g, Rep D.β (D.r n) f Ξ g → (∃ f', IsHolomorphicOverRadius D.β (D.r n) f' ∧ f = PowerSeries.X * f') →
      ∀ a ∈ Ξ, PowerSeries.constantCoeff (g a) = 0)
    {e : Fin m → IteratedPowerSeries D.K} {f : Fin m → (Fin h → ℤ_[p]) → IteratedPowerSeries D.K} (hf : ∀ k, D.IsLevelDecomposition₂ n D.F (e k) Ξ (f k))
    (la : Fin m → D.K)
    (hv : ∃ v', IsHolomorphicOverRadius D.β (D.r n) v' ∧ ∑ k, PowerSeries.C (la k) * restrictYZero (e k) = PowerSeries.X * v') :
    ∀ ξ ∈ Ξ, ∑ k, la k * co (f k ξ) 0 0 = 0 := by
  have hr := D.r_pos n
  have h0 : ∀ ξ ∈ Ξ, ∑ k, la k * co (f k ξ) 0 0 = 0 := fun ξ hξ => by
    have h1 := hI _ (fun a => ∑ k, PowerSeries.C (la k) * restrictYZero (f k a)) ⟨?_, fun a ha => ?_⟩ hv ξ hξ
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sum] at h1
      simpa only [PowerSeries.coeff_C_mul, coeff_restrictYZero] using h1
    · simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [(hf k).1, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, restrictYZero_planeExp]
      ring
    · have h4 : (∑ k, PowerSeries.C (la k) * restrictYZero (f k a)) ∈ TT D.K (D.r n) := by
        refine Subring.sum_mem _ fun k _ => Subring.mul_mem _ (mem_tateAlgebra_of_convergent hr ?_)
          (mem_tateAlgebra_of_convergent hr (converges_restrictYZero_of_twoVarTate hr (D.ρ_pos n) ((hf k).2 a ha).1))
        have h2 := converges_restrictYZero_of_twoVarTate hr (D.ρ_pos n) (twoVarTate_planeConst_and_gaussNorm hr (D.ρ_pos n) (la k)).1
        simpa [restrictYZero, kC] using h2
      rw [mem_TT, abs_of_pos hr] at h4
      exact h4
  exact h0

end

theorem originBounds_of_almostOrthonormalBasis_atEveryPrime (p : ℕ) [Fact p.Prime] : Gfx_Cut → TateAlgebraModuleAlmostOrthonormalBasisLattice → originBoundsWeightOnePartAtEveryPrime p := by
  classical
  intro hGfx hLat h R D C CE
  have hκ : 0 < ‖D.cr‖ := norm_pos_iff.2 D.planeConstantNeZero
  obtain ⟨CL, -, hCL⟩ := hLat p D.m Fact.out
  obtain ⟨K1, i1, i2, i3, φ, t, hφ, ht, hG⟩ := hGfx D.K ‖D.cr‖⁻¹ (inv_pos.2 hκ)
  have : CharZero K1 := (RingHom.charZero_iff φ.injective).1 inferInstance
  rw [← ht] at hG
  obtain ⟨CY, hCY, hW⟩ := norm_weight_one_value_le_div_radius_atEveryPrime (m := D.m) D hφ t
  obtain ⟨C1, hC1, hE⟩ := norm_second_coefficient_le_atEveryPrime (m := D.m) D hφ t
  let M : ℝ := CY / ‖D.cr‖ * |C| * (|CL| ^ 2 * |C|)
  have hM : 0 ≤ M := by positivity
  have hb1 : 0 ≤ M * (CY / ‖D.cr‖ * |C|) := by positivity
  have hb2 : 0 ≤ C1 / ‖D.cr‖ * (M * |C|) := by positivity
  refine ⟨M * (CY / ‖D.cr‖ * |C|) + C1 / ‖D.cr‖ * (M * |C|), 0, ?_⟩
  intro n _ e g V q hF hT Y g0 hY hg0
  obtain ⟨hH, -, hg, -, -⟩ := hF
  obtain ⟨hV, hq, hq0, hd, hVe, hGr⟩ := hT
  have hr := D.r_pos n
  have hρ := D.ρ_pos n
  have hP : (0 : ℝ) < (p : ℝ) ^ n := hρ
  have hrP : D.r n = (p : ℝ) ^ n * ‖D.cr‖ := rfl
  obtain ⟨c, -, hc0, hcr, hne⟩ := D.r_val n
  obtain ⟨Ξ, hΞ0, hΞ1, -, -, hI⟩ := (D.hInd D.K D.io h D.β D.io_norm D.β_lin).2 (D.r n) hr ⟨c, hcr⟩ hne
  have hΞ : D.IsLevelTransversal n Ξ := ⟨hΞ0, hΞ1⟩
  choose f hf using fun k r => D.A_rep le_rfl hΞ ((hH k).1.2.2.2 r)
  have hp1 : ‖(p : K1)‖ = (p : ℝ)⁻¹ := by rw [← map_natCast φ, hφ, D.norm_p]
  obtain ⟨G, H0, hH0, hinv, hu⟩ := li_key hφ hG hr hρ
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
  set G0 : Matrix (Fin D.m) (Fin D.m) K1 := G.map PowerSeries.constantCoeff with hG0
  have hgi : (g0⁻¹).map φ = G0 * H0 * G0ᵀ := by
    have h1 : IsUnit g0.det := by
      have h2 := congrArg Matrix.det hinv
      rw [Matrix.det_mul, Matrix.det_one, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at h2
      exact isUnit_iff_ne_zero.2 fun h0 => by simp [h0] at h2
    have h3 : g0.map φ * (g0⁻¹).map φ = 1 := by
      rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ h1, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [← Matrix.one_mul ((g0⁻¹).map φ), ← hinv, Matrix.mul_assoc, h3, Matrix.mul_one]
  have h0 : 0 ≤ CY / D.r n * |C| := by positivity
  have hYG : ∀ r j, ‖((Y.map φ)ᵀ * G0) r j‖ ≤ CY / D.r n * |C| := fun r j => by
    have h1 := hW n Ξ hΞ e f (fun k => G k j) |C| (abs_nonneg C) (fun k => ⟨(hH k).1.2.1, (hH k).1.2.2.1⟩) hf
      (fun r ξ hξ => hu' r ξ hξ j) r
    simp only [← hY] at h1
    exact h1
  have hMe : CY / D.r n * |C| * (|CL| ^ 2 * (|C| * (p : ℝ) ^ n)) = M := by
    simp only [M, hrP]; field_simp
  have hμ : ∀ r j, ‖((Y.map φ)ᵀ * G0 * H0) r j‖ ≤ M := fun r j =>
    (norm_sum_mul_le_mul Finset.univ _ _ h0 (by positivity) (fun i _ => hYG r i) (fun i _ => hH0 i j)).trans hMe.le
  have hYg : (Yᵀ * g0⁻¹).map φ = (Y.map φ)ᵀ * G0 * H0 * G0ᵀ := by
    rw [Matrix.map_mul, hgi, Matrix.transpose_map]
    simp only [Matrix.mul_assoc]
  refine ⟨fun r r' => ?_, fun r0 v hv hvX hv1 r => ?_⟩
  · have h4 : (Yᵀ * g0⁻¹ * Y).map φ = (Y.map φ)ᵀ * G0 * H0 * ((Y.map φ)ᵀ * G0)ᵀ := by
      rw [Matrix.map_mul, hYg]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have h1 : ‖((Y.map φ)ᵀ * G0 * H0 * ((Y.map φ)ᵀ * G0)ᵀ) r r'‖ ≤ M * (CY / D.r n * |C|) :=
      norm_sum_mul_le_mul Finset.univ _ _ hM h0 (fun i _ => hμ r i) (fun i _ => hYG r' i)
    rw [← h4, Matrix.map_apply, hφ] at h1
    refine (mul_le_mul_of_nonneg_right h1 hP.le).trans ((le_of_eq ?_).trans (le_add_of_nonneg_right hb2))
    rw [hrP]; field_simp
  · have hco : ∀ q i, PowerSeries.coeff i (v q) = ∑ k, (Yᵀ * g0⁻¹) r0 k * co (wg D.cu (e k) q) i 0 := fun q i => by
      rw [hv q]
      simp only [map_sum, PowerSeries.coeff_C_mul, coeff_restrictYZero]
    have h1 := hE n Ξ e f (fun k => ∑ j, PowerSeries.C (((Y.map φ)ᵀ * G0 * H0) r0 j) * G k j) (M * |C|)
      (fun k => (Yᵀ * g0⁻¹) r0 k) (by positivity) (fun k => (hH k).1.2.1) hf
      (fun q ξ hξ i => by
        have h2 : ∑ k, (∑ j, PowerSeries.C (((Y.map φ)ᵀ * G0 * H0) r0 j) * G k j) * restrictToLine₂ φ t (f k q ξ) =
            ∑ j, PowerSeries.C (((Y.map φ)ᵀ * G0 * H0) r0 j) * ∑ k, G k j * restrictToLine₂ φ t (f k q ξ) := by
          simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
        rw [h2, map_sum, ← le_div_iff₀ (pow_pos hr i), mul_div_assoc]
        simp only [PowerSeries.coeff_C_mul]
        exact norm_sum_mul_le_mul _ _ _ hM (by positivity) (fun j _ => hμ r0 j)
          fun j _ => (le_div_iff₀ (pow_pos hr i)).2 (hu' q ξ hξ j i))
      (fun k => by
        simp only [map_sum, map_mul, PowerSeries.constantCoeff_C]
        exact (congrFun (congrFun hYg r0) k).symm)
      (fun q => sum_mul_co_origin_eq_zero_atEveryPrime D.toPBAtEveryPrime (fun f g hfg => (hI f g hfg).1) (fun k => hf k q) _ (hv q ▸ hvX q))
      (fun q => (hco q 1).symm.trans (hv1 q)) r
    rw [← hco] at h1
    refine (mul_le_mul_of_nonneg_right h1 hP.le).trans ((le_of_eq ?_).trans (le_add_of_nonneg_left hb1))
    rw [hrP]; field_simp

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
