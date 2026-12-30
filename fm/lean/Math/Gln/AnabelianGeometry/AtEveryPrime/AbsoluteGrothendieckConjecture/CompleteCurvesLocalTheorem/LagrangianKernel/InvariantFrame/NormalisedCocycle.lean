import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.InvariantFrame.NormalisedCocycle
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.InvariantFrame.FormalTrivialisation

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.InvariantFrame
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ConstantClassPlane.BoundedCocycles Matrix PowerSeries

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} (D : ConstantClassModuloVectorDataAtEveryPrime p h R)

theorem exists_frame_normalised_cocycle_atEveryPrime (hO : Orth_Cut) (hL : TateAlgebraModuleAlmostOrthonormalBasisLattice) (hJ : twistedCocycleJetTrivialAtEveryPrime p) : ∃ M : ℝ, 1 ≤ M ∧
    ∀ (n : ℕ) (CE : ℝ) (e : Fin D.m → Fin R → IteratedPowerSeries D.K)
    (g : Matrix (Fin D.m) (Fin D.m) (TT D.K (D.ρ n))), D.Frame n ⊤ CE e g →
    (∀ w, D.IsHorizontalCycle₂ n ⊤ w → ∃ f : Fin D.m → TT D.K (D.ρ n),
      wg D.cu (w - ∑ i, (C (f i : PowerSeries D.K) : IteratedPowerSeries D.K) • e i) = 0) →
    ∃ e1 g1 c, D.Frame n ⊤ CE e1 g1 ∧ frameCocycleRelationAtEveryPrime D e1 c ∧ (∀ σ, (c σ).map constantCoeff = 1) ∧
      ∀ σ i k j, ‖coeff j (c σ i k)‖ * D.ρ n ^ j ≤ M := by
  obtain ⟨C0, hC0, hL⟩ := exists_frame_bounded_cocycle₂_atEveryPrime D hL
  obtain ⟨M, hM, hO⟩ := exists_bounded_matrix_coboundary hO p D.m (Fact.out : p.Prime).one_lt ((p : ℝ) ^ 3) C0 hC0.le
  refine ⟨max 1 (M * C0), le_max_left _ _, fun n CE e g hF hsp => ?_⟩
  obtain ⟨e1, g1, c, hF1, hc, hb⟩ := hL n CE e g hF hsp
  obtain ⟨hc1, hcm⟩ := cocycle_of_frameCocycleRelation_atEveryPrime D hF1 hc
  obtain ⟨H, gh, -, hH, hdet, hg⟩ := exists_finiteIndex_cocycle_trivial_modXPow_atEveryPrime D hJ (fun i => ⟨(hF1.1 i).1.2.1, (hF1.1 i).1.2.2.1⟩) hF1.2.1 hc 1
  obtain rfl := hH rfl
  obtain ⟨B, B', hBB, hB, hB', hfix⟩ := hO D.K D.Γ (fun σ => (c σ).map constantCoeff) (gh.map constantCoeff)
    D.norm_p D.ax D.isom (fun σ i k => by simpa using hb σ i k 0)
    (by simp only [hc1]; exact Matrix.map_one _ (map_zero _) (map_one _))
    (fun σ τ => by simp only [hcm]; rw [Matrix.map_mul, seriesMatrixAction_map_constantCoeff]) hdet
    (fun σ => by
      have := matrixModXPow_one_iff.mp (hg σ (Subgroup.mem_top σ))
      rwa [Matrix.map_mul, map_constantCoeff_es_smul, seriesMatrixAction_map_constantCoeff] at this)
  have hu : IsUnit (B.map (tateAlgebraConstants D.K (D.ρ n))).det := by
    have := (Matrix.isUnit_det_of_right_inverse hBB).map (tateAlgebraConstants D.K (D.ρ n))
    rwa [RingHom.map_det] at this
  have hF2 := frame_change_of_isUnit_det₂_atEveryPrime D hF1 _ hu
  have e1 : tateMatrixToSeries (B.map (tateAlgebraConstants D.K (D.ρ n))) = B.map C := rfl
  have e2 : ∀ σ : D.Γ, ccS σ (B.map C) = (B.map fun a => σ • a).map C := by
    intro σ; ext1 i k; simp [ccS]
  rw [e1] at hF2
  have hρ := D.toPBAtEveryPrime.ρ_pos n
  refine ⟨_, _, _, hF2, frameCocycleRelation_frameChange_atEveryPrime D hc (G' := B'.map C)
    (by rw [← Matrix.map_mul, hBB, Matrix.map_one _ (map_zero _) (map_one _)]), fun σ => ?_, fun σ i k j => ?_⟩
  · have := map_coeff_C_mul_mul_C B' (B.map fun a => σ • a) (c σ) 0
    simp only [coeff_zero_eq_constantCoeff] at this
    rw [e2, this, Matrix.mul_assoc, hfix σ, mul_eq_one_comm.mp hBB]
  · have h1 := congrFun (congrFun (map_coeff_C_mul_mul_C B' (B.map fun a => σ • a) (c σ) j) i) k
    rw [Matrix.map_apply] at h1
    rw [e2, h1]
    have h2 := norm_matrix_mul_apply_le₂ (a := M * (C0 / D.ρ n ^ j)) (B := B.map fun a => σ • a) (by positivity) zero_le_one
      (norm_matrix_mul_apply_le₂ (B := (c σ).map (coeff j)) (by positivity) (by positivity) hB'
        (fun i k => (le_div_iff₀ (by positivity)).mpr (hb σ i k j)))
      (fun i k => by rw [Matrix.map_apply, D.isom]; exact hB i k) i k
    refine le_trans ?_ (le_max_right _ _)
    rw [← le_div_iff₀ (by positivity), mul_div_assoc]
    simpa using h2

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
