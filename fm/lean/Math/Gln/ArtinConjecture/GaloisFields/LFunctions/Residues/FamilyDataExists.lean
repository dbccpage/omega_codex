import Gln.ArtinConjecture.GaloisFields.LFunctions.Residues.PointwiseResidue
set_option autoImplicit false
open MeasureTheory Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ContourResidueLimit
open ArtinGalois.AW ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ContourShiftClaims ArtinGalois.ContourResidueClaims

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

theorem exists_env_of_choiceEx (ax : W.Ax c) (hCE : ArtinGalois.MeanValueIntermediateSteps.ChoiceEx) :
    ∃ T₀ : ℝ, ∀ i, T₀ ≤ W.T i → Env W c i := by
  obtain ⟨K1, T1, -, hT1⟩ := hCE B c W ax
  obtain ⟨T2, hT2⟩ := ax.a4.zero_repulsion (c.C₁ + 1)
  have hϑ := theta_pos' c
  refine ⟨max (max T1 T2) (max 30 (Real.exp (max 4 (30 / c.ϑ)))), fun i hi => ?_⟩
  have hT1' : T1 ≤ W.T i := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hi
  have hT2' : T2 ≤ W.T i := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hi
  have hT30 : 30 ≤ W.T i := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hi
  have hTe : Real.exp (max 4 (30 / c.ϑ)) ≤ W.T i := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hi
  have hParameterPos : 0 < W.T i := by linarith
  have hL : max 4 (30 / c.ϑ) ≤ W.𝓛 i := by
    unfold TowerWithFamilies.𝓛
    rw [Real.le_log_iff_exp_le hParameterPos]; exact hTe
  have hL4 : 4 ≤ W.𝓛 i := le_trans (le_max_left _ _) hL
  have hLϑ : 30 / c.ϑ ≤ W.𝓛 i := le_trans (le_max_right _ _) hL
  have hL0 : 0 < W.𝓛 i := by linarith
  have hL1 : (1 : ℝ) ≤ W.𝓛 i := by linarith
  have inv1 : W.𝓛 i ^ (-1 : ℝ) = W.ι i := by rw [Real.rpow_neg_one]; unfold TowerWithFamilies.ι; rw [one_div]
  have hι4 : W.ι i ≤ 1 / 4 := by
    unfold TowerWithFamilies.ι; rw [div_le_div_iff₀ hL0 (by norm_num)]; linarith
  have hιϑ : W.ι i ≤ c.ϑ / 30 := by
    unfold TowerWithFamilies.ι; rw [div_le_div_iff₀ hL0 (by norm_num)]
    rw [div_le_iff₀ hϑ] at hLϑ; linarith
  have hιpos : 0 < W.ι i := by unfold TowerWithFamilies.ι; positivity
  have mono : ∀ x y : ℝ, x ≤ y → W.𝓛 i ^ x ≤ W.𝓛 i ^ y := fun x y hxy => Real.rpow_le_rpow_of_exponent_le hL1 hxy
  have p2 := mono (-2) (-1) (by norm_num)
  have p3 := mono (-3) (-1) (by norm_num)
  have p4 := mono (-4) (-1) (by norm_num)
  have n2 : 0 ≤ W.𝓛 i ^ (-2 : ℝ) := Real.rpow_nonneg hL0.le _
  have n3 : 0 ≤ W.𝓛 i ^ (-3 : ℝ) := Real.rpow_nonneg hL0.le _
  have n4 : 0 ≤ W.𝓛 i ^ (-4 : ℝ) := Real.rpow_nonneg hL0.le _
  have n5 : 0 ≤ W.𝓛 i ^ (-5 : ℝ) := Real.rpow_nonneg hL0.le _
  have e4 : W.𝓛 i ^ (-4 : ℝ) = W.𝓛 i ^ (-1 : ℝ) * W.𝓛 i ^ (-3 : ℝ) := by
    rw [← Real.rpow_add hL0]; norm_num
  have e5 : W.𝓛 i ^ (-5 : ℝ) = W.𝓛 i ^ (-1 : ℝ) * W.𝓛 i ^ (-4 : ℝ) := by
    rw [← Real.rpow_add hL0]; norm_num
  have e4' : W.𝓛 i ^ (-4 : ℝ) = W.𝓛 i ^ (-2 : ℝ) * W.𝓛 i ^ (-2 : ℝ) := by
    rw [← Real.rpow_add hL0]; norm_num
  have e5' : W.𝓛 i ^ (-5 : ℝ) = W.𝓛 i ^ (-2 : ℝ) * W.𝓛 i ^ (-3 : ℝ) := by
    rw [← Real.rpow_add hL0]; norm_num
  rw [inv1] at p2 p3 p4 e4 e5
  have q4 : W.𝓛 i ^ (-4 : ℝ) ≤ W.ι i / 4 := by rw [e4]; nlinarith
  have q5 : W.𝓛 i ^ (-5 : ℝ) ≤ W.ι i / 4 := by rw [e5]; nlinarith
  have q4' : W.𝓛 i ^ (-4 : ℝ) ≤ W.𝓛 i ^ (-2 : ℝ) / 4 := by rw [e4']; nlinarith
  have q5' : W.𝓛 i ^ (-5 : ℝ) ≤ W.𝓛 i ^ (-2 : ℝ) / 4 := by rw [e5']; nlinarith
  have hdl : dl W i = W.𝓛 i ^ (-4 : ℝ) := rfl
  have hH : 0 ≤ W.H c i := by unfold TowerWithFamilies.H; exact Real.rpow_nonneg hParameterPos.le _
  have hHE : 30 * W.H c i ≤ W.T i ^ (c.C₁ + 1) := by
    unfold TowerWithFamilies.H; rw [Real.rpow_add hParameterPos, Real.rpow_one]
    have := Real.rpow_nonneg hParameterPos.le c.C₁
    nlinarith
  have hcE : ∀ π, W.Pool c i π → B.rank π ≤ c.R ∧ B.cond π ≤ W.T i ^ (c.C₁ + 1) := fun π hp =>
    ⟨hp.1, le_trans hp.2 (by unfold TowerWithFamilies.H; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))⟩
  refine ⟨by linarith, ?_, ?_, ?_, by rw [hdl]; exact n4, hH, by linarith, n5, ?_, (hT1 i hT1').2⟩
  · rw [hdl]; linarith
  · rw [hdl]; linarith
  · rw [hdl]; linarith
  · intro π π₁ π₂ z₁ z₂ hp hp₁ hp₂ hi₁ hi₂ hr₁ hr₂ h₁ h₂
    refine hT2 (W.T i) hT2' π π₁ π₂ z₁ z₂ ?_ ?_ h₁ h₂
    · intro ρ hρ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
      rcases hρ with rfl | rfl | rfl
      · exact hcE _ hp
      · exact hcE _ hp₁
      · exact hcE _ hp₂
    · intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨by linarith, hr₁⟩
      · exact ⟨by linarith, hr₂⟩

end ArtinGaloisProofs.ContourResidueLimit
