import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.InvariantFrame.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.InvariantFrame.NormalisedCocycle

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.InvariantFrame
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ConstantClassPlane.BoundedCocycles Matrix PowerSeries

noncomputable section

theorem invariantFrame_of_freeness_of_jetTrivial_atEveryPrime (p : ℕ) [Fact p.Prime] :
    Orth_Cut → TateAlgebraModuleAlmostOrthonormalBasisLattice → Coc_Cut → Lam_Cut → twistedCocycleJetTrivialAtEveryPrime p → horizontalCyclesFree₂AtEveryPrime p → invariantFrameExists₂AtEveryPrime p := by
  intro hO hL hC hLa hJ hFr h R D
  obtain ⟨CE, n0, hFr⟩ := hFr h R D
  obtain ⟨M, hM, hone⟩ := exists_frame_normalised_cocycle_atEveryPrime D hO hL hJ
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hA : (1 : ℝ) ≤ (p : ℝ) ^ 3 := one_le_pow₀ hp.le
  have hgood : ∀ n, n0 ≤ n → ∃ e1 g1 c, D.Frame n ⊤ CE e1 g1 ∧ frameCocycleRelationAtEveryPrime D e1 c ∧
      (∀ σ, (c σ).map constantCoeff = 1) ∧ ∀ σ i k j, ‖coeff j (c σ i k)‖ * D.ρ n ^ j ≤ M := by
    intro n hn
    obtain ⟨e, g, hF, hsp⟩ := hFr n hn
    exact hone n CE e g hF hsp
  by_cases hm : Nonempty (Fin D.m)
  swap
  · refine ⟨CE, n0, fun n hn => ?_⟩
    obtain ⟨e, g, hF, -⟩ := hFr n hn
    have hs : ∀ σ i, wg D.cu (D.star σ (e i) - e i) = 0 := fun σ i => absurd ⟨i⟩ hm
    exact ⟨e, g, frame_subfield_of_star_invariant_atEveryPrime D hF hs, hs⟩
  obtain ⟨i0⟩ := hm
  obtain ⟨a, ha⟩ := hLa D.K D.Γ ((p : ℝ) ^ 3) (fun σ => D.γ (D.κ σ) + D.lg1 σ) D.ax D.isom
    (fun σ τ => by simp only [kappa_mul_cocycle₂_atEveryPrime, (D.toPBAtEveryPrime.β_add _ _).2, D.γ_act, D.lg1_mul, smul_add]; ring)
    (fun ε hε => by
      obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (M / ε) hp
      obtain ⟨e, g, c, hF, hc, hc0, hb⟩ := hgood (n0 + N) (Nat.le_add_right _ _)
      obtain ⟨H, gh, hH, -, hdet, hg⟩ := exists_finiteIndex_cocycle_trivial_modXPow_atEveryPrime D hJ (fun i => ⟨(hF.1 i).1.2.1, (hF.1 i).1.2.2.1⟩) hF.2.1 hc 2
      obtain ⟨h1, w, h2⟩ := coeff_one_diag_cocycle_and_coboundary c hc0 (cocycle_of_frameCocycleRelation_atEveryPrime D hF hc).2 (fun σ => D.γ (D.κ σ) + D.lg1 σ) i0 H gh hdet hg
      refine ⟨fun σ => coeff 1 (c σ i0 i0), H, w, h1, fun σ => ?_, hH, h2⟩
      have h3 := hb σ i0 i0 1
      rw [pow_one] at h3
      have h4 : (p : ℝ) ^ N ≤ D.ρ (n0 + N) := pow_le_pow_right₀ hp.le (Nat.le_add_left _ _)
      rw [div_lt_iff₀ hε] at hN
      have h5 := D.toPBAtEveryPrime.ρ_pos (n0 + N)
      refine le_of_mul_le_mul_right (h3.trans ?_) h5
      nlinarith)
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ((p : ℝ) ^ 3 * M) hp
  refine ⟨CE * (p : ℝ) ^ j, n0, fun n hn => ?_⟩
  obtain ⟨e, g, c, hF, hc, hc0, hb⟩ := hgood (n + j) (hn.trans (Nat.le_add_right _ _))
  obtain ⟨G, hG0, hGb, hG⟩ := hC D.K D.Γ ((p : ℝ) ^ 3) M (D.ρ (n + j)) D.m c hA hM (D.toPBAtEveryPrime.ρ_pos _) D.ax D.isom hb hc0
    (cocycle_of_frameCocycleRelation_atEveryPrime D hF hc).2 (fun k => by
      obtain ⟨H, gh, hH, -, hdet, hg⟩ := exists_finiteIndex_cocycle_trivial_modXPow_atEveryPrime D hJ (fun i => ⟨(hF.1 i).1.2.1, (hF.1 i).1.2.2.1⟩) hF.2.1 hc k
      refine ⟨H, es a • gh, hH, by rwa [map_constantCoeff_es_smul], fun σ hσ i l j hj => ?_⟩
      have h1 := hg σ hσ
      rw [show D.γ (D.κ σ) + D.lg1 σ = σ • a - a from ha σ] at h1
      rw [Matrix.sub_apply, map_sub, sub_eq_zero]
      exact matrixModXPow_iff.mp (matrixModXPow_expSeries_smul σ (c σ) gh a h1) i l j hj)
  have hAM : 0 < (p : ℝ) ^ 3 * M := by positivity
  have hρ := D.toPBAtEveryPrime.ρ_pos n
  have hρ' := D.toPBAtEveryPrime.ρ_pos (n + j)
  obtain ⟨G1, hG1, hG1v⟩ := exists_tateMatrix_isUnit_det (τ := D.ρ (n + j) / ((p : ℝ) ^ 3 * M)) hρ
    (by
      rw [lt_div_iff₀ hAM, show D.ρ (n + j) = D.ρ n * (p : ℝ) ^ j from pow_add _ _ _]
      exact mul_lt_mul_of_pos_left hj hρ) G hG0
    (fun i k l => by
      rw [div_pow, inv_div, le_div_iff₀ (by positivity)]; exact hGb i k l)
  obtain ⟨g', hF'⟩ := exists_frame_lower_level_atEveryPrime D hF
  have hF2 := frame_change_of_isUnit_det₂_atEveryPrime D hF' G1 hG1
  have e1 : tateMatrixToSeries G1 = G := Matrix.ext hG1v
  rw [e1] at hF2
  have hs : ∀ σ i, wg D.cu (D.star σ (ivC e G i) - ivC e G i) = 0 := by
    intro σ i
    have h1 := wedge_star_frameChange_atEveryPrime D σ e G
    rw [hc σ, seriesCombination_mul, show c σ * ccS σ G = G from hG σ] at h1
    rw [wedge_sub_eq_zero_iff, wedge_ivC]
    exact congrFun h1 i
  exact ⟨_, _, frame_subfield_of_star_invariant_atEveryPrime D hF2 hs, hs⟩

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
