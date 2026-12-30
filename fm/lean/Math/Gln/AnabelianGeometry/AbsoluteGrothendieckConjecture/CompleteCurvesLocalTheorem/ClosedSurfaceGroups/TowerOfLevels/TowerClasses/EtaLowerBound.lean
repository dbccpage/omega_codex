import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Tower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.TowerClasses.ClassesAtPoint
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Steps.DetectingSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Tower.ScalingLemmas
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Persistence.WeightZeroForms

section
namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.EtaLowerBound
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Dc AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Nl AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Cl
variable {X : Ctx p} {A : Arith X.toBase}

theorem exists_le_norm_E_diag (hI : In p) {M : L0.Mod X} (z : Pt M) :
    ∃ s : ℝ, ∀ x, z.Cl x → ∀ a, z.E x a a ≠ 0 → (p : ℝ) ^ (-s) ≤ ‖z.E x a a‖ := by
  obtain ⟨XX, hX⟩ := (hI.cl X M z).2.2.2.1
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h1 : ∀ u : XX × Fin (M.d + 1), ∀ᶠ s : ℝ in atTop, z.E u.1 u.2 u.2 ≠ 0 → (p : ℝ) ^ (-s) ≤ ‖z.E u.1 u.2 u.2‖ :=
    fun u => by
      by_cases h : z.E u.1 u.2 u.2 = 0
      · exact Eventually.of_forall fun _ h' => absurd h h'
      · exact (((tendsto_rpow_atBot_of_base_gt_one _ hp1).comp tendsto_neg_atTop_atBot).eventually
          (ge_mem_nhds (norm_pos_iff.2 h))).mono fun _ h _ => h
  obtain ⟨s, hs⟩ := (eventually_all.2 h1).exists
  refine ⟨s, fun x hx a => ?_⟩
  obtain ⟨u, hu, e⟩ := hX.2.2 x hx
  have := hs (⟨u, hu⟩, a)
  simpa only [Pt.E, (((hI.cl X M z).2.2.2.2.2.2.1 u).2.2.2.1 x e).2] using this

theorem eval_eq_ap_of_sub_mem_span_weight_zero {M : L0.Mod X} {z : Pt M} {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω] {y : Fin (M.d + 1) → Ω}
    {𝒴 : ContinuousPadicComplexHoms p M.V →ₗ[ℂ_[p]] Ω} (h : IsEv z y 𝒴) (φ : ContinuousPadicComplexHoms p M.V) (la : Fin (M.d + 1) → ℂ_[p])
    (hφ : (fun v : M.V => (φ : M.V → ℂ_[p]) v - ∑ j, la j * form (z.c j) (M.ab v)) ∈
      Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ M.V 0)) : 𝒴 φ = ap p la y := by
  have hsub : ∀ k, Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ M.V k) ≤ ContinuousPadicComplexHoms p M.V := fun k =>
    Submodule.span_le.2 fun φ ⟨_, _, _, h⟩ => h.1
  have z0 : ∀ ψ (hψ : ψ ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ M.V 0)), 𝒴 ⟨ψ, hsub 0 hψ⟩ = 0 := fun ψ hψ => by
    induction hψ using Submodule.span_induction with
    | mem ψ hψ => exact h.1 _ hψ
    | zero => exact map_zero 𝒴
    | add f g hf hg a b => exact (map_add 𝒴 ⟨f, hsub 0 hf⟩ ⟨g, hsub 0 hg⟩).trans (by rw [a, b, add_zero])
    | smul s f hf a => exact (map_smul 𝒴 s ⟨f, hsub 0 hf⟩).trans (by rw [a, smul_zero])
  let f : Fin (M.d + 1) → ContinuousPadicComplexHoms p M.V := fun j =>
    ⟨fun v => form (z.c j) (M.ab v), hsub 1 (Submodule.subset_span (z.c_wt j))⟩
  have e : φ = ⟨_, hsub 0 hφ⟩ + ∑ j, la j • f j := Subtype.ext (funext fun v => by simp [f])
  conv_lhs => rw [e, map_add, z0 _ hφ, zero_add, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, h.2 j (f j) fun _ => rfl, Algebra.smul_def]

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.EtaLowerBound
end
