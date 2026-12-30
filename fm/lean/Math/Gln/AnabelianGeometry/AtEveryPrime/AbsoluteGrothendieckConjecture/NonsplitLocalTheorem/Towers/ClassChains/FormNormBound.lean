import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.ClassChains.FormNormBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.GaussFields.GaussPointClasses


section

namespace AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Ee
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
  AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.LevelTower Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.DeterminantFactorization AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Dc
variable {X : CtxAtEveryPrime p}

theorem norm_eval_form_le_div_relIndex₂_atEveryPrime (hI : InAtEveryPrime p) (M : L0.ModAtEveryPrime X) : ∃ c : ℝ, M.IsFull → ∀ (k : ℕ) (M' : L0.ModAtEveryPrime X), M'.IsFull →
    M.IsModPowerKernel k M'.V → ∀ S : Subgroup X.F, M'.V ≤ S → S ≤ M.V →
    ∀ (g : ℕ) (G : GaussField₂ p g) (Y : ContinuousPadicComplexHoms p M'.V →ₗ[ℂ_[p]] G.CC),
      (∀ φ : ContinuousPadicComplexHoms p M'.V, (φ : M'.V → ℂ_[p]) ∈ HomsOfWeight₂ p X.ρ M'.V 0 → Y φ = 0) →
      (∀ s ∈ S, ∀ φ φ' : ContinuousPadicComplexHoms p M'.V, (∀ u u' : M'.V, (u' : X.F) = s * u * s⁻¹ →
        (φ' : M'.V → ℂ_[p]) u = (φ : M'.V → ℂ_[p]) u') → Y φ' = Y φ) →
      ∀ C : ℝ, 0 ≤ C → (∀ i (φ : ContinuousPadicComplexHoms p M'.V), (∀ v : M'.V, (φ : M'.V → ℂ_[p]) v = GaussFieldAbelConverse.zc p (M'.ab v i)) → ‖Y φ‖ ≤ C) →
      ∀ (cc : Fin M.h → ℂ_[p]) (D : ℝ), 0 ≤ D → (∀ i, ‖cc i‖ ≤ D) → ∀ φ : ContinuousPadicComplexHoms p M'.V,
        (∀ v : M'.V, (φ : M'.V → ℂ_[p]) v = form cc (M.ab v)) →
        ‖Y φ‖ ≤ D * ((p : ℝ) ^ ((k : ℝ) + c) * C / (M'.V.relIndex S : ℝ)) := by
  obtain ⟨c, hc⟩ := extension_by_zero_relation_atEveryPrime hI.hii X.hyp.1 X.w01 M.ex.1
  refine ⟨c, fun hM k M' hM' hV S h1 h2 g G Y y0 yS C hC yC cc D hD hcc φ hφ => ?_⟩
  letI : NormedAlgebra ℂ_[p] G.CC :=
    { (inferInstance : Algebra ℂ_[p] G.CC) with
      norm_smul_le := fun r x => by
        rw [Algebra.smul_def, norm_mul]
        exact (congrArg (· * ‖x‖) (G.io_norm r)).le }
  have key := hc k M'.V S (fun v => (hV v).trans (and_congr_right fun hv => ⟨fun h l hl => by
      obtain ⟨a, ha⟩ := exists_eq_sum_ab_coord_of_abH_atEveryPrime M hM hl
      rw [ha v hv]
      exact Finset.dvd_sum fun i _ => (h i).mul_right _, fun h i => h _ (abH_ab_coord₂_atEveryPrime M hM i)⟩)) h1 h2 G.CC Y y0 yS C
    fun l ψ hl hψ => by
      obtain ⟨a, ha⟩ := exists_eq_sum_ab_coord_of_abH_atEveryPrime M' hM' hl
      have := norm_functional_form_le_mul_atEveryPrime Y M'.ab (genusZero_isHom_ab_coord_atEveryPrime M') C 1 hC zero_le_one yC (fun i => GaussFieldAbelConverse.zc p (a i))
        (fun i => (norm_zc_eq₂ _).trans_le (PadicInt.norm_le_one _)) ψ fun v => by
          rw [hψ v, ha v v.2]
          change GaussFieldAbelConverse.zc p _ = _
          simp [form]
      rwa [one_mul] at this
  exact norm_functional_form_le_mul_atEveryPrime Y M.ab (fun i => ⟨(genusZero_isHom_ab_coord_atEveryPrime M i).1.mono (h1.trans h2), fun a ha b hb =>
    (genusZero_isHom_ab_coord_atEveryPrime M i).2 a (h2 (h1 ha)) b (h2 (h1 hb))⟩) _ D (by positivity) hD
    (fun i ψ hψ => key _ ψ (abH_ab_coord₂_atEveryPrime M hM i) hψ) cc hcc φ hφ

end

end AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Ee

end
