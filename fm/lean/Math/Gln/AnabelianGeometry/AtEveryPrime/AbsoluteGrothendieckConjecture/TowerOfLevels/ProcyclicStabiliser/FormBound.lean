import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ProcyclicStabiliser.FormBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.ProcyclicStabiliser.ExtensionByZero
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.EtaEquivariance.Equivariance


namespace AbsoluteGrothendieck.LevelTower.Ee
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.LevelTower Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.DeterminantFactorization AbsoluteGrothendieck.LevelTower.Dc
variable {X : CtxAtEveryPrime p}

theorem abH_ab_coord₂_atEveryPrime (M : L0.ModAtEveryPrime X) (hM : M.IsFull) (i : Fin M.h) : AbH p X.ρ M.V fun v => M.ab v i :=
  ⟨genusZero_isHom_ab_coord_atEveryPrime M i, fun v hv => congrFun ((hM v).2 hv) i⟩

theorem exists_eq_sum_ab_coord_of_abH_atEveryPrime (M : L0.ModAtEveryPrime X) (hM : M.IsFull) {l : X.F → ℤ_[p]} (hl : AbH p X.ρ M.V l) :
    ∃ a : Fin M.h → ℤ_[p], ∀ v ∈ M.V, l v = ∑ i, M.ab v i * a i := by
  classical
  obtain ⟨c, hc⟩ := HodgeTateAction.ht_factor M.ex.1 (genusZero_isHom_ab_coord_atEveryPrime M) (genusZero_exists_mem_ab_eq_atEveryPrime M) (Xx.zc_comp_isHom_mem_HC_atEveryPrime hl.1) fun v hv => by
    rw [hl.2 v ((hM v).1 hv), map_zero]
  choose w hw hw' using fun i => genusZero_exists_mem_ab_eq_atEveryPrime M (Pi.single i 1)
  have e : ∀ v : M.V, GaussFieldAbelConverse.zc p (l v) = form c (M.ab v) := fun v =>
    (hc v).trans (Finset.sum_congr rfl fun i _ => mul_comm _ _)
  have hinj : Function.Injective (GaussFieldAbelConverse.zc p) := (algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective
  refine ⟨fun i => l (w i), fun v hv => hinj ?_⟩
  rw [e ⟨v, hv⟩, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, e ⟨w i, hw i⟩, hw', form_single_one₇]

theorem norm_functional_form_le_mul_atEveryPrime {V : Subgroup X.F} {Ω : Type} [NormedField Ω] [NormedAlgebra ℂ_[p] Ω] [IsUltrametricDist Ω]
    (Y : ContinuousPadicComplexHoms p V →ₗ[ℂ_[p]] Ω) {h : ℕ} (L : X.F → Fin h → ℤ_[p]) (hL : ∀ i, IsHom p V fun v => L v i) (B D : ℝ)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hY : ∀ i (φ : ContinuousPadicComplexHoms p V), (∀ v : V, (φ : V → ℂ_[p]) v = GaussFieldAbelConverse.zc p (L v i)) → ‖Y φ‖ ≤ B)
    (c : Fin h → ℂ_[p]) (hc : ∀ i, ‖c i‖ ≤ D) (φ : ContinuousPadicComplexHoms p V) (hφ : ∀ v : V, (φ : V → ℂ_[p]) v = form c (L v)) :
    ‖Y φ‖ ≤ D * B := by
  let ψ : Fin h → ContinuousPadicComplexHoms p V := fun i => ⟨_, Xx.zc_comp_isHom_mem_HC_atEveryPrime (hL i)⟩
  have e : φ = ∑ i, c i • ψ i := Subtype.ext (funext fun v => by simp [ψ, hφ v, form, mul_comm])
  rw [e, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
  rw [map_smul, norm_smul]
  exact mul_le_mul (hc j) (hY j _ fun _ => rfl) (norm_nonneg _) hD

theorem norm_functional_form_le_div_relIndex_atEveryPrime (hI : InAtEveryPrime p) (M : L0.ModAtEveryPrime X) : ∃ c : ℝ, M.IsFull → ∀ (k : ℕ) (M' : L0.ModAtEveryPrime X), M'.IsFull →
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

end AbsoluteGrothendieck.LevelTower.Ee
