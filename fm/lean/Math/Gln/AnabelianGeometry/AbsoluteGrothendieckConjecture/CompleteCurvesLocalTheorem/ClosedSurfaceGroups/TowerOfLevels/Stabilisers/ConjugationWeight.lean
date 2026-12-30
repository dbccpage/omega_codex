import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Tower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Persistence.WeightZeroForms

section
namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Ee
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open AbsoluteGrothendieck.DeterminantFactorization AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Dc
variable {X : Ctx p}

theorem abelianHom_ab_coord_of_isFull (M : L0.Mod X) (hM : M.IsFull) (i : Fin M.h) : AbH p X.ρ M.V fun v => M.ab v i :=
  ⟨isHom_ab_coord₇ M i, fun v hv => congrFun ((hM v).2 hv) i⟩

theorem exists_eq_sum_ab_mul_of_isFull (M : L0.Mod X) (hM : M.IsFull) {l : X.F → ℤ_[p]} (hl : AbH p X.ρ M.V l) :
    ∃ a : Fin M.h → ℤ_[p], ∀ v ∈ M.V, l v = ∑ i, M.ab v i * a i := by
  classical
  obtain ⟨c, hc⟩ := HodgeTateAction.ht_factor (exists_pair_foxDerivationMatrix₂ M).1 (isHom_ab_coord₇ M) (exists_mem_ab_eq₃ M) (Xx.zc_comp_mem_homSpace hl.1) fun v hv => by
    rw [hl.2 v ((hM v).1 hv), map_zero]
  choose w hw hw' using fun i => exists_mem_ab_eq₃ M (Pi.single i 1)
  have e : ∀ v : M.V, GaussFieldAbelConverse.zc p (l v) = form c (M.ab v) := fun v =>
    (hc v).trans (Finset.sum_congr rfl fun i _ => mul_comm _ _)
  have hinj : Function.Injective (GaussFieldAbelConverse.zc p) := (algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective
  refine ⟨fun i => l (w i), fun v hv => hinj ?_⟩
  rw [e ⟨v, hv⟩, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, e ⟨w i, hw i⟩, hw', form_single_one₇]

theorem norm_apply_le_mul_of_eq_form {V : Subgroup X.F} {Ω : Type} [NormedField Ω] [NormedAlgebra ℂ_[p] Ω] [IsUltrametricDist Ω]
    (Y : ContinuousPadicComplexHoms p V →ₗ[ℂ_[p]] Ω) {h : ℕ} (L : X.F → Fin h → ℤ_[p]) (hL : ∀ i, IsHom p V fun v => L v i) (B D : ℝ)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hY : ∀ i (φ : ContinuousPadicComplexHoms p V), (∀ v : V, (φ : V → ℂ_[p]) v = GaussFieldAbelConverse.zc p (L v i)) → ‖Y φ‖ ≤ B)
    (c : Fin h → ℂ_[p]) (hc : ∀ i, ‖c i‖ ≤ D) (φ : ContinuousPadicComplexHoms p V) (hφ : ∀ v : V, (φ : V → ℂ_[p]) v = form c (L v)) :
    ‖Y φ‖ ≤ D * B := by
  let ψ : Fin h → ContinuousPadicComplexHoms p V := fun i => ⟨_, Xx.zc_comp_mem_homSpace (hL i)⟩
  have e : φ = ∑ i, c i • ψ i := Subtype.ext (funext fun v => by simp [ψ, hφ v, form, mul_comm])
  rw [e, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
  rw [map_smul, norm_smul]
  exact mul_le_mul (hc j) (hY j _ fun _ => rfl) (norm_nonneg _) hD

theorem norm_apply_form_le_div_relIndex₂ (hI : In p) (M : L0.Mod X) : ∃ c : ℝ, M.IsFull → ∀ (k : ℕ) (M' : L0.Mod X), M'.IsFull →
    M.IsModPowerKernel k M'.V → ∀ S : Subgroup X.F, M'.V ≤ S → S ≤ M.V →
    ∀ (g : ℕ) (G : GaussField₂ p g) (Y : ContinuousPadicComplexHoms p M'.V →ₗ[ℂ_[p]] G.CC),
      (∀ φ : ContinuousPadicComplexHoms p M'.V, (φ : M'.V → ℂ_[p]) ∈ HomsOfWeight₂ p X.ρ M'.V 0 → Y φ = 0) →
      (∀ s ∈ S, ∀ φ φ' : ContinuousPadicComplexHoms p M'.V, (∀ u u' : M'.V, (u' : X.F) = s * u * s⁻¹ →
        (φ' : M'.V → ℂ_[p]) u = (φ : M'.V → ℂ_[p]) u') → Y φ' = Y φ) →
      ∀ C : ℝ, 0 ≤ C → (∀ i (φ : ContinuousPadicComplexHoms p M'.V), (∀ v : M'.V, (φ : M'.V → ℂ_[p]) v = GaussFieldAbelConverse.zc p (M'.ab v i)) → ‖Y φ‖ ≤ C) →
      ∀ (cc : Fin M.h → ℂ_[p]) (D : ℝ), 0 ≤ D → (∀ i, ‖cc i‖ ≤ D) → ∀ φ : ContinuousPadicComplexHoms p M'.V,
        (∀ v : M'.V, (φ : M'.V → ℂ_[p]) v = form cc (M.ab v)) →
        ‖Y φ‖ ≤ D * ((p : ℝ) ^ (2 * (k : ℝ) + c) * C / (M'.V.relIndex S : ℝ)) := by
  obtain ⟨c, hc⟩ := hI.hii X.H0 X.F X.ρ _ _ _ X.hyp.1 X.hyp.2.1 X.hyp.2.2 X.w01 _ (exists_pair_foxDerivationMatrix₂ M).1
  refine ⟨c, fun hM k M' hM' hV S h1 h2 g G Y y0 yS C hC yC cc D hD hcc φ hφ => ?_⟩
  letI : NormedAlgebra ℂ_[p] G.CC :=
    { (inferInstance : Algebra ℂ_[p] G.CC) with
      norm_smul_le := fun r x => by
        rw [Algebra.smul_def, norm_mul]
        exact (congrArg (· * ‖x‖) (G.io_norm r)).le }
  have key := hc k M'.V S (fun v => (hV v).trans (and_congr_right fun hv => ⟨fun h l hl => by
      obtain ⟨a, ha⟩ := exists_eq_sum_ab_mul_of_isFull M hM hl
      rw [ha v hv]
      exact Finset.dvd_sum fun i _ => (h i).mul_right _, fun h i => h _ (abelianHom_ab_coord_of_isFull M hM i)⟩)) h1 h2 G.CC Y y0 yS C
    fun l ψ hl hψ => by
      obtain ⟨a, ha⟩ := exists_eq_sum_ab_mul_of_isFull M' hM' hl
      have := norm_apply_le_mul_of_eq_form Y M'.ab (isHom_ab_coord₇ M') C 1 hC zero_le_one yC (fun i => GaussFieldAbelConverse.zc p (a i))
        (fun i => (norm_zc_eq₂ _).trans_le (PadicInt.norm_le_one _)) ψ fun v => by
          rw [hψ v, ha v v.2]
          change GaussFieldAbelConverse.zc p _ = _
          simp [form]
      rwa [one_mul] at this
  exact norm_apply_le_mul_of_eq_form Y M.ab (fun i => ⟨(isHom_ab_coord₇ M i).1.mono (h1.trans h2), fun a ha b hb =>
    (isHom_ab_coord₇ M i).2 a (h2 (h1 ha)) b (h2 (h1 hb))⟩) _ D (by positivity) hD
    (fun i ψ hψ => key _ ψ (abelianHom_ab_coord_of_isFull M hM i) hψ) cc hcc φ hφ

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Ee
end

section
namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Ee
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem comp_conj_mem_weightSpace (X : Ctx p) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) (s : X.F)
    (hs : ∀ u ∈ V, s * u * s⁻¹ ∈ V) {k : ℤ} {φ : V → ℂ_[p]} (h : φ ∈ HomsOfWeight₂ p X.ρ V k) :
    (fun u : V => φ ⟨s * u * s⁻¹, hs u u.2⟩) ∈ HomsOfWeight₂ p X.ρ V k := by
  obtain ⟨H, h1, h2, h3⟩ := h
  obtain ⟨H', g1, g2, hK, -⟩ := X.hyp.1.2.2.2.2.2 V hV
  let K : Subgroup X.H0 :=
    { carrier := {σ | (σ : padicInertiaSubgroup p) ∈ H' ∧ X.ρ σ s * s⁻¹ ∈ V}
      one_mem' := ⟨H'.one_mem, by simp⟩
      mul_mem' := fun {a b} ha hb => ⟨H'.mul_mem ha.1 hb.1, by
        have := V.mul_mem ((hK a ha.1 _).2 hb.2) ha.2
        simpa [mul_assoc] using this⟩
      inv_mem' := fun {a} ha => ⟨H'.inv_mem ha.1, by
        have := V.inv_mem ((hK a⁻¹ (H'.inv_mem ha.1) _).2 ha.2)
        simpa [mul_assoc] using this⟩ }
  have hc : Continuous fun σ : X.H0 => X.ρ σ s * s⁻¹ :=
    (X.hyp.1.2.2.2.2.1.comp (continuous_id.prodMk continuous_const)).mul continuous_const
  have hKo : IsOpen (K : Set X.H0) := (g1.preimage continuous_subtype_val).inter (hV.preimage hc)
  have hK2 : IsOpen ((K.map X.H0.subtype : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_map]
    exact X.hyp.1.2.1.isOpenMap_subtype_val _ hKo
  refine ⟨H ⊓ K.map X.H0.subtype, by rw [Subgroup.coe_inf]; exact h1.inter hK2, inf_le_left.trans h2,
    ⟨h3.1.1.comp (((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _),
      fun u v => ?_⟩, fun σ hσ u hu => ?_⟩
  · rw [← h3.1.2]
    exact congrArg φ (Subtype.ext (by simp [mul_assoc]))
  · have hσK : σ ∈ K := (Subgroup.mem_map_iff_mem X.H0.subtype_injective).1 hσ.2
    have hm : X.ρ σ (s * u * s⁻¹) ∈ V := (hK σ hσK.1 _).2 (hs u u.2)
    refine Eq.trans ?_ (h3.2 σ hσ.1 ⟨s * u * s⁻¹, hs u u.2⟩ hm)
    exact (Xx.homSpace_apply_conj (φ := φ) h3.1 ⟨_, hσK.2⟩ _).symm.trans (congrArg φ (Subtype.ext (by simp [mul_assoc])))

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Ee
end
