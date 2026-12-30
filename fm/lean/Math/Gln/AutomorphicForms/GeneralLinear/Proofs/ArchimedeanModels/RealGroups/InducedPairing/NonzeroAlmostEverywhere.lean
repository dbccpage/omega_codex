import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.PrincipalSeriesMap
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.IwasawaBounds
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Restriction.UnitaryPoint
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliEigenvalues.TestFunctions
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.GodementJacquet.Slices
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.GodementJacquet.EmbeddingContinuity

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CommutingActionsContinuousFunctional
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {ι : Type}
  (R : ι → GL (Fin n) 𝕜 →* (X →L[ℂ] X)) {𝒱 : Submodule ℂ X} {𝔑 : ℕ → X → ℝ → Prop}

instance sc : SecondCountableTopology (GL (Fin n) 𝕜) := by
  have h1 : SecondCountableTopology (Matrix (Fin n) (Fin n) 𝕜) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → 𝕜))
  have h2 : SecondCountableTopology (Matrix (Fin n) (Fin n) 𝕜)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isInducing.secondCountableTopology
  exact Units.isInducing_embedProduct.secondCountableTopology
instance mz : TopologicalSpace.MetrizableSpace (GL (Fin n) 𝕜) := by
  have h1 : TopologicalSpace.MetrizableSpace (Matrix (Fin n) (Fin n) 𝕜) :=
    inferInstanceAs (TopologicalSpace.MetrizableSpace (Fin n → Fin n → 𝕜))
  have h2 : TopologicalSpace.MetrizableSpace (Matrix (Fin n) (Fin n) 𝕜)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.metrizableSpace
  exact Units.isEmbedding_embedProduct.metrizableSpace

def act (l : List ι) (o : ι → GL (Fin n) 𝕜) (v : X) : X := l.foldr (fun i w => R i (o i) w) v

variable {R}

theorem act_mem (hR : ∀ i, SmoothVectorSpace (R i) 𝒱 𝔑) (l : List ι) (o : ι → GL (Fin n) 𝕜) {v : X} (hv : v ∈ 𝒱) : act R l o v ∈ 𝒱 := by
  induction l with
  | nil => exact hv
  | cons i l ih => exact (hR i).tr _ ih _

theorem continuousForm_comp_action (hR : ∀ i, SmoothVectorSpace (R i) 𝒱 𝔑) {τ : X →ₗ[ℂ] ℂ} (hτ : Ctv 𝔑 𝒱 τ) (i : ι) (g : GL (Fin n) 𝕜) :
    Ctv 𝔑 𝒱 (τ.comp (R i g).toLinearMap) := by
  obtain ⟨N, C, h⟩ := hτ
  obtain ⟨K, M, hK⟩ := (hR i).ng N
  obtain ⟨C0, hC0⟩ := GeneralLinearForms.Proofs₂.JacquetRestrictionBound.exists_entry_bound_gl g
  have hb : HasEntriesBoundedBy (max 1 C0) g := fun a b => ⟨(hC0 a b).1.trans (le_max_right _ _), (hC0 a b).2.trans (le_max_right _ _)⟩
  refine ⟨N, C * (K * (max 1 C0) ^ M), fun v hv B hB => ?_⟩
  have := h _ ((hR i).tr v hv g) _ (hK v hv B g _ (le_max_left _ _) hb hB)
  calc ‖τ (R i g v)‖ ≤ _ := this
    _ = _ := by ring

theorem exists_bound_form_unitary_action (hR : ∀ i, SmoothVectorSpace (R i) 𝒱 𝔑) {τ : X →ₗ[ℂ] ℂ} {N : ℕ} {C : ℝ} (h : ∀ v ∈ 𝒱, ∀ B, 𝔑 N v B → ‖τ v‖ ≤ C * B) (i : ι) :
    ∃ K : ℝ, ∀ v ∈ 𝒱, ∀ B, 𝔑 N v B → ∀ g, IsUnitaryGL g → ‖τ (R i g v)‖ ≤ C * (K * B) := by
  obtain ⟨K, M, hK⟩ := (hR i).ng N
  refine ⟨K * 1 ^ M, fun v hv B hB g hg => ?_⟩
  exact h _ ((hR i).tr v hv g) _ (hK v hv B g 1 le_rfl (GeneralLinearForms.Proofs₂.SmoothIwasawaBounds.bn1 hg) hB)

theorem act_bd (hR : ∀ i, SmoothVectorSpace (R i) 𝒱 𝔑) (l : List ι) (N : ℕ) :
    ∃ K : ℝ, ∀ v ∈ 𝒱, ∀ (B : ℝ) (o : ι → GL (Fin n) 𝕜), (∀ i, IsUnitaryGL (o i)) → 𝔑 N v B → 𝔑 N (act R l o v) (K * B) := by
  induction l with
  | nil => exact ⟨1, fun v _ B _ _ h => by rw [one_mul]; exact h⟩
  | cons i l ih =>
    obtain ⟨K, hK⟩ := ih
    obtain ⟨K', M, hK'⟩ := (hR i).ng N
    refine ⟨K' * 1 ^ M * K, fun v hv B o ho hB => ?_⟩
    rw [mul_assoc]
    exact hK' _ (act_mem hR l o hv) _ _ 1 le_rfl (GeneralLinearForms.Proofs₂.SmoothIwasawaBounds.bn1 (ho i)) (hK v hv B o ho hB)

theorem exists_bound_form_act_unitary (hR : ∀ i, SmoothVectorSpace (R i) 𝒱 𝔑) [Nonempty ι] (l : List ι) {τ : X →ₗ[ℂ] ℂ} (hτ : Ctv 𝔑 𝒱 τ) {v : X} (hv : v ∈ 𝒱) :
    ∃ C : ℝ, ∀ o : ι → GL (Fin n) 𝕜, (∀ i, IsUnitaryGL (o i)) → ‖τ (act R l o v)‖ ≤ C := by
  obtain ⟨N, C, h⟩ := hτ
  obtain ⟨K, hK⟩ := act_bd hR l N
  obtain ⟨B, hB⟩ := (hR (Classical.arbitrary ι)).nb v hv N
  exact ⟨C * (K * B), fun o ho => h _ (act_mem hR l o hv) _ (hK v hv B o ho hB)⟩

theorem meas (hR : ∀ i, SmoothVectorSpace (R i) 𝒱 𝔑) (l : List ι) : ∀ τ : X →ₗ[ℂ] ℂ, Ctv 𝔑 𝒱 τ → ∀ v ∈ 𝒱,
    Measurable fun o : ι → GL (Fin n) 𝕜 => τ (act R l o v) := by
  induction l with
  | nil => exact fun τ _ v _ => (measurable_const : Measurable fun _ : ι → GL (Fin n) 𝕜 => τ v)
  | cons i l ih =>
    intro τ hτ v hv
    have key : Measurable (Function.uncurry fun (g : GL (Fin n) 𝕜) (o : ι → GL (Fin n) 𝕜) => τ (R i g (act R l o v))) :=
      measurable_uncurry_of_continuous_of_measurable
        (fun o => GeneralLinearForms.Proofs₂.RealCapelliEigenvalues.continuous_of_smoothGL ((hR i).smoothAtAndDerivativeEq τ hτ _ (act_mem hR l o hv)).1)
        (fun g => ih (τ.comp (R i g).toLinearMap) (continuousForm_comp_action hR hτ i g) v hv)
    exact key.comp (f := fun o : ι → GL (Fin n) 𝕜 => (o i, o)) ((measurable_pi_apply i).prodMk measurable_id)

theorem pos (ν : Measure (GL (Fin n) 𝕜)) (hν : NuK ν) (W : GL (Fin n) 𝕜 → ℂ) (hW : Continuous W) (h1 : W 1 ≠ 0) :
    ¬ ∀ᵐ g ∂ν, W g = 0 := by
  intro h
  obtain ⟨hp, hu, hi⟩ := hν
  have hU : IsOpen {g | W g ≠ 0} := isOpen_ne_fun hW continuous_const
  have h0 : ν {g | W g ≠ 0} = 0 := ae_iff.1 h
  let V : {κ : GL (Fin n) 𝕜 // IsUnitaryGL κ} → Set (GL (Fin n) 𝕜) := fun κ => (κ.1 * ·) ⁻¹' {g | W g ≠ 0}
  have hVo : ∀ κ, IsOpen (V κ) := fun κ => hU.preimage (continuous_const_mul κ.1)
  have hV0 : ∀ κ, ν (V κ) = 0 := fun κ => by
    have := (hi κ.1 κ.2).1
    rw [← Measure.map_apply (continuous_const_mul κ.1).measurable hU.measurableSet, this, h0]
  obtain ⟨T, hT, hTe⟩ := TopologicalSpace.isOpen_iUnion_countable V hVo
  have hz : ν (⋃ κ, V κ) = 0 := by
    rw [← hTe]; exact (measure_biUnion_null_iff hT).2 fun κ _ => hV0 κ
  have hs : (Set.univ : Set (GL (Fin n) 𝕜)) ⊆ (⋃ κ, V κ) ∪ {g | ¬ IsUnitaryGL g} := by
    intro g _
    by_cases hg : IsUnitaryGL g
    · left
      refine Set.mem_iUnion.2 ⟨⟨g⁻¹, GeneralLinearForms.Proofs₂.SmoothIwasawaBounds.unitary_inv₂ hg⟩, ?_⟩
      show W (g⁻¹ * g) ≠ 0
      rwa [inv_mul_cancel]
    · right; exact hg
  have : ν Set.univ = 0 := measure_mono_null hs (measure_union_null hz (ae_iff.1 hu))
  rw [measure_univ] at this
  exact one_ne_zero this

end GeneralLinearForms.Proofs₂.CommutingActionsContinuousFunctional
