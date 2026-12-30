import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.RelationsStatement
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex TopologicalSpace
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralMeasureRelations

instance scOp {M : Type} [TopologicalSpace M] [SecondCountableTopology M] : SecondCountableTopology Mᵐᵒᵖ :=
  (MulOpposite.opHomeomorph (M := M)).symm.isInducing.secondCountableTopology

instance scUnits {M : Type} [TopologicalSpace M] [Monoid M] [SecondCountableTopology M] : SecondCountableTopology Mˣ :=
  Units.isEmbedding_embedProduct.isInducing.secondCountableTopology

theorem scG {k : Type} [Field k] [NumberField k] (v : RamanujanSelberg.Pl k) (r : ℕ) :
    SecondCountableTopology (GL (Fin r) (v.adicCompletion k)) := scUnits

theorem secondCountableTopology_localProduct {k : Type} [Field k] [NumberField k] (T : Finset (RamanujanSelberg.Pl k)) (r : ℕ) :
    SecondCountableTopology (ArtinGalois.AdelicMeasuresSpectralDensities.GT T r) := by
  have := fun w : T => scG w.1 r
  unfold ArtinGalois.AdelicMeasuresSpectralDensities.GT
  infer_instance

theorem cpt_open_countable (X : Type) [TopologicalSpace X] [SecondCountableTopology X] :
    {U : Set X | IsOpen U ∧ IsCompact U}.Countable := by
  obtain ⟨B, hBc, -, hB⟩ := exists_countable_basis X
  refine ((Set.countable_ofPred_finite_subset hBc).image Set.sUnion).mono ?_
  rintro U ⟨hUo, hUc⟩
  have hcov : U ⊆ ⋃ b ∈ {s ∈ B | s ⊆ U}, id b := by
    intro x hx
    have e := hB.open_eq_sUnion' hUo
    rw [e] at hx
    obtain ⟨b, hb, hxb⟩ := hx
    exact Set.mem_biUnion hb hxb
  obtain ⟨b', hb'sub, hb'fin, hb'cov⟩ := hUc.elim_finite_subcover_image (fun b hb => hB.isOpen hb.1) hcov
  refine ⟨b', ⟨hb'fin, fun b hb => (hb'sub hb).1⟩, Set.Subset.antisymm ?_ ?_⟩
  · exact Set.sUnion_subset fun b hb => (hb'sub hb).2
  · intro x hx
    obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.1 (hb'cov hx)
    exact ⟨b, hb, hxb⟩

theorem lc_decomp {X : Type} [TopologicalSpace X] {h : X → ℂ} (hlc : IsLocallyConstant h) (hcs : HasCompactSupport h) :
    ∃ F : Finset ℂ, (∀ v ∈ F, v ≠ 0) ∧ ∀ z, h z = ∑ v ∈ F, v * (h ⁻¹' {v}).indicator 1 z := by
  obtain ⟨t, ht⟩ := hcs.elim_finite_subcover (fun x => h ⁻¹' {h x}) (fun x => hlc.isOpen_fiber _)
    (fun z _ => Set.mem_iUnion.2 ⟨z, rfl⟩)
  refine ⟨(t.image h).filter (· ≠ 0), fun v hv => (Finset.mem_filter.1 hv).2, fun z => ?_⟩
  have key : ∀ v ∈ (t.image h).filter (· ≠ 0), v * (h ⁻¹' {v}).indicator 1 z = if h z = v then v else 0 := by
    intro v _
    by_cases e : h z = v
    · simp [Set.indicator, e]
    · simp [Set.indicator, e]
  rw [Finset.sum_congr rfl key, Finset.sum_ite_eq]
  split_ifs with hmem
  · rfl
  · by_contra hne
    apply hmem
    have hz : z ∈ tsupport h := subset_tsupport h hne
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.1 (ht hz)
    exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨x, hx, (hzx : h z = h x).symm⟩, hne⟩

theorem fiber_props {X : Type} [TopologicalSpace X] {h : X → ℂ} (hlc : IsLocallyConstant h) (hcs : HasCompactSupport h)
    {v : ℂ} (hv : v ≠ 0) : IsOpen (h ⁻¹' {v}) ∧ IsCompact (h ⁻¹' {v}) ∧
      IsLocallyConstant ((h ⁻¹' {v}).indicator (1 : X → ℂ)) ∧ HasCompactSupport ((h ⁻¹' {v}).indicator (1 : X → ℂ)) := by
  have hc : IsCompact (h ⁻¹' {v}) := hcs.of_isClosed_subset (hlc.isClosed_fiber v) (fun z hz => subset_tsupport h (by
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz
    rw [Function.mem_support, hz]; exact hv))
  have e : (h ⁻¹' {v}).indicator (1 : X → ℂ) = (fun a => if a = v then (1 : ℂ) else 0) ∘ h := by
    funext z; simp [Set.indicator]
  refine ⟨hlc.isOpen_fiber v, hc, e ▸ hlc.comp _, HasCompactSupport.intro' hc (hlc.isClosed_fiber v) fun z hz => ?_⟩
  simp [Set.indicator_of_notMem hz]

end ArtinGaloisProofs.SpectralMeasureRelations
