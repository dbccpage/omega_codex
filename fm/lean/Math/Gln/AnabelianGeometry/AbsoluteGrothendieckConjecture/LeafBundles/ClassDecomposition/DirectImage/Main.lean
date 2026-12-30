import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.DirectImage.Bundle

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem isAdmissibleBundleFactor_directImageBundle (N : leafBundle S L Y) (hW : W4Norm S) (j : ℕ) (hA : directImageActionAlgebraic N j)
    (hT : directImageActionContinuous N j (directImageSubgroup N) (directImageSubgroup_le N)) : isAdmissibleBundleFactor (directImageBundleOfAction Y N hW j hA hT) := by
  obtain ⟨hc, h1, -⟩ := shrink_thm S Y.cs Y.cs_ne
  refine ⟨hc.comp continuous_subtype_val, ?_, fun σ => ?_⟩
  · show connectionTwistFactor S Y.cs ((1 : directImageSubgroup N) : G) = 1
    exact h1
  · exact shrunkOpenSubgroup_spec.2 _ (Subgroup.mem_inf.1 σ.2).2

theorem directImageBundle_of_directImageConnectionBound (N : leafBundle S L Y) (hW : W4Norm S) (j : ℕ) (hA : directImageActionAlgebraic N j)
    (hT : directImageActionContinuous N j (directImageSubgroup N) (directImageSubgroup_le N)) (hB : directImageConnectionBound N j) :
    directImageBundle N j (directImageSubgroup N) (directImageSubgroup_le N) := by
  set e := (Fintype.equivFin (Fin N.B.n × (Fin S.h → Fin (p ^ j)))).symm with he
  refine ⟨seriesActionHom Y, fun _ _ => rfl, directImageBundleOfAction Y N hW j hA hT, e, rfl, isAdmissibleBundleFactor_directImageBundle N hW j hA hT, ?_,
    ?_, ?_, ?_⟩
  · obtain ⟨la0, hla⟩ := hB
    refine ⟨la0, fun la hla0 r hr w hw => ?_⟩
    have hw' : w ∘ e.symm ∈ directImageSections N j r :=
      ⟨(forall_iff_forall_comp_symm e _ w).1 hw.1, (submatrix_mulVec_eq_self_iff e _ w).1 hw.2⟩
    obtain ⟨K, hK⟩ := hla la hla0 r hr _ hw'
    refine ⟨K, fun k => ?_⟩
    have h := hK k
    unfold pairVectorNorm at h
    unfold vectorGaussNorm connectionIterate
    have h1 : (⨆ i, polyradiusGaussNorm (fun _ : Fin S.g => r) ((⇑(directImageBundleOfAction Y N hW j hA hT).na)^[k] w i)) =
        ⨆ x, polyradiusGaussNorm (fun _ : Fin S.g => r) ((⇑(directImageConnection Y N j))^[k] (w ∘ e.symm) x) :=
      (iSup_comp_equiv_symm e (fun i => polyradiusGaussNorm (fun _ : Fin S.g => r)
        ((⇑(directImageBundleOfAction Y N hW j hA hT).na)^[k] w i))).symm.trans
        (iSup_congr fun x => congrArg (polyradiusGaussNorm (fun _ : Fin S.g => r))
          (congrFun (reindexAddHom_iter e (directImageConnection Y N j) w k) x))
    rw [h1]
    exact h
  · intro r hr hr0 w
    constructor
    · intro hw
      have hm := (forall_iff_forall_comp_symm e _ w).1 hw.1
      refine ⟨hw.1, (directImageIdempotent_fix_iff N hW j hr hr0 _ hm).1 ((submatrix_mulVec_eq_self_iff e _ w).1 hw.2)⟩
    · rintro ⟨hm, hfix⟩
      have hm' := (forall_iff_forall_comp_symm e _ w).1 hm
      exact ⟨hm, (submatrix_mulVec_eq_self_iff e _ w).2 ((directImageIdempotent_fix_iff N hW j hr hr0 _ hm').2 hfix)⟩
  · intro r hr _ w hw
    have hm := (forall_iff_forall_comp_symm e _ w).1 hw.1
    have hf := (submatrix_mulVec_eq_self_iff e _ w).1 hw.2
    exact (congrArg (sectionFromDirectImage Y j) (reindexAddHom_comp e (directImageConnection Y N j) w)).trans
      (directImageSection_directImageConnection N hW j hr hm hf)
  · intro r hr _ σ w hw
    have hw' : w ∘ e.symm ∈ directImageSections N j r :=
      ⟨(forall_iff_forall_comp_symm e _ w).1 hw.1, (submatrix_mulVec_eq_self_iff e _ w).1 hw.2⟩
    exact (congrArg (sectionFromDirectImage Y j) (reindexAddHom_comp e (directImageAction N j ⟨(σ : G), directImageSubgroup_le N σ.2⟩) w)).trans
      ((hA r hr).1 _ _ hw')

theorem exists_directImages_of_action_bound (N : leafBundle S L Y)
    (hA : W4Norm S → ∀ j, directImageActionAlgebraic N j)
    (hT : W4Norm S → ∀ j, directImageActionContinuous N j (directImageSubgroup N) (directImageSubgroup_le N))
    (hB : W4Norm S → ∀ j, directImageConnectionBound N j) : directImagesExist N := fun hW =>
  ⟨directImageSubgroup N, directImageSubgroup_le N, directImageSubgroup_open N, fun j => directImageBundle_of_directImageConnectionBound N hW j (hA hW j) (hT hW j) (hB hW j)⟩

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
