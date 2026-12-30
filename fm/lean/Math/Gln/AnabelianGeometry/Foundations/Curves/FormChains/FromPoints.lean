import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FormChains.QuotientOfSections
import Gln.AnabelianGeometry.Foundations.Curves.FormChains.EvaluationBasis
import Gln.AnabelianGeometry.Foundations.Curves.ConstantModel.LiftFixesFunctions

noncomputable section

open Classical

namespace PadicSections.G.GeneratorsFromPoints

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.PointDivisorRatio

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem riemannRochSpace_pointDivisor_mono (C : Cv k Ω) (V₀ : C.CurvePlace₂) {N N' : ℕ} (h : N ≤ N') :
    B.LSp ((N : ℤ) • C.pnt V₀) ≤ B.LSp ((N' : ℤ) • C.pnt V₀) := by
  apply Submodule.span_mono
  intro f hf V t ht
  have h1 := hf V t ht
  rw [zsmul_pointDivisor_apply] at h1 ⊢
  have hx0 : 0 < V.1.valuation t := lt_of_le_of_ne zero_le (B.Voc_unif_ne_zero V ht).symm
  split_ifs at h1 ⊢
  · exact le_trans h1 (zpow_le_zpow_right_of_le_one₀ hx0 (le_of_lt ht.1) (by omega))
  · exact h1

theorem ga (hJp : RationalSpanStatement) (hGv : GenericValuesStatement) (hPv : PlaceDivisorSecondStatement) : PadicSections.G.GeneratorsFromValues.OnePointPoleFunctionsGenerate := by
  intro p k Ω _ _ _ hp hU C hC V₀ hV₀
  have : IsAlgClosed k := hU.2.1.isAlgClosed
  have : IsAlgClosed Ω := hU.2.2.1
  have hk0F : ∀ c : k, algebraMap k C.F c ∈ C.F₀ := hC.2.2.2.1
  have hFLle : C.FunctionSubfieldOver (k0 k k Ω) ≤ C.F₀ := by
    apply Subfield.closure_le.2
    rintro z (hz | ⟨a, ⟨c, rfl⟩, rfl⟩)
    · exact hz
    · show algebraMap Ω C.F (algebraMap k Ω c) ∈ C.F₀
      rw [← IsScalarTower.algebraMap_apply]
      exact hk0F c
  obtain ⟨G, hG⟩ := hC.1.1
  have hGmem : ∀ g ∈ G, ∃ T : Finset C.F, (T : Set C.F) ⊆ C.F₀ ∧
      g ∈ IntermediateField.adjoin Ω (T : Set C.F) := by
    intro g _
    have hg : g ∈ IntermediateField.adjoin Ω (C.F₀ : Set C.F) := by
      have h1 : g ∈ C.FunctionSubfieldOver ⊤ := by rw [hC.2.2.2.2.1]; trivial
      have h2 : C.FunctionSubfieldOver ⊤ ≤ (IntermediateField.adjoin Ω (C.F₀ : Set C.F)).toSubfield := by
        rw [IntermediateField.adjoin_toSubfield]
        apply Subfield.closure_le.2
        rintro z (hz | ⟨a, -, rfl⟩)
        · exact Subfield.subset_closure (Or.inr hz)
        · exact Subfield.subset_closure (Or.inl ⟨a, rfl⟩)
      exact h2 h1
    exact IntermediateField.exists_finset_of_mem_adjoin hg
  choose T hTF hTg using hGmem
  let Tall : Finset C.F := G.attach.biUnion fun g => T g.1 g.2
  have hTallF : ∀ x ∈ Tall, x ∈ C.FunctionSubfieldOver (k0 k k Ω) := by
    intro x hx
    obtain ⟨g, -, hxg⟩ := Finset.mem_biUnion.1 hx
    exact Subfield.subset_closure (Or.inl (hTF g.1 g.2 hxg))
  have hrat : ∀ x ∈ Tall, ∃ (N : ℕ) (a b : C.F), a ∈ B.LSp ((N : ℤ) • C.pnt V₀) ∧
      a ∈ C.FunctionSubfieldOver (k0 k k Ω) ∧ b ∈ B.LSp ((N : ℤ) • C.pnt V₀) ∧ b ∈ C.FunctionSubfieldOver (k0 k k Ω) ∧ b ≠ 0 ∧
      x = a / b := fun x hx => ratio hJp hGv hPv p hp hU C hC V₀ hV₀ x (hTallF x hx)
  choose Nx a b ha haK hb hbK hb0 hab using hrat
  let N : ℕ := Tall.attach.sup fun x => Nx x.1 x.2
  have hNx : ∀ x (hx : x ∈ Tall), Nx x hx ≤ N := fun x hx =>
    Finset.le_sup (f := fun x : Tall => Nx x.1 x.2) (Finset.mem_attach _ ⟨x, hx⟩)
  set E := Subfield.closure ((algebraMap Ω C.F '' (k0 k k Ω : Set Ω)) ∪
    ((B.LSp ((N : ℤ) • C.pnt V₀) : Set C.F) ∩ (C.FunctionSubfieldOver (k0 k k Ω) : Set C.F))) with hE
  have le_preimage_slice_box : E ≤ C.FunctionSubfieldOver (k0 k k Ω) := by
    apply Subfield.closure_le.2
    rintro z (⟨w, hw, rfl⟩ | ⟨-, hz⟩)
    · exact Subfield.subset_closure (Or.inr ⟨w, hw, rfl⟩)
    · exact hz
  have hkE : ∀ c : k, algebraMap k C.F c ∈ E := by
    intro c
    rw [IsScalarTower.algebraMap_apply k Ω C.F]
    exact Subfield.subset_closure (Or.inl ⟨_, ⟨c, rfl⟩, rfl⟩)
  have hTE : ∀ x ∈ Tall, x ∈ E := by
    intro x hx
    rw [hab x hx]
    refine E.div_mem ?_ ?_
    · exact Subfield.subset_closure (Or.inr ⟨riemannRochSpace_pointDivisor_mono C V₀ (hNx x hx) (ha x hx), haK x hx⟩)
    · exact Subfield.subset_closure (Or.inr ⟨riemannRochSpace_pointDivisor_mono C V₀ (hNx x hx) (hb x hx), hbK x hx⟩)
  refine ⟨N, le_antisymm le_preimage_slice_box ?_, ?_⟩
  · intro f hf
    refine PadicSections.G.FixedSpanRepresentation.mem_of_mem_closure_of_lift_fixed C hC hU.2.2.2 E (le_preimage_slice_box.trans hFLle) hkE f ?_
      (fun σ => PadicSections.G.ConstantModelTransport.lift_fix C hC σ f hf)
    have hfT : f ∈ IntermediateField.adjoin Ω (Tall : Set C.F) := by
      have : IntermediateField.adjoin Ω (G : Set C.F) ≤ IntermediateField.adjoin Ω (Tall : Set C.F) := by
        apply IntermediateField.adjoin_le_iff.2
        intro g hg
        have h1 := hTg g hg
        have h2 : IntermediateField.adjoin Ω (T g hg : Set C.F) ≤
            IntermediateField.adjoin Ω (Tall : Set C.F) := by
          exact IntermediateField.adjoin.mono _ _ _ (fun x hx =>
            Finset.mem_biUnion.2 ⟨⟨g, hg⟩, Finset.mem_attach _ _, hx⟩)
        exact h2 h1
      apply this
      rw [hG]
      trivial
    have h3 : (IntermediateField.adjoin Ω (Tall : Set C.F)).toSubfield ≤
        Subfield.closure ((E : Set C.F) ∪ Set.range (algebraMap Ω C.F)) := by
      rw [IntermediateField.adjoin_toSubfield]
      apply Subfield.closure_le.2
      rintro z (hz | hz)
      · exact Subfield.subset_closure (Or.inr hz)
      · exact Subfield.subset_closure (Or.inl (hTE z hz))
    exact h3 hfT
  · have hsupp : ∀ V ∈ ((N : ℤ) • C.pnt V₀).support, C.IsRationalPointOver (k0 k k Ω) V := by
      intro V hV
      have : V = V₀ := by
        have h1 := Finsupp.support_smul hV
        exact Finset.mem_singleton.1 (Finsupp.support_single_subset h1)
      rw [this]
      exact hV₀
    exact (hJp p k k Ω hp hU C hC (k0 k k Ω) _ hsupp).1

theorem gens (hDn : CurveFormAuxiliaryA) (hJp : RationalSpanStatement) (hPv : PlaceDivisorSecondStatement) (hCf : CurveWithFormSecondClause) (hGv : GenericValuesStatement) : PadicSections.G.RationalPointsOfForm.Gens :=
  PadicSections.G.GeneratorsFromValues.gens_of (ga hJp hGv hPv) PadicSections.G.EvaluationBasis.gb (PadicSections.G.RiemannRochSpaceRational.gc_of hDn hJp hPv hCf)

theorem ue_of_rationalPointsOfForm (hP : PadicSections.G.RationalPointsOfForm.Pts) (hDn : CurveFormAuxiliaryA) (hJp : RationalSpanStatement) (hPv : PlaceDivisorSecondStatement) (hCf : CurveWithFormSecondClause)
    (hGv : GenericValuesStatement) : CurveFormAuxiliaryB :=
  PadicSections.G.RationalPointsOfForm.ue_of_pts_gens hP (gens hDn hJp hPv hCf hGv)

end PadicSections.G.GeneratorsFromPoints
