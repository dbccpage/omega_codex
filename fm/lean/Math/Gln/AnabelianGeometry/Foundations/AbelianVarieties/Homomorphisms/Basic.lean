import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Homomorphisms.Stability

noncomputable section

open Classical

namespace PadicSections.G.HomClosureProperties

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.Stability₂

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem add_mem_thetaHom {T T' : ThetaVarietyData K Ω} (h2 : IsStableUnderAutomorphismsAndReductions k T') {u w : ThetaQuotientGroup T →+ ThetaQuotientGroup T'} (hu : u ∈ Hom k T T')
    (hw : w ∈ Hom k T T') : u + w ∈ Hom k T T' := by
  intro X X' hX
  obtain ⟨X1, hX1⟩ := QuotientAddGroup.mk_surjective (u (cl T X))
  obtain ⟨X2, hX2⟩ := QuotientAddGroup.mk_surjective (w (cl T X))
  have a := hu X X1 hX1.symm
  have b := hw X X2 hX2.symm
  have e : cl T' (X1 + X2) = cl T' X' := by
    rw [← hX, AddMonoidHom.add_apply, ← hX1, ← hX2]; rfl
  refine ⟨fun σ hσ => ?_, fun s hs => ?_⟩
  · rw [AddMonoidHom.add_apply, (a.1 σ hσ), (b.1 σ hσ), ← cS h2 σ hσ e, smul_add]; rfl
  · rw [AddMonoidHom.add_apply, (a.2 s hs), (b.2 s hs), ← cR h2 s hs e, map_add]; rfl

theorem hm_neg {T T' : ThetaVarietyData K Ω} (h2 : IsStableUnderAutomorphismsAndReductions k T') {u : ThetaQuotientGroup T →+ ThetaQuotientGroup T'} (hu : u ∈ Hom k T T') :
    -u ∈ Hom k T T' := by
  intro X X' hX
  obtain ⟨X1, hX1⟩ := QuotientAddGroup.mk_surjective (u (cl T X))
  have a := hu X X1 hX1.symm
  have e : cl T' (-X1) = cl T' X' := by
    rw [← hX, AddMonoidHom.neg_apply, ← hX1]; rfl
  refine ⟨fun σ hσ => ?_, fun s hs => ?_⟩
  · rw [AddMonoidHom.neg_apply, (a.1 σ hσ), ← cS h2 σ hσ e, smul_neg]; rfl
  · rw [AddMonoidHom.neg_apply, (a.2 s hs), ← cR h2 s hs e, map_neg]; rfl

theorem comp_mem_thetaHom {T T' T'' : ThetaVarietyData K Ω} {u : ThetaQuotientGroup T →+ ThetaQuotientGroup T'} {w : ThetaQuotientGroup T' →+ ThetaQuotientGroup T''}
    (hu : u ∈ Hom k T T') (hw : w ∈ Hom k T' T'') : w.comp u ∈ Hom k T T'' := by
  intro X X' hX
  obtain ⟨Y, hY⟩ := QuotientAddGroup.mk_surjective (u (cl T X))
  have a := hu X Y hY.symm
  have b := hw Y X' (by show w (QuotientAddGroup.mk Y) = _; rw [hY]; exact hX)
  refine ⟨fun σ hσ => ?_, fun s hs => ?_⟩
  · rw [AddMonoidHom.comp_apply, a.1 σ hσ, b.1 σ hσ]
  · rw [AddMonoidHom.comp_apply, a.2 s hs, b.2 s hs]

theorem id_mem_thetaHom {T : ThetaVarietyData K Ω} (h1 : IsStableUnderAutomorphismsAndReductions k T) : AddMonoidHom.id (ThetaQuotientGroup T) ∈ Hom k T T := by
  intro X X' hX
  exact ⟨fun σ hσ => cS h1 σ hσ hX, fun s hs => cR h1 s hs hX⟩

theorem jInl_mem_Hom {T T' : ThetaVarietyData K Ω} (h1 : IsStableUnderAutomorphismsAndReductions k T) (h2 : IsStableUnderAutomorphismsAndReductions k T') : jInl T T' ∈ Hom k T (T.prod T') := by
  intro X X' hX
  have e : cl (T.prod T') ((X, 0) : T.M × T'.M) = cl (T.prod T') X' := hX
  have hp := st_prod h1 h2
  refine ⟨fun σ hσ => ?_, fun s hs => ?_⟩
  · have := cS hp σ hσ e
    refine Eq.trans ?_ this
    show cl (T.prod T') ((σ • X, 0) : T.M × T'.M) = _
    congr 1
    exact Prod.ext rfl (smul_zero σ).symm
  · have := cR hp s hs e
    refine Eq.trans ?_ this
    show cl (T.prod T') ((T.red s X, 0) : T.M × T'.M) = _
    congr 1
    exact Prod.ext rfl (map_zero (T'.red s)).symm

theorem jInr_mem_Hom {T T' : ThetaVarietyData K Ω} (h1 : IsStableUnderAutomorphismsAndReductions k T) (h2 : IsStableUnderAutomorphismsAndReductions k T') : jInr T T' ∈ Hom k T' (T.prod T') := by
  intro X X' hX
  have e : cl (T.prod T') ((0, X) : T.M × T'.M) = cl (T.prod T') X' := hX
  have hp := st_prod h1 h2
  refine ⟨fun σ hσ => ?_, fun s hs => ?_⟩
  · have := cS hp σ hσ e
    refine Eq.trans ?_ this
    show cl (T.prod T') ((0, σ • X) : T.M × T'.M) = _
    congr 1
    exact Prod.ext (smul_zero σ).symm rfl
  · have := cR hp s hs e
    refine Eq.trans ?_ this
    show cl (T.prod T') ((0, T'.red s X) : T.M × T'.M) = _
    congr 1
    exact Prod.ext (map_zero (T.red s)).symm rfl

theorem jFst_mem_Hom {T T' : ThetaVarietyData K Ω} (h1 : IsStableUnderAutomorphismsAndReductions k T) : jFst T T' ∈ Hom k (T.prod T') T := by
  intro X X' hX
  have e : cl T X.1 = cl T X' := hX
  exact ⟨fun σ hσ => cS h1 σ hσ e, fun s hs => cR h1 s hs e⟩

theorem jSnd_mem_Hom {T T' : ThetaVarietyData K Ω} (h2 : IsStableUnderAutomorphismsAndReductions k T') : jSnd T T' ∈ Hom k (T.prod T') T' := by
  intro X X' hX
  have e : cl T' X.2 = cl T' X' := hX
  exact ⟨fun σ hσ => cS h2 σ hσ e, fun s hs => cR h2 s hs e⟩

theorem homClosedUnderOperations_holds : HomClosedUnderOperations := by
  intro p K k Ω _ _ _ _ _ _ _ _ _ h h' h'' T T' T'' hT hT' hT''
  have s1 := St_of_OK hT
  have s2 := St_of_OK hT'
  have _s3 := St_of_OK hT''
  exact ⟨fun u hu w hw => ⟨add_mem_thetaHom s2 hu hw, hm_neg s2 hu⟩, fun u hu w hw => comp_mem_thetaHom hu hw,
    id_mem_thetaHom s1, jInl_mem_Hom s1 s2, jInr_mem_Hom s1 s2, jFst_mem_Hom s1, jSnd_mem_Hom s2⟩

end PadicSections.G.HomClosureProperties
