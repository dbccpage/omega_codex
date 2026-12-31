import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedTrace.SumOverEmbeddings
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped Classical
noncomputable section
open LocalCorrespondence (lf WD)
open ArtinGaloisProofs.InducedTraceFormula

theorem ArtinGalois.InducedFamilyCharacter.nIndTr_holds : ArtinGalois.InducedFamilyCharacter.NIndTr := by
  unfold ArtinGalois.InducedFamilyCharacter.NIndTr ArtinGalois.InducedFamilyCharacter.IndTr
  intro hL F K _ _ _ _ _ v
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds (lf v)
  refine ⟨fun σ hσ => ?_, fun φ' φ g hInd => ?_⟩
  · obtain ⟨p, hp⟩ := (cosetEmbeddingOverPlace_bijective hL M).2 ⟨σ, hσ⟩
    have hp' : emb hL M p = σ := congrArg Subtype.val hp
    subst hp'
    refine ⟨p.1.1, twist (eE hL p.1) (wOf hL M p.2), p.1.2, over_eE hL p.1, emb_def hL M p, fun g => ?_⟩
    rw [emb_fix_iff hL M p g, ← theta_conj hL M p g,
      ← im_iff (eE hL p.1) M (ExtensionModel hL M p.1) (point_le_extensionModel hL M p.1) (extensionModel_embedding_compat hL M p.1)]
    exact exists_congr fun g' => (twist_im _ _ g' g).symm
  · let T : (K →+* (lf v).Kb) → ℂ := fun σ =>
      if h : ∃ q : (Σ u : RamanujanSelberg.Pl K, LocalCorrespondence.Ext (lf v) (lf u) × (lf u).W), ArtinGalois.InducedFamilyCharacter.Def σ q.2.1 ∧ q.2.1.Im q.2.2 g
      then (φ'.fin h.choose.1).tr h.choose.2.2 else 0
    have hT : ∀ (σ : K →+* (lf v).Kb) (u : RamanujanSelberg.Pl K) (e : LocalCorrespondence.Ext (lf v) (lf u)) g', ArtinGalois.InducedFamilyCharacter.IsEmbeddingOver v σ →
        ArtinGalois.InducedFamilyCharacter.Def σ e → e.Im g' g → T σ = (φ'.fin u).tr g' := by
      intro σ u e g' hov hd hi
      have h : ∃ q : (Σ u : RamanujanSelberg.Pl K, LocalCorrespondence.Ext (lf v) (lf u) × (lf u).W), ArtinGalois.InducedFamilyCharacter.Def σ q.2.1 ∧ q.2.1.Im q.2.2 g :=
        ⟨⟨u, e, g'⟩, hd, hi⟩
      show (if h : _ then _ else _) = _
      rw [dif_pos h]
      exact tr_wd φ' σ hov g _ _ _ _ h.choose_spec.1 h.choose_spec.2 hd hi
    exact ⟨T, sum_formula hL M φ' φ g hInd T hT, hT⟩
