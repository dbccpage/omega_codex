import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LayerMultiplicities.Part03
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LayerMultiplicity.CyclicStep
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.CyclicLayerMultiplicity₂
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par DworkFamily.St ArtinGaloisProofs.layerMult
open LocalCorrespondence (lf)

set_option maxHeartbeats 800000 in
theorem glue' (hEM : ArtinGalois.CharacterRestrictionTraces.ExtMid) (hD1 : ArtinGalois.CharacterRestrictionTraces.ParameterTransportDegreeOne) (hDec : ArtinGalois.CharacterRestrictionTraces.DecLayer) (hLift : ArtinGalois.CharacterRestrictionTraces.Lift)
    (hEC : ArtinGalois.CharacterRestrictionTraces.EmbConj) (hRk : ArtinGalois.CharacterRestrictionTraces.RankEq) (hCM : ArtinGalois.CharacterRestrictionTraces.ConjMult) (hRC : ArtinGalois.CharacterRestrictionTraces.ResChar)
    (hDC : ArtinGalois.CharacterRestrictionTraces.DecComm) (hCE : ArtinGalois.CharacterRestrictionTraces.CharExt) (hPE : ArtinGalois.CharacterRestrictionTraces.PlaceEq) (hSF : ArtinGalois.CharacterRestrictionTraces.SameFamL) :
    ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.E.Ops → ArtinGalois.CyclicLayerMultiplicity.CycMultR → ArtinGalois.CharacterMultiplicity.ResMult → ArtinGalois.CharacterMultiplicity.LayerMult := by
  intro _ hM _ hCyc hR
  intro a ε r hL F L _ _ h hfd hg A hA hLay u hu m hm
  obtain ⟨i, hi⟩ := ArtinGaloisProofs.e_loc3.over_ex u
  have hLD : Gal L ≤ RelativeDecompositionGroup F i L := le_sup_right
  have hGE₀ : Gal (IntermediateField.fixedField (RelativeDecompositionGroup F i L)) = RelativeDecompositionGroup F i L := gal_fixedField (L := L) _ hLD
  have hE₀L : IntermediateField.fixedField (RelativeDecompositionGroup F i L) ≤ L := by
    calc IntermediateField.fixedField (RelativeDecompositionGroup F i L) ≤ IntermediateField.fixedField (Gal L) :=
          IntermediateField.fixedField_antitone hLD
      _ = L := InfiniteGalois.fixedField_fixingSubgroup L
  haveI : NumberField (IntermediateField.fixedField (RelativeDecompositionGroup F i L)) := numberField_of_le hE₀L
  have hFE₀ : F ≤ IntermediateField.fixedField (RelativeDecompositionGroup F i L) := by
    calc F = IntermediateField.fixedField (Gal F) := (InfiniteGalois.fixedField_fixingSubgroup F).symm
      _ ≤ _ := IntermediateField.fixedField_antitone (relativeDecompositionGroup_le_gal h i)
  obtain ⟨hE₀l, w₀, i₀, e₀, hi₀, ⟨-, he₀⟩, hsurj, hq, hi₀e⟩ := hDec F L h hfd hg u hu i hi _ hFE₀ hGE₀
  have hi₀' : RegularReciprocity.St.Over w₀ (e₀.b.toRingHom.comp i) := by
    have : e₀.b.toRingHom.comp i = i₀ := RingHom.ext fun z => (hi₀e z).symm
    rw [this]; exact hi₀
  obtain ⟨SE₀, hSE₀, hAE₀⟩ := hLay _ hFE₀ hE₀l
  obtain ⟨ψ₀, hψ₀⟩ := (hM.comp a ε r hL _ SE₀ hSE₀.2).1
  have hn₀ : ψ₀.n = m := by
    letI := ArtinGalois.alg hFE₀
    rw [((hM.comp a ε r hL _ SE₀ hSE₀.2).2 ψ₀ hψ₀).1, hRk F _ A SE₀ hA hSE₀ hAE₀, hm]
  obtain ⟨X, hXN, hXρ, hXs⟩ := hD1 _ _ e₀ hsurj hq m (hn₀ ▸ ψ₀.fin w₀)
  have hX : LocalCorrespondence.WD.IsRes e₀ X (hn₀ ▸ ψ₀.fin w₀ : LocalCorrespondence.WD (lf w₀) m) :=
    ⟨1, by simp [hXN], fun w' w hw => by simp [hXρ w' w hw]⟩
  have hsmall : SmallF X := hXs (smallF_cast hn₀ _ ((hM.small a ε r hL _ SE₀ ψ₀ hSE₀ hψ₀).1 w₀))
  refine ⟨X, hsmall, ?_⟩
  intro M _ hFM hMl SM hSM hAEM ψ hψ
  letI := ArtinGalois.alg hFM
  intro w e hwu he U hU
  obtain ⟨j, hj⟩ := ArtinGaloisProofs.e_loc3.over_ex w
  set iu : Qb →+* (lf u).Kb := e.b.symm.toRingHom.comp j with hiu_def
  have hje : e.b.toRingHom.comp iu = j := RingHom.ext fun z => by simp [iu]
  have hjw : RegularReciprocity.St.Over w (e.b.toRingHom.comp iu) := by rw [hje]; exact hj
  have hiu : RegularReciprocity.St.Over u iu := over_down hFM e he iu hjw
  obtain ⟨δ, hδ, hδi⟩ := hEC F u i iu hi hiu
  have hLD' : Gal L ≤ RelativeDecompositionGroup F iu L := le_sup_right
  have hGE₀' : Gal (IntermediateField.fixedField (RelativeDecompositionGroup F iu L)) = RelativeDecompositionGroup F iu L := gal_fixedField (L := L) _ hLD'
  have hE₀'L : IntermediateField.fixedField (RelativeDecompositionGroup F iu L) ≤ L := by
    calc IntermediateField.fixedField (RelativeDecompositionGroup F iu L) ≤ IntermediateField.fixedField (Gal L) :=
          IntermediateField.fixedField_antitone hLD'
      _ = L := InfiniteGalois.fixedField_fixingSubgroup L
  haveI : NumberField (IntermediateField.fixedField (RelativeDecompositionGroup F iu L)) := numberField_of_le hE₀'L
  have hFE₀' : F ≤ IntermediateField.fixedField (RelativeDecompositionGroup F iu L) := by
    calc F = IntermediateField.fixedField (Gal F) := (InfiniteGalois.fixedField_fixingSubgroup F).symm
      _ ≤ _ := IntermediateField.fixedField_antitone (relativeDecompositionGroup_le_gal h iu)
  have hiuδ : iu = i.comp (δ : Qb →+* Qb) := RingHom.ext hδi
  have hmap : (IntermediateField.fixedField (RelativeDecompositionGroup F i L)).map ((δ⁻¹ : AbsGaloisRat) : Qb →ₐ[ℚ] Qb) =
      IntermediateField.fixedField (RelativeDecompositionGroup F iu L) := by
    rw [hiuδ]; exact dec_conj h hg i δ hδ
  obtain ⟨hE₀'l, -⟩ := hDec F L h hfd hg u hu iu hiu _ hFE₀' hGE₀'
  have hbase : Q r A X iu _ hFE₀' := stepC hM hRk hR hDec hCM hRC hPE hSF hL h hfd hg hA hu hm X i hFE₀ hE₀l w₀ e₀
    he₀ hsurj hq hi₀' SE₀ hSE₀ hAE₀ ψ₀ hψ₀ hn₀ hX iu hiu δ hδ hδi hFE₀' hE₀'l hmap hGE₀'
  have hLK : Gal L ≤ RelativeDecompositionGroup M iu L := le_sup_right
  have hGM₁ : Gal (IntermediateField.fixedField (RelativeDecompositionGroup M iu L)) = RelativeDecompositionGroup M iu L := gal_fixedField (L := L) _ hLK
  have hM₁L : IntermediateField.fixedField (RelativeDecompositionGroup M iu L) ≤ L := by
    calc IntermediateField.fixedField (RelativeDecompositionGroup M iu L) ≤ IntermediateField.fixedField (Gal L) :=
          IntermediateField.fixedField_antitone hLK
      _ = L := InfiniteGalois.fixedField_fixingSubgroup L
  haveI : NumberField (IntermediateField.fixedField (RelativeDecompositionGroup M iu L)) := numberField_of_le hM₁L
  have hMM₁ : M ≤ IntermediateField.fixedField (RelativeDecompositionGroup M iu L) := by
    calc M = IntermediateField.fixedField (Gal M) := (InfiniteGalois.fixedField_fixingSubgroup M).symm
      _ ≤ _ := IntermediateField.fixedField_antitone (relativeDecompositionGroup_le_gal hMl.2.1 iu)
  have hK' : Gal (IntermediateField.fixedField (RelativeDecompositionGroup M iu L)) ≤ Gal (IntermediateField.fixedField (RelativeDecompositionGroup F iu L)) := by
    rw [hGM₁, hGE₀']; exact relativeDecompositionGroup_anti hFM iu L
  have hup := field_chain h hg hE₀'l _ (IntermediateField.fixingSubgroup_antitone hM₁L) hK'
  rw [InfiniteGalois.fixedField_fixingSubgroup] at hup
  have hQup : ∀ b : Fld, Relation.ReflTransGen (IsPrimeIndexLayerStep F L) b (IntermediateField.fixedField (RelativeDecompositionGroup F iu L)) →
      ∀ hb : ArtinGalois.FieldTowers.ALayer F L b, @Q F _ u m r A X iu b (numberField_of_le hb.2.1) hb.1 := by
    intro b hc
    induction hc using Relation.ReflTransGen.head_induction_on with
    | refl => intro _; exact hbase
    | head hs hc ih =>
      rename_i b' c
      intro hb
      have hcl : ArtinGalois.FieldTowers.ALayer F L c := layer_between hE₀'l (chain_le hc) (hs.1.trans hb.2.1)
      haveI := numberField_of_le hb.2.1
      haveI := numberField_of_le hcl.2.1
      exact stepB' hM hRk hCyc hR hEM hLift hRC hDC hCE hL h hfd hg hA hLay hu hm X iu hiu hs hcl (ih hcl)
  have hQM₁ := hQup _ hup (layer_between hMl hMM₁ hM₁L)
  have hdown := field_chain h hg hMl (RelativeDecompositionGroup M iu L) hLK (relativeDecompositionGroup_le_gal hMl.2.1 iu)
  have hQdown : ∀ b : Fld, Relation.ReflTransGen (IsPrimeIndexLayerStep F L) (IntermediateField.fixedField (RelativeDecompositionGroup M iu L)) b →
      M ≤ b → ∀ hb : ArtinGalois.FieldTowers.ALayer F L b, @Q F _ u m r A X iu b (numberField_of_le hb.2.1) hb.1 := by
    intro b hc
    induction hc with
    | refl => intro _ _; exact hQM₁
    | tail hab hbc ih =>
      rename_i b' c
      intro hMc hcl
      have hb'l : ArtinGalois.FieldTowers.ALayer F L b' := layer_between hMl (hMc.trans hbc.1) ((chain_le hab).trans hM₁L)
      haveI := numberField_of_le hb'l.2.1
      haveI := numberField_of_le hcl.2.1
      have hdec : RelativeDecompositionGroup c iu L ≤ Gal b' := (relativeDecompositionGroup_anti hMc iu L).trans
        (hGM₁ ▸ IntermediateField.fixingSubgroup_antitone (chain_le hab))
      exact stepA' hM hRk hCyc hR hEM hDec hRC hL h hfd hg hA hLay hu hm X iu hbc hcl hdec
        (ih (hMc.trans hbc.1) hb'l)
  have hQM := hQdown M hdown le_rfl hMl
  have hwu2 : w.under (𝓞 F) = u := IsDedekindDomain.HeightOneSpectrum.ext hwu
  obtain ⟨hn, hG⟩ := hQM SM hSM hAEM ψ hψ w e hwu2 he hjw
  exact ⟨hn, fun μ μ' hμ hμμ' => hG U hU μ μ' hμ hμμ'⟩

end ArtinGaloisProofs.CyclicLayerMultiplicity₂
