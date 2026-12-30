import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LayerMultiplicities.RestrictedCharacters
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.layerMult
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par DworkFamily.St
open LocalCorrespondence (lf)

theorem relativeDecompositionGroup_comp_le (hS : LocalCorrespondence.LocalDataNonempty) (E : Fld) {K K' : Fld} [NumberField K] [NumberField K'] {v : RamanujanSelberg.Pl K} {w : RamanujanSelberg.Pl K'}
    (e : LocalCorrespondence.Ext (lf v) (lf w)) (i : Qb →+* (lf v).Kb) (L : Fld) :
    RelativeDecompositionGroup E (e.b.toRingHom.comp i) L ≤ RelativeDecompositionGroup E i L := by
  refine sup_le_sup_right (Subgroup.closure_mono fun g hg => ?_) _
  obtain ⟨hgE, t, ht⟩ := hg
  obtain ⟨t', ht'⟩ := (hS.2.1 _ _ e t).exists
  exact ⟨hgE, t', img_down e i t t' ht' g ht⟩

theorem stepA (hM : ArtinGalois.LocalGlobalCompatibilityInputs.Main) (hRk : ArtinGalois.CharacterRestrictionTraces.RankEq) (hCyc : ArtinGalois.CharacterMultiplicity.CycMult)
    (hR : ArtinGalois.CharacterMultiplicity.ResMult) (hEM : ArtinGalois.CharacterRestrictionTraces.ExtMid) (hDec : ArtinGalois.CharacterRestrictionTraces.DecLayer) (hRC : ArtinGalois.CharacterRestrictionTraces.ResChar)
    {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {F L : Fld} [NumberField F] [NumberField L]
    (h : F ≤ L) (hfd : FiniteDimensional ℚ L) (hg : letI := ArtinGalois.alg h; IsGalois F L) {A : RamanujanSelberg.RealIsobaricSum F} (hA : IsSum A)
    (hLay : ArtinGalois.BrauerParameterFamilies.Layers F L A) {u : RamanujanSelberg.Pl F} (hu : ArtinGalois.BrauerParameterFamilies.UnrIn F L h u) {m : ℕ} (hm : A.rank = m)
    (X : LocalCorrespondence.WD (lf u) m) (i : Qb →+* (lf u).Kb)
    {E E' : Fld} [NumberField E] [NumberField E'] (hs : IsPrimeIndexLayerStep F L E' E) (hEl : ArtinGalois.FieldTowers.ALayer F L E)
    (hdec : RelativeDecompositionGroup E i L ≤ Gal E') (hQ : Q r A X i E' (hEl.1.trans hs.1)) : Q r A X i E hEl.1 := by
  have hS : LocalCorrespondence.LocalDataNonempty := hM.llc.2.1
  have hFE : F ≤ E := hEl.1
  have hEE' : E ≤ E' := hs.1
  have hE'L : E' ≤ L := hs.2.2.1
  have hEL : E ≤ L := hEE'.trans hE'L
  intro SE hSE hAE ψ hψ w e hwu he hie
  set j : Qb →+* (lf w).Kb := e.b.toRingHom.comp i with hj
  set D : Subgroup AbsGaloisRat := RelativeDecompositionGroup E j L with hD
  have hLD : Gal L ≤ D := le_sup_right
  set M₀ := IntermediateField.fixedField D with hM₀
  have hGM₀ : Gal M₀ = D := gal_fixedField (L := L) D hLD
  have hM₀L : M₀ ≤ L := by
    calc M₀ ≤ IntermediateField.fixedField (Gal L) := IntermediateField.fixedField_antitone hLD
      _ = L := InfiniteGalois.fixedField_fixingSubgroup L
  haveI : NumberField M₀ := numberField_of_le hM₀L
  have hE'M₀ : E' ≤ M₀ := by
    calc E' = IntermediateField.fixedField (Gal E') := (InfiniteGalois.fixedField_fixingSubgroup E').symm
      _ ≤ M₀ := IntermediateField.fixedField_antitone ((relativeDecompositionGroup_comp_le hS E e i L).trans hdec)
  have hEM₀ : E ≤ M₀ := hEE'.trans hE'M₀
  have hwu' : (letI := ArtinGalois.alg hFE; w.asIdeal.under (𝓞 F) = u.asIdeal) := congrArg (·.asIdeal) hwu
  have hunr : ArtinGalois.BrauerParameterFamilies.UnrIn E L hEL w := ArtinGaloisProofs.LocalParameterComposite.unrIn_top hFE hEL hwu' hu
  obtain ⟨-, w₀, i₀, e₀, hi₀, ⟨hw₀, he₀⟩, hsurj, hq, hi₀e⟩ :=
    hDec E L hEL hfd (ArtinGaloisProofs.LocalParameterComposite.galois_top hFE hEL hg) w hunr j hie M₀ hEM₀ hGM₀
  letI := ArtinGalois.alg hEE'; letI := ArtinGalois.alg hE'M₀; letI := ArtinGalois.alg hEM₀
  haveI : IsScalarTower E E' M₀ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  set w' : RamanujanSelberg.Pl E' := w₀.under (𝓞 E') with hw'
  have hw'w : w'.under (𝓞 E) = w := by
    rw [hw', under_two' (F := E) (K := E') (M := M₀) w₀]
    exact IsDedekindDomain.HeightOneSpectrum.ext hw₀
  obtain ⟨es, e₂, hes, he₂, hb₀⟩ := hEM E E' M₀ w w' w₀ hw'w rfl e₀ he₀
  have hon : ∀ g : (lf w).W, ∃ g' : (lf w').W, es.Im g' g := fun g => by
    obtain ⟨g₀, hg₀⟩ := deg1_onto e₀ hsurj hq g
    obtain ⟨g', hg'⟩ := (hS.2.1 _ _ e₂ g₀).exists
    exact ⟨g', im_split es e₂ e₀ hb₀ hg₀ hg'⟩
  have hemb : RegularReciprocity.St.Over w' ((comp e es).b.toRingHom.comp i) := by
    refine over_down hE'M₀ e₂ he₂ _ ?_
    have : e₂.b.toRingHom.comp ((comp e es).b.toRingHom.comp i) = i₀ := by
      ext z
      show e₂.b (es.b (e.b (i z))) = i₀ z
      rw [hi₀e z, hb₀]; rfl
    rw [this]; exact hi₀
  letI := ArtinGalois.alg hFE; letI := ArtinGalois.alg (hFE.trans hEE')
  haveI : IsScalarTower F E E' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hw'u : w'.under (𝓞 F) = u := by
    rw [← under_two' (F := F) (K := E) (M := E') w', hw'w, hwu]
  have hco : (comp e es).Over := comp_over he hes
  obtain ⟨SE', hSE', hAE'⟩ := hLay E' (hFE.trans hEE') (layer_between hEl hEE' hE'L)
  obtain ⟨ψ', hψ'⟩ := ((hM.comp a ε r hL E' SE' hSE'.2).1)
  obtain ⟨hn', hG'⟩ := hQ SE' hSE' hAE' ψ' hψ' w' (comp e es) hw'u hco hemb
  have hn : ψ.n = m := by
    rw [((hM.comp a ε r hL E SE hSE.2).2 ψ hψ).1, hRk F E A SE hA hSE hAE, hm]
  refine ⟨hn, fun U hU μ μ' hμ hμμ' => ?_⟩
  have hμ'o := res_open hS hRC e μ μ' hμ hμμ'
  obtain ⟨μ'', hμ''o, hμ''⟩ := hRC _ _ es μ' hμ'o
  obtain ⟨U', hU'⟩ := ArtinGaloisProofs.LocalParameterResInd.res_ex es U
  have hU'c : LocalCorrespondence.WD.IsRes (comp e es) X U' := res_comp hS e es (comp e es) (fun _ => rfl) hU hU'
  have hres : ∀ g'' g, (comp e es).Im g'' g → μ'' g'' = μ g := fun g'' g hgg => by
    obtain ⟨g', hg'⟩ := (hS.2.1 _ _ es g'').exists
    rw [hμ'' g'' g' hg', hμμ' g' g (im_split e es (comp e es) (fun _ => rfl) hgg hg')]
  have h1 := hG' U' hU'c μ μ'' hμ hres
  obtain ⟨θ, hθ⟩ := ArtinGaloisProofs.LocalParameterResInd.ex_res (F := E) (K := E') ψ
  obtain ⟨_, hgal, hpr⟩ := isGalois_of_isPrimeIndexLayerStep hs
  have hram := ram_mid hEE' hE'L hw'w hunr
  have hAEs := ae_up hFE hEE' hAE hAE'
  obtain ⟨hc, hcm⟩ := hCyc a ε r hL E E' hgal hpr SE SE' hSE hSE' hAEs ψ θ ψ' hψ hθ hψ' w' hram
  have h2 := hcm μ'' hμ''o
  obtain ⟨hθn, hθr⟩ := res_at' hθ w' w hw'w es hes
  have h3 := mult_onto hR es hon _ _ hθr μ' μ'' hμ'o hμ''
  have h4 := mult_onto hR es hon U U' hU' μ' μ'' hμ'o hμ''
  rw [mult_cast'] at h1 h2 h3 ⊢
  rw [← h4, ← h1, h2, h3]

end ArtinGaloisProofs.layerMult
