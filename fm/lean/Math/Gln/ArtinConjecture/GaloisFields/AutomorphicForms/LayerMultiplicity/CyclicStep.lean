import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LayerMultiplicities.Part02
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.CyclicMultiplicity
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.CyclicLayerMultiplicity₂
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par DworkFamily.St ArtinGaloisProofs.layerMult
open LocalCorrespondence (lf)

theorem mult_res_eq_of_cyclic {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {n₁ n₂ : ℕ}
    (V₁ : ∀ w : RamanujanSelberg.Pl K, LocalCorrespondence.WD (lf w) n₁) (V₂ : ∀ w : RamanujanSelberg.Pl K, LocalCorrespondence.WD (lf w) n₂)
    (H : ∀ (w : RamanujanSelberg.Pl K) (e : LocalCorrespondence.Ext (lf (w.under (𝓞 F))) (lf w)), e.Over →
      ∀ (μ : (lf (w.under (𝓞 F))).W →* ℂˣ) (μ' : (lf w).W →* ℂˣ), IsOpen {g | μ g = 1} →
        (∀ g' g, e.Im g' g → μ' g' = μ g) → mult (V₁ w) μ' = mult (V₂ w) μ')
    (w : RamanujanSelberg.Pl K) (v : RamanujanSelberg.Pl F) (hv : w.under (𝓞 F) = v) (e : LocalCorrespondence.Ext (lf v) (lf w)) (he : e.Over)
    (μ : (lf v).W →* ℂˣ) (μ' : (lf w).W →* ℂˣ) (hμ : IsOpen {g | μ g = 1})
    (hc : ∀ g' g, e.Im g' g → μ' g' = μ g) : mult (V₁ w) μ' = mult (V₂ w) μ' := by
  subst hv
  exact H w e he μ μ' hμ hc

theorem stepA' (hM : ArtinGalois.LocalGlobalCompatibilityInputs.Main) (hRk : ArtinGalois.CharacterRestrictionTraces.RankEq) (hCyc : ArtinGalois.CyclicLayerMultiplicity.CycMultR)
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
  have hAEs := ae_up hFE hEE' hAE hAE'
  obtain ⟨hc, hcm⟩ := hCyc a ε r hL E E' hgal hpr SE SE' hSE hSE' hAEs ψ θ ψ' hψ hθ hψ'
  have h2 := mult_res_eq_of_cyclic _ _ hcm w' w hw'w es hes μ' μ'' hμ'o hμ''
  obtain ⟨hθn, hθr⟩ := res_at' hθ w' w hw'w es hes
  have h3 := mult_onto hR es hon _ _ hθr μ' μ'' hμ'o hμ''
  have h4 := mult_onto hR es hon U U' hU' μ' μ'' hμ'o hμ''
  rw [mult_cast'] at h1 h3 ⊢
  rw [← h4, ← h1, h2, h3]

set_option maxHeartbeats 800000 in
theorem stepB' (hM : ArtinGalois.LocalGlobalCompatibilityInputs.Main) (hRk : ArtinGalois.CharacterRestrictionTraces.RankEq) (hCyc : ArtinGalois.CyclicLayerMultiplicity.CycMultR)
    (hR : ArtinGalois.CharacterMultiplicity.ResMult) (hEM : ArtinGalois.CharacterRestrictionTraces.ExtMid) (hLift : ArtinGalois.CharacterRestrictionTraces.Lift) (hRC : ArtinGalois.CharacterRestrictionTraces.ResChar)
    (hDC : ArtinGalois.CharacterRestrictionTraces.DecComm) (hCE : ArtinGalois.CharacterRestrictionTraces.CharExt)
    {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {F L : Fld} [NumberField F] [NumberField L]
    (h : F ≤ L) (hfd : FiniteDimensional ℚ L) (hg : letI := ArtinGalois.alg h; IsGalois F L) {A : RamanujanSelberg.RealIsobaricSum F} (hA : IsSum A)
    (hLay : ArtinGalois.BrauerParameterFamilies.Layers F L A) {u : RamanujanSelberg.Pl F} (hu : ArtinGalois.BrauerParameterFamilies.UnrIn F L h u) {m : ℕ} (hm : A.rank = m)
    (X : LocalCorrespondence.WD (lf u) m) (i : Qb →+* (lf u).Kb) (hi : RegularReciprocity.St.Over u i)
    {E E' : Fld} [NumberField E] [NumberField E'] (hs : IsPrimeIndexLayerStep F L E' E) (hEl : ArtinGalois.FieldTowers.ALayer F L E)
    (hQ : Q r A X i E hEl.1) : Q r A X i E' (hEl.1.trans hs.1) := by
  have hS : LocalCorrespondence.LocalDataNonempty := hM.llc.2.1
  have hFE : F ≤ E := hEl.1
  have hEE' : E ≤ E' := hs.1
  have hE'L : E' ≤ L := hs.2.2.1
  have hEL : E ≤ L := hEE'.trans hE'L
  intro SE' hSE' hAE' ψ' hψ' w' e' hw'u he' hie'
  letI := ArtinGalois.alg hFE; letI := ArtinGalois.alg hEE'; letI := ArtinGalois.alg (hFE.trans hEE')
  haveI : IsScalarTower F E E' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  set w : RamanujanSelberg.Pl E := w'.under (𝓞 E) with hw
  have hwu : w.under (𝓞 F) = u := by rw [hw, under_two' (F := F) (K := E) (M := E') w', hw'u]
  obtain ⟨e₁, e₂, he₁, he₂, hb⟩ := hEM F E E' u w w' hwu rfl e' he'
  have hemb : RegularReciprocity.St.Over w (e₁.b.toRingHom.comp i) := by
    refine over_down hEE' e₂ he₂ _ ?_
    have : e₂.b.toRingHom.comp (e₁.b.toRingHom.comp i) = e'.b.toRingHom.comp i := by
      ext z; exact (hb (i z)).symm
    rw [this]; exact hie'
  obtain ⟨SE, hSE, hAE⟩ := hLay E hFE hEl
  obtain ⟨ψ, hψ⟩ := ((hM.comp a ε r hL E SE hSE.2).1)
  obtain ⟨hn, hG⟩ := hQ SE hSE hAE ψ hψ w e₁ hwu he₁ hemb
  have hn' : ψ'.n = m := by
    rw [((hM.comp a ε r hL E' SE' hSE'.2).2 ψ' hψ').1, hRk F E' A SE' hA hSE' hAE', hm]
  refine ⟨hn', fun U' hU' μ μ'' hμ hμμ'' => ?_⟩
  obtain ⟨μ', hμ'o, hμ'⟩ := hRC _ _ e₁ μ hμ
  have hμ''o := res_open hS hRC e' μ μ'' hμ hμμ''
  have hμ''μ' : ∀ g'' g', e₂.Im g'' g' → μ'' g'' = μ' g' := fun g'' g' hgg => by
    obtain ⟨g, hg₀⟩ := (hS.2.1 _ _ e₁ g').exists
    rw [hμμ'' g'' g (im_join e₁ e₂ e' hb hg₀ hgg), hμ' g' g hg₀]
  obtain ⟨U₁, hU₁⟩ := ArtinGaloisProofs.LocalParameterResInd.res_ex e₁ X
  obtain ⟨U₂, hU₂⟩ := ArtinGaloisProofs.LocalParameterResInd.res_ex e₂ U₁
  have hU₂' : LocalCorrespondence.WD.IsRes e' X U₂ := res_comp hS e₁ e₂ e' hb hU₁ hU₂
  have hwu' : w.asIdeal.under (𝓞 F) = u.asIdeal := congrArg (·.asIdeal) hwu
  have hunr : ArtinGalois.BrauerParameterFamilies.UnrIn E L hEL w := ArtinGaloisProofs.LocalParameterComposite.unrIn_top hFE hEL hwu' hu
  have hcomm : ∀ g g₁ : (lf w).W, ∃ g' : (lf w').W, e₂.Im g' (g * g₁ * g⁻¹ * g₁⁻¹) := by
    intro g g₁
    obtain ⟨γ, hγ, -⟩ := ArtinGaloisProofs.e_loc3.img_ex hemb g
    obtain ⟨δ, hδ, -⟩ := ArtinGaloisProofs.e_loc3.img_ex hemb g₁
    obtain ⟨g₀, hg₀⟩ := (hS.2.1 _ _ e₁ g).exists
    obtain ⟨h₀, hh₀⟩ := (hS.2.1 _ _ e₁ g₁).exists
    have hγ' := img_down e₁ i g g₀ hg₀ γ hγ
    have hδ' := img_down e₁ i g₁ h₀ hh₀ δ hδ
    have hc := hDC F L h hfd hg u hu i hi g₀ h₀ γ δ hγ' hδ'
    have himg : RegularReciprocity.St.IsWeilGroupImage (e₁.b.toRingHom.comp i) (g * g₁ * g⁻¹ * g₁⁻¹) (γ * δ * γ⁻¹ * δ⁻¹) :=
      img_mul _ (img_mul _ (img_mul _ hγ hδ) (img_inv _ hγ)) (img_inv _ hδ)
    exact hLift E E' hEE' w w' rfl (e₁.b.toRingHom.comp i) (e'.b.toRingHom.comp i) e₂ hemb hie' he₂
      (fun z => hb (i z)) _ _ himg (IntermediateField.fixingSubgroup_antitone hE'L hc)
  obtain ⟨θ, hθ⟩ := ArtinGaloisProofs.LocalParameterResInd.ex_res (F := E) (K := E') ψ
  obtain ⟨_, hgal, hpr⟩ := isGalois_of_isPrimeIndexLayerStep hs
  have hAEs := ae_up hFE hEE' hAE hAE'
  obtain ⟨hc, hcm⟩ := hCyc a ε r hL E E' hgal hpr SE SE' hSE hSE' hAEs ψ θ ψ' hψ hθ hψ'
  have h2 := hcm w' e₂ he₂ μ' μ'' hμ'o hμ''μ'
  obtain ⟨hθn, hθr⟩ := res_at' hθ w' w rfl e₂ he₂
  have h5 := hR _ _ e₂ _ _ _ hθr hcomm μ' μ'' hμ'o hμ''μ'
  have h6 := hR _ _ e₂ _ _ _ hU₂ hcomm μ' μ'' hμ'o hμ''μ'
  rw [mult_cast', h2, h5, mult_res_same hS e' X U' U₂ hU' hU₂' μ'', h6]
  refine finsum_mem_congr rfl fun α hα => ?_
  obtain ⟨hαo, hα1⟩ := hα
  obtain ⟨α', hα'o, hα'⟩ := hCE F L h hfd hg u hu E E' hFE hEE' hE'L w w' e₁ e₂ ⟨hwu, he₁⟩ ⟨rfl, he₂⟩ α hαo hα1
  have := hG U₁ hU₁ (μ * α') (μ' * α) (open_mul μ α' hμ hα'o) (fun g' g hgg => by
    simp only [MonoidHom.mul_apply, hμ' g' g hgg, hα' g' g hgg])
  rw [mult_cast'] at this ⊢
  exact this

end ArtinGaloisProofs.CyclicLayerMultiplicity₂
