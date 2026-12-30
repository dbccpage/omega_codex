import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LayerMultiplicities.Part01
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionLocalGlobal.PlacesAbovePrime
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.layerMult
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par DworkFamily.St
open LocalCorrespondence (lf)

theorem mult_res_same (hS : LocalCorrespondence.LocalDataNonempty) {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) {n : ℕ} (V : LocalCorrespondence.WD x n) (U U' : LocalCorrespondence.WD y n)
    (hU : LocalCorrespondence.WD.IsRes e V U) (hU' : LocalCorrespondence.WD.IsRes e V U') (μ : y.W →* ℂˣ) : mult U μ = mult U' μ :=
  ArtinGaloisProofs.e_e51.mult_res_cast e (fun t => (hS.2.1 x y e t).exists) rfl rfl rfl V V U U' 1 (fun w => by simp) hU hU' μ

theorem img_mul {x : LocalCorrespondence.LF} (j : Qb →+* x.Kb) {g h : x.W} {γ δ : AbsGaloisRat} (hg : ∀ z, j (γ z) = g.1.1 (j z))
    (hh : ∀ z, j (δ z) = h.1.1 (j z)) : ∀ z, j ((γ * δ) z) = (g * h).1.1 (j z) := by
  intro z
  rw [AlgEquiv.mul_apply, hg, hh]; rfl

theorem img_inv {x : LocalCorrespondence.LF} (j : Qb →+* x.Kb) {g : x.W} {γ : AbsGaloisRat} (hg : ∀ z, j (γ z) = g.1.1 (j z)) :
    ∀ z, j (γ⁻¹ z) = (g⁻¹).1.1 (j z) := by
  intro z
  apply g.1.1.injective
  rw [← hg]
  simp only [Subgroup.coe_inv, Prod.fst_inv, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]

theorem open_mul {x : LocalCorrespondence.LF} (μ α : x.W →* ℂˣ) (hμ : IsOpen {g | μ g = 1}) (hα : IsOpen {g | α g = 1}) :
    IsOpen {g | (μ * α) g = 1} := by
  have h1 : IsOpen ((μ.ker ⊓ α.ker : Subgroup x.W) : Set x.W) := by
    show IsOpen ({g | μ g = 1} ∩ {g | α g = 1})
    exact hμ.inter hα
  have h2 : μ.ker ⊓ α.ker ≤ (μ * α).ker := fun g hg => by
    simp only [Subgroup.mem_inf, MonoidHom.mem_ker] at hg ⊢
    simp [hg.1, hg.2]
  exact Subgroup.isOpen_mono h2 h1

set_option maxHeartbeats 800000 in
theorem stepB (hM : ArtinGalois.LocalGlobalCompatibilityInputs.Main) (hRk : ArtinGalois.CharacterRestrictionTraces.RankEq) (hCyc : ArtinGalois.CharacterMultiplicity.CycMult)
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
  have hram := ram_mid hEE' hE'L (w := w) rfl hunr
  have hAEs := ae_up hFE hEE' hAE hAE'
  obtain ⟨hc, hcm⟩ := hCyc a ε r hL E E' hgal hpr SE SE' hSE hSE' hAEs ψ θ ψ' hψ hθ hψ' w' hram
  have h2 := hcm μ'' hμ''o
  obtain ⟨hθn, hθr⟩ := res_at' hθ w' w rfl e₂ he₂
  have h5 := hR _ _ e₂ _ _ _ hθr hcomm μ' μ'' hμ'o hμ''μ'
  have h6 := hR _ _ e₂ _ _ _ hU₂ hcomm μ' μ'' hμ'o hμ''μ'
  rw [mult_cast'] at h2
  rw [mult_cast', h2, h5, mult_res_same hS e' X U' U₂ hU' hU₂' μ'', h6]
  refine finsum_mem_congr rfl fun α hα => ?_
  obtain ⟨hαo, hα1⟩ := hα
  obtain ⟨α', hα'o, hα'⟩ := hCE F L h hfd hg u hu E E' hFE hEE' hE'L w w' e₁ e₂ ⟨hwu, he₁⟩ ⟨rfl, he₂⟩ α hαo hα1
  have := hG U₁ hU₁ (μ * α') (μ' * α) (open_mul μ α' hμ hα'o) (fun g' g hgg => by
    simp only [MonoidHom.mul_apply, hμ' g' g hgg, hα' g' g hgg])
  rw [mult_cast'] at this ⊢
  exact this

end ArtinGaloisProofs.layerMult
