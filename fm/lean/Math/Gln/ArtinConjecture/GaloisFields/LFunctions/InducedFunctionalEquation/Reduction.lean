import Gln.ArtinConjecture.GaloisFields.LFunctions.InducedFunctionalEquation.EulerProductConvergence
import Gln.ArtinConjecture.GaloisFields.LFunctions.InducedFunctionalEquation.GlobalEpsilon
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField ArtinGalois.Par Filter
open LocalCorrespondence (lf WD)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InductionFunctionalEquation
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem num_eq {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hP : ArtinGalois.DeligneLocalConstants.Loc) (hStd : ArtinGalois.StandardCharacterTrace.StdTr)
    (hLent : ArtinGalois.AutomorphicParameterComparison.Lent) (hBr : ArtinGalois.AutomorphicParameterComparison.FamilyOperationsComparison) (hOE : ArtinGalois.E.OpsEx) (hW : ArtinGalois.EL.WDc) {φ' : Fam K} {φ : Fam F} (h : Ind φ' φ)
    {D : ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.Ms (lf v)} {D' : ∀ w : RamanujanSelberg.Pl K, LocalCorrespondence.Ms (lf w)} {Φ : ∀ v : RamanujanSelberg.Pl F, (lf v).W}
    {Φ' : ∀ w : RamanujanSelberg.Pl K, (lf w).W} (hD : StdPsi D) (hD' : StdPsi D') (hΦ : IsGeometricFrobeniusFamily Φ) (hΦ' : IsGeometricFrobeniusFamily Φ')
    {S : Finset (RamanujanSelberg.Pl F)} (hS : ∀ v ∉ S, ∀ s, (φ.fin v).eps ε (Φ v) (D v).ψ s = 1)
    (hT : ∀ w ∉ PlacesAboveFinset (K := K) S, ∀ s, (φ'.fin w).eps ε (Φ' w) (D' w).ψ s = 1) (s : ℂ) :
    num ε D Φ S φ s = num ε D' Φ' (PlacesAboveFinset S) φ' s := by
  have e1 : ∏ v ∈ S, (φ.fin v).eps ε (Φ v) (D v).ψ s = ∏ᶠ v, (φ.fin v).eps ε (Φ v) (D v).ψ s :=
    (finprod_eq_prod_of_mulSupport_subset _ fun v hv => by
      by_contra h'; exact hv (hS v h' s)).symm
  have e2 : ∏ w ∈ PlacesAboveFinset S, (φ'.fin w).eps ε (Φ' w) (D' w).ψ s = ∏ᶠ w, (φ'.fin w).eps ε (Φ' w) (D' w).ψ s :=
    (finprod_eq_prod_of_mulSupport_subset _ fun w hw => by
      by_contra h'; exact hw (hT w h' s)).symm
  have e3 : ∏ v ∈ S, (φ.fin v).WeilDeligneLFactorInv (Φ v) s = ∏ w ∈ PlacesAboveFinset S, (φ'.fin w).WeilDeligneLFactorInv (Φ' w) s := by
    rw [prod_placesAboveFinset]; exact Finset.prod_congr rfl fun v _ => inverse_lFactor_induced_eq_prod hW h hΦ hΦ' v s
  have e4 := globalEpsilon_eq_globalEpsilon hL hP hStd hLent hBr hOE hW h hD hD' hΦ hΦ' s
  unfold num
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, e1, e2, e3, invLFactorInfinite_ind h]
  linear_combination (∏ w ∈ PlacesAboveFinset S, (φ'.fin w).WeilDeligneLFactorInv (Φ' w) s) * invLFactorInfinite φ' s * e4

theorem den_eq (hW : ArtinGalois.EL.WDc) {φ' : Fam K} {φ : Fam F} (h : Ind φ' φ) {Φ : ∀ v : RamanujanSelberg.Pl F, (lf v).W}
    {Φ' : ∀ w : RamanujanSelberg.Pl K, (lf w).W} (hΦ : IsGeometricFrobeniusFamily Φ) (hΦ' : IsGeometricFrobeniusFamily Φ') (S : Finset (RamanujanSelberg.Pl F)) (s : ℂ) :
    den Φ S φ s = den Φ' (PlacesAboveFinset S) φ' s := by
  unfold den
  rw [invLFactorInfinite_ind h, prod_placesAboveFinset]
  congr 1
  exact Finset.prod_congr rfl fun v _ => inverse_lFactor_induced_eq_prod hW h hΦ hΦ' v (1 - s)

theorem den_split (φ : Fam K) (Φ : ∀ w : RamanujanSelberg.Pl K, (lf w).W) {T T' : Finset (RamanujanSelberg.Pl K)} (hT : T ⊆ T') (s : ℂ) :
    den Φ T' φ s = den Φ T φ s * ∏ w ∈ T' \ T, (φ.fin w).WeilDeligneLFactorInv (Φ w) (1 - s) := by
  unfold den
  rw [← Finset.prod_sdiff hT]
  ring

theorem num_split (ε : LocalCorrespondence.EpsilonFactorFunction) (D : ∀ w : RamanujanSelberg.Pl K, LocalCorrespondence.Ms (lf w)) (φ : Fam K) (Φ : ∀ w : RamanujanSelberg.Pl K, (lf w).W)
    {T T' : Finset (RamanujanSelberg.Pl K)} (hT : T ⊆ T') (s : ℂ) (h1 : ∀ w ∈ T' \ T, (φ.fin w).eps ε (Φ w) (D w).ψ s = 1) :
    num ε D Φ T' φ s = num ε D Φ T φ s * ∏ w ∈ T' \ T, (φ.fin w).WeilDeligneLFactorInv (Φ w) s := by
  unfold num
  rw [← Finset.prod_sdiff hT, Finset.prod_congr rfl fun w hw => by rw [h1 w hw, one_mul]]
  ring

theorem frobs_ex (K : Type) [Field K] [NumberField K] : ∃ Φ : ∀ w : RamanujanSelberg.Pl K, (lf w).W, IsGeometricFrobeniusFamily Φ :=
  ⟨fun w => (llc.2.1.1 (lf w)).2.2.choose, fun w => (llc.2.1.1 (lf w)).2.2.choose_spec⟩

theorem functionalEquation_ind_of_functionalEquation {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hP : ArtinGalois.DeligneLocalConstants.Loc) (hStd : ArtinGalois.StandardCharacterTrace.StdTr)
    (hLent : ArtinGalois.AutomorphicParameterComparison.Lent) (hBr : ArtinGalois.AutomorphicParameterComparison.FamilyOperationsComparison) (hOE : ArtinGalois.E.OpsEx) (hOF : ArtinGalois.E.FunctionalEquationOperations₂) (hW : ArtinGalois.EL.WDc) {φ' : Fam K} {φ : Fam F}
    (h : Ind φ' φ) (hFE : FamilySelfFunctionalEquation ε φ') : FamilySelfFunctionalEquation ε φ := by
  intro D Φ φd hD hΦ hd
  obtain ⟨D', hD'⟩ := (hP.2.2 K).1
  obtain ⟨Φ', hΦ'⟩ := frobs_ex K
  obtain ⟨φ'd, hd'⟩ := ((hOE a ε r hL K K).1 φ' φ').2.1
  have hdi : Ind φ'd φd := ((hOF a ε r hL F K).2.2.1 φ φd φ' φ'd hd hd').1 h
  have h1 := hFE D' Φ' φ'd hD' hΦ' hd'
  rw [Filter.eventually_atTop] at h1 ⊢
  obtain ⟨T0, hT0⟩ := h1
  obtain ⟨S0, hS0⟩ := epsSupp hL hP φ hD hΦ
  obtain ⟨T1, hT1⟩ := epsSupp hL hP φ' hD' hΦ'
  refine ⟨S0 ∪ (T0 ∪ T1).image (fun w => w.under (𝓞 F)), fun S hS => ?_⟩
  have hsub : T0 ∪ T1 ⊆ PlacesAboveFinset S := fun w hw => mem_placesAboveFinset.2 (hS (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw)))
  obtain ⟨Λ, Λd, hm, hmd, hl, hld, hrel⟩ := hT0 (PlacesAboveFinset S) (fun w hw => hsub (Finset.mem_union_left _ hw))
  refine ⟨Λ, Λd, hm, hmd, isLS_induced_of_isLS_above hW h hΦ hΦ' hl, isLS_induced_of_isLS_above hW hdi hΦ hΦ' hld, ?_⟩
  filter_upwards [hrel] with s hs
  rw [den_eq hW hdi hΦ hΦ' S s, num_eq hL hP hStd hLent hBr hOE hW h hD hD' hΦ hΦ'
    (fun v hv => hS0 v fun h' => hv (hS (Finset.mem_union_left _ h')))
    (fun w hw => hT1 w fun h' => hw (hsub (Finset.mem_union_right _ h')))]
  exact hs

theorem functionalEquation_of_functionalEquation_ind {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hP : ArtinGalois.DeligneLocalConstants.Loc) (hStd : ArtinGalois.StandardCharacterTrace.StdTr)
    (hLent : ArtinGalois.AutomorphicParameterComparison.Lent) (hBr : ArtinGalois.AutomorphicParameterComparison.FamilyOperationsComparison) (hOE : ArtinGalois.E.OpsEx) (hOF : ArtinGalois.E.FunctionalEquationOperations₂) (hW : ArtinGalois.EL.WDc) {φ' : Fam K} {φ : Fam F}
    (h : Ind φ' φ) (hp : Poly φ') (hFE : FamilySelfFunctionalEquation ε φ) : FamilySelfFunctionalEquation ε φ' := by
  intro D' Φ' φ'd hD' hΦ' hd'
  obtain ⟨D, hD⟩ := (hP.2.2 F).1
  obtain ⟨Φ, hΦ⟩ := frobs_ex F
  obtain ⟨φd, hd⟩ := ((hOE a ε r hL F K).1 φ φ).2.1
  have hdi : Ind φ'd φd := ((hOF a ε r hL F K).2.2.1 φ φd φ' φ'd hd hd').1 h
  have hpd : Poly φ'd := poly_dual hp hd'
  have h1 := hFE D Φ φd hD hΦ hd
  rw [Filter.eventually_atTop] at h1 ⊢
  obtain ⟨S1, hS1⟩ := h1
  obtain ⟨S0, hS0⟩ := epsSupp hL hP φ hD hΦ
  obtain ⟨T1, hT1⟩ := epsSupp hL hP φ' hD' hΦ'
  refine ⟨T1, fun T hT => ?_⟩
  set S := S1 ∪ S0 ∪ T.image (fun w => w.under (𝓞 F)) with hSdef
  have hTS : T ⊆ PlacesAboveFinset S := fun w hw => mem_placesAboveFinset.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw))
  obtain ⟨Λ, Λd, hm, hmd, hl, hld, hrel⟩ := hS1 S (fun v hv => Finset.mem_union_left _ (Finset.mem_union_left _ hv))
  have hS0' : ∀ v ∉ S, ∀ s, (φ.fin v).eps ε (Φ v) (D v).ψ s = 1 :=
    fun v hv => hS0 v fun h' => hv (Finset.mem_union_left _ (Finset.mem_union_right _ h'))
  have hT1' : ∀ w ∉ PlacesAboveFinset (K := K) S, ∀ s, (φ'.fin w).eps ε (Φ' w) (D' w).ψ s = 1 :=
    fun w hw => hT1 w fun h' => hw (hTS (hT h'))
  refine ⟨fun s => Λ s * (∏ w ∈ PlacesAboveFinset S \ T, (φ'.fin w).WeilDeligneLFactorInv (Φ' w) s)⁻¹,
    fun s => Λd s * (∏ w ∈ PlacesAboveFinset S \ T, (φ'd.fin w).WeilDeligneLFactorInv (Φ' w) s)⁻¹, meromorphicOn_mul_inv_prod_inverseLFactor φ' Φ' _ hm,
    meromorphicOn_mul_inv_prod_inverseLFactor φ'd Φ' _ hmd, isLS_of_subset_mul_inv_prod φ' hTS (isLS_above_of_isLS_induced hW h hp hΦ hΦ' hl),
    isLS_of_subset_mul_inv_prod φ'd hTS (isLS_above_of_isLS_induced hW hdi hpd hΦ hΦ' hld), ?_⟩
  filter_upwards [hrel, (eventually_codiscrete_prod_inverseLFactor_ne_zero φ' Φ' (PlacesAboveFinset S \ T)).1, (eventually_codiscrete_prod_inverseLFactor_ne_zero φ'd Φ' (PlacesAboveFinset S \ T)).2] with s hs hP1 hQ1
  rw [den_eq hW hdi hΦ hΦ' S s, num_eq hL hP hStd hLent hBr hOE hW h hD hD' hΦ hΦ' hS0' hT1' s,
    den_split φ'd Φ' hTS s, num_split ε D' φ' Φ' hTS s (fun w hw => hT1 w (fun h' =>
      (Finset.mem_sdiff.1 hw).2 (hT h')) s)] at hs
  field_simp
  linear_combination hs

theorem sk_empty : PlacesAboveFinset (K := K) (∅ : Finset (RamanujanSelberg.Pl F)) = ∅ := by simp [PlacesAboveFinset]

theorem nice_down {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hP : ArtinGalois.DeligneLocalConstants.Loc) (hStd : ArtinGalois.StandardCharacterTrace.StdTr)
    (hLent : ArtinGalois.AutomorphicParameterComparison.Lent) (hBr : ArtinGalois.AutomorphicParameterComparison.FamilyOperationsComparison) (hOE : ArtinGalois.E.OpsEx) (hOF : ArtinGalois.E.FunctionalEquationOperations₂) (hW : ArtinGalois.EL.WDc) {φ' : Fam K} {φ : Fam F}
    (h : Ind φ' φ) (hN : Nice ε φ') : Nice ε φ := by
  intro D Φ φd hD hΦ hd
  obtain ⟨D', hD'⟩ := (hP.2.2 K).1
  obtain ⟨Φ', hΦ'⟩ := frobs_ex K
  obtain ⟨φ'd, hd'⟩ := ((hOE a ε r hL K K).1 φ' φ').2.1
  have hdi : Ind φ'd φd := ((hOF a ε r hL F K).2.2.1 φ φd φ' φ'd hd hd').1 h
  obtain ⟨Λ, Λd, h1, h2, h3, h4, h5, h6, h7⟩ := hN D' Φ' φ'd hD' hΦ' hd'
  refine ⟨Λ, Λd, h1, h2, h3, h4, ?_, ?_, fun s => ?_⟩
  · rw [← sk_empty (F := F) (K := K)] at h5
    have := isLS_induced_of_isLS_above hW h hΦ hΦ' h5
    simpa only [invLFactorInfinite_ind h] using this
  · rw [← sk_empty (F := F) (K := K)] at h6
    have := isLS_induced_of_isLS_above hW hdi hΦ hΦ' h6
    simpa only [invLFactorInfinite_ind hdi] using this
  · rw [h7 s, globalEpsilon_eq_globalEpsilon hL hP hStd hLent hBr hOE hW h hD hD' hΦ hΦ' s]

theorem nice_up {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hP : ArtinGalois.DeligneLocalConstants.Loc) (hStd : ArtinGalois.StandardCharacterTrace.StdTr)
    (hLent : ArtinGalois.AutomorphicParameterComparison.Lent) (hBr : ArtinGalois.AutomorphicParameterComparison.FamilyOperationsComparison) (hOE : ArtinGalois.E.OpsEx) (hOF : ArtinGalois.E.FunctionalEquationOperations₂) (hW : ArtinGalois.EL.WDc) {φ' : Fam K} {φ : Fam F}
    (h : Ind φ' φ) (hp : Poly φ') (hN : Nice ε φ) : Nice ε φ' := by
  intro D' Φ' φ'd hD' hΦ' hd'
  obtain ⟨D, hD⟩ := (hP.2.2 F).1
  obtain ⟨Φ, hΦ⟩ := frobs_ex F
  obtain ⟨φd, hd⟩ := ((hOE a ε r hL F K).1 φ φ).2.1
  have hdi : Ind φ'd φd := ((hOF a ε r hL F K).2.2.1 φ φd φ' φ'd hd hd').1 h
  have hpd : Poly φ'd := poly_dual hp hd'
  obtain ⟨Λ, Λd, h1, h2, h3, h4, h5, h6, h7⟩ := hN D Φ φd hD hΦ hd
  refine ⟨Λ, Λd, h1, h2, h3, h4, ?_, ?_, fun s => ?_⟩
  · have := isLS_above_of_isLS_induced hW h hp hΦ hΦ' h5
    rw [sk_empty] at this
    simpa only [invLFactorInfinite_ind h] using this
  · have := isLS_above_of_isLS_induced hW hdi hpd hΦ hΦ' h6
    rw [sk_empty] at this
    simpa only [invLFactorInfinite_ind hdi] using this
  · rw [h7 s, globalEpsilon_eq_globalEpsilon hL hP hStd hLent hBr hOE hW h hD hD' hΦ hΦ' s]

theorem induced_functionalEquation_of_localConstants (hStd : ArtinGalois.StandardCharacterTrace.StdTr) (hLent : ArtinGalois.AutomorphicParameterComparison.Lent) (hBr : ArtinGalois.AutomorphicParameterComparison.FamilyOperationsComparison) (hOE : ArtinGalois.E.OpsEx) (hOF : ArtinGalois.E.FunctionalEquationOperations₂) (hW : ArtinGalois.EL.WDc)
    (hP : ArtinGalois.DeligneLocalConstants.Loc) : ArtinGalois.LocalGlobalCompatibilityInputs.GammaFactorInductivity := by
  intro a ε r hL F K _ _ _ _ _ φ' φ h hp
  exact ⟨⟨functionalEquation_of_functionalEquation_ind hL hP hStd hLent hBr hOE hOF hW h hp, functionalEquation_ind_of_functionalEquation hL hP hStd hLent hBr hOE hOF hW h⟩,
    ⟨nice_up hL hP hStd hLent hBr hOE hOF hW h hp, nice_down hL hP hStd hLent hBr hOE hOF hW h⟩⟩

end ArtinGaloisProofs.InductionFunctionalEquation
