import Gln.ArtinConjecture.GaloisFields.Families.ComparisonMap.OnCohomology
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section

open ArtinGaloisProofs.CoefficientComparisonOperators ArtinGalois.Fam in
open DworkFamily.St (Ql) in
theorem ArtinGalois.Fam.complexPointComparisonOfOperators_holds : ArtinGalois.Fam.ComplexPointComparisonOfOperators := by
  intro hLev hVS hPhi hCoh hU hTR hH hIota B D c W0 hNe hNS n χ f hfin hm0 hlev hev πU hπU
  have hyp : CmpHypS n χ f := ⟨hNe, hNS, hfin, hm0, hlev, hev⟩
  obtain ⟨c0, hc0⟩ := hLev B D c W0 n χ f hyp
  refine ⟨c0, fun cc hcc o M _ _ σ hσ => ?_⟩
  obtain ⟨U', Uw, hL⟩ := hc0 cc hcc
  refine ⟨U', Uw, hL.1, hL.2.1, fun i => ?_⟩
  let σp : Representation (Ql B.p) (GL (Fin D.N) D.K) (WeylModuleTensorSpan (WFb W0)) :=
    { toFun := fun γ => (weylModuleRationalRepresentation D (WFb W0) γ).restrict (fun x hx => hVS B D (basic D) (WFb W0) γ x hx)
      map_one' := LinearMap.ext fun v => Subtype.ext (by simp [LinearMap.restrict_apply])
      map_mul' := fun a b => LinearMap.ext fun v => Subtype.ext (by simp [LinearMap.restrict_apply]) }
  have hk : IsPadicCoefficientModule (Mp := ↥(WeylModuleTensorSpan (WFb W0))) W0 σp (LinearEquiv.refl _ _) := by intro γ v; rfl
  exact core hPhi hCoh hU hTR hH hIota hyp hπU o hσ hL (Mp := ↥(WeylModuleTensorSpan (WFb W0))) σp (LinearEquiv.refl _ _) hk i
