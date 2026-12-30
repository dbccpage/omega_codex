import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.AdelicGaloisExtension
import Gln.ArtinConjecture.GaloisFields.Families.GaloisEquivariantComparison.NebentypusInvariance
import Gln.ArtinConjecture.GaloisFields.Families.GaloisEquivariantComparison.CohomologyPullback
import Gln.ArtinConjecture.GaloisFields.Families.GaloisEquivariantComparison.ComparisonMap
import Gln.ArtinConjecture.GaloisFields.Families.GaloisEquivariantComparison.OperatorOnFunctions
import Gln.ArtinConjecture.GaloisFields.Families.GaloisEquivariantComparison.Equivariance
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyComparison.LatticeCohomologyEigenspace
import Gln.ArtinConjecture.GaloisFields.Families.ComparisonMap.UpOperators
import Gln.ArtinConjecture.GaloisFields.Families.ComparisonMap.DiagonalOperatorsArithmetic
import Gln.ArtinConjecture.GaloisFields.Families.ComparisonMap.HeckeOperators
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory Matrix NumberField IsDedekindDomain
open scoped Classical
noncomputable section

open ArtinGalois.Fam ArtinGaloisProofs.NebentypusGaloisInvariance in
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat) in
theorem ArtinGalois.Fam.complexGaloisComparisonOfExtension_holds : ArtinGalois.Fam.ComplexGaloisComparisonOfExtension := by
  unfold ArtinGalois.Fam.ComplexGaloisComparisonOfExtension ArtinGalois.Fam.ComplexGaloisComparisonOfHecke
  intro hAd _ hRep _ _ hLev hVS hPhi _ hG B D c W0 hNe hNS n χ f hfin hm0 hlev hev πU hπU
  have hyp : CmpHypS n χ f := ⟨hNe, hNS, hfin, hm0, hlev, hev⟩
  obtain ⟨c1, hc1⟩ := hLev B D c W0 n χ f hyp
  obtain ⟨c2, hc2⟩ := invNebentypusAtPoint_inv (f := f) hfin hev
  refine ⟨max (max c1 c2) 1, fun cc hcc o M _ _ σ hσ => ?_⟩
  obtain ⟨U', Uw, hL⟩ := hc1 cc (by omega)
  have hcc1 : 1 ≤ cc := by omega
  obtain ⟨hP, hUw, hle, -, -⟩ := id hL
  let σp : Representation (Ql B.p) (GL (Fin D.N) D.K) (WeylModuleTensorSpan (WFb W0)) :=
    { toFun := fun γ => (weylModuleRationalRepresentation D (WFb W0) γ).restrict (fun x hx => hVS B D (basic D) (WFb W0) γ x hx)
      map_one' := LinearMap.ext fun v => Subtype.ext (by simp [LinearMap.restrict_apply])
      map_mul' := fun a b => LinearMap.ext fun v => Subtype.ext (by simp [LinearMap.restrict_apply]) }
  have hk : IsPadicCoefficientModule (Mp := ↥(WeylModuleTensorSpan (WFb W0))) W0 σp (LinearEquiv.refl _ _) := by intro γ v; rfl
  obtain ⟨Φ, hΦ, hinj, -⟩ := hPhi B D c W0 n χ f hyp cc U' Uw hL ↥(WeylModuleTensorSpan (WFb W0)) σp (LinearEquiv.refl _ _) hk
  obtain ⟨s, sl, eq⟩ := ArtinGaloisProofs.CoefficientTransportOperators.mod_iso (Mp := ↥(WeylModuleTensorSpan (WFb W0))) W0 σp (LinearEquiv.refl _ _) hk σ hσ
  let T := ArtinGaloisProofs.CoefficientTransportOperators.onFixedFunctions D U' (M := ↥(WeylModuleTensorSpan (WFb W0))) (φ := (B.iC : Ql B.p →+* ℂ)) (σ := σp) (σ' := σ) s.toAddMonoidHom sl eq
  refine ⟨U', Uw, hP, hUw, fun i => eMap Φ T i, fun i =>
    core2 ArtinGalois.Fam.cohomologyEigenspaceAtPoint_holds phiMatchesUOperatorsAtPoint_holds ArtinGalois.Fam.phiMatchesTOperatorsAtPoint_holds ArtinGalois.Fam.phiMatchesHeckeAlgebraAtPoint_holds hyp hπU o hL
      (LinearEquiv.refl _ _) hk Φ hΦ hinj s sl eq i, ?_⟩
  intro γ hγ hγ' φp hφp
  obtain ⟨a, ha⟩ := (hAd B D γ hγ).1
  obtain ⟨a', ha'⟩ := (hAd B D γ⁻¹ hγ').1
  let α := gK D γ⁻¹ hγ'
  let Ah := gA D a' γ⁻¹
  have hA : ∀ δ, Ah (iK D δ) = iK D (α δ) := adelic_galois_action_diagonalEmbedding γ⁻¹ hγ' a' ha'.1
  have hst : ∀ v ∈ LevelSubgroup D n cc, gA D a γ v ∈ LevelSubgroup D n cc := fun v hv => hG B D n cc γ hγ hcc1 v hv a ha.1
  have hst' : ∀ v ∈ LevelSubgroup D n cc, Ah v ∈ LevelSubgroup D n cc := fun v hv => hG B D n cc γ⁻¹ hγ' hcc1 v hv a' ha'.1
  have hU : ∀ u, u ∈ U' → Ah u ∈ U' := fun u hu =>
    level_map f hcc1 a' hst' (hc2 cc (by omega) γ⁻¹ hγ' a' ha' hst') hP hUw hle hu
  have hU' : ∀ u, u ∈ U' ↔ Ah u ∈ U' := fun u => ⟨hU u, fun hu => by
    have ha2 : AdExt D γ⁻¹ hγ' a' := ha'
    have h := level_map f hcc1 a hst (hc2 cc (by omega) γ hγ a ha hst) hP hUw hle hu
    have hflip : gA D a γ (Ah u) = u := adelic_galois_action_inv_cancel γ hγ hγ' a a' ha ha2 u
    rwa [hflip] at h⟩
  have hPS : ∀ δ (v : WeylModuleTensorSpan (WFb W0)), PS W0 γ hγ (σp (α δ) v) = σp δ (PS W0 γ hγ v) := fun δ v =>
    Subtype.ext (factorPermutation_intertwines_rational_action hRep W0 γ hγ hγ' a a' ha ha' δ v.1)
  let J : M →ₗ[ℂ] M :=
    { toFun := fun m => s (PS W0 γ hγ (s.symm m))
      map_add' := fun x y => by simp
      map_smul' := fun z m => by
        have e : s.symm (z • m) = B.iC.symm z • s.symm m := s.injective (by simp [sl])
        simp [e, sl] }
  have hJ : ∀ δ v, J (σ (α δ) v) = σ δ (J v) := fun δ v => by
    show s (PS W0 γ hγ (s.symm (σ (α δ) v))) = σ δ (s (PS W0 γ hγ (s.symm v)))
    have e : s.symm (σ (α δ) v) = σp (α δ) (s.symm v) := s.injective (by simp [eq])
    rw [e, hPS, eq]
  let ψ := psiOf σ α Ah J hA hU hJ
  refine ⟨α, Ah, J, ψ, ⟨alpha γ⁻¹ hγ', ⟨gRes D γ⁻¹ hγ', a', fun x => rfl, ha'.2, ha'.1, fun u => ?_⟩, hA, hU',
    ?_, hJ, fun F x => rfl⟩, fun i x => ?_⟩
  · by_cases h : FixesBaseFieldPointwise (B := B) γ⁻¹
    · rw [if_pos ((triv_gal γ⁻¹).2 h)]
      show gA D a' γ⁻¹ u = _
      rw [gA, if_pos h]
    · rw [if_neg (mt (triv_gal γ⁻¹).1 h)]
      show gA D a' γ⁻¹ u = _
      rw [gA, if_neg h]
      rfl
  · exact s.bijective.comp ((PS W0 γ hγ).bijective.comp s.symm.bijective)
  · exact e_gal Φ s sl eq α Ah hA hU (PS W0 γ hγ).toLinearMap hPS J hJ
      (fun v => congrArg (fun m => s (PS W0 γ hγ m)) (s.symm_apply_apply v).symm) φp
      (phi_gal hRep (LinearEquiv.refl _ _) Φ hΦ γ hγ hγ' a a' ha ha' φp hφp (PS W0 γ hγ).toLinearMap
        (fun v => rfl)) i x
