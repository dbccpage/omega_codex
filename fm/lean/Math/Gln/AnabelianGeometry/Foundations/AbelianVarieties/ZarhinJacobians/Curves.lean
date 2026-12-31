import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinJacobians.PrimaryComponentRestriction

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

theorem zarhinForCurves_of (hUmP : UniversalDomainFiniteExtension) (hFg : FiniteExtensionFG) (hRes : AutRestrictsToConstants) (hTp : PicPrimaryEqJacobianPrimary) (hGc : JacobianHasGeneratingPoints)
    (hLin : GaloisTorsionMapsFromHom) (hJac : Jac) (hCo : JacobianMapsAreCorrespondences) (hCg : CorrespondenceKeepsDegreeZero) : ZarhinForCurves := by
  intro p l _ _ K K₂ k Ω _ _ _ _ _ _ _ _ _ _ _ _ _ _ hUm hfd hfg hlp F F' _ _ _ _ F₀ F₀' g g' hF hF'
    hKf hKf' C j e C' j' e' hC hC' hCF hC'F hLk hLk' φ hφ n
  have hp : p.Prime := Fact.out
  haveI : IsAlgClosed k := hUm.2.1.isAlgClosed
  have hUm2 := hUmP p K K₂ k Ω hUm hfd
  have hfg2 := hFg K K₂ hfd hfg
  obtain ⟨T, ⟨Φ, d, η, iJ, hJ⟩, hOK⟩ := hJac p K₂ k Ω hp hUm2 C hC
  obtain ⟨T', ⟨Φ', d', η', iJ', hJ'⟩, hyp227⟩ := hJac p K₂ k Ω hp hUm2 C' hC'
  obtain ⟨hdeg, τ, hτ1, hτ2, hτ3⟩ :=
    hTp p l K K₂ k Ω hp hUm2 hlp F F₀ g hF hKf C j e hC hCF hLk T Φ d η iJ hJ hOK
  obtain ⟨hdeg', τ', hτ1', hτ2', hτ3'⟩ :=
    hTp p l K K₂ k Ω hp hUm2 hlp F' F₀' g' hF' hKf' C' j' e' hC' hC'F hLk' T' Φ' d' η' iJ' hJ' hyp227
  let ψ : AddCommGroup.primaryComponent (ThetaQuotientGroup T) l →+ AddCommGroup.primaryComponent (ThetaQuotientGroup T') l :=
    (τ'.toAddMonoidHom.comp (primaryComponentCodRestrict l φ)).comp τ.symm.toAddMonoidHom
  have hψ : ∀ (σ : Ω ≃ₐ[K₂] Ω) (y z : AddCommGroup.primaryComponent (ThetaQuotientGroup T) l) (X : T.M) (X' : T'.M),
      (y : ThetaQuotientGroup T) = cl T X → (z : ThetaQuotientGroup T) = cl T (σ • X) → ((ψ y : ThetaQuotientGroup T')) = cl T' X' →
        ((ψ z : ThetaQuotientGroup T')) = cl T' (σ • X') := by
    intro σ y z X X' hy hz hψy
    obtain ⟨dk, hdk⟩ := hRes p K₂ k Ω hUm2 σ
    let dK : k ≃ₐ[K] k := dk.restrictScalars K
    obtain ⟨s, hs⟩ := hKf.2.2 dK
    obtain ⟨s', hs'⟩ := hKf'.2.2 dK
    exact jacobian_map_galois_equivariant l T T' F₀ F₀' φ hφ τ τ' σ dK s s' hs hs' (hτ3 σ dK hdk s hs) (hτ3' σ dK hdk s' hs')
      y z X X' hy hz hψy
  obtain ⟨r, u, cu, hu, hψu⟩ := hLin p l K₂ k Ω hp hUm2 hfg2 hlp C.g C'.g T T' hOK hyp227
    (hGc p K₂ k Ω hp hUm2 C hC T Φ d η iJ hJ hOK) (hGc p K₂ k Ω hp hUm2 C' hC' T' Φ' d' η' iJ' hJ' hyp227)
    ψ hψ n
  have hLk0 : CarriesFunctionFieldToCurve C (k0 K₂ k Ω) C.g j e := by rw [hLk.2.1]; exact hLk
  have hLk0' : CarriesFunctionFieldToCurve C' (k0 K₂ k Ω) C'.g j' e' := by rw [hLk'.2.1]; exact hLk'
  have hCoI := fun i => hCo p K₂ k Ω hp hUm2 C.g C'.g T T' hOK hyp227 C C' Φ d η iJ Φ' d' η' iJ' F F'
    j e j' e' hC hC' hJ hJ' hF hF' hLk0 hLk0' (u i) (hu i)
  choose nn R E iF iA hE a b cc hCoE using hCoI
  exact picHom_eq_sum_correspondences l φ n _ (zKOfD_fin p l hp hlp hCg hF hF' T T' C C' e e' iJ iJ' hdeg hdeg' φ τ τ'
    hτ1 hτ2' n r u cu hψu nn R E iF iA hE a b cc hCoE)

end PadicSections.G.ZarhinThetaJacobians
