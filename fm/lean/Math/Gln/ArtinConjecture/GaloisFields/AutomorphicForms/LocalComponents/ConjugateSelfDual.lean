import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.ConjugateDual02

open scoped Classical
open NumberField IsDedekindDomain ArtinGalois.AutZ
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.LocalConjugateSelfDuality
open ArtinGaloisProofs.F8B_tw (lT)
open ArtinGaloisProofs.SplitTateLocalConstantDuality (transposeInverseTwist cjI transposeInverseTwist_isDual)

theorem main {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] (f : RamanujanSelberg.Form k) (w w' : RamanujanSelberg.Pl k)
    (hE : AutomorphicRepresentationsGL.plE (IsCMField.complexConj k).toRingEquiv w' = w)
    (σ τ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n) (σb σb' : LocalCorrespondence.Irr (LocalCorrespondence.lf w') f.n) (hp : ArtinGalois.Aut.Polarised f)
    (hl : ArtinGalois.Aut.Loc w f.φ σ) (hlb : ArtinGalois.Aut.Loc w' f.φ σb) (hd : σ.IsDual τ) (ht : ArtinGalois.AutomorphicHeckeAnalysis.DensityFactorLocalData.IsConjugateTransport σb' τ) :
    LocalCorrespondence.Irr.Iso σb σb' := by
  subst hE
  obtain ⟨hs, -, hcsd⟩ := hp
  have h2 := localComponent_conjugateDual f (IsCMField.complexConj k).toRingEquiv hs (eventually_satake_inv_of_conjSelfDual f hcsd) w' σb hlb
  have i1 : σ.Iso (transposeInverseTwist (cjI _ σb)) := ArtinGaloisProofs.StrongMultiplicityOneSatake₂.loc_uniq f.2 f.φ f.cusp _ σ _ hl h2
  have i2 : τ.Iso (cjI _ σb) := ArtinGaloisProofs.WhittakerKirillovProducts.dual_uniq (iso_dual (iso_symm i1) hd) (transposeInverseTwist_isDual _)
  have i3 : ∃ J : τ.V ≃ₗ[ℂ] σb.V, ∀ g a,
      σb.π (lT (IsCMField.complexConj k).toRingEquiv w' g) (J a) = J (τ.π g a) := by
    obtain ⟨J, hJ⟩ := i2
    refine ⟨J, fun g a => ?_⟩
    have := hJ g a
    simp only [MonoidHom.one_apply, Units.val_one, one_smul] at this
    exact this
  obtain ⟨J, hJ⟩ := i3
  obtain ⟨e, Tr, hec, he, hTr⟩ := ht
  refine ⟨(Tr.trans J).symm, fun g a => ?_⟩
  simp only [MonoidHom.one_apply, Units.val_one, one_smul]
  apply (Tr.trans J).injective
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.trans_apply, hTr, ← hJ, localTransport_map w' e hec he g]
  congr 1
  exact (Tr.trans J).apply_symm_apply a

end ArtinGaloisProofs.LocalConjugateSelfDuality

theorem ArtinGalois.AutomorphicHeckeAnalysis.LocalConjSelfDuality.localConjSelfDual_holds : ArtinGalois.AutomorphicHeckeAnalysis.LocalConjSelfDuality.LocalConjSelfDual := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.LocalConjSelfDuality.LocalConjSelfDual
  intro k _ _ f w σ τ σb σb' hp _ hl hlb hd ht
  exact ArtinGaloisProofs.LocalConjugateSelfDuality.main f w (ArtinGalois.PW.conjOf w) (ArtinGaloisProofs.LocalConjugateSelfDuality.placeMap_complexConj_conjOf w) σ τ σb σb' hp hl hlb hd ht
