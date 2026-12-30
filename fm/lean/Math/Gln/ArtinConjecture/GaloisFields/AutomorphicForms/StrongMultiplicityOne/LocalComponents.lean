import Gln.ArtinConjecture.GaloisFields.Statements.CuspForms.LocalIsomorphismGlobal
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.LocalParameterMatching
set_option autoImplicit false
open NumberField Filter
noncomputable section
namespace ArtinGaloisProofs.NearEquivalentLocalComponents
open ArtinGalois.Aut ArtinGalois.Pair

variable {F : Type} [Field F] [NumberField F]

theorem sph_of_near (f g : RamanujanSelberg.Form F) (hf : Sph f.φ) (hN : ArtinGalois.Pair.Near f g) : Sph g.φ := by
  have hN' : ∀ᶠ v in cofinite, ∀ m, 0 < m → cuspFormDatum f v m = cuspFormDatum g v m := hN
  unfold Sph
  filter_upwards [hf, hN'] with v hfa hv
  obtain ⟨a, ha⟩ := hfa
  by_contra hx
  have e : a = 0 := ArtinGaloisProofs.WeakTransferDataEquality.eq_of_ps (ArtinGaloisProofs.WeakTransferDataEquality.sat_zero f.cusp.ne ha) (by simp) fun m hm => by
    have := hv m hm
    simp only [cuspFormDatum, ArtinGaloisProofs.WeakTransferDataEquality.sat_eq f ha] at this
    rw [this, sat, dif_neg hx]
  have hc : a.card = f.n := ha.1
  have hp := f.pos
  rw [e, Multiset.card_zero] at hc
  omega

end ArtinGaloisProofs.NearEquivalentLocalComponents

theorem ArtinGalois.AutomorphicHeckeAnalysis.LocalStrongMultiplicityOne.nearParF_holds : ArtinGalois.AutomorphicHeckeAnalysis.LocalStrongMultiplicityOne.NearParF := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.LocalStrongMultiplicityOne.NearParF
  intro r F _ _ f g h v U hN hU
  obtain ⟨σ, hσ, hI⟩ := hU
  have hf : ArtinGalois.Aut.Sph f.φ := hσ.1
  have hg := ArtinGaloisProofs.NearEquivalentLocalComponents.sph_of_near f g hf hN
  have hN' : ArtinGalois.Pair.Near g f := by
    have hN0 : ∀ᶠ v in cofinite, ∀ m, 0 < m → ArtinGalois.Pair.cuspFormDatum f v m = ArtinGalois.Pair.cuspFormDatum g v m := hN
    exact hN0.mono fun v hv m hm => (hv m hm).symm
  exact ArtinGaloisProofs.sameFam.localParameter_of_near r v g f hg hf hN' h U ⟨σ, hσ, hI⟩
