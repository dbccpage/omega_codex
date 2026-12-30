import Gln.ArtinConjecture.GaloisFields.Statements.KTypes.FrobeniusReciprocity
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpanOfForm.CuspidalRepresentation
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.pimod

theorem model {k : Type} [Field k] [NumberField k] (f : RamanujanSelberg.Form k) (N : ℕ) (hn : f.n = N)
    (hs : ArtinGalois.Aut.Sph f.φ) :
    ∃ (e : RamanujanSelberg.G k N ≃ₜ* RamanujanSelberg.GK k N) (Pi : AutomorphicRepresentationsGL.Cusp k (Fin N)),
      RamanujanSelberg.IsAdelicModelComparison e ∧ Pi.Unitary ∧ ArtinGalois.AutomorphyLiftingGlobalData.Rel e (hn ▸ f.φ) Pi := by
  subst hn
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison k f.n
  obtain ⟨Pi, hu, hR⟩ := (ArtinGalois.AutomorphyLiftingGlobalData.toCusp_holds k f.n e f.pos he).1 f.φ f.cusp hs
  exact ⟨e, Pi, he, hu, hR⟩

end ArtinGaloisProofs.pimod

theorem ArtinGalois.HarmonicFormComparison.piMod_holds : ArtinGalois.HarmonicFormComparison.PiMod := by
  unfold ArtinGalois.HarmonicFormComparison.PiMod
  intro B D f hn hs _
  exact ArtinGaloisProofs.pimod.model f D.N hn hs
