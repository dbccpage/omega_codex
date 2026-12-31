import Gln.ArtinConjecture.GaloisFields.Statements.PairingFiniteness.StrongMultiplicityOne
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.SatakeParameters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.LocalParameterMatching
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnramifiedStrongMultiplicityOne
open DworkFamily.St (Fld)

variable {k : Fld} [NumberField k]

theorem sat_eq_of_near (f g : RamanujanSelberg.Form k) (hf : ArtinGalois.Aut.Sph f.φ) (hg : ArtinGalois.Aut.Sph g.φ) (hN : ArtinGalois.Pair.Near f g)
    (w : RamanujanSelberg.Pl k) (a b : Multiset ℂ) (ha : RamanujanSelberg.Sat w f.φ a) (hb : RamanujanSelberg.Sat w g.φ b) : a = b := by
  have H := ArtinGaloisProofs.sameFam.near_sat f g hf hg hN
  have hn : g.n = f.n := ArtinGaloisProofs.sameFam.near_n f g hf hg hN
  obtain ⟨n, hp, φ, hc⟩ := f
  obtain ⟨m, hp', φ', hc'⟩ := g
  dsimp only at hn ha hb H
  subst hn
  obtain ⟨π, -, hL⟩ : ∃ π : AutomorphicRepresentationsGL.Cusp k (Fin m), π.Unitary ∧ RamanujanSelberg.Link φ π := RamanujanSelberg.down k ⟨m, hp, φ, hc⟩
  obtain ⟨π', -, hL'⟩ : ∃ π' : AutomorphicRepresentationsGL.Cusp k (Fin m), π'.Unitary ∧ RamanujanSelberg.Link φ' π' := RamanujanSelberg.down k ⟨m, hp', φ', hc'⟩
  have hsat : ∀ᶠ u in cofinite, RamanujanSelberg.satR π u = RamanujanSelberg.satR π' u := by
    filter_upwards [H] with u ⟨c, h1, h2⟩
    exact ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds k m φ π u hL).1 c h1).2.trans
      ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds k m φ' π' u hL').1 c h2).2.symm
  have sm := RamanujanSelberg.strongMultiplicityOneSatake_holds k m π π' hp hsat w
  exact ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds k m φ π w hL).1 a ha).2.symm.trans
    (sm.2.2.trans ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds k m φ' π' w hL').1 b hb).2)

end ArtinGaloisProofs.UnramifiedStrongMultiplicityOne

theorem ArtinGalois.AutomorphicHeckeAnalysis.PairingFinitenessInputs.strongMultiplicityOneUnramified_holds : ArtinGalois.AutomorphicHeckeAnalysis.PairingFinitenessInputs.StrongMultiplicityOneUnramified := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.PairingFinitenessInputs.StrongMultiplicityOneUnramified
  intro k _ _ f g hf hg hN w a b ha hb
  exact ArtinGaloisProofs.UnramifiedStrongMultiplicityOne.sat_eq_of_near f g hf.1 hg.1 hN w a b ha hb
