import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalLifts.StableData
import Gln.ArtinConjecture.AllFields.GammaSpaces.IntegralLifts.IntegralPatching
open CategoryTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.GammaSpaceModel
open Ch ArtinAllFields.SphereSpectrum
variable (p : ℕ) [Fact p.Prime]

instance chainData : SphereSpectrum.Pat.ChainData p where
  Integral {_ _ X _} a E N r f := Quot.liftOn a (GammaIntegralModel · E N r f) fun _ _ h =>
    propext ⟨fun k => (k.pre ((GammaLift.setoid X).symm h) :), fun k => (k.pre h :)⟩

instance chainLaws : SphereSpectrum.Pat.ChainLaws p where
  pull := by rintro I J _ _ u X Y N j E ⟨a⟩ ⟨b⟩ r f g h s; exact (GammaIntegralModel.comap h u).pre s
  patch := by
    rintro ι κ G J A B _ _ _ _ _ _ _ β γ ξ X a ⟨b⟩ j Y r E N ρ q f pa pr ⟨a₀, ⟨c⟩, s₀, s, t⟩ h
    obtain ⟨a, rfl⟩ := Function.Surjective.piMap (f := fun i => GammaLift.cls (X := (X i).cx p (β i))) (fun _ => Quot.mk_surjective) a
    obtain ⟨a₀, rfl⟩ := Function.Surjective.piMap (f := fun i => GammaLift.cls (X := (X i).cx p (SphereSpectrum.Pat.withZero (β i)))) (fun _ => Quot.mk_surjective) a₀
    exact IntegralLifts.int_patch (a := a₀) (c := c) (b := b) pa pr s t fun i => IntegralLifts.int_zero (a := a i) (h i) (s₀ i)

end ArtinAllFields.GammaSpaceModel
