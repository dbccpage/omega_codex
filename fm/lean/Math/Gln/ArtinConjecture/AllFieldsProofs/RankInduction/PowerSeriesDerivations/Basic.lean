import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SeriesRings
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PowerSeriesDerivations.PartialDerivatives
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.PowerSeriesDerivation
open ArtinAllFields ArtinAllFields.EF ArtinSoluble ArtinSoluble.CA
variable {O : Type} [CommRing O] [IsCNL O] {τ : Type}

theorem ser_exists_der {M : Type} [AddCommGroup M] [Module (Ser O τ) M] [Module O M] [IsScalarTower O (Ser O τ) M] (m : τ → M) :
    ∃ d : Derivation O (Ser O τ) M, (∀ b, d (Ser.X O b) = m b) ∧
      ∀ {κ : Type} (e : κ → τ) (φ : Ser O κ →ₐ[O] Ser O τ), (∀ a, φ (Ser.X O a) = Ser.X O (e a)) → (∀ a, m (e a) = 0) →
        ∀ r, d (φ r) = 0 :=
  SeriesPartialDeriv.exists_der m

end ArtinAllFieldsProofs.PowerSeriesDerivation
