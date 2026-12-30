import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.LocalClassFieldTheory
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.PrincipalUnitNorms
def NormUnit : Prop := ∀ (z M : LocalCorrespondence.LF) (j : LocalCorrespondence.Ext z M) (ϖz : z.Kˣ) (ϖM : M.Kˣ) (l : ℕ), RamanujanSelberg.Unif z.v ϖz →
  RamanujanSelberg.Unif M.v ϖM → ‖j.f ϖz‖ = ‖(ϖM : M.K) ^ l‖ → ∀ (m : ℕ) (c : M.K), ArtinGalois.EllipticPrimeRank.Congr M ϖM (l * m) c →
  ArtinGalois.EllipticPrimeRank.Congr z ϖz m (j.nm c)
def DepthRestrictionOfUnitNorms : Prop := NormUnit → ArtinGalois.LocalClassFieldConductor.DepthRestrictionOfReciprocity
end ArtinGalois.PrincipalUnitNorms
