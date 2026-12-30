import Gln.ArtinConjecture.GaloisFields.Families.Statements.IntermediateStatements
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (AbsGaloisRat Gal)
def HeckePolynomialGaloisInvariant : Prop := ∀ [CanP], CanHyp → ∀ (B : Base) (D : Datum B) (c : Coef B) (𝔊 : Loci D c)
  (φ0 : RamanujanSelberg.G D.K D.N → ℂ) (𝓕 : FamilyThroughAnchor 𝔊 φ0), D.IsGal → ∀ γ ∈ Gal D.kF, ∀ w : ℕ → RamanujanSelberg.Pl D.K,
  𝓕.FamilyHeckePolynomial (fun n => mvF γ (w n)) = 𝓕.FamilyHeckePolynomial w
end ArtinGalois.Fam
