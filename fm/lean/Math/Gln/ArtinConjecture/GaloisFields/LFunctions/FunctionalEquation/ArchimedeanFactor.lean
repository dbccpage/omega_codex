import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.FunctionalEquation
set_option autoImplicit false
open Complex
noncomputable section
namespace ArtinGaloisProofs.feC

lemma gammaProduct_add (μ ν : Multiset ℂ) (u : ℂ) : ArtinGalois.TwistedNonvanishingTowers₂.ComplexGammaProduct (μ + ν) u = ArtinGalois.TwistedNonvanishingTowers₂.ComplexGammaProduct μ u * ArtinGalois.TwistedNonvanishingTowers₂.ComplexGammaProduct ν u := by
  simp [ArtinGalois.TwistedNonvanishingTowers₂.ComplexGammaProduct, Multiset.map_add, Multiset.prod_add]

lemma gammaProduct_eq_prod_complexGamma (μ : Multiset ℂ) (u : ℂ) :
    ArtinGalois.TwistedNonvanishingTowers₂.ComplexGammaProduct μ u = (μ.map fun m => Gammaℂ (1 / 2 + u + m)).prod := by
  unfold ArtinGalois.TwistedNonvanishingTowers₂.ComplexGammaProduct
  congr 1

lemma gamP_invLFactorComplex (P : ArtinGalois.Par.ComplexParameter₅) (u : ℂ) :
    ArtinGalois.TwistedNonvanishingTowers₂.ComplexGammaProduct (P.map fun c => c.2 + (c.1.natAbs : ℂ) / 2) u = (ArtinGalois.Par.invLFactorComplex P (1 / 2 + u))⁻¹ := by
  rw [gammaProduct_eq_prod_complexGamma, ArtinGalois.Par.invLFactorComplex, Multiset.map_map, ← Multiset.prod_map_inv]
  congr 1
  refine Multiset.map_congr rfl fun c _ => ?_
  simp only [Function.comp_apply, inv_inv]
  ring_nf

end ArtinGaloisProofs.feC
