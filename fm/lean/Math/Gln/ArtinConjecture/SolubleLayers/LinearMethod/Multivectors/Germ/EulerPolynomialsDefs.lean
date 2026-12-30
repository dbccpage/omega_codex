import Gln.ArtinConjecture.GaloisFields.Families.Statements.BaseChangeAndAxis
namespace ArtinSoluble.L.Multivectors.Germ
open ArtinGalois.Fam Polynomial
variable [CanP] {J : ArtinGalois.Fam.Base} {D : Datum J} {c : Coef J} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) {R : Type} [CommRing R]

structure IsGerm (g : 𝓕.TT →+* R) : Prop where
  wt : ∀ w : WeightGroup D, g (algebraMap (WeightDiamondIwasawaAlgebra D c) _ (Iwasawa.of c.O (w, 1))) = 1
  unit : ∀ a, 𝓕.x0 a ≠ 0 → IsUnit (g (algebraMap _ _ a))
  nil : ∀ a, 𝓕.x0 a = 0 → IsNilpotent (g (algebraMap _ _ a))

def EulerAt (g : 𝓕.TT →+* R) (w : RamanujanSelberg.Pl D.K) (Q : R[X]) : Prop := ∃ (h : 𝓕.A) (P : 𝓕.TT[X]), 𝓕.x0 h ≠ 0 ∧
  P.map g = g (algebraMap _ _ h) • Q ∧ ∀ χ x Fs, 𝓕.Appr χ x Fs → χ.μ = 1 → x (algebraMap _ _ h) ≠ 0 → (∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, ArtinGalois.Aut.Sph (Fs n)) →
    ∃ a : ℕ → Multiset ℂ, (∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, SatAt w (Fs n) (a n)) ∧ PolynomialTendsto (fun n => hp J (a n)) ((x (algebraMap _ _ h))⁻¹ • P.map x)

end ArtinSoluble.L.Multivectors.Germ
