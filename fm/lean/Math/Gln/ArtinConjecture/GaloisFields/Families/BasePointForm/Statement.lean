import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGalois.Fam.TwistedFormsAreAnchors
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)
open LocalCorrespondence (lf)

def SatAll : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ) (φ : RamanujanSelberg.G D.K D.N → ℂ),
  AutomorphicInputs → A.IsPi η φ → ∀ (w : RamanujanSelberg.Pl D.K) (P : Ideal Zb) (f : AbsGaloisRat) (a : Multiset ℂ), (B.p : 𝓞 D.K) ∉ w.asIdeal →
    Lies P w → IsFrob D.K P f → SatAt w φ a → hp B a = A.Pol η f⁻¹

def SqDet : Prop := ∀ (B : Base) (n : ℕ) (M : GL (Fin n) (Ql B.p)) (a : Multiset ℂ), Multiset.card a = n →
  hp B a = M.val.charpolyRev → B.iC.symm a.prod = M.val.det ∧ hp B (a.map (· ^ 2)) = (M.val ^ 2).charpolyRev

def BlocksAtLimitPrimes : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ) (φ : RamanujanSelberg.G D.K D.N → ℂ) (χ : Arith D),
  AutomorphicInputs → D.SatisfiesStandingConditions → D.S0p → IsOfFinOrder η → A.IsPi η φ → χ.δ = 1 →
  ∀ᶠ n in NatHyperfilter₂, ∀ (i : Fin D.r) (w : RamanujanSelberg.Pl D.K), n ≠ 0 → PlaceLiesAbove w (D.q i n) → Blk χ i n w φ

def CoefficientsContainHeckeEigenvalues : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D) (φ : RamanujanSelberg.G D.K D.N → ℂ) (c : Coef B) (χ : Arith D),
  AutomorphicInputs → D.SatisfiesStandingConditions → D.S0p → A.IsPi 1 φ → A.ValIn c → χ.μ = 1 → χ.δ = 1 →
  (∀ (w : RamanujanSelberg.Pl D.K) (P : Ideal Zb) (f : AbsGaloisRat) (a : Multiset ℂ), (B.p : 𝓞 D.K) ∉ w.asIdeal →
    Lies P w → IsFrob D.K P f → SatAt w φ a → hp B a = A.Pol 1 f⁻¹) →
  ContainsEigenvalues c χ φ

def N_join : Prop := SatAll → BlocksAtLimitPrimes → CoefficientsContainHeckeEigenvalues → AnchorImplication
end ArtinGalois.Fam.TwistedFormsAreAnchors
