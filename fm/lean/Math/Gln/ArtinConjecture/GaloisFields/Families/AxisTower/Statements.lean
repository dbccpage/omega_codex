import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.Fam.F10_three
open ArtinGalois.Fam
open NumberField
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Ine IsFrob)

def PChain : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D) (m : ℕ) (L : ℕ → ℕ → Fld) (e : ℕ → ℕ),
  (∀ᶠ n in NatHyperfilter₂, L 0 n = D.K ∧ (∀ i < m, ArtinGalois.Data.CycExt (e i) (L i n) (L (i + 1) n)) ∧ ¬ A.TildeCompositumField ≤ L m n) →
  ∃ (k : ℕ) (M : ℕ → ℕ → Fld) (l : ℕ → ℕ), (∀ j < k, (l j).Prime) ∧
    ∀ᶠ n in NatHyperfilter₂, M 0 n = D.K ∧ M k n = L m n ∧
      ∀ j < k, ArtinGalois.Data.CycExt (l j) (M j n) (M (j + 1) n) ∧ A.Rot (M (j + 1) n)

def PrimeDegreeBaseChangeStep : Prop := AutomorphicInputs → ∀ (K K' : Fld) [NumberField K] [NumberField K'] [IsTotallyComplex K] (l : ℕ), l.Prime →
  ArtinGalois.Data.CycExt l K K' → ∀ (n : ℕ), 0 < n → ∀ φ : RamanujanSelberg.G K n → ℂ, IsAlmostSphericalCuspForm φ →
  ∀ (u : RamanujanSelberg.Pl K) (P : Ideal Zb) (f : AbsGaloisRat) (a : Multiset ℂ), Lies P u → IsFrob K P f → f ∈ Gal K → f ∉ Gal K' →
    Ine P ≤ Gal K' → SatAt u φ a → a.sum ≠ 0 → ∃ φ' : RamanujanSelberg.G K' n → ℂ, IsCuspidalBaseChange₃ φ φ'

def RadicalOfPIsPrime : Prop := ∀ (B : Base) (c : Coef B) (d : ℕ),
  (Ideal.span {(B.p : ArtinSoluble.Iwasawa c.O (Multiplicative (Fin d → ℤ_[B.p])))}).radical.IsPrime

def PFrobUp : Prop := ∀ (K K1 : Fld) [NumberField K] [NumberField K1], K ≤ K1 → ∀ (w : RamanujanSelberg.Pl K) (P : Ideal Zb) (f : AbsGaloisRat),
  Lies P w → IsFrob K P f → f ∈ Gal K1 → ∃ u : RamanujanSelberg.Pl K1, Lies P u ∧ IsFrob K1 P f ∧ LiesOverWithResidueDegree u w 1

def N_join : Prop := PChain → PrimeDegreeBaseChangeStep → ∀ [CanP], Up → AutomorphicInputs → WeightRingProperties → FamilyThroughAnchorTheorems → BaseChangeTowerProperties → InertPrimeNonzeroTrace → FamilyAxisTheorem → AxisOpenLocus
end ArtinGalois.Fam.F10_three
