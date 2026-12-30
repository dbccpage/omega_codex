import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.GenericityKirillov
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF

def KirillovContainsFiniteDoubleCosetSupport : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (m : ℕ) (σ : LocalCorrespondence.Irr x (m + 1)), σ.Generic →
  ∀ f : x.G m → ℂ,
    (∀ h (v : x.G m), (v.val.BlockTriangular id ∧ ∀ i, v.val i i = 1) →
      f (v * h) = (D.ψ (∑ i : Fin m, ∑ j : Fin m, if i.val + 1 = j.val then v.val i j else 0) : ℂ) * f h) →
    (∃ (ϖ : x.Kˣ) (l : ℕ) (C : Finset (x.G m)), RamanujanSelberg.Unif x.v ϖ ∧ 1 ≤ l ∧
      (∀ (X : IntegralLocalMatrix x m) (h g : x.G m), InCongruenceSubgroup₂ ϖ l X g → f (h * g) = f h) ∧
      ∀ h, f h ≠ 0 → ∃ u ∈ C, ∃ (v g : x.G m) (X : IntegralLocalMatrix x m), (v.val.BlockTriangular id ∧ ∀ i, v.val i i = 1) ∧
        InCongruenceSubgroup₂ ϖ l X g ∧ h = v * u * g) →
    ∃ W ∈ σ.Wh D.ψ, ∀ h : x.G m, LocalCorrespondence.ev W (QL.d1 h.val) = f h
def FacSt : Prop := ∀ (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a εf rr → LocalCorrespondence.LocalDataNonempty →
  ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n m : ℕ) (σ : LocalCorrespondence.Irr x n) (τ : LocalCorrespondence.Irr x m), 0 < m → m < n → σ.Generic → τ.Generic →
    ∃ P Pd ε : ℂ → ℂ, LocalCorrespondence.HasLocalLAndEpsilonFactors D σ τ P Pd ε ∧ IsNormalizedLocalFactors x P Pd ε
def Fac : Prop := FacSt
def FormalDegreeOfLocalFactors : Prop := OnlyCenterCompactIntertwines → EllipticLevelIsSupercuspidal → WhittakerFunctionalUnique → SupercuspidalWhittakerMirabolicSupport → GelfandKazhdanSupercuspidalGeneric → KirillovContainsFiniteDoubleCosetSupport → DeepFormalDegreeBound
def EpsilonConductorOfKirillov : Prop := RankinSelbergFunctionalEquationOddRank → WhittakerOrbitalStep → WhittakerFunctionalUnique → EllipticLevelIsSupercuspidal → LocalCorrespondence.LocalDataNonempty → EllipticIsCompactInduction → MackeyDiagonalEigenvector → GelfandKazhdanSupercuspidalGeneric → FacSt → KirillovContainsFiniteDoubleCosetSupport → OnlyCenterCompactIntertwines → EllipticEpsilonConductor
def Kir : Prop := KirillovContainsFiniteDoubleCosetSupport
end ArtinGalois.EllipticWhittakerLocal
