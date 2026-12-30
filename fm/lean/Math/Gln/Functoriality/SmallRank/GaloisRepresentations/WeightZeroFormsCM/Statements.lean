import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.Statements
import Gln.Functoriality.SmallRank.Statements.CMFields.GaloisRepresentations
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.DegreeShiftingStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.EqualTracesConjugate
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertModularForms.Patching
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Lrg kp Spl)
open TotallyRealModularity (hp2 pl)
noncomputable section
namespace ModularityOverCMFields.Q
variable {l : ℕ} [Fact l.Prime]
structure Rb (k : Fld) (ρb : Rep 2 (kl l)) : Prop where
  hom : IsHom (Gal k) ρb
  fin : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal k ⊓ Gal N, ρb g = 1
  det : ∀ g ∈ Gal k, eb l g * (ρb g).val.det = 1
  fl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
    ∃ s ∈ Lifts (loc k P) ρb, TameTaylorWilesSystems.Box 2 1 k P s ∧ PadicHodge.D.dR 2 l k P s fun _ => {0, 1}
  img : ImA k ρb
def IsLiftWithInverseCyclotomicDet (k : Fld) (ρb : Rep 2 (kl l)) (R : Rep 2 (Ol l)) : Prop := IsRep (Gal k) R ∧
  (∀ g ∈ Gal k, eps l g * (gen R g).val.det = 1) ∧ ∀ g ∈ Gal k, (red R g).val.trace = (ρb g).val.trace
def ResidualHypothesesHold : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F] (E : Cf l)
  (ρb : Rep 2 (kl l)), IsAdmissibleCMField F → Lrg C l F → Rb F ρb → Gen F ρb → Over E (Gal F) ρb → LocalGlobalTorsion.Res F E ρb
def GaloisRepOverBaseField : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] (ι : Ql l ≃+* ℂ) (B : Finset ℕ)
  (U : Set (Ideal Zb)) (π : Cusp F (Fin 2)) (ρb : Rep 2 (kl l)), IsAdmissibleCMField F → Lrg C l F → IsAuxiliaryLevelPlaceSet l F U → Rb F ρb → Gen F ρb →
  Lev U π → HeckeCongruentResidual ι B U π ρb → ∃ R : Rep 2 (Ol l), IsLiftWithInverseCyclotomicDet F ρb R ∧ ∀ P hP, Cmp l F B U P → UnramifiedWithFrobeniusCharpoly ι F P R (hp2 π P hP)
def IsWeightZeroSphericalCongruent {k : Fld} [NumberField k] (ι : Ql l ≃+* ℂ) (ρb : Rep 2 (kl l)) (π : Cusp k (Fin 2)) : Prop := W0 π ∧
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Sph π P) ∧ ∃ B : Finset ℕ, ∀ P hP, Off B P → Sph π P ∧
    ∀ φ, IsFrob k P φ → ∃ H : (Ol l)[X], (H.map (algebraMap (Ol l) (Ql l))).map ι.toRingHom = hp2 π P hP ∧
      H.map (residue (Ol l)) = (ρb φ⁻¹).val.charpoly
def BcB : Prop := ∀ (l : ℕ) [Fact l.Prime] (K F N₀ : Fld) [NumberField K] [IsCMField K] [NumberField F] [IsCMField F]
  (ι : Ql l ≃+* ℂ) (ρb : Rep 2 (kl l)) (π : Cusp K (Fin 2)) (S T₁ : Finset ℕ) (h : K ≤ F), IsWeightZeroSphericalCongruent ι ρb π → Z.InertiaTrivialOver π N₀ →
  Rb K ρb → Irr (Gal F) ρb → (∀ P : Ideal Zb, P.IsMaximal → Off S P → Sph π P) →
  (∀ P : Ideal Zb, P.IsMaximal → ¬ Off S P → Ine P ⊓ Gal F ≤ Gal N₀) →
  (∀ P hP, ¬ Off T₁ P → Off S P ∧ AutomorphyLiftingStatement.loc K P ≤ Gal F ∧ ∀ φ, IsFrob K P φ → ∃ H : (Ol l)[X],
    (H.map (algebraMap (Ol l) (Ql l))).map ι.toRingHom = hp2 π P hP ∧ H.map (residue (Ol l)) = (ρb φ⁻¹).val.charpoly) →
  ∃ (π' : Cusp F (Fin 2)) (B : Finset ℕ), (∀ p ∈ B, p ∉ T₁) ∧ Lev {P | P.IsMaximal ∧ ¬ Off S P} π' ∧
    HeckeCongruentResidual ι B {P | P.IsMaximal ∧ ¬ Off S P} π' ρb ∧
    ∀ P hP, Off S P → AutomorphyLiftingStatement.loc K P ≤ Gal F → hp2 π' P hP = hp2 π P hP
def GalK : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (k : Fld) [NumberField k] [IsCMField k] (ι : Ql l ≃+* ℂ)
  (ρb : Rep 2 (kl l)) (q : ℕ) (π : Cusp k (Fin 2)), C < l → EllipticTateModule.SplC l k → Rb k ρb → L.IsDecomposedGenericPrime k ρb q → IsWeightZeroSphericalCongruent ι ρb π →
  ∃ R : Rep 2 (Ol l), IsLiftWithInverseCyclotomicDet k ρb R ∧ ∃ B : Finset ℕ, ∀ P hP, Off B P → Sph π P ∧ UnramifiedWithFrobeniusCharpoly ι k P R (hp2 π P hP)
def GalKOf : Prop := GaloisRepOverBaseField → BcB → L.SplitCMExtensionExists → L.GenOf → L.DecomposedGenericPrimeAvoidsFinite → ImIrr → Z.LocalParameterDetOne₂ → HilbertGaloisRepresentation.PatchG → TotallyRealModularity.ChebotarevDegreeOne₂ → GalK
def TrQ : Prop := TotallyRealModularity.LocalCrystallineLiftSplit → TotallyRealModularity.NumberFieldModelExists → GalK → GaloisRepWeightZeroCMField
end ModularityOverCMFields.Q
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Lrg kp Spl)
open TotallyRealModularity (hp2 pl)
noncomputable section
namespace ModularityOverCMFields
structure LargeUnramifiedSplitPrime (C l : ℕ) (F : Fld) : Prop where
  lt : C < l
  unr : UnramIn l F
  spl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl F P
  deg : ∀ P P' : Ideal Zb, P.IsMaximal → P'.IsMaximal → (l : Zb) ∈ P → (l : Zb) ∈ P' → GaloisComparison.qq F P = GaloisComparison.qq F P'
  two : ∃ P P' : Ideal Zb, P.IsMaximal ∧ P'.IsMaximal ∧ (l : Zb) ∈ P ∧ (l : Zb) ∈ P' ∧ ¬ Same (kp F) P P'
def Lift1U : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] (ι : Ql l ≃+* ℂ) (B : Finset ℕ)
  (U : Set (Ideal Zb)) (π' : Cusp F (Fin 2)) (R : Rep 2 (Ol l)), IsAdmissibleCMField F → LargeUnramifiedSplitPrime C l F → IsAuxiliaryLevelPlaceSet l F U → IsLiftingTarget F U R → Lev U π' →
  HeckeCongruentResidual ι B U π' (red R) → SatisfiesRamanujanBound π' → HasseBoundAtOnePlace ι F B U R →
  ∃ π : Cusp F (Fin 2), Lev U π ∧ ∀ P hP, Cmp l F B U P → UnramifiedWithFrobeniusCharpoly ι F P R (hp2 π P hP)
def Lift0U : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] (ι : Ql l ≃+* ℂ) (B : Finset ℕ)
  (U : Set (Ideal Zb)) (π' : Cusp F (Fin 2)) (R : Rep 2 (Ol l)), IsAdmissibleCMField F → LargeUnramifiedSplitPrime C l F → IsAuxiliaryLevelPlaceSet l F U → IsLiftingTarget F U R → Lev U π' →
  HeckeCongruentResidual ι B U π' (red R) → ∃ π : Cusp F (Fin 2), Lev U π ∧ ∀ P hP, Cmp l F B U P → UnramifiedWithFrobeniusCharpoly ι F P R (hp2 π P hP)
section
variable {l : ℕ} [Fact l.Prime]
structure ResidualRepData (N : Fld) (ρb : Rep 2 (kl l)) : Prop where
  hom : IsHom (Gal N) ρb
  fin : ∃ M : Fld, FiniteDimensional ℚ M ∧ ∀ g ∈ Gal N ⊓ Gal M, ρb g = 1
  det : ∀ g ∈ Gal N, eb l g * (ρb g).val.det = 1
  img : ImA N ρb
def IsGenericWithConjugatesIn (F N : Fld) (ρb : Rep 2 (kl l)) : Prop := ∃ σ : G, (∀ x : G, x * σ * x⁻¹ ∈ Gal N) ∧ eb l σ ^ 12 ≠ 1 ∧
  ∀ (x s : G) (α β α' β' : kl l), InducesComplexConjugation F s → (ρb (x * σ * x⁻¹)).val.charpoly = (X - C α) * (X - C β) →
    (ρb (s * (x * σ * x⁻¹) * s⁻¹)).val.charpoly = (X - C α') * (X - C β') →
    α ≠ eb l σ * β ∧ α * α' ≠ eb l σ ^ 2 * (β * β') ∧ α * α' ≠ eb l σ ^ 4 * (β * β')
def CgW {F : Fld} [NumberField F] (ι : Ql l ≃+* ℂ) (B : Finset ℕ) (U : Set (Ideal Zb)) (N : Fld) (π : Cusp F (Fin 2))
    (ρb : Rep 2 (kl l)) : Prop :=
  ∀ P hP, Cmp l F B U P → loc F P ≤ Gal N → ∀ φ, IsFrob F P φ → ∃ H : (Ol l)[X],
    (H.map (algebraMap (Ol l) (Ql l))).map ι.toRingHom = hp2 π P hP ∧ H.map (residue (Ol l)) = (ρb φ⁻¹).val.charpoly
end
def GaloisRepFromRestrictedResidual : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F N : Fld) [NumberField F] (ι : Ql l ≃+* ℂ) (B : Finset ℕ)
  (U : Set (Ideal Zb)) (π : Cusp F (Fin 2)) (ρb : Rep 2 (kl l)), IsAdmissibleCMField F → Lrg C l F → IsAuxiliaryLevelPlaceSet l F U → FiniteDimensional ℚ N →
  F ≤ N → GalOver (kp F) N → ResidualRepData N ρb → IsGenericWithConjugatesIn F N ρb → Lev U π → CgW ι B U N π ρb →
  ∃ R : Rep 2 (Ol l), IsRep (Gal F) R ∧ (∀ g ∈ Gal F, eps l g * (gen R g).val.det = 1) ∧
    ∀ P hP, Cmp l F B U P → UnramifiedWithFrobeniusCharpoly ι F P R (hp2 π P hP)
def ResOfU : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F] (E : Cf l)
  (U : Set (Ideal Zb)) (R : Rep 2 (Ol l)), IsAdmissibleCMField F → LargeUnramifiedSplitPrime C l F → Tg₀ F U R → Over E (Gal F) (red R) → LocalGlobalTorsion.Res F E (red R)
end ModularityOverCMFields
end
end
