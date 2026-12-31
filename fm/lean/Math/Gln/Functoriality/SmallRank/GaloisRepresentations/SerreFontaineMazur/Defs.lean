import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModelTransport
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.TorsionFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.UltrametricIntegers
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.DefiniteUnitaryForms
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.WeierstrassScheme
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.FontaineLaffailleStatements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineLiftingRings.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.TameRelation
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.LocalGaloisGroupStructure
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
open PolarisedDeformation (Sph UnramifiedWithFrobeniusCharpoly)
open EllipticTateModule (IsOpenKernelHom ez um IsEllipticCurveOver GoodAt TorIso Cen E₁ IsValuationRingOf SplC)
noncomputable section
namespace TotallyRealModularity
variable {l : ℕ} [Fact l.Prime]
def eb (l : ℕ) [Fact l.Prime] (g : G) : ZMod l := (um l (ez l g) : (ZMod l)ˣ)
structure IsBigResidualCyclotomicDet (F : Fld) (r : Rep 2 (ZMod l)) : Prop where
  fz : IsOpenKernelHom (Gal F) r
  det : ∀ g ∈ Gal F, (r g).val.det = eb l g
  full : ∀ s : GL (Fin 2) (ZMod l), s.val.det = 1 → ∃ g ∈ Gal F, r g = s
def DualRed (H : Subgroup G) (R : Rep 2 (Ol l)) (r : Rep 2 (ZMod l)) : Prop := ∃ (i : ZMod l →+* kl l) (X : GL (Fin 2) (kl l)),
  ∀ g ∈ H, (red R g).val = X.val * (((r g)⁻¹.val)ᵀ).map i * X⁻¹.val
def IsOrdinaryDistinguished (F : Fld) (P : Ideal Zb) (r : Rep 2 (ZMod l)) : Prop := ∃ X : GL (Fin 2) (ZMod l),
  (∀ g ∈ loc F P, (X * r g * X⁻¹).val 1 0 = 0) ∧ (∀ g ∈ Ine P ⊓ Gal F, (X * r g * X⁻¹).val 1 1 = 1) ∧
  ∃ g ∈ loc F P, (X * r g * X⁻¹).val 1 1 ^ 2 ≠ 1
def Peu (F : Fld) (P : Ideal Zb) (r : Rep 2 (ZMod l)) : Prop := ∃ (X : GL (Fin 2) (ZMod l)) (ζ y : Qb),
  IsPrimitiveRoot ζ l ∧ (∀ g ∈ loc F P, g (y ^ l) = y ^ l) ∧ (∀ O, IsValuationRingOf O P → (y ^ l - 1) / l ∈ O) ∧
  ∀ g ∈ loc F P, ∃ κ : ℕ, g y = ζ ^ κ * y ∧ (X * r g * X⁻¹).val = !![eb l g, (κ : ZMod l); 0, 1]
def UnramifiedLiftingStep : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (K E₀ : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (U : Set (Ideal Zb))
  (π' : Cusp K (Fin 2)) (R : Rep 2 (Ol l)), IsAdmissibleBasePair K E₀ → C < l → UnramIn l K → SplC l E₀ → IsAuxiliaryLevelSet l K E₀ U → ModularityLiftingTarget K E₀ U R →
  Lev U π' → HeckeCongruentAlmostEverywhere ι π' (red R) → ∃ π : Cusp K (Fin 2), Lev U π ∧
    ∀ P hP, P ∉ U → (l : Zb) ∉ P → Dec P ≤ Gal E₀ → UnramifiedWithFrobeniusCharpoly ι K P R (hp2 π P hP)
def CurveA : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime], C < l → ∃ N : Fld, FiniteDimensional ℚ N ∧ UnramIn l N ∧
  ∀ (F : Fld) (r : Rep 2 (ZMod l)) (S : Finset (Ideal Zb)), TR F → UnramIn l F → IsOpenKernelHom (Gal F) r →
  (∀ g ∈ Gal F, (r g).val.det = eb l g) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc F P ≤ Gal N ∧ Peu F P r) →
  (∀ P ∈ S, P.IsMaximal ∧ (l : Zb) ∉ P ∧ (2 : Zb) ∉ P ∧ TorIso F (loc F P) E₁ r ∧ Cen (loc F P) r) →
  ∃ (F' : Fld) (A : WeierstrassCurve Qb), GalOver F F' ∧ TR F' ∧ IsEllipticCurveOver F' A ∧ TorIso F' (Gal F') A r ∧
    (∀ P ∈ S, ∀ g ∈ Gal F, loc F (g • P) ≤ Gal F' ∧ ∃ a, GoodAt F' A (g • P) a) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc F P ≤ Gal F' ∧ ∃ a, GoodAt F' A P a
def ShapeO : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) (P : Ideal Zb) (r : Rep 2 (ZMod l)), l ≠ 2 → FiniteDimensional ℚ F →
  P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal F → IsOpenKernelHom (loc F P) r → (∀ g ∈ loc F P, (r g).val.det = eb l g) → IsOrdinaryDistinguished F P r →
  ∃ N : Fld, FiniteDimensional ℚ N ∧ UnramIn l N ∧ ∀ K : Fld, F ≤ K → FiniteDimensional ℚ K → Ine P ≤ Gal K →
    loc K P ≤ Gal N → Peu K P r
structure CrystallineLiftDatum (F : Fld) (R : Rep 2 (Ol l)) (r : Rep 2 (ZMod l)) : Prop where
  rep : IsRep (Gal F) R
  fin : ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram F P R
  det : ∀ g ∈ Gal F, eps l g * (gen R g).val.det = 1
  box : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → TameTaylorWilesSystems.Box 2 1 F P R
  res : IsBigResidualCyclotomicDet F r
  dual : DualRed (Gal F) R r
def IsPotentiallyPeuRamifiee (F : Fld) (r : Rep 2 (ZMod l)) : Prop := ∃ N : Fld, FiniteDimensional ℚ N ∧ UnramIn l N ∧
  ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ K : Fld, F ≤ K → FiniteDimensional ℚ K → Ine P ≤ Gal K →
    loc K P ≤ Gal N → Peu K P r
def IsModularWeightTwo {F : Fld} [NumberField F] (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l)) : Prop := ∃ π : Cusp F (Fin 2), W2 π ∧
  ∃ B : Finset ℕ, ∀ P hP, Off B P → Sph π P ∧ UnramifiedWithFrobeniusCharpoly ι F P R (hp2 π P hP)
def FontaineMazurRankTwo₂ : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l))
  (r : Rep 2 (ZMod l)), TR F → C < l → UnramIn l F → CrystallineLiftDatum F R r → IsPotentiallyPeuRamifiee F r → IsModularWeightTwo (F := F) ι R
def LiftF : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) (r : Rep 2 (ZMod l)), TR F → C < l → SplC l F →
  IsBigResidualCyclotomicDet F r → (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → IsOrdinaryDistinguished F P r) → ∃ R, CrystallineLiftDatum F R r
def OrdBox : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) (P : Ideal Zb) (R : Rep 2 (Ol l)), C < l →
  FiniteDimensional ℚ F → P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal F → IsRep (loc F P) R →
  (∀ g ∈ loc F P, eps l g * (gen R g).val.det = 1) →
  (∃ X : GL (Fin 2) (Ql l), (∀ g ∈ loc F P, (X * gen R g * X⁻¹).val 1 0 = 0) ∧
    (∀ g ∈ Ine P ⊓ Gal F, (X * gen R g * X⁻¹).val 0 0 = 1) ∧
    ∃ g ∈ loc F P, ¬ ‖(X * gen R g * X⁻¹).val 0 0 ^ 2 - 1‖ < 1) → TameTaylorWilesSystems.Box 2 1 F P R
end TotallyRealModularity
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Big)
open EllipticTateModule (IsOpenKernelHom ez um IsEllipticCurveOver GoodAt TorIso Cen E₁ SplC IsComplexConjugation₄ tf)
open AutomorphicTensorProduct (Isob CF cf WBC IsWeakAutomorphicInduction twI)
noncomputable section
namespace TotallyRealModularity
variable {l : ℕ} [Fact l.Prime]
structure PotentialModularityDatum (ι : Ql l ≃+* ℂ) (F K E₀ : Fld) [NumberField K] (U : Set (Ideal Zb)) (r : Rep 2 (ZMod l))
    (π : Cusp K (Fin 2)) : Prop where
  gal : GalOver F K
  bs : IsAdmissibleBasePair K E₀
  unr : UnramIn l K
  spl : SplC l E₀
  lv : IsAuxiliaryLevelSet l K E₀ U
  lev : Lev U π
  cg : ∀ R : Rep 2 (Ol l), DualRed (Gal K) R r → HeckeCongruentAlmostEverywhere ι π (red R)
  triv : ∀ P ∈ U, ∀ g ∈ loc K P, r g = 1
  out : ∀ P : Ideal Zb, P.IsMaximal → P ∉ U → (l : Zb) ∉ P → Unram K P r
def ResidualPotentialModularityTotallyReal : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F N₀ X : Fld) (ι : Ql l ≃+* ℂ) (r : Rep 2 (ZMod l)) (B₀ : Finset ℕ),
  TR F → C < l → UnramIn l F → IsBigResidualCyclotomicDet F r → IsPotentiallyPeuRamifiee F r → l ∉ B₀ → FiniteDimensional ℚ N₀ → FiniteDimensional ℚ X →
  GalOver F X → ∃ (K E₀ : Fld) (_ : NumberField K) (U : Set (Ideal Zb)) (π : Cusp K (Fin 2)), PotentialModularityDatum ι F K E₀ U r π ∧
    (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B₀ P → P ∈ U) ∧ (∀ P ∈ U, loc K P ≤ Gal N₀) ∧
    ∃ B : Fld, SolStep F B ∧ TR B ∧ B ≤ K ∧ B ≤ X ∧ LinearlyDisjointFromGalois B (K ⊔ E₀) X
def IwahoriLevelBaseChange : Prop := ∀ (k : Fld) [NumberField k] [IsTotallyReal k] (π₀ : Cusp k (Fin 2)), W2 π₀ → ∃ N : Fld,
  FiniteDimensional ℚ N ∧ ∀ (K : Fld) [NumberField K] [IsTotallyReal K] (h : k ≤ K), ∃ π : Cusp K (Fin 2), W2 π ∧
    WBC h {cf π₀ two_pos} {cf π two_pos} ∧ ∀ P : Ideal Zb, P.IsMaximal → (Sph π₀ P → Sph π P) ∧
      (Ine P ⊓ Gal K ≤ Gal N → HasIwahoriFixedVector π P)
def UnramifiedExtensionKeepsSLTwo : Prop := ∀ (l : ℕ) [Fact l.Prime] (F L : Fld) (r : Rep 2 (ZMod l)), 5 ≤ l → FiniteDimensional ℚ L → GalOver F L →
  UnramIn l L → IsBigResidualCyclotomicDet F r → IsBigResidualCyclotomicDet L r ∧ (∀ s : GL (Fin 2) (ZMod l), s.val.det = 1 → ∃ g ∈ Gal L ⊓ Gal (cyc l), r g = s) ∧
    ∃ g ∈ Gal L, eb l g = -1 ∧ (r g).val.trace = 0
def AdequacyOfBigResidualImage : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (L : Fld) (R : Rep 2 (Ol l)) (r : Rep 2 (ZMod l)), C < l →
  IsBigResidualCyclotomicDet L r → DualRed (Gal L) R r → Big L (red R) ∧ Irr (Gal L) (red R)
def SplitAbsorbingFieldTower : Prop := ∀ (l : ℕ) (F F' N₀ : Fld) (S U : Set (Ideal Zb)) (B : Finset ℕ), l.Prime → l ≠ 2 → TR F' →
  GalOver F F' → UnramIn l F' → FiniteDimensional ℚ N₀ → Disjoint S U →
  (∀ P ∈ S ∪ U, P.IsMaximal ∧ (l : Zb) ∉ P ∧ ¬ Off B P) → (∀ P ∈ S, ∀ g ∈ Gal F, g • P ∈ S) →
  (∀ P ∈ U, ∀ g ∈ Gal F, g • P ∈ U) → (∀ P ∈ S, Dec P ≤ Gal F') →
  ∃ K E₀ : Fld, GalOver F K ∧ F' ≤ K ∧ IsAdmissibleBasePair K E₀ ∧ UnramIn l K ∧ SplC l E₀ ∧ (∀ P ∈ S, Dec P ≤ Gal (K ⊔ E₀)) ∧
    ∀ P ∈ U, loc K P ≤ Gal N₀ ⊓ Gal E₀
def IntersectionSolubleTotallyReal₂ : Prop := ∀ (l : ℕ) [Fact l.Prime] (F F₁ T L X : Fld) (r : Rep 2 (ZMod l)), 5 ≤ l → TR F → SolStep F F₁ →
  SolStep F T → FiniteDimensional ℚ L → FiniteDimensional ℚ X → GalOver F L → GalOver F X → IsBigResidualCyclotomicDet F r → IsBigResidualCyclotomicDet L r →
  (∀ g ∈ Gal F₁ ⊓ Gal T, r g = 1 → ∃ h ∈ Gal L, h⁻¹ * g ∈ Gal X) → (∀ c, IsComplexConjugation₄ c → ∃ h ∈ Gal L, h⁻¹ * c ∈ Gal X) →
  ∃ B : Fld, SolStep F B ∧ TR B ∧ B ≤ L ∧ B ≤ X ∧ LinearlyDisjointFromGalois B L X
def CMCurveTorsionFieldSoluble : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld), l ≠ 2 → TR F → SolStep F (tf F E₁ l) ∧
  ∀ (r : Rep 2 (ZMod l)) (P : Ideal Zb) (φ c : G), IsOpenKernelHom (Gal F) r → (∀ g ∈ Gal F, (r g).val.det = eb l g) → P.IsMaximal →
    (l : Zb) ∉ P → (2 : Zb) ∉ P → Unram F P r → IsFrob F P φ → (c = 1 ∨ IsComplexConjugation₄ c) → c⁻¹ * φ ∈ Gal (tf F E₁ l) → r φ = r c →
    TorIso F (loc F P) E₁ r ∧ Cen (loc F P) r
def AtS {K : Fld} [NumberField K] (ι : Ql l ≃+* ℂ) (E₀ : Fld) (π : Cusp K (Fin 2)) (R : Rep 2 (Ol l)) : Prop :=
  ∃ B : Finset ℕ, ∀ P hP, Off B P → Dec P ≤ Gal E₀ → Sph π P ∧ UnramifiedWithFrobeniusCharpoly ι K P R (hp2 π P hP)
def PotentialModularityOfLift₂ : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F X : Fld) (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l)) (r : Rep 2 (ZMod l)),
  TR F → C < l → UnramIn l F → CrystallineLiftDatum F R r → IsPotentiallyPeuRamifiee F r → FiniteDimensional ℚ X → GalOver F X →
  ∃ (K E₀ : Fld) (_ : NumberField K) (π : Cusp K (Fin 2)), GalOver F K ∧ TR K ∧ ImaginaryQuadratic E₀ ∧ UnramIn l (K ⊔ E₀) ∧ W2 π ∧
    AtS ι E₀ π R ∧ ∃ B : Fld, SolStep F B ∧ TR B ∧ B ≤ K ∧ B ≤ X ∧ LinearlyDisjointFromGalois B (K ⊔ E₀) X
def PotentialModularityImplication : Prop := ResidualPotentialModularityTotallyReal → UnramifiedLiftingStep → RankTwoModularityLifting.AutomaticUnipotence → UnramifiedExtensionKeepsSLTwo → AdequacyOfBigResidualImage → PotentialModularityOfLift₂
def DisjointFieldsGaloisDescent : Prop := ∀ (l : ℕ) [Fact l.Prime] (B K₁ K₂ E E' : Fld) [NumberField B] [NumberField K₁] [NumberField K₂]
  (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l)) (π₁ : Cusp K₁ (Fin 2)) (π₂ : Cusp K₂ (Fin 2)), TR B → TR K₁ → TR K₂ → ImaginaryQuadratic E → ImaginaryQuadratic E' →
  GalOver B K₁ → GalOver B K₂ → LinearlyDisjointFromGalois B (K₂ ⊔ E') (K₁ ⊔ E) → IsRep (Gal B) R →
  (∃ S : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off S P → Unram B P R) →
  (∀ g ∈ Gal B, eps l g * (gen R g).val.det = 1) → Irr (Gal (K₁ ⊔ E ⊔ (K₂ ⊔ E'))) (red R) →
  W2 π₁ → W2 π₂ → AtS ι E π₁ R → AtS ι E' π₂ R → IsModularWeightTwo (F := B) ι R
def AuxiliaryImplication : Prop := HilbertGaloisRepresentation.WeightTwoHilbertGaloisRepExists → TotallyRealFunctoriality.WeakInductionRealOrCM → BcX → CuspCM → Pair → Mem → ExactnessAtSplitPlacesAndInfinity → CentralCharacterFromSatake → DisjointFieldsGaloisDescent
def CyclicDescentTotallyReal : Prop := ∀ (k K : Fld) [NumberField k] [IsTotallyReal k] [NumberField K] [IsTotallyReal K] (g : GalOver k K)
  (π : Cusp K (Fin 2)) (t : Ideal Zb → ℂ), (k.relfinrank K).Prime → QuaternionJacquetLanglands.IsWeightTwo π → (∀ x ∈ Gal k, ∀ P, t (x • P) = t P) →
  AlmostAllDegreeOnePlaces K (fun P hP => (sI {cf π two_pos} P hP).sum = t P) →
  ∃ ρ : Cusp k (Fin 2), QuaternionJacquetLanglands.IsWeightTwo ρ ∧ WBC g.1 {cf ρ two_pos} {cf π two_pos}
def CycDOf : Prop := TotallyRealAndCMFunctoriality.FunctorialityTheorems → TotallyRealFunctoriality.WeakInductionRealOrCM → TotallyRealFunctoriality.WeakBaseChangeRealOrCM → CyclicBaseChange.Adj → CyclicBaseChange.BcF → TrEq → BaseChangeInductionTraces → CyclicDescentTotallyReal
def SolubleDescentTotallyReal : Prop := ∀ (l : ℕ) [Fact l.Prime] (F B : Fld) [NumberField F] [NumberField B] (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l)),
  TR F → TR B → SolStep F B → IsRep (Gal F) R → (∃ S : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off S P → Unram F P R) →
  (∀ g ∈ Gal F, eps l g * (gen R g).val.det = 1) → Irr (Gal B) (red R) → IsModularWeightTwo (F := B) ι R → IsModularWeightTwo (F := F) ι R
def SolDOf : Prop := HilbertGaloisRepresentation.WeightTwoHilbertGaloisRepExists → CyclicDescentTotallyReal → CentralCharacterFromSatake → SolubleDescentTotallyReal
def ResidualPotModularityImplication : Prop := CurveA → ModularityTotallyRealSubfields → IwahoriLevelBaseChange → UnramifiedExtensionKeepsSLTwo → SplitAbsorbingFieldTower → IntersectionSolubleTotallyReal₂ → CMCurveTorsionFieldSoluble → ChebotarevDegreeOne₂ → GoodModelsExist → ResidualPotentialModularityTotallyReal
def FontaineMazurUnramifiedImplication : Prop := PotentialModularityOfLift₂ → DisjointFieldsGaloisDescent → SolubleDescentTotallyReal → UnramifiedExtensionKeepsSLTwo → AdequacyOfBigResidualImage → FontaineMazurRankTwo₂
end TotallyRealModularity
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Module
open PolarisedDeformation (integralCyclotomicChar One AreUniversalLocalLifts Cls Pt V van IsGeometricallyIrreducibleSet quotientKrullDim lam loI IsCop Ad Lim Big)
open AutomorphicRepresentationsGL (Cusp)
open EllipticTateModule (IsOpenKernelHom SplC)
noncomputable section
namespace TotallyRealModularity.KhareWintenbergerLifts
variable {l : ℕ} [Fact l.Prime]
def Det (E : Cf l) (H : Subgroup G) {A : Type} [CommRing A] [Algebra (OE E) A] (r : Rep 2 A) : Prop :=
  ∀ g ∈ H, algebraMap _ A (integralCyclotomicChar E g) * (r g).val.det = 1
def dI {E : Cf l} (H : Subgroup G) (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep 2 R.R) : Ideal R.R :=
  Ideal.span {x | ∃ g ∈ H, x = algebraMap _ R.R (integralCyclotomicChar E g) * (ρ g).val.det - 1}
structure ResidualDeformationData (F : Fld) (T : Finset (Ideal Zb)) (E : Cf l) (ρb : Rep 2 (kl l)) : Prop where
  two : l ≠ 2
  tr : TR F
  fd : FiniteDimensional ℚ_[l] E
  reps : PolarisedDeformation.GreenbergWilesCohomology.Reps F T
  ne : T.Nonempty
  ell : ∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out F T P → (l : Zb) ∉ P
  ovr : Over E (Gal F) ρb
  det : ∀ g ∈ Gal F, rs E (integralCyclotomicChar E g) * (ρb g).val.det = 1
  unr : ∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out F T P → Unram F P ρb
  irr : Irr (Gal F ⊓ Gal (cyc l)) ρb
variable {E : Cf l}
structure FixedDeterminantLift (F : Fld) (T : Finset (Ideal Zb)) (ρb : Rep 2 (kl l)) (A : CompleteNoetherianLocalAlgebra E) (r : Rep 2 A.R) : Prop where
  lift : IsLift E (Gal F) ρb (maximalIdeal A.R) r
  det : Det E (Gal F) r
  unr : ∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out F T P → Unram F P r
def IsFr (F : Fld) (T : Finset (Ideal Zb)) (ρb : Rep 2 (kl l)) (C : CompleteNoetherianLocalAlgebra E) (r : Rep 2 C.R) (γ : T → GL (Fin 2) C.R) : Prop :=
  FixedDeterminantLift F T ρb C r ∧ (∀ P, One C (γ P)) ∧ ∀ (A : CompleteNoetherianLocalAlgebra E) (σ : Rep 2 A.R) (γ' : T → GL (Fin 2) A.R), FixedDeterminantLift F T ρb A σ →
    (∀ P, One A (γ' P)) → ∃! f : C.R →ₐ[OE E] A.R, (∀ g ∈ Gal F, push (f : C.R →+* A.R) r g = σ g) ∧
      ∀ P, Matrix.GeneralLinearGroup.map (f : C.R →+* A.R) (γ P) = γ' P
abbrev M0 (k : Type) [Field k] : Type := LinearMap.ker (Matrix.traceLinearMap (Fin 2) k k)
def IsAd {F : Fld} {ρb : Rep 2 (kl l)} (D : Ad E F F ρb) (a : G → M0 D.k ≃ₗ[D.k] M0 D.k) : Prop :=
  ∀ g ∈ Gal F, ∀ X : M0 D.k, (a g X).1 = (D.ρ g).val * X.1 * (D.ρ g)⁻¹.val
def dl (i : ZMod l →+* kl l) (r : Rep 2 (ZMod l)) : Rep 2 (kl l) := fun g => Matrix.GeneralLinearGroup.map i
  ⟨((r g)⁻¹.val)ᵀ, (r g).valᵀ, by rw [← Matrix.transpose_mul]; simp, by rw [← Matrix.transpose_mul]; simp⟩
def Uni (K : Fld) (P : Ideal Zb) (σ : Rep 2 (Ol l)) : Prop := ∀ g ∈ Ine P ⊓ Gal K, ((σ g).val - 1) ^ 2 = 0
namespace T
set_option linter.unusedVariables false
set_option linter.dupNamespace false
def All (p : ∀ (l : ℕ) [Fact l.Prime] (E : Cf l), Fld → Finset (Ideal Zb) → Rep 2 (kl l) → Prop) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) F T ρb, ResidualDeformationData F T E ρb → p l E F T ρb
def Glob : Prop := All fun _ _ E F T ρb => ∃ (C : CompleteNoetherianLocalAlgebra E) (r : _) (γ : _), IsFr F T ρb C r γ
def TraceZeroAdjointExists : Prop := All fun l _ E F T ρb => ∃ (D : Ad E F F ρb) (a a' : G → M0 D.k ≃ₗ[D.k] M0 D.k) (B : _), IsAd D a ∧
  PolarisedDeformation.GreenbergWilesCohomology.Setup l F D.k _ _ a a' B T ∧ (∀ c ∈ Gal F, PolarisedDeformation.GreenbergWilesCohomology.Conj c → PolarisedDeformation.GreenbergWilesCohomology.rk a c ≤ 1) ∧ PolarisedDeformation.GreenbergWilesCohomology.H0 F a' ⊆ {0} ∧
  finrank D.k (M0 D.k) = 3
def Pres : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ι : Type) [Finite ι] (Rv : ι → CompleteNoetherianLocalAlgebra E) (C : CompleteNoetherianLocalAlgebra E)
  (f : ∀ v, (Rv v).R →ₐ[OE E] C.R), FiniteDimensional ℚ_[l] E → ∃ (g : ℕ) (R : CompleteNoetherianLocalAlgebra E) (f' : ∀ v, (Rv v).R →ₐ[OE E] R.R)
    (x : Fin g → R.R) (π : R.R →ₐ[OE E] C.R), IsCop Rv g R f' x ∧ Function.Surjective π ∧ (∀ v, π.comp (f' v) = f v) ∧
    RingHom.ker π ≤ maximalIdeal R.R ^ 2 ⊔ lam R ⊔ loI f' (fun _ => maximalIdeal _) ∧
    maximalIdeal C.R = loI f (fun _ => maximalIdeal _) ⊔ Ideal.span (Set.range fun i => π (x i)) ⊔ lam C
def Cnt : Prop := All fun _ _ E F T ρb => ∀ (D : Ad E F F ρb) a (Rv : T → CompleteNoetherianLocalAlgebra E) ρv (C : CompleteNoetherianLocalAlgebra E) r γ f (g : ℕ) (x : Fin g → C.R),
  IsAd D a → AreUniversalLocalLifts F ρb Rv ρv → IsFr F T ρb C r γ → Cls F ρv r γ f →
  maximalIdeal C.R = loI f (fun _ => maximalIdeal _) ⊔ Ideal.span (Set.range x) ⊔ lam C →
  finrank D.k (Submodule.span D.k (PolarisedDeformation.GreenbergWilesCohomology.FramedCocycles F a T ∅ fun _ => 0)) + T.card ≤ g
def RelationCountBound : Prop := All fun l _ E F T ρb => ∀ (D : Ad E F F ρb) a a' B (Rv : T → CompleteNoetherianLocalAlgebra E) ρv (C : CompleteNoetherianLocalAlgebra E) r γ f (g : ℕ) (R : CompleteNoetherianLocalAlgebra E)
  (f' : ∀ P, (Rv P).R →ₐ[OE E] R.R) (x : Fin g → R.R) (π : R.R →ₐ[OE E] C.R), IsAd D a →
  PolarisedDeformation.GreenbergWilesCohomology.Setup l F D.k (M0 D.k) (M0 D.k) a a' B T → (∀ c ∈ Gal F, PolarisedDeformation.GreenbergWilesCohomology.Conj c → PolarisedDeformation.GreenbergWilesCohomology.rk a c ≤ 1) → PolarisedDeformation.GreenbergWilesCohomology.H0 F a' ⊆ {0} →
  finrank D.k (M0 D.k) = 3 → AreUniversalLocalLifts F ρb Rv ρv → IsFr F T ρb C r γ → Cls F ρv r γ f → IsCop Rv g R f' x →
  Function.Surjective π → (∀ P, π.comp (f' P) = f P) →
  RingHom.ker π ≤ maximalIdeal R.R ^ 2 ⊔ lam R ⊔ loI f' (fun _ => maximalIdeal _) →
  ∃ (n : ℕ) (b : Fin n → R.R), RingHom.ker π = loI f' (fun P => dI (loc F P.1) (Rv P) (ρv P)) ⊔ Ideal.span (Set.range b) ∧
    n + 3 ≤ finrank D.k (Submodule.span D.k (PolarisedDeformation.GreenbergWilesCohomology.FramedCocycles F a T ∅ fun _ => 0)) + finrank ℚ F
def RelationCountBoundImplication : Prop := PolarisedDeformation.GreenbergWilesCohomology.LiftingObstructions → RelationCountBound
def KhareWintenbergerFixedDet₂ : Prop := All fun l _ E F T ρb => ∀ (Rv : T → CompleteNoetherianLocalAlgebra E) (ρv : ∀ P, Rep 2 (Rv P).R) (Z : ∀ P, Set (Pt (Rv P))) (e : T → ℕ),
  AreUniversalLocalLifts F ρb Rv ρv → (∀ P, IsGeometricallyIrreducibleSet _ (Z P) ∧ (e P + 1 : ℕ) ≤ quotientKrullDim _ (van _ (Z P)) ∧ dI (loc F P.1) (Rv P) (ρv P) ≤ van _ (Z P)) →
  3 * T.card + finrank ℚ F ≤ ∑ P, e P →
  (∀ (A : CompleteNoetherianLocalAlgebra E) (r : Rep 2 A.R) (γ : T → GL (Fin 2) A.R) f, IsDomain A.R → (l : A.R) = 0 → FixedDeterminantLift F T ρb A r →
    (∀ P, One A (γ P)) → Cls F ρv r γ f → (∀ P, van _ (Z P) ≤ RingHom.ker (f P)) →
    ∀ g ∈ Gal F, IsIntegral (OE E) (r g).val.trace) →
  ∃ σ ∈ Lifts (Gal F) ρb, (∀ g ∈ Gal F, eps l g * (gen σ g).val.det = 1) ∧
    (∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out F T P → Unram F P σ) ∧ ∀ P : T, ∃ (γ : GL (Fin 2) (Ol l)) (y : Pt (Rv P)),
      y ∈ V _ (van _ (Z P)) ∧ IsPt (loc F P.1) (ρv P) (y : (Rv P).R →+* Ql l) (cj γ σ)
def KhareWintenbergerImplication : Prop := Glob → TraceZeroAdjointExists → Pres → Cnt → RelationCountBound → KhareWintenbergerFixedDet₂
def Retr : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F : Fld) (P : Ideal Zb) (ρb : Rep 2 (kl l)) (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep 2 R.R)
  (Z : Set (Pt R)) (e : ℕ), l ≠ 2 → FiniteDimensional ℚ F → P.IsMaximal → FiniteDimensional ℚ_[l] E →
  IsUniv E (loc F P) ρb R ρ → (∀ g ∈ loc F P, rs E (integralCyclotomicChar E g) * (ρb g).val.det = 1) → IsGeometricallyIrreducibleSet R Z → (e + 2 : ℕ) ≤ quotientKrullDim R (van R Z) →
  dI (Ine P ⊓ Gal F) R ρ ≤ van R Z → ∃ Z₀ : Set (Pt R), IsGeometricallyIrreducibleSet R Z₀ ∧ (e + 1 : ℕ) ≤ quotientKrullDim R (van R Z₀) ∧
    dI (loc F P) R ρ ≤ van R Z₀ ∧ ∀ y₀ ∈ Z₀, ∃ y ∈ Z, ∃ ψ : G → (Ol l)ˣ, IsRep (loc F P) (PolarisedDeformation.c1 ψ) ∧
      (∀ g ∈ Ine P ⊓ Gal F, ψ g = 1) ∧ ∀ g ∈ loc F P, (ρ g).val.map y₀ = ((ψ g : Ol l) : Ql l) • (ρ g).val.map y
def Fam {l : ℕ} [Fact l.Prime] {E : Cf l} (F : Fld) (P : Ideal Zb) (s : Rep 2 (ZMod l)) (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep 2 R.R) : Prop :=
  ∃ Z : Set (Pt R), IsGeometricallyIrreducibleSet R Z ∧ (4 : ℕ) ≤ quotientKrullDim R (van R Z) ∧ dI (loc F P) R ρ ≤ van R Z ∧
    ∀ y ∈ Z, ∀ g ∈ Ine P ⊓ Gal F, s g = 1 → ((ρ g).val.map y - 1) ^ 2 = 0
def Loc (p : ∀ (l : ℕ) [Fact l.Prime], Fld → Ideal Zb → Rep 2 (ZMod l) → Prop) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F : Fld) (P : Ideal Zb) (i : ZMod l →+* kl l) (s : Rep 2 (ZMod l)) (R : CompleteNoetherianLocalAlgebra E)
    (ρ : Rep 2 R.R), 5 ≤ l → TameTaylorWilesSystems.Away l F P → FiniteDimensional ℚ_[l] E → IsOpenKernelHom (loc F P) s →
    (∀ g ∈ loc F P, eb l g * (s g).val.det = 1) → IsUniv E (loc F P) (push i s) R ρ → p l F P s → Fam F P s R ρ
def PrimeToLInertiaFamily : Prop := Loc fun l _ F P s => ∃ e : ℕ, ¬ l ∣ e ∧ ∀ g ∈ Ine P ⊓ Gal F, s g ^ e = 1
def LocAOf : Prop := TameTaylorWilesSystems.T.Min → Retr → PrimeToLInertiaFamily
def StSh {l : ℕ} [Fact l.Prime] (F : Fld) (P : Ideal Zb) (s : Rep 2 (ZMod l)) : Prop :=
  ∃ (X : GL (Fin 2) (ZMod l)) (δ : G → ℤˣ), IsOpenKernelHom (loc F P) δ ∧ (∀ g ∈ loc F P, (X * s g * X⁻¹).val 1 0 = 0 ∧
    (X * s g * X⁻¹).val 0 0 = ((δ g : ℤ) : ZMod l)) ∧ ∃ g ∈ Ine P ⊓ Gal F, (X * s g * X⁻¹).val 0 1 ≠ 0
def SteinbergLocalFamily : Prop := Loc fun _ _ F P s => StSh F P s
def LocalResidualDichotomy : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) (P : Ideal Zb) (s : Rep 2 (ZMod l)), 5 ≤ l → TameTaylorWilesSystems.Away l F P →
  IsOpenKernelHom (loc F P) s → (∀ g ∈ loc F P, eb l g * (s g).val.det = 1) →
  (∃ e : ℕ, ¬ l ∣ e ∧ ∀ g ∈ Ine P ⊓ Gal F, s g ^ e = 1) ∨ StSh F P s
def LocalCrystallineLift : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) (P : Ideal Zb) (i : ZMod l →+* kl l) (r : Rep 2 (ZMod l)),
  C < l → FiniteDimensional ℚ F → P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal F → IsOpenKernelHom (loc F P) r →
  (∀ g ∈ loc F P, (r g).val.det = eb l g) → IsOrdinaryDistinguished F P r →
  (∃ σ ∈ Lifts (loc F P) (dl i r), PadicHodge.D.cris 2 l F P σ ∧ PadicHodge.D.dR 2 l F P σ (PolarisedDeformation.eta l 2)) ∧
  ∀ σ ∈ Lifts (loc F P) (dl i r), TameTaylorWilesSystems.Box 2 1 F P σ → ∀ g ∈ Ine P, eps l g * (gen σ g).val.det = 1
def ResidualPrimeLocalFamily : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F : Fld) (P : Ideal Zb) (i : ZMod l →+* kl l)
  (r : Rep 2 (ZMod l)) (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep 2 R.R), C < l → FiniteDimensional ℚ F → P.IsMaximal → (l : Zb) ∈ P →
  Dec P ≤ Gal F → FiniteDimensional ℚ_[l] E → Large E F P → IsOpenKernelHom (loc F P) r → (∀ g ∈ loc F P, (r g).val.det = eb l g) →
  IsOrdinaryDistinguished F P r → IsUniv E (loc F P) (dl i r) R ρ → ∃ Z : Set (Pt R), IsGeometricallyIrreducibleSet R Z ∧ (5 : ℕ) ≤ quotientKrullDim R (van R Z) ∧
    dI (loc F P) R ρ ≤ van R Z ∧ ∀ y ∈ V R (van R Z), ∀ σ, IsPt (loc F P) ρ (y : R.R →+* Ql l) σ → TameTaylorWilesSystems.Box 2 1 F P σ
def LocLOf : Prop := TameTaylorWilesSystems.T.FontaineLaffailleIrreducible → PerfectRingCohomology.T.BoxCrystallineQuotientExists → PerfectRingCohomology.T.BoxEta → PerfectRingCohomology.T.DimEq → Retr → LocalCrystallineLift → ResidualPrimeLocalFamily
def FinitenessInCharacteristicL : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (K E₀ : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (U : Set (Ideal Zb))
  (π : Cusp K (Fin 2)) (ρb : Rep 2 (kl l)), IsAdmissibleBasePair K E₀ → C < l → UnramIn l K → SplC l E₀ → IsAuxiliaryLevelSet l K E₀ U → Lev U π →
  HeckeCongruentAlmostEverywhere ι π ρb → IsHom (Gal K) ρb → Big (K ⊔ E₀) ρb → (∃ g ∈ Gal (K ⊔ E₀), ‖eps l g + 1‖ < 1 ∧ (ρb g).val.trace = 0) →
  (∀ P ∈ U, ∀ g ∈ loc K P, ρb g = 1) → ∃ E₁ : Cf l, FiniteDimensional ℚ_[l] E₁ ∧ ∀ E, E₁ ≤ E → FiniteDimensional ℚ_[l] E →
    ∀ (A : CompleteNoetherianLocalAlgebra E) (r : Rep 2 A.R), IsDomain A.R → (l : A.R) = 0 → IsLift E (Gal K) ρb (maximalIdeal A.R) r →
      Det E (Gal K) r → (∀ P : Ideal Zb, P.IsMaximal → P ∉ U → (l : Zb) ∉ P → Unram K P r) →
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Lim (loc K P) ρb A r (TameTaylorWilesSystems.Box 2 1 K P)) →
      (∀ P ∈ U, Lim (loc K P) ρb A r (Uni K P)) → ∀ g ∈ Gal (K ⊔ E₀), IsIntegral (OE E) (r g).val.trace
def LiftOf : Prop := ResidualPotentialModularityTotallyReal → UnramifiedExtensionKeepsSLTwo → AdequacyOfBigResidualImage → KhareWintenbergerFixedDet₂ → PrimeToLInertiaFamily → SteinbergLocalFamily → LocalResidualDichotomy → ResidualPrimeLocalFamily → FinitenessInCharacteristicL → LiftF
end T
end TotallyRealModularity.KhareWintenbergerLifts
end
end
section
open scoped Matrix Pointwise Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing NumberField
open PolarisedDeformation (integralCyclotomicChar V van IsGeometricallyIrreducibleSet quotientKrullDim Pt)
noncomputable section
namespace TotallyRealModularity.OrdinaryLocalFamily
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem two_unit (h2 : l ≠ 2) (A : CompleteNoetherianLocalAlgebra E) : IsUnit (2 : A.R) := by
  by_contra h
  have h' : (2 : A.R) ∈ maximalIdeal A.R := (mem_maximalIdeal _).2 h
  have hc : IsCoprime (2 : ℤ) (l : ℤ) := by
    have := (Nat.coprime_primes Nat.prime_two (Fact.out : l.Prime)).2 h2.symm
    exact_mod_cast Nat.isCoprime_iff_coprime.2 this
  obtain ⟨a, b, e⟩ := hc
  have e' : (a : A.R) * 2 + b * l = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → A.R) e
  have : (1 : A.R) ∈ maximalIdeal A.R := by
    rw [← e']; exact add_mem (Ideal.mul_mem_left _ _ h') (Ideal.mul_mem_left _ _ (l_mem A))
  exact (Ideal.ne_top_iff_one _).1 (maximalIdeal.isMaximal _).ne_top this

theorem unit_of (A : CompleteNoetherianLocalAlgebra E) {s : A.R} (hs : s - 1 ∈ maximalIdeal A.R) : IsUnit s := by
  by_contra h
  have h' : s ∈ maximalIdeal A.R := (mem_maximalIdeal _).2 h
  have : (1 : A.R) ∈ maximalIdeal A.R := by simpa using sub_mem h' hs
  exact (Ideal.ne_top_iff_one _).1 (maximalIdeal.isMaximal _).ne_top this

theorem add_one_unit (h2 : l ≠ 2) (A : CompleteNoetherianLocalAlgebra E) {s : A.R} (hs : s - 1 ∈ maximalIdeal A.R) : IsUnit (s + 1) := by
  by_contra h
  have h' : s + 1 ∈ maximalIdeal A.R := (mem_maximalIdeal _).2 h
  have : (2 : A.R) ∈ maximalIdeal A.R := by
    have := sub_mem h' hs
    convert this using 1; ring
  exact (mem_maximalIdeal _).1 this (two_unit h2 A)

theorem exists_sqrt_principalUnit (h2 : l ≠ 2) (A : CompleteNoetherianLocalAlgebra E) {x : A.R} (hx : x - 1 ∈ maximalIdeal A.R) :
    ∃ s : A.R, s * s = x ∧ s - 1 ∈ maximalIdeal A.R := by
  have := A.complete
  obtain ⟨a, ha, h⟩ := HenselianRing.is_henselian (I := maximalIdeal A.R) (Polynomial.X ^ 2 - Polynomial.C x)
    (Polynomial.monic_X_pow_sub_C x two_ne_zero) 1 (by
      have := neg_mem hx
      simpa using this) (by
      have : Polynomial.eval (1 : A.R) (Polynomial.derivative (Polynomial.X ^ 2 - Polynomial.C x)) = 2 := by
        simp; norm_num
      rw [this]
      exact (two_unit h2 A).map _)
  refine ⟨a, ?_, h⟩
  have : a ^ 2 - x = 0 := by simpa [Polynomial.IsRoot] using ha
  rw [← pow_two]; exact sub_eq_zero.1 this

def rt (A : CompleteNoetherianLocalAlgebra E) (x : A.R) : A.R :=
  if h : ∃ s : A.R, s * s = x ∧ s - 1 ∈ maximalIdeal A.R then h.choose else 1

theorem principalSqrt_sub_one_mem (A : CompleteNoetherianLocalAlgebra E) (x : A.R) : rt A x - 1 ∈ maximalIdeal A.R := by
  unfold rt
  split_ifs with h
  · exact h.choose_spec.2
  · simp

theorem principalSqrt_mul_self (h2 : l ≠ 2) (A : CompleteNoetherianLocalAlgebra E) {x : A.R} (hx : x - 1 ∈ maximalIdeal A.R) : rt A x * rt A x = x := by
  have h := exists_sqrt_principalUnit h2 A hx
  unfold rt
  rw [dif_pos h]
  exact h.choose_spec.1

theorem sq_uniq (h2 : l ≠ 2) (A : CompleteNoetherianLocalAlgebra E) {s t : A.R} (hs : s - 1 ∈ maximalIdeal A.R) (ht : t - 1 ∈ maximalIdeal A.R)
    (e : s * s = t * t) : s = t := by
  have hu : IsUnit (s + t) := by
    have h3 : (s + t - 1) - 1 ∈ maximalIdeal A.R := by
      have := add_mem hs ht
      convert this using 1; ring
    simpa using add_one_unit h2 A h3
  have : (s - t) * (s + t) = 0 := by linear_combination e
  exact sub_eq_zero.1 ((hu.mul_left_eq_zero).1 this)

theorem rt_sub_one_mem_ideal (h2 : l ≠ 2) (A : CompleteNoetherianLocalAlgebra E) {x : A.R} (hx : x - 1 ∈ maximalIdeal A.R) {I : Ideal A.R} (hI : x - 1 ∈ I) :
    rt A x - 1 ∈ I := by
  have e : (rt A x - 1) * (rt A x + 1) = x - 1 := by
    linear_combination principalSqrt_mul_self h2 A hx
  obtain ⟨u, hu⟩ := add_one_unit h2 A (principalSqrt_sub_one_mem A x)
  have : rt A x - 1 = (x - 1) * (↑u⁻¹ : A.R) := by
    rw [← e, ← hu, mul_assoc, Units.mul_inv, mul_one]
  rw [this]
  exact Ideal.mul_mem_right _ _ hI

theorem principalSqrt_mul (h2 : l ≠ 2) (A : CompleteNoetherianLocalAlgebra E) {x y : A.R} (hx : x - 1 ∈ maximalIdeal A.R) (hy : y - 1 ∈ maximalIdeal A.R) :
    rt A (x * y) = rt A x * rt A y := by
  have hxy : x * y - 1 ∈ maximalIdeal A.R := by
    have := add_mem (Ideal.mul_mem_right y _ hx) hy
    convert this using 1; ring
  refine sq_uniq h2 A (principalSqrt_sub_one_mem A _) ?_ ?_
  · have := add_mem (Ideal.mul_mem_right (rt A y) _ (principalSqrt_sub_one_mem A x)) (principalSqrt_sub_one_mem A y)
    convert this using 1; ring
  · rw [principalSqrt_mul_self h2 A hxy]
    linear_combination - (rt A y * rt A y) * principalSqrt_mul_self h2 A hx - x * principalSqrt_mul_self h2 A hy

def eU (E : Cf l) (g : G) : (OE E)ˣ where
  val := integralCyclotomicChar E g
  inv := integralCyclotomicChar E g⁻¹
  val_inv := Subtype.ext (by
    show eps l g * eps l g⁻¹ = 1
    rw [← LocalLiftingRing.B.eps_mul, mul_inv_cancel, LocalLiftingRing.B.eps_one])
  inv_val := Subtype.ext (by
    show eps l g⁻¹ * eps l g = 1
    rw [← LocalLiftingRing.B.eps_mul, inv_mul_cancel, LocalLiftingRing.B.eps_one])

theorem eU_map_mul (a b : G) : eU E (a * b) = eU E a * eU E b :=
  Units.ext (Subtype.ext (LocalLiftingRing.B.eps_mul a b))

def du {R : CompleteNoetherianLocalAlgebra E} (ρ : Rep 2 R.R) (g : G) : R.Rˣ :=
  Units.map (algebraMap (OE E) R.R : OE E →* R.R) (eU E g) * Matrix.GeneralLinearGroup.det (ρ g)

theorem coe_cyclotomicMulDet {R : CompleteNoetherianLocalAlgebra E} (ρ : Rep 2 R.R) (g : G) :
    (du ρ g : R.R) = algebraMap _ R.R (integralCyclotomicChar E g) * (ρ g).val.det := rfl

theorem isHom_cyclotomicMulDet {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep 2 R.R} {H : Subgroup G} (hρ : IsHom H ρ) : IsHom H (du ρ) := fun a ha b hb => by
  simp only [du, eU_map_mul, hρ a ha b hb, map_mul]
  exact mul_mul_mul_comm _ _ _ _

def ps {R : CompleteNoetherianLocalAlgebra E} (ρ : Rep 2 R.R) (g : G) : R.Rˣ :=
  (unit_of R (principalSqrt_sub_one_mem R (((du ρ g)⁻¹ : R.Rˣ) : R.R))).unit

theorem ps_val {R : CompleteNoetherianLocalAlgebra E} (ρ : Rep 2 R.R) (g : G) : (ps ρ g : R.R) = rt R (((du ρ g)⁻¹ : R.Rˣ) : R.R) := rfl

theorem inv_sub {R : CompleteNoetherianLocalAlgebra E} (u : R.Rˣ) {I : Ideal R.R} (h : (u : R.R) - 1 ∈ I) : ((u⁻¹ : R.Rˣ) : R.R) - 1 ∈ I := by
  have : ((u⁻¹ : R.Rˣ) : R.R) - 1 = -((u : R.R) - 1) * ((u⁻¹ : R.Rˣ) : R.R) := by
    rw [neg_mul, sub_mul, Units.mul_inv]; ring
  rw [this]
  exact Ideal.mul_mem_right _ _ (neg_mem h)

theorem ps_cong (h2 : l ≠ 2) {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep 2 R.R} {g : G} (hm : (du ρ g : R.R) - 1 ∈ maximalIdeal R.R)
    {I : Ideal R.R} (hI : (du ρ g : R.R) - 1 ∈ I) : (ps ρ g : R.R) - 1 ∈ I :=
  rt_sub_one_mem_ideal h2 R (inv_sub _ hm) (inv_sub _ hI)

theorem ps_sq (h2 : l ≠ 2) {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep 2 R.R} {g : G} (hm : (du ρ g : R.R) - 1 ∈ maximalIdeal R.R) :
    (ps ρ g : R.R) * ps ρ g * du ρ g = 1 := by
  rw [ps_val, principalSqrt_mul_self h2 R (inv_sub _ hm), Units.inv_mul]

theorem ps_hom (h2 : l ≠ 2) {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep 2 R.R} {H : Subgroup G} (hρ : IsHom H ρ)
    (hm : ∀ g ∈ H, (du ρ g : R.R) - 1 ∈ maximalIdeal R.R) : IsHom H (ps ρ) := fun a ha b hb => Units.ext (by
  rw [Units.val_mul, ps_val, ps_val, ps_val, isHom_cyclotomicMulDet hρ a ha b hb, mul_inv, Units.val_mul,
    principalSqrt_mul h2 R (inv_sub _ (hm a ha)) (inv_sub _ (hm b hb))])

theorem tw_val {A : Type} [CommRing A] {n : ℕ} (r : Rep n A) (θ : G → Aˣ) (g : G) :
    (TensorProductLifting.tw r θ g).val = ((θ g : Aˣ) : A) • (r g).val := by
  show (TensorProductLifting.dg (fun _ : Fin n => θ) g * r g).val = _
  rw [Units.val_mul, TensorProductLifting.diagonalCharacters_val₂, ← Matrix.smul_one_eq_diagonal, Matrix.smul_mul, Matrix.one_mul]

theorem tw_lift {n : ℕ} {R : CompleteNoetherianLocalAlgebra E} {H : Subgroup G} {ρb : Rep n (kl l)} {ρ : Rep n R.R} {θ : G → R.Rˣ}
    (hρ : IsLift E H ρb (maximalIdeal R.R) ρ) (hθ : IsHom H θ)
    (hc : ∀ N : ℕ, ∃ U ∈ nhds (1 : G), ∀ g ∈ U, g ∈ H → (θ g : R.R) - 1 ∈ maximalIdeal R.R ^ N)
    (hm : ∀ g, (θ g : R.R) - 1 ∈ maximalIdeal R.R) : IsLift E H ρb (maximalIdeal R.R) (TensorProductLifting.tw ρ θ) := by
  refine ⟨fun a ha b hb => Units.ext ?_, fun N => ?_, fun g hg i j => ?_⟩
  · rw [Units.val_mul, tw_val, tw_val, tw_val, hθ a ha b hb, hρ.hom a ha b hb, Units.val_mul, Units.val_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  · obtain ⟨U, hU, h1⟩ := hρ.cont N
    obtain ⟨U', hU', h2⟩ := hc N
    refine ⟨U ∩ U', Filter.inter_mem hU hU', fun g hg hH i j => ?_⟩
    have e : (((TensorProductLifting.tw ρ θ) g).val - 1) i j = (θ g : R.R) * ((ρ g).val - 1) i j + ((θ g : R.R) - 1) * (1 : Matrix (Fin n) (Fin n) R.R) i j := by
      simp only [tw_val, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [e]
    exact add_mem (Ideal.mul_mem_left _ _ (h1 g hg.1 hH i j)) (Ideal.mul_mem_right _ _ (h2 g hg.2 hH))
  · obtain ⟨o, h1, h2⟩ := hρ.red g hg i j
    refine ⟨o, ?_, h2⟩
    have e : ((TensorProductLifting.tw ρ θ) g).val i j - algebraMap _ R.R o = ((θ g : R.R) - 1) * (ρ g).val i j + ((ρ g).val i j - algebraMap _ R.R o) := by
      simp only [tw_val, Matrix.smul_apply, smul_eq_mul]; ring
    rw [e]
    exact add_mem (Ideal.mul_mem_right _ _ (hm g)) h1

theorem eps_cong (R : CompleteNoetherianLocalAlgebra E) (fd : FiniteDimensional ℚ_[l] E) (N : ℕ) : ∃ U ∈ nhds (1 : G), ∀ g ∈ U,
    algebraMap _ R.R (integralCyclotomicChar E g) - 1 ∈ maximalIdeal R.R ^ N := by
  have hpos : 0 < ‖(l : Ql l) ^ N‖ := by
    rw [norm_pos_iff]; exact pow_ne_zero _ norm_natCast_lt_one_and_ne_zero.2
  have hU : (eps l) ⁻¹' Metric.ball 1 ‖(l : Ql l) ^ N‖ ∈ nhds (1 : G) :=
    LocalLiftingRing.B.eps_cont.continuousAt.preimage_mem_nhds (by
      rw [LocalLiftingRing.B.eps_one]; exact Metric.ball_mem_nhds _ hpos)
  refine ⟨_, hU, fun g hg => ?_⟩
  have hn : ‖eps l g - 1‖ < ‖(l : Ql l) ^ N‖ := by simpa [dist_eq_norm] using hg
  set z : Ql l := (eps l g - 1) / (l : Ql l) ^ N with hz
  have hE : z ∈ E := by
    refine div_mem (sub_mem (mem_coefficientRing_iff.1 (integralCyclotomicChar E g).2).1 (one_mem _)) (pow_mem (natCast_mem _ _) _)
  have hl : ‖z‖ ≤ 1 := by
    rw [hz, norm_div]; exact (div_lt_one hpos).2 hn |>.le
  have hO : z ∈ OE E := mem_coefficientRing_iff.2 ⟨hE, hl⟩
  have e : algebraMap _ R.R (integralCyclotomicChar E g) - 1 = (l : R.R) ^ N * algebraMap _ R.R (⟨z, hO⟩ : OE E) := by
    have : integralCyclotomicChar E g = 1 + (l : OE E) ^ N * ⟨z, hO⟩ := Subtype.ext (by
      show eps l g = 1 + (l : Ql l) ^ N * z
      rw [hz]; field_simp [norm_natCast_lt_one_and_ne_zero.2]; ring)
    rw [this]; simp
  rw [e]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (l_mem R) N)

end TotallyRealModularity.OrdinaryLocalFamily
end
end
section
open scoped Matrix Pointwise Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing NumberField
open PolarisedDeformation (integralCyclotomicChar V van IsGeometricallyIrreducibleSet quotientKrullDim Pt)
noncomputable section
namespace TotallyRealModularity.OrdinaryLocalFamily
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem du_sub_one_mem_maximalIdeal {R : CompleteNoetherianLocalAlgebra E} {H : Subgroup G} {ρb : Rep 2 (kl l)} {ρ : Rep 2 R.R}
    (hρ : IsLift E H ρb (maximalIdeal R.R) ρ) (hres : ∀ g ∈ H, rs E (integralCyclotomicChar E g) * (ρb g).val.det = 1) :
    ∀ g ∈ H, (du ρ g : R.R) - 1 ∈ maximalIdeal R.R := fun g hg => by
  have h1 : (rr R).mapMatrix (ρ g).val = (ρb g).val := by
    ext i j
    obtain ⟨o, a, b⟩ := hρ.red g hg i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, ← b]
    exact (residueMap_eq_iff_sub_mem_maximalIdeal R).2 a
  rw [← ker_residueMap, RingHom.mem_ker, map_sub, coe_cyclotomicMulDet, map_mul, residueMap_algebraMap₃, RingHom.map_det, h1, hres g hg, map_one, sub_self]

theorem cyclotomicMulDet_sub_one_mem_pow_near_one (fd : FiniteDimensional ℚ_[l] E) {R : CompleteNoetherianLocalAlgebra E} {H : Subgroup G} {ρ : Rep 2 R.R}
    (hc : Cont H (maximalIdeal R.R) ρ) (N : ℕ) : ∃ U ∈ nhds (1 : G), ∀ g ∈ U, g ∈ H →
      (du ρ g : R.R) - 1 ∈ maximalIdeal R.R ^ N := by
  obtain ⟨U, hU, h1⟩ := hc N
  obtain ⟨U', hU', h2⟩ := eps_cong R fd N
  refine ⟨U ∩ U', Filter.inter_mem hU hU', fun g hg hH => ?_⟩
  have e := h1 g hg.1 hH
  have hdet : (ρ g).val.det - 1 ∈ maximalIdeal R.R ^ N := by
    have a := e 0 0
    have b := e 0 1
    have c := e 1 0
    have d := e 1 1
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
      Matrix.one_apply_ne, sub_zero] at a b c d
    rw [Matrix.det_fin_two]
    have : (ρ g).val 0 0 * (ρ g).val 1 1 - (ρ g).val 0 1 * (ρ g).val 1 0 - 1 =
      ((ρ g).val 0 0 - 1) * (ρ g).val 1 1 + ((ρ g).val 1 1 - 1) - (ρ g).val 0 1 * (ρ g).val 1 0 := by ring
    rw [this]
    exact sub_mem (add_mem (Ideal.mul_mem_right _ _ a) d) (Ideal.mul_mem_right _ _ b)
  have : (du ρ g : R.R) - 1 = (algebraMap _ R.R (integralCyclotomicChar E g) - 1) * (ρ g).val.det + ((ρ g).val.det - 1) := by
    rw [coe_cyclotomicMulDet]; ring
  rw [this]
  exact add_mem (Ideal.mul_mem_right _ _ (h2 g hg.2)) hdet

theorem mem_of_all {R : CompleteNoetherianLocalAlgebra E} {J : Ideal R.R} (hJ : J ≤ maximalIdeal R.R) {r : R.R}
    (h : ∀ N : ℕ, r ∈ J ⊔ maximalIdeal R.R ^ N) : r ∈ J := by
  have := (quotientCompleteLocal R J hJ).complete.toIsHausdorff
  have e : Ideal.Quotient.mk J r = 0 := by
    refine IsHausdorff.haus this (Ideal.Quotient.mk J r : (quotientCompleteLocal R J hJ).R) fun N => SModEq.zero.2 ?_
    rw [smul_eq_mul, Ideal.mul_top, quot_max]
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (h N)
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_add]
    have h3 := Ideal.mem_map_of_mem (Ideal.Quotient.mk J) hb
    rw [Ideal.map_pow] at h3
    exact h3
  exact Ideal.Quotient.eq_zero_iff_mem.1 e

theorem one_mul_mem {A : Type} [CommRing A] {I : Ideal A} {x y : A} (hx : x - 1 ∈ I) (hy : y - 1 ∈ I) : x * y - 1 ∈ I := by
  have := add_mem (Ideal.mul_mem_right y _ hx) hy
  convert this using 1; ring

theorem one_pow_mem {A : Type} [CommRing A] {I : Ideal A} {x : A} (hx : x - 1 ∈ I) (a : ℕ) : x ^ a - 1 ∈ I := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ]; exact one_mul_mem ih hx

theorem hom_pow {M : Type} [Monoid M] {H : Subgroup G} {f : G → M} (hf : IsHom H f) (h1 : f 1 = 1) {φ : G} (hφ : φ ∈ H) (a : ℕ) :
    f (φ ^ a) = f φ ^ a := by
  induction a with
  | zero => simp [h1]
  | succ a ih => rw [pow_succ, pow_succ, hf _ (H.pow_mem hφ a) _ hφ, ih]

theorem triv_lift (R : CompleteNoetherianLocalAlgebra E) (H : Subgroup G) :
    IsLift E H (fun _ => 1 : Rep 1 (kl l)) (maximalIdeal R.R) (fun _ => 1 : Rep 1 R.R) := by
  refine ⟨fun _ _ _ _ => (mul_one _).symm, fun N => ⟨Set.univ, Filter.univ_mem, fun g _ _ i j => by simp⟩,
    fun g _ i j => ⟨1, by
      rw [Subsingleton.elim i j]; simp, by
      rw [Subsingleton.elim i j]; simp⟩⟩

theorem pt_char (fd : FiniteDimensional ℚ_[l] E) {R : CompleteNoetherianLocalAlgebra E} {H : Subgroup G} (y : Pt R) {θ : G → R.Rˣ} (hθ : IsHom H θ)
    (hc : ∀ N : ℕ, ∃ U ∈ nhds (1 : G), ∀ g ∈ U, g ∈ H → (θ g : R.R) - 1 ∈ maximalIdeal R.R ^ N)
    (hm : ∀ g, (θ g : R.R) - 1 ∈ maximalIdeal R.R) :
    ∃ ψ : G → (Ol l)ˣ, IsRep H (PolarisedDeformation.c1 ψ) ∧ ∀ g ∈ H, ((ψ g : Ol l) : Ql l) = y (θ g) := by
  have hl := tw_lift (triv_lift R H) hθ hc hm
  obtain ⟨⟨σ, hσ⟩, h2⟩ := (ptInt l E R y fd).2.2 1 H _ _ hl
  have hr := (h2 σ hσ).1
  let ψ : G → (Ol l)ˣ := fun g => Matrix.GeneralLinearGroup.det (σ g)
  have e : PolarisedDeformation.c1 ψ = σ := by
    funext g
    refine Units.ext ?_
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, TensorProductLifting.diagonalCharacters_val₂]
    simp [ψ, Matrix.det_unique]
  refine ⟨ψ, e ▸ hr, fun g hg => ?_⟩
  have h3 := congrArg (fun u : GL (Fin 1) (Ql l) => u.val 0 0) (hσ g hg)
  simp only [push_val] at h3
  have h4 : (gen σ g).val 0 0 = (((σ g).val 0 0 : Ol l) : Ql l) := rfl
  rw [h4, tw_val] at h3
  simp only [Matrix.smul_apply, Units.val_one, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h3
  simp only [ψ, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_unique, Fin.default_eq_zero]
  exact h3.symm

theorem pull_bar {R : CompleteNoetherianLocalAlgebra E} (f : R.R →+* R.R) (c : Ql l ⊗[OE E] R.R) :
    ∃ c' : Ql l ⊗[OE E] R.R, ∀ (z y : Pt R), (∀ r, y r = z (f r)) → bar z c' = bar y c := by
  induction c using TensorProduct.induction_on with
  | zero => exact ⟨0, fun _ _ _ => by simp⟩
  | tmul a r => exact ⟨a ⊗ₜ f r, fun z y h => by simp [bar, h]⟩
  | add a b ha hb =>
    obtain ⟨a', ha⟩ := ha
    obtain ⟨b', hb⟩ := hb
    exact ⟨a' + b', fun z y h => by rw [map_add, map_add, ha z y h, hb z y h]⟩

theorem gIrr_image {R : CompleteNoetherianLocalAlgebra E} {Z : Set (Pt R)} (hZ : IsGeometricallyIrreducibleSet R Z) (τ : R.R →ₐ[OE E] R.R) :
    IsGeometricallyIrreducibleSet R ((fun y : Pt R => y.comp τ) '' Z) := by
  obtain ⟨y0, hy0⟩ := hZ.1
  refine ⟨⟨_, y0, hy0, rfl⟩, fun c d hcd => ?_⟩
  obtain ⟨c', hc⟩ := pull_bar (τ : R.R →+* R.R) c
  obtain ⟨d', hd⟩ := pull_bar (τ : R.R →+* R.R) d
  have key := hZ.2 c' d' fun z hz => by
    rw [hc z (z.comp τ) fun _ => rfl, hd z (z.comp τ) fun _ => rfl]
    exact hcd _ ⟨z, hz, rfl⟩
  refine key.imp ?_ ?_
  · rintro k _ ⟨z, hz, rfl⟩
    rw [← hc z (z.comp τ) fun _ => rfl]; exact k z hz
  · rintro k _ ⟨z, hz, rfl⟩
    rw [← hd z (z.comp τ) fun _ => rfl]; exact k z hz

theorem du_sub_one_mem_dI {H : Subgroup G} {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep 2 R.R} {g : G} (hg : g ∈ H) :
    (du ρ g : R.R) - 1 ∈ KhareWintenbergerLifts.dI H R ρ := Ideal.subset_span ⟨g, hg, rfl⟩

theorem van_le_max {R : CompleteNoetherianLocalAlgebra E} {Z : Set (Pt R)} (hZ : Z.Nonempty) : van R Z ≤ maximalIdeal R.R := by
  obtain ⟨y, hy⟩ := hZ
  refine le_maximalIdeal fun h => ?_
  have : (1 : R.R) ∈ van R Z := h ▸ Submodule.mem_top
  have h1 := (Ideal.mem_iInf.1 (Ideal.mem_iInf.1 this y) hy)
  simp [RingHom.mem_ker] at h1

theorem mem_van {R : CompleteNoetherianLocalAlgebra E} {Z : Set (Pt R)} {r : R.R} : r ∈ van R Z ↔ ∀ y ∈ Z, y r = 0 := by
  simp [van, Ideal.mem_iInf, RingHom.mem_ker]

end TotallyRealModularity.OrdinaryLocalFamily
end
end
section
open scoped Matrix Pointwise Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing NumberField
open PolarisedDeformation (integralCyclotomicChar V van IsGeometricallyIrreducibleSet quotientKrullDim Pt)
noncomputable section
namespace TotallyRealModularity.OrdinaryLocalFamily

theorem retr : KhareWintenbergerLifts.T.Retr := by
  intro l _ E F P ρb R ρ Z e h2 fdF hP fd hU hres hZ hk hI
  have hF : NumberField F := { to_charZero := inferInstance, to_finiteDimensional := fdF }
  have hL := hU.1
  have hdm := du_sub_one_mem_maximalIdeal hL hres
  have hdc := cyclotomicMulDet_sub_one_mem_pow_near_one fd hL.cont
  have hpm : ∀ g, (ps ρ g : R.R) - 1 ∈ maximalIdeal R.R := fun g => principalSqrt_sub_one_mem R _
  have hph : IsHom (loc F P) (ps ρ) := ps_hom h2 hL.hom hdm
  have hp1 : ps ρ 1 = 1 := by
    have := hph 1 (loc F P).one_mem 1 (loc F P).one_mem
    rw [mul_one] at this
    exact left_eq_mul.1 this
  have hpc : ∀ N : ℕ, ∃ U ∈ nhds (1 : G), ∀ g ∈ U, g ∈ loc F P → (ps ρ g : R.R) - 1 ∈ maximalIdeal R.R ^ N := fun N => by
    obtain ⟨U, hU, h⟩ := hdc N
    exact ⟨U, hU, fun g hg hgH => ps_cong h2 (hdm g hgH) (h g hg hgH)⟩
  obtain ⟨τ, hτ, -⟩ := hU.2 R (TensorProductLifting.tw ρ (ps ρ)) (tw_lift hL hph hpc hpm)
  have hτm : ∀ g ∈ loc F P, ∀ i j, τ ((ρ g).val i j) = (ps ρ g : R.R) * (ρ g).val i j := fun g hg i j => by
    have h1 := congrArg (fun u : GL (Fin 2) R.R => u.val i j) (hτ g hg)
    simp only [push_val, tw_val, Matrix.smul_apply, smul_eq_mul] at h1
    exact h1
  have := hP
  obtain ⟨φ, hφ⟩ := exists_frob F P
  have hφH : φ ∈ loc F P := LocalLiftingRing.B.frob_loc fdF hP hφ
  have hJ : van R Z ⊔ Ideal.span (Set.range fun _ : Unit => (ps ρ φ : R.R) - 1) ≤ maximalIdeal R.R :=
    sup_le (van_le_max hZ.1) (Ideal.span_le.2 (by rintro _ ⟨_, rfl⟩; exact hpm φ))
  set J := van R Z ⊔ Ideal.span (Set.range fun _ : Unit => (ps ρ φ : R.R) - 1) with hJd
  have hIH : ∀ σ ∈ Ine P ⊓ Gal F, σ ∈ loc F P := fun σ hσ => ⟨Ideal.inertia_le_stabilizer P hσ.1, hσ.2⟩
  have hine : ∀ σ ∈ Ine P ⊓ Gal F, (ps ρ σ : R.R) - 1 ∈ van R Z := fun σ hσ =>
    ps_cong h2 (hdm σ (hIH σ hσ)) (hI (du_sub_one_mem_dI hσ))
  have hpJ : ∀ g ∈ loc F P, (ps ρ g : R.R) - 1 ∈ J := fun g hg => mem_of_all hJ fun N => by
    obtain ⟨U, hU, h⟩ := hpc N
    obtain ⟨K, fK, hK⟩ := nhds_Gal hU
    obtain ⟨a, σ, u, hσ, hu, huK, rfl⟩ := (LocalLiftingRing.unr F P φ fdF hP hφ).1 K fK g hg
    have hσH := hIH σ hσ
    have h1 : (ps ρ σ : R.R) - 1 ∈ J ⊔ maximalIdeal R.R ^ N := Ideal.mem_sup_left (Ideal.mem_sup_left (hine σ hσ))
    have h3 : (ps ρ φ : R.R) - 1 ∈ J ⊔ maximalIdeal R.R ^ N :=
      Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span ⟨(), rfl⟩))
    have h4 : (ps ρ u : R.R) - 1 ∈ J ⊔ maximalIdeal R.R ^ N := Ideal.mem_sup_right (h u (hK huK) hu)
    rw [hph _ ((loc F P).mul_mem hσH ((loc F P).pow_mem hφH a)) _ hu, hph _ hσH _ ((loc F P).pow_mem hφH a),
      hom_pow hph hp1 hφH a, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val]
    exact one_mul_mem (one_mul_mem h1 (one_pow_mem h3 a)) h4
  let π : R.R →ₐ[OE E] (quotientCompleteLocal R J hJ).R := Ideal.Quotient.mkₐ (OE E) J
  have hπ : ∀ g ∈ loc F P, π (ps ρ g : R.R) = 1 := fun g hg => by
    have : π ((ps ρ g : R.R) - 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (hpJ g hg)
    rwa [map_sub, map_one, sub_eq_zero] at this
  have hu := (hU.2 (quotientCompleteLocal R J hJ) (push (π : R.R →+* _) ρ) (lift_push (𝔠 := maximalIdeal (quotientCompleteLocal R J hJ).R) hU.1 π fun r hr => map_max π hr)).unique
    (y₁ := π.comp τ) (y₂ := π) (fun g hg => Units.ext (by
      ext i j
      simp only [push_val]
      show π (τ _) = _
      rw [hτm g hg, map_mul, hπ g hg, one_mul]; rfl)) (fun _ _ => rfl)
  have hker : ∀ x, τ x - x ∈ J := fun x => Ideal.Quotient.eq.1 (DFunLike.congr_fun hu x)
  have hvan : van R ((fun y : Pt R => y.comp τ) '' Z) ≤ J := fun x hx => by
    have h1 : τ x ∈ van R Z := mem_van.2 fun y hy => mem_van.1 hx _ ⟨y, hy, rfl⟩
    have h5 : τ x - (τ x - x) = x := by ring
    rw [← h5]
    exact sub_mem (Ideal.mem_sup_left h1 : τ x ∈ J) (hker x)
  refine ⟨_, gIrr_image hZ τ, ?_, ?_, ?_⟩
  · have h3 := PolarisedDeformation.ca1.kd_le_kd_sup_span_add_card (I := van R Z) (fun _ : Unit => (ps ρ φ : R.R) - 1) (fun _ => hpm φ)
    obtain ⟨n, hn⟩ := PolarisedDeformation.ca1.exists_nat_eq_kd_of_ne_top (A := R) (I := J) (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top hJ)
    rw [← hJd, hn] at h3
    refine le_trans ?_ (PolarisedDeformation.ca1.quotientKrullDim_antitone hvan)
    rw [hn]
    have h4 : ((e + 2 : ℕ) : WithBot ℕ∞) ≤ ((n + 1 : ℕ) : WithBot ℕ∞) := by
      simpa using hk.trans h3
    have h5 : e + 2 ≤ n + 1 := by exact_mod_cast h4
    exact_mod_cast (by omega : e + 1 ≤ n)
  · refine Ideal.span_le.2 ?_
    rintro _ ⟨g, hg, rfl⟩
    refine mem_van.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    have h1 : (ρ g).val.map τ = (ps ρ g : R.R) • (ρ g).val := by
      ext i j; exact hτm g hg i j
    have h3 : τ (ρ g).val.det = ((ρ g).val.map τ).det := (τ : R.R →+* R.R).map_det _
    have h4 : τ (algebraMap _ R.R (integralCyclotomicChar E g) * (ρ g).val.det - 1) = 0 := by
      rw [map_sub, map_mul, AlgHom.commutes, map_one, h3, h1, Matrix.det_smul, Fintype.card_fin, pow_two, sub_eq_zero]
      have := ps_sq h2 (hdm g hg)
      rw [coe_cyclotomicMulDet] at this
      linear_combination this
    show y (τ _) = 0
    rw [h4, map_zero]
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨ψ, hψ, hv⟩ := pt_char fd y hph hpc hpm
    refine ⟨y, hy, ψ, hψ, fun g hg => Units.ext (Subtype.ext ?_), fun g hg => ?_⟩
    · have h1 := mem_van.1 (hine g hg) y hy
      rw [map_sub, map_one, sub_eq_zero] at h1
      rw [hv g (hIH g hg), h1]; rfl
    · ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
      show y (τ _) = _
      rw [hτm g hg, map_mul, hv g hg]

end TotallyRealModularity.OrdinaryLocalFamily
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
noncomputable section
namespace TotallyRealModularity.KhareWintenbergerLifts.T
def MinEx : Prop := ∀ (l n e : ℕ) [Fact l.Prime] (E : Cf l) (k : Fld) (P : Ideal Zb) (ρb : Rep n (kl l)) (A : CompleteNoetherianLocalAlgebra E),
  TameTaylorWilesSystems.Away l k P → FiniteDimensional ℚ_[l] E → ¬ l ∣ e → Over E (loc k P) ρb → (∀ g ∈ Ine P ⊓ Gal k, ρb g ^ e = 1) →
  ∃ σ : Rep n A.R, IsLift E (loc k P) ρb (maximalIdeal A.R) σ ∧ ∀ g ∈ Ine P ⊓ Gal k, σ g ^ e = 1
def LocAOf' : Prop := TameTaylorWilesSystems.T.KhareWintenbergerFiniteInertiaFamily → MinEx → Retr → PrimeToLInertiaFamily
end TotallyRealModularity.KhareWintenbergerLifts.T
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.B TameTaylorWilesSystems.TameRingComponents IsLocalRing
open EllipticTateModule (IsOpenKernelHom)
noncomputable section
namespace TotallyRealModularity.Kb
section
variable {A B : Type} [CommRing A] [CommRing B]
def Up (a d : Aˣ) (b : A) : GL (Fin 2) A :=
  ⟨!![a, b; 0, d], !![(a⁻¹ : Aˣ), -((a⁻¹ : Aˣ) * b * (d⁻¹ : Aˣ)); 0, (d⁻¹ : Aˣ)],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ← mul_assoc],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_assoc]⟩
@[simp] lemma Up_val (a d : Aˣ) (b : A) : (Up a d b).val = !![(a : A), b; 0, (d : A)] := rfl
lemma Up_mul (a d a' d' : Aˣ) (b b' : A) :
    Up a d b * Up a' d' b' = Up (a * a') (d * d') (a * b' + b * d') := Units.ext (by simp)
lemma Up_one : Up (1 : Aˣ) 1 0 = 1 := Units.ext (by simp [Matrix.one_fin_two])
lemma U_pow (x : A) (n : ℕ) : Up 1 1 x ^ n = Up 1 1 (n * x) := by
  induction n with
  | zero => simp [Up_one]
  | succ n ih => rw [pow_succ, ih, Up_mul]; congr 1 <;> simp; ring
lemma U_div (x y : A) : Up 1 1 x * (Up 1 1 y)⁻¹ = Up 1 1 (x - y) := by
  rw [mul_inv_eq_iff_eq_mul, Up_mul]; simp
lemma upperTriangular_conj_scalarUnipotent {g : GL (Fin 2) A} (h : g.val 1 0 = 0) {d : Aˣ} {x y : A} (e : g.val 0 0 * x = y * g.val 1 1) :
    g * Up d d x * g⁻¹ = Up d d y := by
  rw [mul_inv_eq_iff_eq_mul]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h, e] <;> ring
lemma conj_unipotent_val_of_det_eq_one {h : GL (Fin 2) A} (d : h.val.det = 1) (k : A) : (h * Up 1 1 k * h⁻¹).val =
    !![1 - k * h.val 0 0 * h.val 1 0, k * h.val 0 0 ^ 2; -(k * h.val 1 0 ^ 2), 1 + k * h.val 0 0 * h.val 1 0] := by
  rw [Units.val_mul, Units.mul_inv_eq_iff_eq_mul]
  rw [Matrix.det_fin_two] at d
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ring
  · linear_combination (-k * h.val 0 0) * d
  · ring
  · linear_combination (-k * h.val 1 0) * d
end
variable {l : ℕ} [Fact l.Prime]

lemma eq_zero_of_unipotent_pow_eq_one {p j : ℕ} (c : l.Coprime p) {x : ZMod l} (h : Up 1 1 x ^ p ^ j = 1) : x = 0 := by
  rw [U_pow] at h
  have := congrArg (fun u => u.val 0 1) h
  have p0 : (p : ZMod l) ≠ 0 := fun e =>
    (Fact.out : l.Prime).coprime_iff_not_dvd.1 c ((ZMod.natCast_eq_zero_iff _ _).1 e)
  simpa [p0] using this
lemma nz (hl : 5 ≤ l) {n : ℕ} (a : 0 < n) (b : n < 5) : (n : ZMod l) ≠ 0 := fun e =>
  absurd (Nat.le_of_dvd a ((ZMod.natCast_eq_zero_iff _ _).1 e)) (by omega)

lemma grp (hl : 5 ≤ l) {p : ℕ} (c : l.Coprime p) (H : Subgroup (GL (Fin 2) (ZMod l)))
    (det : ∀ h ∈ H, h.val.det = 1) (com : ∀ g ∈ H, ∀ h ∈ H, ∃ j, (g * h * g⁻¹ * h⁻¹) ^ p ^ j = 1)
    {b : ZMod l} (b0 : b ≠ 0) (hb : Up 1 1 b ∈ H) : ∀ h ∈ H, h.val 1 0 = 0 ∧ h.val 0 0 ^ 2 = 1 := by
  have all : ∀ x, Up 1 1 x ∈ H := fun x => by
    simpa [U_pow, b0] using pow_mem hb (x / b).val
  have A : ∀ h ∈ H, h.val 1 0 = 0 → h.val 0 0 ^ 2 = 1 := fun h m z => by
    obtain ⟨j, hj⟩ := com h m _ (all 1)
    have d := det h m
    rw [Matrix.det_fin_two, z] at d
    rw [upperTriangular_conj_scalarUnipotent z (y := h.val 0 0 ^ 2) (by linear_combination (-h.val 0 0) * d), U_div] at hj
    exact sub_eq_zero.1 (eq_zero_of_unipotent_pow_eq_one c hj)
  refine fun h m => (and_iff_left_of_imp (A h m)).2 (by_contra fun z => ?_)
  have t : (2 : ZMod l) ≠ 0 := by exact_mod_cast nz hl (n := 2) (by omega) (by omega)
  have cj := fun k => mul_mem (mul_mem m (all k)) (inv_mem m)
  have := A _ (mul_mem (mul_mem (cj (-2⁻¹)) (all (-(h.val 1 0 ^ 2)⁻¹))) (cj 1))
  rw [Units.val_mul, Units.val_mul, conj_unipotent_val_of_det_eq_one (det h m), conj_unipotent_val_of_det_eq_one (det h m)] at this
  simp only [Up_val, Matrix.mul_fin_two] at this
  have := this (by simp; field_simp; ring)
  refine nz hl (n := 3) (by omega) (by omega) ?_
  have e : ∀ x : ZMod l, x ^ 2 = 1 → x = 2 → ((3 : ℕ) : ZMod l) = 0 := by
    rintro _ e rfl; push_cast; linear_combination e
  exact e _ this (by simp; field_simp; ring)

lemma unip {u : GL (Fin 2) (ZMod l)} (h : u ^ l = 1) (h1 : u ≠ 1) :
    ∃ (X : GL (Fin 2) (ZMod l)) (b : ZMod l), b ≠ 0 ∧ X * u * X⁻¹ = Up 1 1 b := by
  have nil : IsNilpotent (u.val - 1) := ⟨l, by
    rw [sub_pow_char_of_commute _ (Commute.one_right _), one_pow, ← Units.val_pow_eq_pow_val, h]; simp⟩
  have tr := (Matrix.isNilpotent_trace_of_isNilpotent nil).eq_zero
  have dt : (u.val - 1).det = 0 := by
    obtain ⟨k, hk⟩ := nil
    have := congrArg Matrix.det hk
    rw [Matrix.det_pow, Matrix.det_zero] at this
    exact eq_zero_of_pow_eq_zero this
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.sub_apply, Matrix.one_apply] at tr dt
  simp at tr dt
  by_cases c : u.val 1 0 = 0
  · have a : u.val 0 0 = 1 := by
      have : (u.val 0 0 - 1) ^ 2 = 0 := by rw [c] at dt; linear_combination (u.val 0 0 - 1) * tr - dt
      exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero this)
    have d : u.val 1 1 = 1 := by rw [a] at tr; linear_combination tr
    have e : u = Up 1 1 (u.val 0 1) := by ext i j; fin_cases i <;> fin_cases j <;> simp [a, c, d]
    exact ⟨1, u.val 0 1, fun z => h1 (by rw [e, z, Up_one]), by simpa using e⟩
  · let Y := Matrix.GeneralLinearGroup.mkOfDetNeZero !![u.val 0 0 - 1, 1; u.val 1 0, 0] (by simpa using c)
    refine ⟨Y⁻¹, 1, one_ne_zero, ?_⟩
    rw [inv_inv, mul_assoc, inv_mul_eq_iff_eq_mul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Y, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination (u.val 0 0 - 1) * tr - dt
    · linear_combination (u.val 1 0) * tr

variable {F : Fld} {P : Ideal Zb} {s : Rep 2 (ZMod l)} {φ : G}
lemma eb_eq_toZMod_epsH (g : G) : eb l g = PadicInt.toZMod (WeilDeligneTheory.padicCyclotomicCharacter₃ l g).val := rfl
lemma eb_eq_one_of_Away_of_mem_Ine (K : TameTaylorWilesSystems.Away l F P) {g : G} (h : g ∈ Ine P ⊓ Gal F) : eb l g = 1 := by
  have := K.2.1; rw [eb_eq_toZMod_epsH, WeilDeligneTheory.epsH_eq_one_of_mem_inertia K.2.2 h.1]; simp
lemma smooth_of_openKernel {Q : Type} [Monoid Q] {f : G → Q} {H : Subgroup G} (h : IsOpenKernelHom H f) : Sm H f :=
  h.2.imp fun _ h => ⟨h.1, fun g a b => h.2 g ⟨a, b⟩⟩

lemma core (hl : 5 ≤ l) (K : TameTaylorWilesSystems.Away l F P) (hs : IsOpenKernelHom (loc F P) s)
    (d : ∀ g ∈ loc F P, eb l g * (s g).val.det = 1) {τ : G} (hτ : τ ∈ Ine P ⊓ Gal F) {b : ZMod l}
    (b0 : b ≠ 0) (hb : s τ = Up 1 1 b) : ∃ δ : G → ℤˣ, IsOpenKernelHom (loc F P) δ ∧ ∀ g ∈ loc F P,
      (s g).val 1 0 = 0 ∧ (s g).val 0 0 = ((δ g : ℤ) : ZMod l) := by
  have := K.2.1
  have := K.1
  classical
  obtain ⟨p, hp, hpP⟩ := exists_prime_under P
  obtain ⟨h, N, fN, hN⟩ := id hs
  have rel : ∀ g ∈ loc F P, ∀ a : ℕ, (∀ x : Zb, g • x - x ^ a ∈ P) → ∀ σ ∈ Ine P ⊓ Gal F,
      ∃ j, (s g * s σ * (s g)⁻¹ * (s σ ^ a)⁻¹) ^ p ^ j = 1 := fun g hg a ha σ hσ => by
    obtain ⟨j, hj⟩ := (tm p P N hp K.2.1 hpP fN).1 g a hg.1 ha σ hσ.1
    have m0 := ile hσ
    have m1 := mul_mem (mul_mem hg m0) (inv_mem hg)
    have m2 := inv_mem (pow_mem m0 a)
    have := hN _ ⟨pow_mem (mul_mem m1 m2) _, hj⟩
    rw [h.pow (mul_mem m1 m2), h _ m1 _ m2, AutomorphyLiftingStatement.IsHom.inv h (pow_mem m0 a), h.pow m0,
      h _ (mul_mem hg m0) _ (inv_mem hg), h _ hg _ m0, AutomorphyLiftingStatement.IsHom.inv h hg] at this
    exact ⟨j, this⟩
  let H : Subgroup (GL (Fin 2) (ZMod l)) :=
    { carrier := s '' (Ine P ⊓ Gal F : Subgroup G)
      mul_mem' := by rintro _ _ ⟨a, x, rfl⟩ ⟨b, y, rfl⟩; exact ⟨_, mul_mem x y, h _ (ile x) _ (ile y)⟩
      one_mem' := ⟨1, one_mem _, AutomorphyLiftingStatement.IsHom.one h⟩
      inv_mem' := by rintro _ ⟨a, x, rfl⟩; exact ⟨_, inv_mem x, AutomorphyLiftingStatement.IsHom.inv h (ile x)⟩ }
  have c := cop_l K.2.2 hp hpP
  have G1 := grp hl c H (by rintro _ ⟨a, x, rfl⟩; simpa [eb_eq_one_of_Away_of_mem_Ine K x] using d a (ile x))
    (by rintro _ ⟨a, x, rfl⟩ _ ⟨b, y, rfl⟩
        simpa using rel a (ile x) 1 (fun z => by simpa using x.1 z) b y) b0 ⟨τ, hτ, hb⟩
  have tri : ∀ g ∈ loc F P, (s g).val 1 0 = 0 := fun g hg => by
    have := (G1 _ ⟨_, cI hg hτ, rfl⟩).1
    rw [h _ (mul_mem hg (ile hτ)) _ (inv_mem hg), h _ hg _ (ile hτ), AutomorphyLiftingStatement.IsHom.inv h hg, hb] at this
    have e := congrArg (fun u => u.val 1 1) (inv_mul_cancel_right (s g * Up 1 1 b) (s g))
    have e' := congrArg (fun u => u.val 1 0) (inv_mul_cancel_right (s g * Up 1 1 b) (s g))
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, this] at e e'
    simp [Matrix.mul_apply, Fin.sum_univ_two] at e e'
    by_contra z
    rw [mul_left_eq_self₀, or_iff_left z] at e'
    simp [e', z, b0] at e
  have d' : ∀ g ∈ loc F P, eb l g * ((s g).val 0 0 * (s g).val 1 1) = 1 := fun g hg => by
    simpa [Matrix.det_fin_two, tri g hg] using d g hg
  have m : IsHom (loc F P) fun g => (s g).val 0 0 := fun x hx y hy => by
    simp [h x hx y hy, Matrix.mul_apply, Fin.sum_univ_two, tri y hy]
  have n0 : ∀ g ∈ loc F P, (s g).val 0 0 ≠ 0 := fun g hg z => by simpa [z] using d' g hg
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob F P
  have f1 := B.frob_loc K.1 K.2.1 hφ
  have sq : ∀ g ∈ loc F P, (s g).val 0 0 ^ 2 = 1 := by
    let f : G → (ZMod l)ˣ := fun g => if z : g ∈ loc F P then Units.mk0 _ (n0 g z) ^ 2 else 1
    have := det_eq K.1 K.2.1 hφ (f := f) (f' := fun _ => 1)
      (fun x hx y hy => Units.ext (by simp [f, hx, hy, mul_mem hx hy, m x hx y hy, mul_pow]))
      (fun _ _ _ _ => by simp) ⟨N, fN, fun g a b => Units.ext (by simp [f, a, hN g ⟨a, b⟩])⟩
      ⟨N, fN, fun _ _ _ => rfl⟩ (Units.ext ?_)
      (fun σ a => Units.ext (by simpa [f, ile a] using (G1 _ ⟨σ, a, rfl⟩).2))
    · intro g hg; simpa [f, hg] using congrArg Units.val (this g hg)
    · obtain ⟨j, hj⟩ := rel φ f1 _ hφ.2 τ hτ
      rw [hb, upperTriangular_conj_scalarUnipotent (tri φ f1) (y := eb l φ * (s φ).val 0 0 ^ 2 * b)
        (by linear_combination (-(s φ).val 0 0 * b) * d' φ f1), U_pow, U_div] at hj
      have e := eq_zero_of_unipotent_pow_eq_one c hj
      have e2 : eb l φ ≠ 0 := fun z => by simpa [z] using d' φ f1
      have e3 : eb l φ = (GaloisComparison.qq F P : ZMod l) := by rw [eb_eq_toZMod_epsH, WeilDeligneTheory.padicCyclotomicCharacter_frobenius₂ K.2.2 hφ]; simp
      have e4 : eb l φ * b * ((s φ).val 0 0 ^ 2 - 1) = 0 := by
        rw [← e, e3, GaloisComparison.qq]; ring
      simpa [f, f1, e2, b0, sub_eq_zero] using e4
  have t : (-1 : ZMod l) ≠ 1 := fun e => nz hl (n := 2) (by omega) (by omega)
    (by push_cast; linear_combination -e)
  refine ⟨fun g => if (s g).val 0 0 = 1 then 1 else -1, ⟨fun x hx y hy => ?_, N, fN, fun g hg => by
    simp [hN g hg]⟩, fun g hg => ⟨tri g hg, ?_⟩⟩
  · have := m x hx y hy
    rcases sq_eq_one_iff.1 (sq x hx) with a | a <;>
      rcases sq_eq_one_iff.1 (sq y hy) with b | b <;> simp_all
  · rcases sq_eq_one_iff.1 (sq g hg) with a | a <;> simp [a, t]

theorem localResidualDichotomy_holds : KhareWintenbergerLifts.T.LocalResidualDichotomy := by
  intro l _ F P s hl K hs d
  classical
  by_cases c : ∀ g ∈ Ine P ⊓ Gal F, ¬ l ∣ orderOf (s g)
  · refine .inl ⟨∏ x : GL (Fin 2) (ZMod l) with ¬ l ∣ orderOf x, orderOf x, ?_, fun g hg => ?_⟩
    · rw [(Fact.out : l.Prime).prime.dvd_finsetProd_iff]; simp
    · exact orderOf_dvd_iff_pow_eq_one.1 (Finset.dvd_prod_of_mem _ (by simpa using c g hg))
  push Not at c
  obtain ⟨g, hg, n, hn⟩ := c
  have o0 := (orderOf_pos (s g)).ne'
  have n0 : n ≠ 0 := by rintro rfl; simp at hn; exact o0 (by simpa using hn)
  obtain ⟨X, b, b0, hb⟩ := unip (u := s g ^ n) (by rw [← pow_mul, mul_comm, ← hn, pow_orderOf_eq_one])
    (pow_ne_one_of_lt_orderOf n0 (by rw [hn]; nlinarith [Nat.pos_of_ne_zero n0]))
  rw [← hs.1.pow (ile hg)] at hb
  obtain ⟨δ, a, e⟩ := core (s := cj X s) hl K ⟨fun x hx y hy => by simp [cj, hs.1 x hx y hy, mul_assoc],
    hs.2.imp fun _ h => ⟨h.1, fun g hg => by simp [cj, h.2 g hg]⟩⟩
    (fun g hg => by rw [← d g hg]; congr 1; exact Matrix.det_units_conj X _) (pow_mem hg n) b0 hb
  exact .inr ⟨X, δ, a, e, _, pow_mem hg n, by rw [hb]; simpa using b0⟩
end TotallyRealModularity.Kb
end
end
section
open scoped Matrix Pointwise Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing NumberField
open PolarisedDeformation (integralCyclotomicChar V van IsGeometricallyIrreducibleSet quotientKrullDim Pt)
noncomputable section
namespace TotallyRealModularity.OrdinaryLocalFamily
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem nat_unit (A : CompleteNoetherianLocalAlgebra E) {e : ℕ} (he : ¬ l ∣ e) : IsUnit (e : A.R) := by
  by_contra h
  have h' : (e : A.R) ∈ maximalIdeal A.R := (mem_maximalIdeal _).2 h
  have hc : IsCoprime (e : ℤ) (l : ℤ) := by
    have := ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 he).symm
    exact_mod_cast Nat.isCoprime_iff_coprime.2 this
  obtain ⟨a, b, c⟩ := hc
  have e' : (a : A.R) * e + b * l = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → A.R) c
  have : (1 : A.R) ∈ maximalIdeal A.R := by
    rw [← e']; exact add_mem (Ideal.mul_mem_left _ _ h') (Ideal.mul_mem_left _ _ (l_mem A))
  exact (Ideal.ne_top_iff_one _).1 (maximalIdeal.isMaximal _).ne_top this

theorem natCast_residueField_ne_zero_of_not_dvd (A : CompleteNoetherianLocalAlgebra E) {e : ℕ} (he : ¬ l ∣ e) : (e : kl l) ≠ 0 := by
  have := ((nat_unit A he).map (rr A)).ne_zero
  simpa using this

theorem sc_one (A : CompleteNoetherianLocalAlgebra E) {e : ℕ} (he : ¬ l ∣ e) {I : Ideal A.R} {x : A.R} (hx : x - 1 ∈ maximalIdeal A.R)
    (h : x ^ e - 1 ∈ I) : x - 1 ∈ I := by
  have h1 : rr A x = 1 := by
    rw [← ker_residueMap, RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hx; exact hx
  have hS : rr A (∑ i ∈ Finset.range e, x ^ i) = e := by simp [map_sum, h1]
  have hu : IsUnit (∑ i ∈ Finset.range e, x ^ i) := by
    by_contra hc
    have : (∑ i ∈ Finset.range e, x ^ i) ∈ RingHom.ker (rr A) := by
      rw [ker_residueMap]; exact (mem_maximalIdeal _).2 hc
    exact natCast_residueField_ne_zero_of_not_dvd A he (hS ▸ this)
  obtain ⟨u, hu⟩ := hu
  have e1 := geom_sum_mul x e
  rw [← hu] at e1
  have : x - 1 = (↑u⁻¹ : A.R) * (x ^ e - 1) := by
    rw [← e1, ← mul_assoc, Units.inv_mul, one_mul]
  rw [this]
  exact Ideal.mul_mem_left _ _ h

theorem mat_one (A : CompleteNoetherianLocalAlgebra E) {e : ℕ} (he : ¬ l ∣ e) {I : Ideal A.R} {M : Matrix (Fin 2) (Fin 2) A.R}
    (hM : M.map (rr A) = 1) (h : ∀ a b, (M ^ e - 1) a b ∈ I) : ∀ a b, (M - 1) a b ∈ I := by
  have h1 : (rr A).mapMatrix M = 1 := hM
  set S := ∑ i ∈ Finset.range e, M ^ i with hS
  have h2 : (rr A).mapMatrix S = (e : kl l) • (1 : Matrix (Fin 2) (Fin 2) (kl l)) := by
    rw [hS, map_sum]
    simp only [map_pow, h1, one_pow, Finset.sum_const, Finset.card_range]
    rw [Nat.cast_smul_eq_nsmul]
  have h3 : IsUnit S.det := by
    by_contra hc
    have : S.det ∈ RingHom.ker (rr A) := by
      rw [ker_residueMap]; exact (mem_maximalIdeal _).2 hc
    rw [RingHom.mem_ker, RingHom.map_det, h2, Matrix.det_smul, Matrix.det_one, mul_one] at this
    exact natCast_residueField_ne_zero_of_not_dvd A he (pow_eq_zero_iff (by simp) |>.1 this)
  have e1 : S * (M - 1) = M ^ e - 1 := geom_sum_mul M e
  have e2 : M - 1 = S⁻¹ * (M ^ e - 1) := by
    rw [← e1, ← mul_assoc, Matrix.nonsing_inv_mul _ h3, one_mul]
  intro a b
  rw [e2, Matrix.mul_apply]
  exact Ideal.sum_mem _ fun c _ => Ideal.mul_mem_left _ _ (h c b)

theorem det_one_mem {A : Type} [CommRing A] {I : Ideal A} {M : Matrix (Fin 2) (Fin 2) A} (h : ∀ a b, (M - 1) a b ∈ I) :
    M.det - 1 ∈ I := by
  have a := h 0 0
  have b := h 0 1
  have d := h 1 1
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true,
    Matrix.one_apply_ne, sub_zero] at a b d
  rw [Matrix.det_fin_two]
  have : M 0 0 * M 1 1 - M 0 1 * M 1 0 - 1 = (M 0 0 - 1) * M 1 1 + (M 1 1 - 1) - M 0 1 * M 1 0 := by ring
  rw [this]
  exact sub_mem (add_mem (Ideal.mul_mem_right _ _ a) d) (Ideal.mul_mem_right _ _ b)

def padicIntInclusion₂ (E : Cf l) : ℤ_[l] →+* OE E := ((algebraMap ℚ_[l] (Ql l)).comp PadicInt.Coe.ringHom).codRestrict _
  fun z => mem_coefficientRing_iff.2 ⟨E.algebraMap_mem _, by
    change ‖algebraMap ℚ_[l] (Ql l) z‖ ≤ 1
    rw [norm_algebraMap']; exact PadicInt.norm_le_one _⟩
def jA (A : CompleteNoetherianLocalAlgebra E) : ℤ_[l] →+* A.R := (algebraMap (OE E) A.R).comp (padicIntInclusion₂ E)
theorem algebraMap_cyclotomic_eq_padicIntMap (A : CompleteNoetherianLocalAlgebra E) (g : G) : algebraMap _ A.R (integralCyclotomicChar E g) = jA A (WeilDeligneTheory.padicCyclotomicCharacter₃ l g).val := rfl
theorem residue_padicIntMap_eq_toZMod (A : CompleteNoetherianLocalAlgebra E) (i : ZMod l →+* kl l) (z : ℤ_[l]) : rr A (jA A z) = i (PadicInt.toZMod z) := by
  obtain ⟨w, hw⟩ : (l : ℤ_[l]) ∣ z - z.zmodRepr := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p]; exact z.sub_zmodRepr_mem
  rw [sub_eq_iff_eq_add.1 hw]; simp
theorem tr_map {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (M : Matrix (Fin 2) (Fin 2) A) :
    ψ M.trace = (M.map ψ).trace := by simp [Matrix.trace, map_sum]

theorem residue_cyclotomic_eq_modCyclotomic (A : CompleteNoetherianLocalAlgebra E) (i : ZMod l →+* kl l) (g : G) : rs E (integralCyclotomicChar E g) = i (eb l g) := by
  rw [← residueMap_algebraMap₃ A, algebraMap_cyclotomic_eq_padicIntMap, residue_padicIntMap_eq_toZMod, Kb.eb_eq_toZMod_epsH]

theorem res_det (A : CompleteNoetherianLocalAlgebra E) (i : ZMod l →+* kl l) {H : Subgroup G} {s : Rep 2 (ZMod l)}
    (h : ∀ g ∈ H, eb l g * (s g).val.det = 1) : ∀ g ∈ H, rs E (integralCyclotomicChar E g) * (push i s g).val.det = 1 := fun g hg => by
  have e1 : (push i s g).val.det = i (s g).val.det := (i.map_det _).symm
  rw [e1, residue_cyclotomic_eq_modCyclotomic A i, ← map_mul, h g hg, map_one]

theorem map_residue_eq_one_of_isLift {R : CompleteNoetherianLocalAlgebra E} {H : Subgroup G} {ρb : Rep 2 (kl l)} {ρ : Rep 2 R.R} (h : IsLift E H ρb (maximalIdeal R.R) ρ)
    {g : G} (hg : g ∈ H) (h1 : ρb g = 1) : (ρ g).val.map (rr R) = 1 := by
  ext a b
  obtain ⟨o, c, d⟩ := h.red g hg a b
  rw [Matrix.map_apply, (residueMap_eq_iff_sub_mem_maximalIdeal R).2 c, d, h1]; rfl

theorem locAOf' : KhareWintenbergerLifts.T.LocAOf' := by
  intro hKW hMin hRe l _ E F P i s R ρ h5 hA fd hs hdet hU ⟨e, hle, hpe⟩
  have hl2 : l ≠ 2 := by omega
  have hres := res_det R i hdet
  have hov : Over E (loc F P) (push i s) :=
    ⟨IsHom.push _ hs.1, TameTaylorWilesSystems.TameRingComponents.smooth_push_of_smooth _ (Kb.smooth_of_openKernel hs), fun g _ a b => ⟨((s g).val a b).val, by
      rw [map_natCast, ← map_natCast i, ZMod.natCast_zmod_val]; rfl⟩⟩
  have hpow : ∀ g ∈ Ine P ⊓ Gal F, push i s g ^ e = 1 := fun g hg => by
    have := congrArg (Matrix.GeneralLinearGroup.map i) (hpe g hg)
    simpa [push] using this
  have hIH : ∀ σ ∈ Ine P ⊓ Gal F, σ ∈ loc F P := fun σ hσ => ⟨Ideal.inertia_le_stabilizer P hσ.1, hσ.2⟩
  obtain ⟨σ, hσ, hσe⟩ := hMin l 2 e E F P _ (alg.self E fd) hA fd hle hov hpow
  obtain ⟨f, hf, -⟩ := hU.2 _ σ hσ
  let j : (alg.self E fd).R →ₐ[OE E] Ql l := Algebra.ofId (OE E) (Ql l)
  let y : Pt R := j.comp f
  have hy : ∀ g ∈ loc F P, Matrix.GeneralLinearGroup.map (y : R.R →+* Ql l) (ρ g) =
      Matrix.GeneralLinearGroup.map (j : (alg.self E fd).R →+* Ql l) (σ g) := fun g hg => by
    rw [← hf g hg]; rfl
  have hp : ∀ g ∈ Ine P ⊓ Gal F, (ρ g ^ e).val.map y = 1 := fun g hg => by
    have h1 : Matrix.GeneralLinearGroup.map (y : R.R →+* Ql l) (ρ g ^ e) = 1 := by
      rw [map_pow, hy g (hIH g hg), ← map_pow, hσe g hg, map_one]
    exact congrArg Units.val h1
  have htr : ∀ g ∈ Ine P ⊓ Gal F, ∃ o : OE E, y (ρ g).val.trace = (o : Ql l) := fun g hg =>
    ⟨(σ g).val.trace, by
      have h1 := congrArg Units.val (hy g (hIH g hg))
      have h2 : y (ρ g).val.trace = ((ρ g).val.map y).trace := tr_map (y : R.R →+* Ql l) _
      rw [h2]
      refine (congrArg Matrix.trace h1).trans ?_
      exact (tr_map (j : (alg.self E fd).R →+* Ql l) _).symm⟩
  obtain ⟨Z, hyZ, hZ, hk, hZp⟩ := hKW l 2 e E F P _ R ρ y hA fd (Nat.pos_of_ne_zero fun z => hle (z ▸ dvd_zero l)) hU hp htr
  have hIe : ∀ g ∈ Ine P ⊓ Gal F, ∀ a b, ((ρ g).val ^ e - 1) a b ∈ van R Z := fun g hg a b => mem_van.2 fun y' hy' => by
    have h1 := (hZp y' (fun r hr => (Ideal.mem_iInf.1 (Ideal.mem_iInf.1 hr y') hy')) g hg).1
    have h2 := congrFun (congrFun h1 a) b
    simp only [Matrix.map_apply, Units.val_pow_eq_pow_val] at h2
    simp only [Matrix.sub_apply, map_sub, h2]
    simp [Matrix.one_apply, apply_ite y]
  have hI : KhareWintenbergerLifts.dI (Ine P ⊓ Gal F) R ρ ≤ van R Z := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨g, hg, rfl⟩
    have e1 : integralCyclotomicChar E g = 1 := Subtype.ext (LocalLiftingRing.B.cyclotomicChar_eq_one_of_mem_inertia hA.2.1 hA.2.2 hg.1)
    have h1 := du_sub_one_mem_maximalIdeal hU.1 hres g (hIH g hg)
    rw [coe_cyclotomicMulDet, e1, map_one, one_mul] at h1
    show _ ∈ van R Z
    rw [e1, map_one, one_mul]
    refine sc_one R hle h1 ?_
    rw [← Matrix.det_pow]
    exact det_one_mem (hIe g hg)
  obtain ⟨Z₀, h1, h2, h3, h4⟩ := hRe l E F P _ R ρ Z 3 hl2 hA.1 hA.2.1 fd hU hres hZ (by simpa using hk) hI
  refine ⟨Z₀, h1, by simpa using h2, h3, fun y₀ hy₀ g hg hsg => ?_⟩
  obtain ⟨y₁, hy₁, ψ, -, hψ1, hψ2⟩ := h4 y₀ hy₀
  have hb : push i s g = 1 := by rw [push, hsg, map_one]
  have hm := mat_one R hle (map_residue_eq_one_of_isLift hU.1 (hIH g hg) hb) (hIe g hg)
  have e1 : (ρ g).val.map y₁ = 1 := by
    ext a b
    have := mem_van.1 (hm a b) y₁ hy₁
    simp only [Matrix.sub_apply, map_sub, sub_eq_zero] at this
    simp [this, Matrix.one_apply, apply_ite y₁]
  rw [hψ2 g (hIH g hg), hψ1 g hg, e1]
  simp

end TotallyRealModularity.OrdinaryLocalFamily
end
end
