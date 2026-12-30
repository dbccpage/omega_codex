import Gln.AnabelianGeometry.Foundations.Statements.SectionsOfLine.EqualClasses
import Gln.AnabelianGeometry.Foundations.Assembly.SectionsOfLine.PositionsOnRoots
import Gln.AnabelianGeometry.Foundations.Statements.FreeGroups.InjectiveDerivation

namespace PadicSections
namespace G
namespace PuncturedLineSections

open B HR AffineCurveCorrespondences

noncomputable section
variable {K : Type} [Field K] (p l : ℕ) {n : ℕ} (a : Fin n → Option (HE.Cl K))
abbrev TowerPlaceOfMarkedLine : Type := towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a)
def TowerPlaceLiesOverPoint (x : Option (HE.Cl K)) (P : TowerPlaceOfMarkedLine l a) : Prop := twOverSet (HE.Cl K) (RatFunc (HE.Cl K)) {V | OverPt x V} _ P.1
def CuspSubgroupOff (I : Set (Fin n)) : Subgroup (MarkedLineGaloisGroup l a) := Ncl {σ : MarkedLineGaloisGroup l a | ∃ k ∉ I, ∃ P : TowerPlaceOfMarkedLine l a, TowerPlaceLiesOverPoint l a (a k) P ∧ σ ∈ twStab P}
def FixesPlaceOfSubtower (s : HE.GK K →* RingAut (MarkedLineTower l a)) (I : Set (Fin n)) (x : Option (HE.Cl K)) : Prop := ∃ P : TowerPlaceOfMarkedLine l a, TowerPlaceLiesOverPoint l a x P ∧
  ∀ g : HE.GK K, ∃ σ ∈ CuspSubgroupOff l a I, ∀ y : MarkedLineTower l a, s g y ∈ P.1 ↔ σ y ∈ P.1
def MarkedPointLinearFactor (i : Fin n) : MarkedLineTower l a := (a i).elim 1 fun x => tM l a - cM l a x
def MarkedPointDifference (i j : Fin n) : HE.Cl K := (a i).elim 1 fun x => (a j).elim 1 fun y => x - y
def Y3 (i t j : Fin n) : MarkedLineTower l a := MarkedPointLinearFactor l a i * cM l a (MarkedPointDifference a t j) / (MarkedPointLinearFactor l a j * cM l a (MarkedPointDifference a t i))
def D3 (i t j : Fin n) : Prop := i ≠ t ∧ t ≠ j ∧ i ≠ j
end
def SectionFixesPlace : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (n : ℕ) (a : Fin n → Option (HE.Cl K)), 3 ≤ n → PtNorm a → Fxa a → ∀ s : HE.GK K →* RingAut (MarkedLineTower l a), IsPuncturedLineSection l a s → IsNonisotrivial p a → ∀ S : Set (ValuationSubring K), IsUnramifiedSectionOutside l a s S → ∃ P : TowerPlaceOfMarkedLine l a, ∀ (g : HE.GK K) (y : MarkedLineTower l a), s g y ∈ P.1 ↔ y ∈ P.1
def KummerCoverGroupFree : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (n : ℕ) (a : Fin n → Option (HE.Cl K)), 3 ≤ n → PtNorm a → ∀ (i t j : Fin n) (e : ℕ) (y' : MarkedLineTower l a) (H : Subgroup (MarkedLineGaloisGroup l a)), D3 i t j → y' ^ l ^ e = Y3 l a i t j → (∀ σ : MarkedLineGaloisGroup l a, σ ∈ H ↔ σ y' = y') →
  CgProL l H ∧ ∃ (m : ℕ) (x : Fin m → H) (lb : Fin m → Fin n) (W : Fin m → TowerPlaceOfMarkedLine l a), CgFreeOn l x ∧
    (∀ r, lb r ≠ j ∧ TowerPlaceLiesOverPoint l a (a (lb r)) (W r) ∧ ∀ σ : H, σ.1 ∈ twStab (W r) ↔ σ ∈ (Subgroup.zpowers (x r)).topologicalClosure) ∧
    ∀ (k : Fin n) (P : TowerPlaceOfMarkedLine l a), k ≠ j → TowerPlaceLiesOverPoint l a (a k) P → ∃ (r : Fin m) (σ : H), ∀ y : MarkedLineTower l a, σ.1 y ∈ P.1 ↔ y ∈ (W r).1
def EqualClassesModuloCusps : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (n : ℕ) (a : Fin n → Option (HE.Cl K)), 3 ≤ n → PtNorm a → Fxa a → ∀ s : HE.GK K →* RingAut (MarkedLineTower l a), IsPuncturedLineSection l a s → ∀ (s' : HE.GK K →* RingAut (MarkedLineTower l a)) (c : HE.GK K → MarkedLineGaloisGroup l a) (I : Set (Fin n)) (i j : Fin n) (F : HE.GK K) (d : ℕ), IsPuncturedLineSection l a s' →
  (∀ (g : HE.GK K) (y : MarkedLineTower l a), s g y = c g (s' g y)) → i ∈ I → j ∈ I → i ≠ j → 1 ≤ d → HasFrobeniusDegree₃ p F d → c F ∈ CuspSubgroupOff l a I →
  (∀ g : HE.GK K, HasFrobeniusDegree₃ p g 0 → ∀ k ∈ I, ∀ (e : ℕ) (φ : MarkedLineTower l a), φ ^ l ^ e * MarkedPointLinearFactor l a j = MarkedPointLinearFactor l a k → c g φ = φ) → ∀ g : HE.GK K, c g ∈ CuspSubgroupOff l a I
def AuxiliaryStatementEleven : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (n : ℕ) (a : Fin n → Option (HE.Cl K)), 3 ≤ n → PtNorm a → Fxa a → ∀ s : HE.GK K →* RingAut (MarkedLineTower l a), IsPuncturedLineSection l a s → ∀ (I : Set (Fin n)) (i t j : Fin n) (x : Option (HE.Cl K)) (e : ℕ) (γ : HE.GK K), D3 i t j → i ∈ I → t ∈ I → j ∈ I →
  (x ∉ Set.range a ∨ x = a i) → FixesPlaceOfSubtower l a s (I \ {t}) x → FixesPlaceOfSubtower l a s {i, t, j} x → HasFrobeniusDegree₃ p γ 0 →
  (∀ k ∈ I, D3 i k j → ∀ φ : MarkedLineTower l a, φ ^ l ^ e = Y3 l a i k j → s γ φ = φ) → (∃ φ : MarkedLineTower l a, φ ^ l ^ (e + 1) = Y3 l a i t j ∧ s γ φ ≠ φ) → FixesPlaceOfSubtower l a s I x
def AuxiliaryStatementTwelve : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (n : ℕ) (a : Fin n → Option (HE.Cl K)), 3 ≤ n → PtNorm a → Fxa a → ∀ s : HE.GK K →* RingAut (MarkedLineTower l a), IsPuncturedLineSection l a s → ∀ (S : Set (ValuationSubring K)) (V : Type) [AddCommGroup V] [Module ℚ_[l] V] (D : Pos l (kF (K := K) p) (HE.Cl K) (MarkedLineTower l a) V), IsUnramifiedSectionOutside l a s S → Rds p l a s D →
  ∀ i t j : Fin n, D3 i t j → D.cl (Y3 l a i t j) ≠ 0 → (∀ μ : HE.Cl K, D.HasClassesAtPoints (tM l a) (FiniteMarkedPoints a) μ → FixesPlaceOfSubtower l a s {i, t, j} (some μ)) ∧
    (D.cl (1 - Y3 l a i t j) = 0 → FixesPlaceOfSubtower l a s {i, t, j} (a i))
def IntOf : Prop := InjectivityProperty → TruncatedMagnusAlgebra → AuxiliaryPrimeStatement₃
def FrOf : Prop := AuxiliaryStatementNine → KummerCoverGroupFree
def EqualClassesModuloCuspsReduction : Prop := TripodTopologicalGroupLemma → TripodProfiniteGroupLemma → KummerCharacterDataExists₂ → Tm → WeightTwoUnramifiedVanishing → KummerCoverGroupFree → ProfiniteGroupProperty → EqualClassesModuloCusps
def StOf : Prop := KummerCharacterDataExists₂ → Tm → WeightTwoUnramifiedVanishing → AuxiliaryStatementNine → KummerCoverGroupFree → ProfiniteGroupProperty → AuxiliaryPrimeStatement₃ → EqualClassesModuloCusps → AuxiliaryStatementEleven
def NonconstantTripodReduction : Prop := AuxiliaryStatementOne → GraphDichotomyOnOpenSubgroup → SectionKeepingSubfield → AlgebraicSectionUniqueness → ExistsCommutingLift → KummerCoverGroupFree → ProfiniteGroupProperty → AuxiliaryStatementTwelve
def SectionFixesPlaceReduction : Prop := SectionKeepingSubfield → PuncturedLineSectionProperty → GroupAuxiliaryProposition → AuxiliaryStatementFive → AuxiliaryStatementTen → AuxiliaryStatementTwelve → AuxiliaryStatementEleven → SectionFixesPlace
def PointAtOnePlaceOfFixedPlace : Prop := TripodEmbedsInTower → TripodFrobeniusFixesTwoPlaces → AuxiliaryStatementNine → AuxiliaryStatement₃ → SectionFixesPlace → PointAtOnePlaceIsPoint

end PuncturedLineSections
end G
end PadicSections
