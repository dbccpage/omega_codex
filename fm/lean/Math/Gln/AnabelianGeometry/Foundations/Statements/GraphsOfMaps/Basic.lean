import Gln.AnabelianGeometry.Foundations.Statements.KummerTheory.DegreeZeroDivisors
import Gln.AnabelianGeometry.Foundations.Statements.KummerTheory.CommonFrobenius
import Gln.AnabelianGeometry.Foundations.Statements.Tripod.Main

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

section
variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p] (X Y : Cv K) (C : Subgroup (HE.GK K × HE.GK K))
def IsGraphOfMapOverConstants : Prop := IsClosed (C : Set (HE.GK K × HE.GK K)) ∧ (∀ g, g ∈ X.G ↔ ∃ g', (g, g') ∈ C) ∧
  (∀ q ∈ C, q.2 ∈ Y.G ∧ ∀ c ∈ HE.kSet (K := K) p, q.1 c = q.2 c) ∧ ∀ g', ((1 : HE.GK K), g') ∈ C ↔ g' ∈ GeometricProLKernelSet p l Y
def KillsInertiaAtGoodPlaces : Prop := ∀ w : ValuationSubring (HE.Cl K), Gd X.F X.S w → ∀ i ∈ X.G, HE.InertAt i w → (i, (1 : HE.GK K)) ∈ C
def Same (w w' : ValuationSubring (HE.Cl K)) : Prop := ∀ z ∈ ConstantFieldCompositum₄ p X, z ∈ w ↔ z ∈ w'
def MapsToCuspWithExponent (w v : ValuationSubring (HE.Cl K)) (α : ℤ_[l]) : Prop := w ≠ ⊤ ∧ v ≠ ⊤ ∧ ¬ Gd Y.F Y.S v ∧ α ≠ 0 ∧ KummerOrderProportional p l X Y C w v α
def Dgr (v : ValuationSubring (HE.Cl K)) (d : ℤ_[l]) : Prop := ∃ (T : Finset (ValuationSubring (HE.Cl K))) (α : ValuationSubring (HE.Cl K) → ℤ_[l]),
  (∀ w ∈ T, MapsToCuspWithExponent p l X Y C w v (α w)) ∧ (∀ w β, MapsToCuspWithExponent p l X Y C w v β → ∃! w', w' ∈ T ∧ Same p X w w') ∧ d = ∑ w ∈ T, α w
def HasDegreeAtAllCusps (d : ℤ_[l]) : Prop := ∀ v : ValuationSubring (HE.Cl K), v ≠ ⊤ → ¬ Gd Y.F Y.S v → Dgr p l X Y C v d
def Lift (X' Y' : Cv K) (C' : Subgroup (HE.GK K × HE.GK K)) : Prop := FiniteDimensional K X'.F ∧ X.F ≤ X'.F ∧ Y.F ≤ Y'.F ∧ X'.S.Finite ∧
  GeometricProLKernelSet p l Y ⊆ GeometricProLKernelSet p l Y' ∧ IsGraphOfMapOverConstants p l X' Y' C' ∧ KillsInertiaAtGoodPlaces X' C' ∧ ∀ g ∈ X'.G, ∃ g' ∈ Y'.G, (g, g') ∈ C ∧ (g, g') ∈ C'
def Two (m : ℕ) : Prop := ∃ w₁ w₂ v₁ v₂ α₁ α₂, MapsToCuspWithExponent p l X Y C w₁ v₁ α₁ ∧ MapsToCuspWithExponent p l X Y C w₂ v₂ α₂ ∧ ¬ Same p Y v₁ v₂ ∧
  ¬ (l : ℤ_[l]) ^ (m + 1) ∣ α₁ * α₂
def Ope : Prop := IsOpen {g' : HE.GK K | ∃ g, (g, g') ∈ C}
end
def H0 (P : ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (_ _ : Cv K) (_ : Subgroup (HE.GK K × HE.GK K)) (_ : ℕ), Prop) : Prop :=
  ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X Y : Cv K) C a, FiniteDimensional K X.F → X.S.Finite → Y.IsAdmissibleCurve p a → IsGraphOfMapOverConstants p l X Y C → KillsInertiaAtGoodPlaces X C → P p l K X Y C a
def CuspExponentStatement : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X Y : Cv K) C a, FiniteDimensional K X.F → Y.IsAdmissibleCurve p a → IsGraphOfMapOverConstants p l X Y C → ∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ →
  (∀ v v' α α', MapsToCuspWithExponent p l X Y C w v α → MapsToCuspWithExponent p l X Y C w v' α' → Same p Y v v' ∧ α = α') ∧
  (((∀ i ∈ X.G, HE.InertAt i w → (i, (1 : HE.GK K)) ∈ C) ∧ ∀ v α, ¬ MapsToCuspWithExponent p l X Y C w v α) ∨
    ∃ v α, MapsToCuspWithExponent p l X Y C w v α ∧ ∀ g ∈ X.G, HE.act g w = w → ∃ g', (g, g') ∈ C ∧ HE.act g' v = v)
def DLf : Prop := H0 fun p l _ _ K _ _ X Y C _ => ∀ Y' : Cv K, FiniteDimensional K Y'.F → Y.F ≤ Y'.F → GeometricProLKernelSet p l Y ⊆ GeometricProLKernelSet p l Y' →
  ∃ (X' : Cv K) (C' : Subgroup (HE.GK K × HE.GK K)), Lift p l X Y C X' Y' C' ∧ ∀ q ∈ C, q.2 ∈ Y'.G → q.1 ∈ X'.G
def WeightTwoUnramifiedVanishing : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X : Cv K) (F : HE.GK K) (n m : ℕ) (e : HE.GK K → ℤ_[l]), FiniteDimensional K X.F → F ∈ X.G → HasFrobeniusDegree₃ p F n →
  1 ≤ n → 1 ≤ m → ContinuousOn e (GeometricGaloisSubgroup₃ p X) → (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → ∀ i ∈ X.G, HE.InertAt i w → e i = 0) →
  (∀ g ∈ GeometricGaloisSubgroup₃ p X, (∀ h ∈ GeometricGaloisSubgroup₃ p X, e (g * h) = e g + e h) ∧ e (F * g * F⁻¹) = ((p : ℤ_[l]) ^ n) ^ m * e g) → ∀ g ∈ GeometricGaloisSubgroup₃ p X, e g = 0
def DDe : Prop := H0 fun p l _ _ _ _ _ X Y C _ => ∃! d : ℤ_[l], HasDegreeAtAllCusps p l X Y C d
def DDc : Prop := H0 fun p l _ _ K _ _ X Y C _ => ∀ (X' Y' : Cv K) C' (a' : ℕ) (d d' : ℤ_[l]) (v : ValuationSubring (HE.Cl K)), Y'.IsAdmissibleCurve p a' →
  Lift p l X Y C X' Y' C' → v ≠ ⊤ → (∀ v', v' ≠ ⊤ → Same p Y v v' → ¬ Gd Y'.F Y'.S v') → HasDegreeAtAllCusps p l X Y C d → HasDegreeAtAllCusps p l X' Y' C' d' →
    ∃ i j : ℕ, (p : ℤ_[l]) ^ i * (((GeometricGaloisSubgroup₃ p X').relIndex (GeometricGaloisSubgroup₃ p X) : ℕ) : ℤ_[l]) * d = (p : ℤ_[l]) ^ j * (((GeometricGaloisSubgroup₃ p Y').relIndex (GeometricGaloisSubgroup₃ p Y) : ℕ) : ℤ_[l]) * d'
def DOp : Prop := H0 fun p l _ _ _ _ _ X Y C _ => ∀ d : ℤ_[l], HasDegreeAtAllCusps p l X Y C d → d ≠ 0 → Ope C
def DOn : Prop := H0 fun p l _ _ _ _ _ X Y C a => ∀ y, IsTripodCoordinate p Y a y → Two p l X Y C 0 → Ope C
def DSt : Prop := H0 fun p l _ _ K _ _ X Y C a => ∀ y (m : ℕ), IsTripodCoordinate p Y a y → Two p l X Y C (m + 1) → Two p l X Y C m ∨
  ∃ (X' Y' : Cv K) (C' : Subgroup (HE.GK K × HE.GK K)) (a' : ℕ) (y' : HE.Cl K) (v : ValuationSubring (HE.Cl K)), Y'.IsAdmissibleCurve p a' ∧ IsTripodCoordinate p Y' a' y' ∧ Lift p l X Y C X' Y' C' ∧
    v ≠ ⊤ ∧ (∀ v', v' ≠ ⊤ → Same p Y v v' → ¬ Gd Y'.F Y'.S v') ∧ Two p l X' Y' C' m
def DEn : Prop := H0 fun p l _ _ _ _ _ X Y C a => ∀ y (d : ℤ_[l]), IsTripodCoordinate p Y a y → Ope C → HasDegreeAtAllCusps p l X Y C d → d ≠ 0
def DCu : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X Y : Cv K) C a y, FiniteDimensional K X.F → Y.IsAdmissibleCurve p a → IsGraphOfMapOverConstants p l X Y C → IsTripodCoordinate p Y a y →
  (∀ m : ℕ, ¬ Two p l X Y C m) → (∀ g ∈ GeometricGaloisSubgroup₃ p X, (g, (1 : HE.GK K)) ∈ C) ∨
    ∃ v : ValuationSubring (HE.Cl K), v ≠ ⊤ ∧ ¬ Gd Y.F Y.S v ∧ ∀ g ∈ X.G, ∃ g', (g, g') ∈ C ∧ HE.act g' v = v
def GraphDichotomyForTriples : Prop := H0 fun p l _ _ K _ _ X Y C a => ∀ y, IsTripodCoordinate p Y a y → (∀ g ∈ GeometricGaloisSubgroup₃ p X, (g, (1 : HE.GK K)) ∈ C) ∨
  (∃ v : ValuationSubring (HE.Cl K), v ≠ ⊤ ∧ ¬ Gd Y.F Y.S v ∧ ∀ g ∈ X.G, ∃ g', (g, g') ∈ C ∧ HE.act g' v = v) ∨ (Ope C ∧ EndC p l X C y)
def IsMapToTripod {K : Type} [Field K] (p l : ℕ) (om : HE.GK K →* RingAut (TT p l K)) (S : Set (ValuationSubring K)) : Prop :=
  (∀ t : TT p l K, IsOpen {g : HE.GK K | om g t = t}) ∧ 
  (∀ g, om g (algebraMap (RatFunc (kF (K := K) p)) _ RatFunc.X) = algebraMap (RatFunc (kF (K := K) p)) _ RatFunc.X) ∧
  (∀ (g : HE.GK K) (c c' : kF (K := K) p), g (c : HE.Cl K) = (c' : HE.Cl K) →
    om g (algebraMap (RatFunc (kF (K := K) p)) _ (RatFunc.C c)) = algebraMap (RatFunc (kF (K := K) p)) _ (RatFunc.C c')) ∧ S.Finite ∧
    ∀ w : ValuationSubring (HE.Cl K), HE.below w ∉ S → ∀ g, HE.InertAt g w → om g = 1
def GraphDichotomy : Prop := ∀ p l : ℕ, p.Prime → l.Prime → p ≠ l → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
  IsFunField ka K → ∀ (om : HE.GK K →* RingAut (TT p l K)) (S : Set (ValuationSubring K)), IsMapToTripod p l om S →
    (∀ g : HE.GK K, (∀ c ∈ HE.kSet (K := K) p, g c = c) → om g = 1) ∨
    (∃ W : ValuationSubring (TT p l K), (∃ V ∈ Tri (kF (K := K) p), W.comap (algebraMap (RatFunc (kF (K := K) p)) (TT p l K)) = V.1) ∧ ∀ g t, om g t ∈ W ↔ t ∈ W) ∨
    ∃ pi : TT p l K →+* HE.Cl K, ∀ (g : HE.GK K) (t : TT p l K), pi (om g t) = g (pi t)
def GraphOfMapFirstReduction : Prop := Br → KummerCharacterDataExists₂ → Tm → CuspRamifiedFiniteCharacter → CuspExponentStatement
def GraphOfMapSecondReduction : Prop := KummerCharacterDataExists₂ → Tm → DivisorsDetectExponents → FiniteSetOfPlacesExists → CuspExponentStatement → DDe
def GraphOfMapThirdReduction : Prop := Br → KummerCharacterDataExists₂ → Tm → CuspExponentStatement → DDc
def DOpOf : Prop := Br → MoreConstantsStatement → DLf → DDe → DDc → DOp
def DOnOf : Prop := Br → KummerCharacterDataExists₂ → Tm → TripodMagnusFiltration → CuspExponentStatement → DOn
def DStOf : Prop := Br → MoreConstantsStatement → KummerCharacterDataExists₂ → Tm → CuspExponentStatement → DLf → DSt
def GraphOfMapFourthReduction : Prop := MoreConstantsStatement → KummerCharacterDataExists₂ → Tm → DivisorsDetectExponents → CuspExponentStatement → DLf → DDe → DDc → EndAll → DEn
def GraphOfMapCuspReduction : Prop := Br → TripodTopologicalGroupLemma → KummerCharacterDataExists₂ → Tm → TripodMagnusFiltration → CuspExponentStatement → WeightTwoUnramifiedVanishing → DCu
def GraphDichotomyForTriplesReduction : Prop := MoreConstantsStatement → DLf → DDe → DDc → DOp → DOn → DSt → DEn → DCu → EndAll → GraphDichotomyForTriples
def GraphDichotomyReduction : Prop := Br → GraphDichotomyForTriples → TripodMainTheorem → GraphDichotomy


end AffineCurveCorrespondences
end G
end PadicSections
