import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConverseTheorem.AffineCurves

noncomputable section

namespace PadicSections
namespace G
namespace Add

open B HR SecGH ConstantCurveSections SecGh RepresentationTraceConjugacy ProfiniteSystemConjugacy GeometricGaloisSubgroup Cap CapF

variable {K : Type} [Field K] {p : ℕ} {L A : Type} [Field L] [Field A] [Algebra (kF (K := K) p) L]
  [Algebra L A] {L0 : Type} [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A]

def IsPlaceAwayFrom {n : ℕ} (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A) (W : ValuationSubring T) :
    Prop :=
  W ≠ ⊤ ∧ (∀ c, constantsToIntermediateField (K := K) (p := p) T c ∈ W) ∧ ¬ LiesOverCusp (K := K) (p := p) S T W

def IntegralOffCusps {n : ℕ} (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A) : Set T :=
  {t | ∀ W : ValuationSubring T, IsPlaceAwayFrom (K := K) (p := p) S T W → t ∈ W}

def HasPrimeRoots {n : ℕ} (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A) : Prop :=
  ∀ f : T, f ≠ 0 → ∀ r : ℕ, r.Prime → r ≠ p →
    (∀ W : ValuationSubring T, IsPlaceAwayFrom (K := K) (p := p) S T W → ∃ w : T, W.valuation f = (W.valuation w) ^ r) →
    ∃ s : T, s ^ r = f

def HasProductEquationRoots {n : ℕ} (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A) : Prop :=
  ∀ (k : ℕ) (r : Fin k → T), (∀ i, r i ∈ IntegralOffCusps (K := K) (p := p) S T) → ∃ m : T, m * ∏ i, (m ^ p - r i) = 1

variable {T : IntermediateField L A}

def IsOpenGaloisMap (om : HE.GK K →* TowerAutomorphismGroup L0 T) (F0 : Subgroup (TowerAutomorphismGroup L0 T)) (S0 : Set (ValuationSubring K)) : Prop :=
  Continuous om ∧ (∀ g, LiftsOnConstants (K := K) (p := p) (om g) g) ∧ F0 ≤ (GeometricGaloisSubgroup₅ K p).map om ∧
  IsOpen ((F0.subgroupOf (ConstantFixingSubgroup₂ (K := K) (p := p) L0 T) : Subgroup (ConstantFixingSubgroup₂ (K := K) (p := p) L0 T)) :
    Set (ConstantFixingSubgroup₂ (K := K) (p := p) L0 T)) ∧ S0.Finite ∧
  ∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S0, ∀ g : HE.GK K, HE.InertAt g u → om g = 1

def CompatibleRootsCondition (om : HE.GK K →* TowerAutomorphismGroup L0 T) (si : kF (K := K) p →+* kF (K := K) p) (a : T) (a' : HE.Cl K) : Prop :=
  a ≠ 0 ∧ a' ≠ 0 ∧ ∃ H : Subgroup (HE.GK K), IsOpen (H : Set (HE.GK K)) ∧
    (∀ g ∈ H, g a' = a' ∧ om g a = a) ∧
    ∀ m : ℕ, 1 ≤ m → Nat.Coprime m p → ∀ ro : T, ro ^ m = a → ∃ ro' : HE.Cl K, ro' ^ m = a' ∧
      ∀ g ∈ H, ∀ c : kF (K := K) p, om g ro = constantsToIntermediateField (K := K) (p := p) T c * ro → g ro' = (si c : HE.Cl K) * ro'

def KummerPartnersAllUnits {n : ℕ} (S : Fin n → HPlace (kF (K := K) p) L) (om : HE.GK K →* TowerAutomorphismGroup L0 T) : Prop :=
  ∃ si : kF (K := K) p →+* kF (K := K) p, (∀ a : T, IsUnitOffCusps₂ (K := K) (p := p) S T a → ∃ a', CompatibleRootsCondition (K := K) (p := p) om si a a') ∧
    ∀ (a : T) (y : HE.Cl K), IsUnitOffCusps₂ (K := K) (p := p) S T a → IsUnitOffCusps₂ (K := K) (p := p) S T (1 - a) →
      CompatibleRootsCondition (K := K) (p := p) om si a y → CompatibleRootsCondition (K := K) (p := p) om si (1 - a) (1 - y)

def AddOut (om : HE.GK K →* TowerAutomorphismGroup L0 T) (g0 : T) : Prop :=
  ∃ (si : kF (K := K) p →+* kF (K := K) p) (y : HE.Cl K), CompatibleRootsCondition (K := K) (p := p) om si g0 y ∧ CompatibleRootsCondition (K := K) (p := p) om si (1 - g0) (1 - y)

def PiOut (om : HE.GK K →* TowerAutomorphismGroup L0 T) : Prop :=
  ∃ pi : T →+* HE.Cl K, ∀ g t, pi (om g t) = g (pi t)

end Add

open B HR SecGH ConstantCurveSections SecGh RepresentationTraceConjugacy ProfiniteSystemConjugacy GeometricGaloisSubgroup Cap CapF

def UnitEquationKummerPartners : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A),
    CapSet (K := K) (p := p) L0 T l g ka S → 1 ≤ n → Add.HasPrimeRoots (K := K) (p := p) S T →
  ∀ (om : HE.GK K →* TowerAutomorphismGroup L0 T) (F0 : Subgroup (TowerAutomorphismGroup L0 T)) (S0 : Set (ValuationSubring K)),
    Add.IsOpenGaloisMap (K := K) (p := p) om F0 S0 →
  ∀ g0 : T, g0 ∉ Set.range (constantsToIntermediateField (K := K) (p := p) T) → IsUnitOffCusps₂ (K := K) (p := p) S T g0 →
    IsUnitOffCusps₂ (K := K) (p := p) S T (1 - g0) → Add.AddOut (K := K) (p := p) om g0

def PartnersAllUnitsOfUnitEquation : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A),
    CapSet (K := K) (p := p) L0 T l g ka S → 1 ≤ n → Add.HasPrimeRoots (K := K) (p := p) S T →
  ∀ (om : HE.GK K →* TowerAutomorphismGroup L0 T) (F0 : Subgroup (TowerAutomorphismGroup L0 T)) (S0 : Set (ValuationSubring K)),
    Add.IsOpenGaloisMap (K := K) (p := p) om F0 S0 →
  Add.HasProductEquationRoots (K := K) (p := p) S T →
  (∀ g0 : T, g0 ∉ Set.range (constantsToIntermediateField (K := K) (p := p) T) → IsUnitOffCusps₂ (K := K) (p := p) S T g0 →
    IsUnitOffCusps₂ (K := K) (p := p) S T (1 - g0) → Add.AddOut (K := K) (p := p) om g0) →
  Add.KummerPartnersAllUnits (K := K) (p := p) S om

def RingMapOfKummerPartners : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A),
    CapSet (K := K) (p := p) L0 T l g ka S → 1 ≤ n → Add.HasPrimeRoots (K := K) (p := p) S T →
  ∀ (om : HE.GK K →* TowerAutomorphismGroup L0 T) (F0 : Subgroup (TowerAutomorphismGroup L0 T)) (S0 : Set (ValuationSubring K)),
    Add.IsOpenGaloisMap (K := K) (p := p) om F0 S0 →
  Add.HasProductEquationRoots (K := K) (p := p) S T →
  (∀ g0 : T, g0 ∉ Set.range (constantsToIntermediateField (K := K) (p := p) T) → IsUnitOffCusps₂ (K := K) (p := p) S T g0 →
    IsUnitOffCusps₂ (K := K) (p := p) S T (1 - g0) → Add.AddOut (K := K) (p := p) om g0) →
  Add.KummerPartnersAllUnits (K := K) (p := p) S om → Add.PiOut (K := K) om

def RingMapOfOpenMap : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A),
    CapSet (K := K) (p := p) L0 T l g ka S → 1 ≤ n → Add.HasPrimeRoots (K := K) (p := p) S T →
  ∀ (om : HE.GK K →* TowerAutomorphismGroup L0 T) (F0 : Subgroup (TowerAutomorphismGroup L0 T)) (S0 : Set (ValuationSubring K)),
    Add.IsOpenGaloisMap (K := K) (p := p) om F0 S0 →
  Add.HasProductEquationRoots (K := K) (p := p) S T → Add.PiOut (K := K) om

theorem ringMapOfOpenMap_of_partners (hT : UnitEquationKummerPartners) (hR : PartnersAllUnitsOfUnitEquation) (hF : RingMapOfKummerPartners) : RingMapOfOpenMap := by
  intro p l g ka K _ _ _ _ _ L A _ _ _ _ L0 _ _ _ _ n S T hC hn hRt om F0 S0 hO hRi
  exact hF p l g ka K L A L0 n S T hC hn hRt om F0 S0 hO hRi
    (fun g0 h1 h2 h3 => hT p l g ka K L A L0 n S T hC hn hRt om F0 S0 hO g0 h1 h2 h3)
    (hR p l g ka K L A L0 n S T hC hn hRt om F0 S0 hO hRi
      (fun g0 h1 h2 h3 => hT p l g ka K L A L0 n S T hC hn hRt om F0 S0 hO g0 h1 h2 h3))



open B HR SecGH ConstantCurveSections SecGh RepresentationTraceConjugacy ProfiniteSystemConjugacy GeometricGaloisSubgroup Cap CapF

def ArtinLiftSystemConjugateOpenMap : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A),
    CapSet (K := K) (p := p) L0 T l g ka S → 1 ≤ n → Add.HasPrimeRoots (K := K) (p := p) S T → Add.HasProductEquationRoots (K := K) (p := p) S T →
  ∀ [(ConstantFixingSubgroup₂ (K := K) (p := p) L0 T).Normal] (d : HE.GK K →* TowerAutomorphismGroup L0 T ⧸ ConstantFixingSubgroup₂ (K := K) (p := p) L0 T) (c : HE.GK K → TowerAutomorphismGroup L0 T)
    (F0 : Subgroup (TowerAutomorphismGroup L0 T)), Continuous d →
    (∀ (e : TowerAutomorphismGroup L0 T) (g : HE.GK K), QuotientGroup.mk' (ConstantFixingSubgroup₂ (K := K) (p := p) L0 T) e = d g ↔ LiftsOnConstants (K := K) (p := p) e g) →
    Sys (ConstantFixingSubgroup₂ (K := K) (p := p) L0 T) d c F0 →
  ∀ S0 : Set (ValuationSubring K), S0.Finite → (∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S0, ∀ g : HE.GK K, HE.InertAt g u → c g = 1) →
    ∃ om : HE.GK K →* TowerAutomorphismGroup L0 T, Continuous om ∧ (∀ g, IsConjBySubgroup (ConstantFixingSubgroup₂ (K := K) (p := p) L0 T) (c g) (om g)) ∧
      Add.PiOut (K := K) om

def ArtinSystemMapIsOpen : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A),
    CapSet (K := K) (p := p) L0 T l g ka S →
  ∀ [(ConstantFixingSubgroup₂ (K := K) (p := p) L0 T).Normal] (d : HE.GK K →* TowerAutomorphismGroup L0 T ⧸ ConstantFixingSubgroup₂ (K := K) (p := p) L0 T) (c : HE.GK K → TowerAutomorphismGroup L0 T)
    (F0 : Subgroup (TowerAutomorphismGroup L0 T)), Continuous d →
    (∀ (e : TowerAutomorphismGroup L0 T) (g : HE.GK K), QuotientGroup.mk' (ConstantFixingSubgroup₂ (K := K) (p := p) L0 T) e = d g ↔ LiftsOnConstants (K := K) (p := p) e g) →
    Sys (ConstantFixingSubgroup₂ (K := K) (p := p) L0 T) d c F0 →
  ∀ S0 : Set (ValuationSubring K), S0.Finite → (∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S0, ∀ g : HE.GK K, HE.InertAt g u → c g = 1) →
  ∀ om : HE.GK K →* TowerAutomorphismGroup L0 T, Continuous om → (∀ g, IsConjBySubgroup (ConstantFixingSubgroup₂ (K := K) (p := p) L0 T) (c g) (om g)) →
    F0 ≤ d.ker.map om → ∃ F1 : Subgroup (TowerAutomorphismGroup L0 T), Add.IsOpenGaloisMap (K := K) (p := p) om F1 S0

def OpenMapOfRingMap : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A),
    CapSet (K := K) (p := p) L0 T l g ka S → 1 ≤ n →
  ∀ pi : L →+* HE.Cl K,
    (∀ (e : TowerAutomorphismGroup L0 T) (g : HE.GK K), LiftsOnConstants (K := K) (p := p) e g → ∀ y y' : L,
      e (algebraMap L T y) = algebraMap L T y' → pi y' = g (pi y)) →
    (∀ f ∈ ConstantFixingSubgroup₂ (K := K) (p := p) L0 T, ∀ W : ValuationSubring T, Add.IsPlaceAwayFrom (K := K) (p := p) S T W →
      (∀ t, f t ∈ W ↔ t ∈ W) → f = 1) →
    ∃ (om : HE.GK K →* TowerAutomorphismGroup L0 T) (F0 : Subgroup (TowerAutomorphismGroup L0 T)) (S0 : Set (ValuationSubring K)),
      Add.IsOpenGaloisMap (K := K) (p := p) om F0 S0 ∧ ∃ piT : T →+* HE.Cl K, (∀ y, piT (algebraMap L T y) = pi y) ∧
        ∀ g t, piT (om g t) = g (piT t)


namespace Add
variable {K : Type} [Field K] {p : ℕ} {L A : Type} [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
def HasRootsPrimeToP (T : IntermediateField L A) (a : T) : Prop :=
  ∀ m : ℕ, 1 ≤ m → Nat.Coprime m p → ∃ r : T, r ^ m = a
end Add

def UnitsHavePrimeToPRoots : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A),
    CapSet (K := K) (p := p) L0 T l g ka S → 1 ≤ n → Add.HasPrimeRoots (K := K) (p := p) S T →
  ∀ (om : HE.GK K →* TowerAutomorphismGroup L0 T) (F0 : Subgroup (TowerAutomorphismGroup L0 T)) (S0 : Set (ValuationSubring K)),
    Add.IsOpenGaloisMap (K := K) (p := p) om F0 S0 →
  ∀ a : T, IsUnitOffCusps₂ (K := K) (p := p) S T a → Add.HasRootsPrimeToP (p := p) T a

def KummerPartnerUnique : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A),
    CapSet (K := K) (p := p) L0 T l g ka S → 1 ≤ n → Add.HasPrimeRoots (K := K) (p := p) S T →
  ∀ (om : HE.GK K →* TowerAutomorphismGroup L0 T) (F0 : Subgroup (TowerAutomorphismGroup L0 T)) (S0 : Set (ValuationSubring K)),
    Add.IsOpenGaloisMap (K := K) (p := p) om F0 S0 →
  ∀ (si : kF (K := K) p →+* kF (K := K) p) (a : T) (a' a'' : HE.Cl K), Add.HasRootsPrimeToP (p := p) T a → Add.CompatibleRootsCondition (K := K) (p := p) om si a a' → Add.CompatibleRootsCondition (K := K) (p := p) om si a a'' → a' = a''

def KummerPartnerMulInv : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A),
    CapSet (K := K) (p := p) L0 T l g ka S → 1 ≤ n → Add.HasPrimeRoots (K := K) (p := p) S T →
  ∀ (om : HE.GK K →* TowerAutomorphismGroup L0 T) (F0 : Subgroup (TowerAutomorphismGroup L0 T)) (S0 : Set (ValuationSubring K)),
    Add.IsOpenGaloisMap (K := K) (p := p) om F0 S0 →
  ∀ (si : kF (K := K) p →+* kF (K := K) p) (a b : T) (a' b' : HE.Cl K), Add.HasRootsPrimeToP (p := p) T a → Add.CompatibleRootsCondition (K := K) (p := p) om si a a' → Add.CompatibleRootsCondition (K := K) (p := p) om si b b' →
    Add.CompatibleRootsCondition (K := K) (p := p) om si (a * b) (a' * b') ∧ Add.CompatibleRootsCondition (K := K) (p := p) om si a⁻¹ a'⁻¹

def KummerPartnerConstants : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A),
    CapSet (K := K) (p := p) L0 T l g ka S → 1 ≤ n → Add.HasPrimeRoots (K := K) (p := p) S T →
  ∀ (om : HE.GK K →* TowerAutomorphismGroup L0 T) (F0 : Subgroup (TowerAutomorphismGroup L0 T)) (S0 : Set (ValuationSubring K)),
    Add.IsOpenGaloisMap (K := K) (p := p) om F0 S0 →
  ∀ (si : kF (K := K) p →+* kF (K := K) p) (c : kF (K := K) p), c ≠ 0 → Add.CompatibleRootsCondition (K := K) (p := p) om si (constantsToIntermediateField (K := K) (p := p) T c) (si c : HE.Cl K)

def KummerPartnerEquivariant : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A),
    CapSet (K := K) (p := p) L0 T l g ka S → 1 ≤ n → Add.HasPrimeRoots (K := K) (p := p) S T →
  ∀ (om : HE.GK K →* TowerAutomorphismGroup L0 T) (F0 : Subgroup (TowerAutomorphismGroup L0 T)) (S0 : Set (ValuationSubring K)),
    Add.IsOpenGaloisMap (K := K) (p := p) om F0 S0 →
  ∀ (si : kF (K := K) p →+* kF (K := K) p) (a : T) (a' : HE.Cl K) (g : HE.GK K), Add.CompatibleRootsCondition (K := K) (p := p) om si a a' → Add.CompatibleRootsCondition (K := K) (p := p) om si (om g a) (g a')

def KummerPartnerConstantOfConstant : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A),
    CapSet (K := K) (p := p) L0 T l g ka S → 1 ≤ n → Add.HasPrimeRoots (K := K) (p := p) S T →
  ∀ (om : HE.GK K →* TowerAutomorphismGroup L0 T) (F0 : Subgroup (TowerAutomorphismGroup L0 T)) (S0 : Set (ValuationSubring K)),
    Add.IsOpenGaloisMap (K := K) (p := p) om F0 S0 →
  ∀ (si : kF (K := K) p →+* kF (K := K) p) (a : T) (a' : HE.Cl K), Add.HasRootsPrimeToP (p := p) T a → Add.CompatibleRootsCondition (K := K) (p := p) om si a a' → a' ∈ kF (K := K) p → a ∈ Set.range (constantsToIntermediateField (K := K) (p := p) T)

def KummerPartnerFrobeniusTwist : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A),
    CapSet (K := K) (p := p) L0 T l g ka S → 1 ≤ n → Add.HasPrimeRoots (K := K) (p := p) S T →
  ∀ (om : HE.GK K →* TowerAutomorphismGroup L0 T) (F0 : Subgroup (TowerAutomorphismGroup L0 T)) (S0 : Set (ValuationSubring K)),
    Add.IsOpenGaloisMap (K := K) (p := p) om F0 S0 →
  ∀ (si si' : kF (K := K) p →+* kF (K := K) p) (a : T) (a' : HE.Cl K),
    (∀ c, (si' c : HE.Cl K) = (si c : HE.Cl K) ^ p) → (Add.CompatibleRootsCondition (K := K) (p := p) om si a a' ↔ Add.CompatibleRootsCondition (K := K) (p := p) om si' a (a' ^ p))

def GaloisMovesRootOfNonconstant : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A),
    CapSet (K := K) (p := p) L0 T l g ka S → 1 ≤ n → Add.HasPrimeRoots (K := K) (p := p) S T →
  ∀ (om : HE.GK K →* TowerAutomorphismGroup L0 T) (F0 : Subgroup (TowerAutomorphismGroup L0 T)) (S0 : Set (ValuationSubring K)),
    Add.IsOpenGaloisMap (K := K) (p := p) om F0 S0 →
  ∀ a : T, a ∉ Set.range (constantsToIntermediateField (K := K) (p := p) T) → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → Nat.Coprime N p → ∀ s : T, s ^ N = a →
    ∃ ga ∈ GeometricGaloisSubgroup₅ K p, ∃ et : kF (K := K) p, et ^ N = 1 ∧ et ^ 2 ≠ 1 ∧ om ga s = constantsToIntermediateField (K := K) (p := p) T et * s

def TwistsFrobeniusOrbitOfProduct : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A),
    CapSet (K := K) (p := p) L0 T l g ka S → 1 ≤ n → Add.HasPrimeRoots (K := K) (p := p) S T →
  ∀ (om : HE.GK K →* TowerAutomorphismGroup L0 T) (F0 : Subgroup (TowerAutomorphismGroup L0 T)) (S0 : Set (ValuationSubring K)),
    Add.IsOpenGaloisMap (K := K) (p := p) om F0 S0 →
  ∀ (s1 s2 s3 : kF (K := K) p →+* kF (K := K) p) (a b : T) (a' b' c' : HE.Cl K), Add.HasRootsPrimeToP (p := p) T a → Add.HasRootsPrimeToP (p := p) T b →
    a ∉ Set.range (constantsToIntermediateField (K := K) (p := p) T) → b ∉ Set.range (constantsToIntermediateField (K := K) (p := p) T) → a * b ∉ Set.range (constantsToIntermediateField (K := K) (p := p) T) →
    Add.CompatibleRootsCondition (K := K) (p := p) om s1 a a' → Add.CompatibleRootsCondition (K := K) (p := p) om s2 b b' → Add.CompatibleRootsCondition (K := K) (p := p) om s3 (a * b) c' →
    ∃ e : ℕ, (∀ c, (s1 c : HE.Cl K) = (s2 c : HE.Cl K) ^ (p ^ e)) ∨ ∀ c, (s2 c : HE.Cl K) = (s1 c : HE.Cl K) ^ (p ^ e)

def TwistsFrobeniusOrbitAtUnit : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A),
    CapSet (K := K) (p := p) L0 T l g ka S → 1 ≤ n → Add.HasPrimeRoots (K := K) (p := p) S T →
  ∀ (om : HE.GK K →* TowerAutomorphismGroup L0 T) (F0 : Subgroup (TowerAutomorphismGroup L0 T)) (S0 : Set (ValuationSubring K)),
    Add.IsOpenGaloisMap (K := K) (p := p) om F0 S0 →
  ∀ (s1 s2 : kF (K := K) p →+* kF (K := K) p) (a : T) (a' a'' : HE.Cl K), Add.HasRootsPrimeToP (p := p) T a → a ∉ Set.range (constantsToIntermediateField (K := K) (p := p) T) →
    Add.CompatibleRootsCondition (K := K) (p := p) om s1 a a' → Add.CompatibleRootsCondition (K := K) (p := p) om s2 a a'' →
    ∃ e : ℕ, (∀ c, (s1 c : HE.Cl K) = (s2 c : HE.Cl K) ^ (p ^ e)) ∨ ∀ c, (s2 c : HE.Cl K) = (s1 c : HE.Cl K) ^ (p ^ e)


def OpenSubgroupKeepsCuspPlaces : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A),
    CapSet (K := K) (p := p) L0 T l g ka S → 1 ≤ n → Add.HasPrimeRoots (K := K) (p := p) S T →
  ∀ (om : HE.GK K →* TowerAutomorphismGroup L0 T) (F0 : Subgroup (TowerAutomorphismGroup L0 T)) (S0 : Set (ValuationSubring K)),
    Add.IsOpenGaloisMap (K := K) (p := p) om F0 S0 →
  ∃ H1 : Subgroup (HE.GK K), IsOpen (H1 : Set (HE.GK K)) ∧ ∀ g ∈ H1, ∀ (W : ValuationSubring T) (i : Fin n),
    W.comap (algebraMap L T) = (S i).1 ↔
      (W.comap ((om g : T ≃ₐ[L0] T) : T →+* T)).comap (algebraMap L T) = (S i).1

end G
end PadicSections
