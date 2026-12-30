import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.RationalityReduction

noncomputable section

namespace PadicSections
namespace G
namespace GeometricTowerFields

open B CurveTraceFormula EigenvalueRatioUnit

variable (p : ℕ) (K : Type) [Field K]

abbrev kk : Subfield (HE.Cl K) := Subfield.closure (HE.kSet (K := K) p)

abbrev LL : IntermediateField K (HE.Cl K) :=
  IntermediateField.adjoin K ((kk p K : Subfield (HE.Cl K)) : Set (HE.Cl K))

instance algebra_constants_constantExtension : Algebra (kk p K) (LL p K) :=
  (RingHom.codRestrict (kk p K).subtype (LL p K)
    (fun x => IntermediateField.subset_adjoin K _ x.2)).toAlgebra

def SL (S : Set (ValuationSubring K)) : Set (HPlace (kk p K) (LL p K)) :=
  {x | x.1.comap (algebraMap K (LL p K)) ∈ S}

def piK (x : HPlace (kk p K) (LL p K)) : ValuationSubring K := x.1.comap (algebraMap K (LL p K))

abbrev TT (l : ℕ) (S : Set (ValuationSubring K)) : IntermediateField (LL p K) (HE.Cl K) :=
  twT (kk p K) (LL p K) (HE.Cl K) l (SL p K S)

variable {p K}

def IsRestrictionToTower {l : ℕ} {S : Set (ValuationSubring K)} (σ : HE.GK K)
    (g : towerGaloisGroup₂ (kk p K) (LL p K) (HE.Cl K) l (SL p K S)) : Prop :=
  ∀ x : TT p K l S, ((g x : TT p K l S) : HE.Cl K) = σ (x : HE.Cl K)

def IsTowerRestriction {l : ℕ} {S : Set (ValuationSubring K)} (σ : HE.GK K) (ph : RingAut (TT p K l S)) : Prop :=
  ∀ x : TT p K l S, ((ph x : TT p K l S) : HE.Cl K) = σ (x : HE.Cl K)

def Cmp {O E : Type} [CommRing O] [Field E] (ι : O →+* E) {n : ℕ} (M : Matrix (Fin n) (Fin n) E)
    (f : (Fin n → O) → (Fin n → O)) : Prop :=
  ∀ v, (fun i => ι (f v i)) = M.mulVec (fun i => ι (v i))

def ConstP : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E],
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (n : ℕ) (R : HE.GK K →* Matrix.GeneralLinearGroup (Fin n) E),
    (∀ i j, Continuous fun g => (R g : Matrix (Fin n) (Fin n) E) i j) →
    (∀ g i j, HR.IsIntegralOverPadicInt l ((R g : Matrix (Fin n) (Fin n) E) i j)) →
    (∀ g i j, HE.InPrimeSqIntegralClosure l ((R g : Matrix (Fin n) (Fin n) E) i j - (1 : Matrix (Fin n) (Fin n) E) i j)) →
  ∀ S : Set (ValuationSubring K), S.Finite → (⊤ : ValuationSubring K) ∉ S → 3 ≤ S.ncard →
    (∀ s : ValuationSubring (HE.Cl K), s ≠ ⊤ → HE.below s ∉ S → ∀ g, HE.InertAt g s → R g = 1) →
  IsAlgClosed (kk p K) ∧ PadicSections.V.IsAlgebraicOverFiniteField (kk p K) ∧ IsFunField (kk p K) (LL p K) ∧
    IsAlgClosed (HE.Cl K) ∧ Algebra.IsAlgebraic (LL p K) (HE.Cl K) ∧ ((l : kk p K) ≠ 0)

def PlacesOverHyperbolicCondition : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E],
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (n : ℕ) (R : HE.GK K →* Matrix.GeneralLinearGroup (Fin n) E),
    (∀ i j, Continuous fun g => (R g : Matrix (Fin n) (Fin n) E) i j) →
    (∀ g i j, HR.IsIntegralOverPadicInt l ((R g : Matrix (Fin n) (Fin n) E) i j)) →
    (∀ g i j, HE.InPrimeSqIntegralClosure l ((R g : Matrix (Fin n) (Fin n) E) i j - (1 : Matrix (Fin n) (Fin n) E) i j)) →
  ∀ S : Set (ValuationSubring K), S.Finite → (⊤ : ValuationSubring K) ∉ S → 3 ≤ S.ncard →
    (∀ s : ValuationSubring (HE.Cl K), s ≠ ⊤ → HE.below s ∉ S → ∀ g, HE.InertAt g s → R g = 1) →
  twHypS (SL p K S) ∧ (SL p K S).Nonempty

def PadicIntegerRingExists : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E],
  ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (_ : IsDiscreteValuationRing O)
    (_ : Algebra ℤ_[l] O) (_ : Module.Finite ℤ_[l] O) (ι : O →+* E),
    Function.Injective ι ∧ ∀ x : E, HR.IsIntegralOverPadicInt l x → x ∈ Set.range ι

def LiftP : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E],
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (n : ℕ) (R : HE.GK K →* Matrix.GeneralLinearGroup (Fin n) E),
    (∀ i j, Continuous fun g => (R g : Matrix (Fin n) (Fin n) E) i j) →
    (∀ g i j, HR.IsIntegralOverPadicInt l ((R g : Matrix (Fin n) (Fin n) E) i j)) →
    (∀ g i j, HE.InPrimeSqIntegralClosure l ((R g : Matrix (Fin n) (Fin n) E) i j - (1 : Matrix (Fin n) (Fin n) E) i j)) →
  ∀ S : Set (ValuationSubring K), S.Finite → (⊤ : ValuationSubring K) ∉ S → 3 ≤ S.ncard →
    (∀ s : ValuationSubring (HE.Cl K), s ≠ ⊤ → HE.below s ∉ S → ∀ g, HE.InertAt g s → R g = 1) →
  ∀ g : towerGaloisGroup₂ (kk p K) (LL p K) (HE.Cl K) l (SL p K S), ∃ σ : HE.GK K, IsRestrictionToTower σ g

def RepTrivialOverTower : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E],
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (n : ℕ) (R : HE.GK K →* Matrix.GeneralLinearGroup (Fin n) E),
    (∀ i j, Continuous fun g => (R g : Matrix (Fin n) (Fin n) E) i j) →
    (∀ g i j, HR.IsIntegralOverPadicInt l ((R g : Matrix (Fin n) (Fin n) E) i j)) →
    (∀ g i j, HE.InPrimeSqIntegralClosure l ((R g : Matrix (Fin n) (Fin n) E) i j - (1 : Matrix (Fin n) (Fin n) E) i j)) →
  ∀ S : Set (ValuationSubring K), S.Finite → (⊤ : ValuationSubring K) ∉ S → 3 ≤ S.ncard →
    (∀ s : ValuationSubring (HE.Cl K), s ≠ ⊤ → HE.below s ∉ S → ∀ g, HE.InertAt g s → R g = 1) →
  ∀ σ : HE.GK K, (∀ x : TT p K l S, σ (x : HE.Cl K) = x) → R σ = 1

def PhP : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E],
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (n : ℕ) (R : HE.GK K →* Matrix.GeneralLinearGroup (Fin n) E),
    (∀ i j, Continuous fun g => (R g : Matrix (Fin n) (Fin n) E) i j) →
    (∀ g i j, HR.IsIntegralOverPadicInt l ((R g : Matrix (Fin n) (Fin n) E) i j)) →
    (∀ g i j, HE.InPrimeSqIntegralClosure l ((R g : Matrix (Fin n) (Fin n) E) i j - (1 : Matrix (Fin n) (Fin n) E) i j)) →
  ∀ S : Set (ValuationSubring K), S.Finite → (⊤ : ValuationSubring K) ∉ S → 3 ≤ S.ncard →
    (∀ s : ValuationSubring (HE.Cl K), s ≠ ⊤ → HE.below s ∉ S → ∀ g, HE.InertAt g s → R g = 1) →
  ∃ (ph0 : HE.GK K) (ph : RingAut (TT p K l S)), IsTowerRestriction ph0 ph ∧ twFrob (Nat.card ka) ph

def IntegralTowerRepresentation : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E],
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (n : ℕ) (R : HE.GK K →* Matrix.GeneralLinearGroup (Fin n) E),
    (∀ i j, Continuous fun g => (R g : Matrix (Fin n) (Fin n) E) i j) →
    (∀ g i j, HR.IsIntegralOverPadicInt l ((R g : Matrix (Fin n) (Fin n) E) i j)) →
    (∀ g i j, HE.InPrimeSqIntegralClosure l ((R g : Matrix (Fin n) (Fin n) E) i j - (1 : Matrix (Fin n) (Fin n) E) i j)) →
  ∀ S : Set (ValuationSubring K), S.Finite → (⊤ : ValuationSubring K) ∉ S → 3 ≤ S.ncard →
    (∀ s : ValuationSubring (HE.Cl K), s ≠ ⊤ → HE.below s ∉ S → ∀ g, HE.InertAt g s → R g = 1) →
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[l] O]
      [Module.Finite ℤ_[l] O] (ι : O →+* E), Function.Injective ι →
      (∀ x : E, HR.IsIntegralOverPadicInt l x → x ∈ Set.range ι) →
  ∀ (ph0 : HE.GK K) (ph : RingAut (TT p K l S)), IsTowerRestriction ph0 ph → twFrob (Nat.card ka) ph →
    (∀ g : towerGaloisGroup₂ (kk p K) (LL p K) (HE.Cl K) l (SL p K S), ∃ σ : HE.GK K, IsRestrictionToTower σ g) →
    (∀ σ : HE.GK K, (∀ x : TT p K l S, σ (x : HE.Cl K) = x) → R σ = 1) →
    ∃ (ρ : Representation O (towerGaloisGroup₂ (kk p K) (LL p K) (HE.Cl K) l (SL p K S)) (Fin n → O)) (Φ : (Fin n → O) ≃ₗ[O] (Fin n → O)),
      (∀ (g : towerGaloisGroup₂ (kk p K) (LL p K) (HE.Cl K) l (SL p K S)) (σ : HE.GK K), IsRestrictionToTower σ g → Cmp ι (R σ : Matrix (Fin n) (Fin n) E) (ρ g)) ∧
      Cmp ι (R ph0 : Matrix (Fin n) (Fin n) E) Φ

def OpenKernelsModPrimePower : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E],
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (n : ℕ) (R : HE.GK K →* Matrix.GeneralLinearGroup (Fin n) E),
    (∀ i j, Continuous fun g => (R g : Matrix (Fin n) (Fin n) E) i j) →
    (∀ g i j, HR.IsIntegralOverPadicInt l ((R g : Matrix (Fin n) (Fin n) E) i j)) →
    (∀ g i j, HE.InPrimeSqIntegralClosure l ((R g : Matrix (Fin n) (Fin n) E) i j - (1 : Matrix (Fin n) (Fin n) E) i j)) →
  ∀ S : Set (ValuationSubring K), S.Finite → (⊤ : ValuationSubring K) ∉ S → 3 ≤ S.ncard →
    (∀ s : ValuationSubring (HE.Cl K), s ≠ ⊤ → HE.below s ∉ S → ∀ g, HE.InertAt g s → R g = 1) →
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[l] O]
      [Module.Finite ℤ_[l] O] (ι : O →+* E), Function.Injective ι →
      (∀ x : E, HR.IsIntegralOverPadicInt l x → x ∈ Set.range ι) →
  ∀ (ph0 : HE.GK K) (ph : RingAut (TT p K l S)), IsTowerRestriction ph0 ph → twFrob (Nat.card ka) ph →
  ∀ (ρ : Representation O (towerGaloisGroup₂ (kk p K) (LL p K) (HE.Cl K) l (SL p K S)) (Fin n → O)) (Φ : (Fin n → O) ≃ₗ[O] (Fin n → O)),
      (∀ g : towerGaloisGroup₂ (kk p K) (LL p K) (HE.Cl K) l (SL p K S), ∃ σ : HE.GK K, IsRestrictionToTower σ g) →
      (∀ σ : HE.GK K, (∀ x : TT p K l S, σ (x : HE.Cl K) = x) → R σ = 1) →
      (∀ (g : towerGaloisGroup₂ (kk p K) (LL p K) (HE.Cl K) l (SL p K S)) (σ : HE.GK K), IsRestrictionToTower σ g → Cmp ι (R σ : Matrix (Fin n) (Fin n) E) (ρ g)) →
      Cmp ι (R ph0 : Matrix (Fin n) (Fin n) E) Φ →
    ∀ c : ℕ, ∃ U : Subgroup (towerGaloisGroup₂ (kk p K) (LL p K) (HE.Cl K) l (SL p K S)), IsOpen (U : Set (towerGaloisGroup₂ (kk p K) (LL p K) (HE.Cl K) l (SL p K S))) ∧
      ∀ u ∈ U, ∀ v, ρ u v - v ∈ (Ideal.span {(l : O) ^ c}) • (⊤ : Submodule O (Fin n → O))

def FrobeniusConjugationCompatible : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E],
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (n : ℕ) (R : HE.GK K →* Matrix.GeneralLinearGroup (Fin n) E),
    (∀ i j, Continuous fun g => (R g : Matrix (Fin n) (Fin n) E) i j) →
    (∀ g i j, HR.IsIntegralOverPadicInt l ((R g : Matrix (Fin n) (Fin n) E) i j)) →
    (∀ g i j, HE.InPrimeSqIntegralClosure l ((R g : Matrix (Fin n) (Fin n) E) i j - (1 : Matrix (Fin n) (Fin n) E) i j)) →
  ∀ S : Set (ValuationSubring K), S.Finite → (⊤ : ValuationSubring K) ∉ S → 3 ≤ S.ncard →
    (∀ s : ValuationSubring (HE.Cl K), s ≠ ⊤ → HE.below s ∉ S → ∀ g, HE.InertAt g s → R g = 1) →
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[l] O]
      [Module.Finite ℤ_[l] O] (ι : O →+* E), Function.Injective ι →
      (∀ x : E, HR.IsIntegralOverPadicInt l x → x ∈ Set.range ι) →
  ∀ (ph0 : HE.GK K) (ph : RingAut (TT p K l S)), IsTowerRestriction ph0 ph → twFrob (Nat.card ka) ph →
  ∀ (ρ : Representation O (towerGaloisGroup₂ (kk p K) (LL p K) (HE.Cl K) l (SL p K S)) (Fin n → O)) (Φ : (Fin n → O) ≃ₗ[O] (Fin n → O)),
      (∀ g : towerGaloisGroup₂ (kk p K) (LL p K) (HE.Cl K) l (SL p K S), ∃ σ : HE.GK K, IsRestrictionToTower σ g) →
      (∀ σ : HE.GK K, (∀ x : TT p K l S, σ (x : HE.Cl K) = x) → R σ = 1) →
      (∀ (g : towerGaloisGroup₂ (kk p K) (LL p K) (HE.Cl K) l (SL p K S)) (σ : HE.GK K), IsRestrictionToTower σ g → Cmp ι (R σ : Matrix (Fin n) (Fin n) E) (ρ g)) →
      Cmp ι (R ph0 : Matrix (Fin n) (Fin n) E) Φ →
    ∀ g g', twIsConj ph g g' → ∀ v, Φ (ρ g v) = ρ g' (Φ v)

def TracesAtFixedPlaces : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E],
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (n : ℕ) (R : HE.GK K →* Matrix.GeneralLinearGroup (Fin n) E),
    (∀ i j, Continuous fun g => (R g : Matrix (Fin n) (Fin n) E) i j) →
    (∀ g i j, HR.IsIntegralOverPadicInt l ((R g : Matrix (Fin n) (Fin n) E) i j)) →
    (∀ g i j, HE.InPrimeSqIntegralClosure l ((R g : Matrix (Fin n) (Fin n) E) i j - (1 : Matrix (Fin n) (Fin n) E) i j)) →
  ∀ S : Set (ValuationSubring K), S.Finite → (⊤ : ValuationSubring K) ∉ S → 3 ≤ S.ncard →
    (∀ s : ValuationSubring (HE.Cl K), s ≠ ⊤ → HE.below s ∉ S → ∀ g, HE.InertAt g s → R g = 1) →
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[l] O]
      [Module.Finite ℤ_[l] O] (ι : O →+* E), Function.Injective ι →
      (∀ x : E, HR.IsIntegralOverPadicInt l x → x ∈ Set.range ι) →
  ∀ (ph0 : HE.GK K) (ph : RingAut (TT p K l S)), IsTowerRestriction ph0 ph → twFrob (Nat.card ka) ph →
  ∀ (ρ : Representation O (towerGaloisGroup₂ (kk p K) (LL p K) (HE.Cl K) l (SL p K S)) (Fin n → O)) (Φ : (Fin n → O) ≃ₗ[O] (Fin n → O)),
      (∀ g : towerGaloisGroup₂ (kk p K) (LL p K) (HE.Cl K) l (SL p K S), ∃ σ : HE.GK K, IsRestrictionToTower σ g) →
      (∀ σ : HE.GK K, (∀ x : TT p K l S, σ (x : HE.Cl K) = x) → R σ = 1) →
      (∀ (g : towerGaloisGroup₂ (kk p K) (LL p K) (HE.Cl K) l (SL p K S)) (σ : HE.GK K), IsRestrictionToTower σ g → Cmp ι (R σ : Matrix (Fin n) (Fin n) E) (ρ g)) →
      Cmp ι (R ph0 : Matrix (Fin n) (Fin n) E) Φ →
    ∀ j : ℕ, 1 ≤ j → ∀ (W : towerPlace (kk p K) (LL p K) (HE.Cl K) l (SL p K S)) (g : towerGaloisGroup₂ (kk p K) (LL p K) (HE.Cl K) l (SL p K S))
      (x : HPlace (kk p K) (LL p K)),
      x ∉ SL p K S → phFix (ph ^ j) x → lies W x → keeps (ph ^ j) g W →
      ι (LinearMap.trace O _ (dualRep ρ g ∘ₗ ((Φ ^ j).symm : (Fin n → O) →ₗ[O] (Fin n → O)).dualMap)) =
        trF R (piK p K x) (j / placeDegreeLog (Nat.card ka) (piK p K x))

def FixedPlaceCount : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E],
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (n : ℕ) (R : HE.GK K →* Matrix.GeneralLinearGroup (Fin n) E),
    (∀ i j, Continuous fun g => (R g : Matrix (Fin n) (Fin n) E) i j) →
    (∀ g i j, HR.IsIntegralOverPadicInt l ((R g : Matrix (Fin n) (Fin n) E) i j)) →
    (∀ g i j, HE.InPrimeSqIntegralClosure l ((R g : Matrix (Fin n) (Fin n) E) i j - (1 : Matrix (Fin n) (Fin n) E) i j)) →
  ∀ S : Set (ValuationSubring K), S.Finite → (⊤ : ValuationSubring K) ∉ S → 3 ≤ S.ncard →
    (∀ s : ValuationSubring (HE.Cl K), s ≠ ⊤ → HE.below s ∉ S → ∀ g, HE.InertAt g s → R g = 1) →
  ∀ (ph0 : HE.GK K) (ph : RingAut (TT p K l S)), IsTowerRestriction ph0 ph → twFrob (Nat.card ka) ph →
    ∀ j : ℕ, 1 ≤ j → {x : HPlace (kk p K) (LL p K) | x ∉ SL p K S ∧ phFix (ph ^ j) x}.Finite →
      {s : ValuationSubring K | s ≠ ⊤ ∧ s ∉ S ∧ placeDegreeLog (Nat.card ka) s ∣ j}.Finite ∧
      ∀ f : ValuationSubring K → E,
        ∑ᶠ x ∈ {x : HPlace (kk p K) (LL p K) | x ∉ SL p K S ∧ phFix (ph ^ j) x}, f (piK p K x) =
          ∑ᶠ (s : ValuationSubring K) (_ : s ≠ ⊤ ∧ s ∉ S ∧ placeDegreeLog (Nat.card ka) s ∣ j),
            (placeDegreeLog (Nat.card ka) s : E) * f s

def H0P : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E],
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (n : ℕ) (R : HE.GK K →* Matrix.GeneralLinearGroup (Fin n) E),
    (∀ i j, Continuous fun g => (R g : Matrix (Fin n) (Fin n) E) i j) →
    (∀ g i j, HR.IsIntegralOverPadicInt l ((R g : Matrix (Fin n) (Fin n) E) i j)) →
    (∀ g i j, HE.InPrimeSqIntegralClosure l ((R g : Matrix (Fin n) (Fin n) E) i j - (1 : Matrix (Fin n) (Fin n) E) i j)) →
  ∀ S : Set (ValuationSubring K), S.Finite → (⊤ : ValuationSubring K) ∉ S → 3 ≤ S.ncard →
    (∀ s : ValuationSubring (HE.Cl K), s ≠ ⊤ → HE.below s ∉ S → ∀ g, HE.InertAt g s → R g = 1) →
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[l] O]
      [Module.Finite ℤ_[l] O] (ι : O →+* E), Function.Injective ι →
      (∀ x : E, HR.IsIntegralOverPadicInt l x → x ∈ Set.range ι) →
  ∀ (ph0 : HE.GK K) (ph : RingAut (TT p K l S)), IsTowerRestriction ph0 ph → twFrob (Nat.card ka) ph →
  ∀ (ρ : Representation O (towerGaloisGroup₂ (kk p K) (LL p K) (HE.Cl K) l (SL p K S)) (Fin n → O)) (Φ : (Fin n → O) ≃ₗ[O] (Fin n → O)),
      (∀ g : towerGaloisGroup₂ (kk p K) (LL p K) (HE.Cl K) l (SL p K S), ∃ σ : HE.GK K, IsRestrictionToTower σ g) →
      (∀ σ : HE.GK K, (∀ x : TT p K l S, σ (x : HE.Cl K) = x) → R σ = 1) →
      (∀ (g : towerGaloisGroup₂ (kk p K) (LL p K) (HE.Cl K) l (SL p K S)) (σ : HE.GK K), IsRestrictionToTower σ g → Cmp ι (R σ : Matrix (Fin n) (Fin n) E) (ρ g)) →
      Cmp ι (R ph0 : Matrix (Fin n) (Fin n) E) Φ →
    ∀ γ : AlgebraicClosure E, FrobeniusPowerCocycle.IsEigenvalueOnDualInvariants ((algebraMap E (AlgebraicClosure E)).comp ι) ρ Φ γ →
      ∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → HE.below w ∉ S → ∀ g, HE.FrobAt g w →
        Polynomial.eval (γ ^ placeDegreeLog (Nat.card ka) (HE.below w))
          ((Matrix.charpoly (R g⁻¹ : Matrix (Fin n) (Fin n) E)).map (algebraMap E (AlgebraicClosure E))) = 0

theorem geometricTowerSemidirectMap_of_parts (hC : ConstP) (hH : PlacesOverHyperbolicCondition) (hO : PadicIntegerRingExists) (hL : LiftP) (hK : RepTrivialOverTower) (hP : PhP)
    (hR : IntegralTowerRepresentation) (hOp : OpenKernelsModPrimePower) (hCj : FrobeniusConjugationCompatible) (hT : TracesAtFixedPlaces) (hN : FixedPlaceCount) (hZ : H0P) : FrobeniusPowerCocycle.GeometricTowerSemidirectMap := by
  intro l p _ hp hlp E _ _ _ _ _ ka K _ _ _ _ _ hF n R hc hi hl2 S hSf htop h3 hur
  obtain ⟨hk, hCI, hFL, hA, hAlg, hl⟩ := hC l p hp hlp E ka K hF n R hc hi hl2 S hSf htop h3 hur
  obtain ⟨hHyp, hNe⟩ := hH l p hp hlp E ka K hF n R hc hi hl2 S hSf htop h3 hur
  obtain ⟨O, _, _, _, _, _, ι, hι, hιr⟩ := hO l E
  have hLf := hL l p hp hlp E ka K hF n R hc hi hl2 S hSf htop h3 hur
  have hKr := hK l p hp hlp E ka K hF n R hc hi hl2 S hSf htop h3 hur
  obtain ⟨ph0, ph, hph, hFr⟩ := hP l p hp hlp E ka K hF n R hc hi hl2 S hSf htop h3 hur
  obtain ⟨ρ, Φ, hρ, hΦ⟩ := hR l p hp hlp E ka K hF n R hc hi hl2 S hSf htop h3 hur O ι hι hιr
    ph0 ph hph hFr hLf hKr
  refine ⟨kk p K, LL p K, HE.Cl K, inferInstance, inferInstance, algebra_constants_constantExtension p K, inferInstance,
    inferInstance, SL p K S, O, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ι, ph, ρ, Φ, piK p K, hι, hk, hCI, hFL, hA, hAlg, hl, hHyp, hNe, hFr,
    hOp l p hp hlp E ka K hF n R hc hi hl2 S hSf htop h3 hur O ι hι hιr ph0 ph hph hFr ρ Φ hLf hKr hρ hΦ,
    hCj l p hp hlp E ka K hF n R hc hi hl2 S hSf htop h3 hur O ι hι hιr ph0 ph hph hFr ρ Φ hLf hKr hρ hΦ,
    hT l p hp hlp E ka K hF n R hc hi hl2 S hSf htop h3 hur O ι hι hιr ph0 ph hph hFr ρ Φ hLf hKr hρ hΦ,
    hN l p hp hlp E ka K hF n R hc hi hl2 S hSf htop h3 hur ph0 ph hph hFr,
    hZ l p hp hlp E ka K hF n R hc hi hl2 S hSf htop h3 hur O ι hι hιr ph0 ph hph hFr ρ Φ hLf hKr hρ hΦ⟩

end GeometricTowerFields
end G
end PadicSections
