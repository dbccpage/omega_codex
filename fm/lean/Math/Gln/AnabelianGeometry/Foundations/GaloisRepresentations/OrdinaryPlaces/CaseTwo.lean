import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.OrdinaryPlaces.OddCase
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.EllAdicLemmas
import Gln.AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.MobiusCoordinateStatement

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def IsGaloisSubfieldIdentification {F : Type} [Field F] (T : IntermediateField (RatFunc F) (HE.Cl (RatFunc F)))
    (φ : HE.Cl T ≃+* HE.Cl (RatFunc F)) (Φ : HE.GK T ≃* T.fixingSubgroup) : Prop :=
  FiniteDimensional (RatFunc F) T ∧ IsGalois (RatFunc F) T ∧
    (∀ x : T, φ (algebraMap T (HE.Cl T) x) = (x : HE.Cl (RatFunc F))) ∧
    Continuous Φ ∧ Continuous Φ.symm ∧
    ∀ (σ : HE.GK T) (x : HE.Cl T), φ (σ x) = (Φ σ : HE.GK (RatFunc F)) (φ x)

def RepRestrictFixingSubgroup {F E : Type} [Field F] [Field E]
    (V : HE.GK (RatFunc F) →* Matrix.GeneralLinearGroup (Fin 2) E)
    (T : IntermediateField (RatFunc F) (HE.Cl (RatFunc F))) (Φ : HE.GK T ≃* T.fixingSubgroup) :
    HE.GK T →* Matrix.GeneralLinearGroup (Fin 2) E :=
  V.comp (T.fixingSubgroup.subtype.comp Φ.toMonoidHom)

def RestrictedRepOrdinarity : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ v : Valuation (EllAdicAlgClosure l) NNReal, v (p : EllAdicAlgClosure l) < 1 →
  ∀ (F : Type) [Field F] [Finite F] [CharP F p]
    (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
    [TopologicalSpace E] [IsModuleTopology ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (V : HE.GK (RatFunc F) →* Matrix.GeneralLinearGroup (Fin 2) E),
    (∀ i k, Continuous fun g => (V g : Matrix (Fin 2) (Fin 2) E) i k) →
    (∀ g i k, IsPadicIntIntegral l ((V g : Matrix (Fin 2) (Fin 2) E) i k)) →
    (∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ → ∀ g, HE.InertAt g w →
      COneMod l V g → V g = 1) →
  ∀ (T : IntermediateField (RatFunc F) (HE.Cl (RatFunc F))) (φ : HE.Cl T ≃+* HE.Cl (RatFunc F))
    (Φ : HE.GK T ≃* T.fixingSubgroup), IsGaloisSubfieldIdentification T φ Φ →
    T.fixingSubgroup ≤ (principalCongruenceSubgroup l E 3).comap V →
  IsUnramifiedOneModCube l (RepRestrictFixingSubgroup V T Φ) ∧
  (∀ w w' : ValuationSubring (HE.Cl T), w ≠ ⊤ → w' ≠ ⊤ →
    w.comap (algebraMap (RatFunc F) (HE.Cl T)) = w'.comap (algebraMap (RatFunc F) (HE.Cl T)) →
    (OrdAt l v j (RepRestrictFixingSubgroup V T Φ) w ↔ OrdAt l v j (RepRestrictFixingSubgroup V T Φ) w')) ∧
  ∀ (w : ValuationSubring (HE.Cl T)) (u : ValuationSubring (HE.Cl (RatFunc F))), w ≠ ⊤ → u ≠ ⊤ →
    w.comap (algebraMap (RatFunc F) (HE.Cl T)) = HE.below u →
    (∀ u' : ValuationSubring (HE.Cl (RatFunc F)), u' ≠ ⊤ → HE.below u' = HE.below u →
      ∀ g, HE.InertAt g u' → V g = 1) →
    (OrdAt l v j (RepRestrictFixingSubgroup V T Φ) w ↔ OrdAt l v j V u)

def ExistsModCubeKernelField : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Field F] [Finite F]
    (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
    [TopologicalSpace E] [IsModuleTopology ℚ_[l] E]
    (V : HE.GK (RatFunc F) →* Matrix.GeneralLinearGroup (Fin 2) E),
    (∀ i k, Continuous fun g => (V g : Matrix (Fin 2) (Fin 2) E) i k) →
    (∀ g i k, IsPadicIntIntegral l ((V g : Matrix (Fin 2) (Fin 2) E) i k)) →
    ∃ (T : IntermediateField (RatFunc F) (HE.Cl (RatFunc F))) (φ : HE.Cl T ≃+* HE.Cl (RatFunc F))
      (Φ : HE.GK T ≃* T.fixingSubgroup), IsGaloisSubfieldIdentification T φ Φ ∧
      T.fixingSubgroup = (principalCongruenceSubgroup l E 3).comap V

def ExistsPlaceOverPoint₂ : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (t₀ : AlgebraicClosure F),
    ∃ u : ValuationSubring (HE.Cl (RatFunc F)), u ≠ ⊤ ∧ LiesOverClosedPoint t₀ u

def OverPointDependsOnPlaceBelow : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (t₀ : AlgebraicClosure F)
    (u u' : ValuationSubring (HE.Cl (RatFunc F))), u ≠ ⊤ → u' ≠ ⊤ → LiesOverClosedPoint t₀ u →
    HE.below u' = HE.below u → LiesOverClosedPoint t₀ u'

def ComapPlaceNeTop : Prop :=
  ∀ (K C : Type) [Field K] [Field C] [Algebra K C] [Algebra.IsAlgebraic K C]
    (w : ValuationSubring (HE.Cl C)), w ≠ ⊤ → w.comap (algebraMap K (HE.Cl C)) ≠ ⊤

def FiniteExtIsFunctionField₂ : Prop :=
  ∀ (p : ℕ) (F : Type) [Field F] [Finite F] [CharP F p] (C : Type) [Field C]
    [Algebra (RatFunc F) C], FiniteDimensional (RatFunc F) C →
    ∃ (ka : Type) (_ : Field ka) (_ : Finite ka) (_ : CharP ka p) (_ : Algebra ka C),
      B.IsFunField ka C

def CharacteristicTwoFamilyData : Prop :=
  ∀ v : Valuation (EllAdicAlgClosure 3) NNReal, v (2 : EllAdicAlgClosure 3) < 1 →
  ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : CharP F 2), 3 ∣ Nat.card F - 1 ∧
  ∃ ch₀ ch₁ chₜ : MulChar F (EllAdicAlgClosure 3), KummerFamilyCharacterData 3 ch₀ ch₁ chₜ ∧
    (∀ (E : Type) [Field E] [Algebra ℚ_[3] E] [FiniteDimensional ℚ_[3] E]
      [TopologicalSpace E] [IsModuleTopology ℚ_[3] E] (j : E →ₐ[ℚ_[3]] EllAdicAlgClosure 3)
      (V : HE.GK (RatFunc F) →* Matrix.GeneralLinearGroup (Fin 2) E),
      IsIntegralRepUnramifiedOffCusps 3 V → CTrace 3 ch₀ ch₁ chₜ j V →
      (∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ → LiesOverZeroOneInfinity w →
        ∃ ta, HE.InertAt ta w ∧ RankTwoCharpolyDiscriminant V ta ≠ 0) ∧
      ((∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ → ∀ g, HE.InertAt g w →
        COneMod 3 V g → V g = 1) →
      ∀ (T : IntermediateField (RatFunc F) (HE.Cl (RatFunc F)))
        (φ : HE.Cl T ≃+* HE.Cl (RatFunc F)) (Φ : HE.GK T ≃* T.fixingSubgroup), IsGaloisSubfieldIdentification T φ Φ →
        T.fixingSubgroup = (principalCongruenceSubgroup 3 E 3).comap V → ¬ TauEqFourOnGeometricPart 2 (RepRestrictFixingSubgroup V T Φ))) ∧
  ∃ t₁ : AlgebraicClosure F, t₁ ≠ 0 ∧ t₁ ≠ 1 ∧
    ∀ d : ℕ, 1 ≤ d → t₁ ^ (Nat.card F ^ d) = t₁ →
      v (KummerFamilyCharacterSum ch₀ ch₁ chₜ (Nat.card F ^ d) t₁ * KummerFamilyCharacterSum ch₀⁻¹ ch₁⁻¹ chₜ⁻¹ (Nat.card F ^ d) t₁) = 1

end FunctionFieldLFunctionRoots
end G
end PadicSections
