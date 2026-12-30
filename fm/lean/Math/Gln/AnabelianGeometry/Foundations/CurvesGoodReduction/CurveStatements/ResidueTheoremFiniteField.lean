import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.RiemannRochResidueMaps

namespace PadicSections
namespace V

open B

def ResidueSumZeroFiniteClosure : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsAlgebraicOverFiniteField k → IsFunField k F → ∀ r : HPlace k F → KaehlerDifferential k F →ₗ[k] k,
    (∀ V, IsResidueMapAt V (r V)) →
    ∀ ω : KaehlerDifferential k F, {V | r V ω ≠ 0}.Finite ∧ ∑ᶠ V : HPlace k F, r V ω = 0

def HolomorphicFormsDimFiniteClosure₂ : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsAlgebraicOverFiniteField k → IsFunField k F → ∀ g : ℕ, IsGenus k F g →
    FiniteDimensional k (O.BoundedPoleForms k F 0) ∧ Module.finrank k (O.BoundedPoleForms k F 0) = g

def ResidueTheoremFiniteClosure : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsAlgebraicOverFiniteField k → IsFunField k F → (∀ V : HPlace k F, ∃ r, IsResidueMapAt V r) ∧
    ∀ r : HPlace k F → KaehlerDifferential k F →ₗ[k] k, (∀ V, IsResidueMapAt V (r V)) →
      ∀ ω : KaehlerDifferential k F, {V | r V ω ≠ 0}.Finite ∧ ∑ᶠ V : HPlace k F, r V ω = 0

def HurwitzCyclicCover : Prop := ∀ (k F F' : Type) [Field k] [IsAlgClosed k] [Field F] [Field F']
  [Algebra k F] [Algebra k F'] [Algebra F F'] [IsScalarTower k F F'], IsFunField k F →
    IsFunField k F' → ∀ N : ℕ, (N : k) ≠ 0 → ∀ _c : O.CycCov (k := k) (F := F) N F',
    ∀ g g' : ℕ, IsGenus k F g → IsGenus k F' g' → (g' : ℤ) - 1 = (N : ℤ) * ((g : ℤ) - 1)

def FormDivisorExistsFiniteClosure : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsAlgebraicOverFiniteField k → IsFunField k F → ∀ ω : KaehlerDifferential k F, ω ≠ 0 →
    ∃ K : HDiv k F, ∀ E : HDiv k F, O.FormIn E ω ↔ -K ≤ E

def FormDivisorOfResidueMaps₂ : Prop := CurveBasicProperties.{0} → ResidueMapExists₂ → FormDivisorExistsFiniteClosure

def RiemannRochCanonicalOfResidues : Prop :=
  CurveBasicProperties.{0} → RiemannRochAlgClosed.{0} → ResidueMapExists₂ → FormDivisorExistsFiniteClosure → ResidueSumZeroFiniteClosure → RiemannRochCanonicalFiniteClosure

def HolomorphicFormsDimOfRiemannRoch : Prop := CurveBasicProperties.{0} → RiemannRochCanonicalFiniteClosure → HolomorphicFormsDimFiniteClosure₂

def HurwitzCyclicCoverOfRiemannRoch : Prop := CurveBasicProperties.{0} → RiemannRochAlgClosed.{0} → HurwitzCyclicCover

theorem residueTheorem_of_residueSum (hE : ResidueMapExists₂) (hS : ResidueSumZeroFiniteClosure) : ResidueTheoremFiniteClosure := by
  intro k F _ _ _ _ hk hF
  exact ⟨hE k F hF, fun r hr ω => hS k F hk hF r hr ω⟩

def CurveTheoremsFiniteClosure : Prop :=
  RiemannRochCanonicalFiniteClosure ∧ HolomorphicFormsDimFiniteClosure₂ ∧ ResidueMapExists₂ ∧ FormDivisorExistsFiniteClosure ∧ ResidueSumZeroFiniteClosure ∧ ResidueTheoremFiniteClosure ∧ HurwitzCyclicCover

theorem curveTheorems_of_residueSum (hB : CurveBasicProperties.{0}) (hRR : RiemannRochAlgClosed.{0}) (hS : ResidueSumZeroFiniteClosure) (sE : ResidueMapExistsOfBaseFacts)
    (sF : FormDivisorOfResidueMaps₂) (sK : RiemannRochCanonicalOfResidues) (sH : HolomorphicFormsDimOfRiemannRoch) (sU : HurwitzCyclicCoverOfRiemannRoch) : CurveTheoremsFiniteClosure := by
  have hE := sE hB
  have hF := sF hB hE
  have hK := sK hB hRR hE hF hS
  exact ⟨hK, sH hB hK, hE, hF, hS, residueTheorem_of_residueSum hE hS, sU hB hRR⟩

end V
end PadicSections
