import Mathlib
import Gln.AnabelianGeometry.Foundations.Adeles.FunctionFieldIdeles.DivisorsAndWeilDifferentials
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.OrdinaryPlaces.Statements

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def FunctionalEquationOfRepresentation : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E), IsUnramifiedOneModCube l W → ¬ TauEqFourOnGeometricPart p W →
  ∀ (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka), WeilDifferentialData ka K g K0 om →
  ∀ ψ : AddChar ka (EllAdicAlgClosure l), ψ ≠ 1 →
  ∀ pi : B.HPlace ka K → Kˣ, (∀ V, B.IsUnif V (pi V : K)) →
  ∀ x0 : B.HPlace ka K, x0.deg = 1 →
    ∃ la : B.HDiv ka K → EllAdicAlgClosure l, IsHeckeMultiplicative la ∧ HeckeTwistFunctionalEquation g K0 om ψ pi x0 la ∧
      ∀ (x : B.HPlace ka K) (w : ValuationSubring (HE.Cl K)), HE.below w = x.1 →
        ∀ gg : HE.GK K, HE.FrobAt gg w →
          la (Finsupp.single x 1) ^ 2 = j (HE.tau W gg) * ((Nat.card ka ^ x.deg : ℕ) : EllAdicAlgClosure l)

end FunctionFieldLFunctionRoots
end G
end PadicSections
