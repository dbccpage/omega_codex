import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.AbelianLayerFibre.GenusStatements
import Gln.AnabelianGeometry.Foundations.Curves.KummerGenus.StepGenus

noncomputable section

namespace PadicSections
namespace G

open B

def grdOne2GenUnr (k X Y : Type) [Field k] [Field X] [Field Y] [Algebra k X] [Algebra k Y]
    [Algebra X Y] : Prop :=
  ∀ (P : HPlace k X) (P' : HPlace k Y), P'.1.comap (algebraMap X Y) = P.1 →
    ∀ t, IsUnif P t → IsUnif P' (algebraMap X Y t)

def AbelianExponentKummerChain : Prop :=
  ∀ (k E E' : Type) [Field k] [Field E] [Field E'] [Algebra k E] [Algebra k E'] [Algebra E E']
    [IsScalarTower k E E'] (p l : ℕ), IsAlgClosed k → p.Prime → CharP k p → l.Prime → l ≠ p →
    FiniteDimensional E E' → IsGalois E E' →
    (∀ σ τ : E' ≃ₐ[E] E', σ * τ = τ * σ) → (∀ σ : E' ≃ₐ[E] E', σ ^ l = 1) →
    ∃ (r : ℕ) (K : ℕ → IntermediateField E E') (y : ℕ → E'), K 0 = ⊥ ∧ K r = ⊤ ∧
      Module.finrank E E' = l ^ r ∧
      ∀ i < r, y i ^ l ∈ K i ∧ y i ∉ K i ∧ K (i + 1) = K i ⊔ IntermediateField.adjoin E {y i}

def UnramifiedIntermediateStep : Prop :=
  ∀ (k F F₁ F₂ F₃ : Type) [Field k] [Field F] [Field F₁] [Field F₂] [Field F₃]
    [Algebra k F] [Algebra k F₁] [Algebra k F₂] [Algebra k F₃]
    [Algebra F F₁] [Algebra F F₂] [Algebra F F₃] [Algebra F₁ F₂] [Algebra F₁ F₃] [Algebra F₂ F₃]
    [IsScalarTower k F F₁] [IsScalarTower k F₁ F₂] [IsScalarTower k F₂ F₃]
    [IsScalarTower F F₁ F₂] [IsScalarTower F₁ F₂ F₃] [IsScalarTower F F₁ F₃] [IsScalarTower F F₂ F₃]
    [IsScalarTower k F F₃],
    FiniteDimensional F F₃ → grdOne2GenUnr k F F₃ → grdOne2GenUnr k F₁ F₂

def UnramifiedKummerDivisorDivisible : Prop :=
  ∀ (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [Algebra F F']
    [IsScalarTower k F F'] (l : ℕ), IsAlgClosed k → l.Prime → IsFunField k F →
    FiniteDimensional F F' → ∀ (y : F') (f : Fˣ), y ^ l = algebraMap F F' (f : F) →
    grdOne2GenUnr k F F' →
    ∃ D : HDiv k F, IsDivOf k F (f : F) D ∧ ∀ V, (l : ℤ) ∣ D V

end G
end PadicSections
