import Mathlib
import Gln.AnabelianGeometry.Foundations.Adeles.FunctionFieldIdeles.HeckeCharacters

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def IsIdDiv (x : Ide ka K) (D : B.HDiv ka K) : Prop :=
  ∀ (V : B.HPlace ka K) (t : K), B.IsUnif V t →
    V.1.valuation ((x : B.HPlace ka K → Kˣ) V : K) = V.1.valuation t ^ D V

variable (ka K) in
def FunctionFieldBasicProperties : Prop :=
  (∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t) ∧
    (∀ D : B.HDiv ka K, FiniteDimensional ka (B.LSp D)) ∧
    (∀ D : B.HDiv ka K, D.deg < 0 → B.LSp D = ⊥) ∧
    Module.finrank ka (B.LSp (0 : B.HDiv ka K)) = 1 ∧
    (∀ a : K, a ≠ 0 → ∃ D : B.HDiv ka K, B.IsDivOf ka K a D) ∧
    (∀ (a : K) (D : B.HDiv ka K), a ≠ 0 → B.IsDivOf ka K a D → D.deg = 0) ∧
    (∀ V : B.HPlace ka K, 1 ≤ V.deg ∧ Nat.card (PlaceResidueField ka K V) = Nat.card ka ^ V.deg) ∧
    (∀ (S : Finset (B.HPlace ka K)) (a : B.HPlace ka K → K) (t : B.HPlace ka K → K) (n : ℤ),
      (∀ V ∈ S, B.IsUnif V (t V)) →
      ∃ x : K, ∀ V ∈ S, V.1.valuation (x - a V) ≤ V.1.valuation (t V) ^ n) ∧
    ∀ x : Ide ka K, ∃ D : B.HDiv ka K, IsIdDiv x D

def Base : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K], B.IsFunField ka K → FunctionFieldBasicProperties ka K

def weilDifferentialLocalForm (om : (B.HPlace ka K → K) →ₗ[ka] ka) (pi : B.HPlace ka K → Kˣ) (K0 : B.HDiv ka K)
    (v : B.HPlace ka K) (y : K) : ka :=
  om (Function.update 0 v ((pi v : K) ^ (-(K0 v) - 1) * y))

def RepartitionDuality : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka), WeilDifferentialData ka K g K0 om →
    (∀ (D : B.HDiv ka K) (φ : Module.Dual ka (B.LSp (K0 - D))),
      ∃ ξ ∈ PadicSections.K.RepartitionSpace ka K, ∀ a : B.LSp (K0 - D), om ((a : K) • ξ) = φ a) ∧
    ∀ (pi : B.HPlace ka K → Kˣ), (∀ V, B.IsUnif V (pi V : K)) → ∀ V : B.HPlace ka K,
      ∃ y ∈ V.1, weilDifferentialLocalForm om pi K0 V y ≠ 0

end FunctionFieldLFunctionRoots
end G
end PadicSections
