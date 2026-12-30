import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.Poles.Pole

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def twistedFrobeniusCharpolyEval {ka K : Type} [Field ka] [Field K] [Algebra ka K] {l : ℕ} [Fact l.Prime] {E : Type} [Field E]
    [Algebra ℚ_[l] E] (pi : B.HPlace ka K → Kˣ) (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E) (s : HE.GK K →* (EllAdicAlgClosure l)ˣ)
    (ch : Ide ka K →* (PadicAlgCl l)ˣ) (x : B.HPlace ka K) (b : EllAdicAlgClosure l) : EllAdicAlgClosure l :=
  (b ^ x.deg) ^ 2 - (ch (piE pi (Finsupp.single x 1)) : EllAdicAlgClosure l) * y0 j W s (frX x) * b ^ x.deg +
    (ch (piE pi (Finsupp.single x 1)) : EllAdicAlgClosure l) ^ 2

def PoleLoc : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ (pi : B.HPlace ka K → Kˣ) (E : Type) [Field E] [Algebra ℚ_[l] E]
    (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E) (s : HE.GK K →* (EllAdicAlgClosure l)ˣ),
    (∀ g, (s g : EllAdicAlgClosure l) ^ 2 = j (Matrix.det (W g : Matrix (Fin 2) (Fin 2) E))) →
  ∀ (f T : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ), Disjoint f T →
    ∃ BT : Multiset (EllAdicAlgClosure l), (∀ b ∈ BT, b ≠ 0 ∧ ∃ x ∈ T, twistedFrobeniusCharpolyEval pi j W s ch x b = 0) ∧
      ∀ m : ℕ, 1 ≤ m → tS pi f (y0 j W s) ch m = tS pi (f ∪ T) (y0 j W s) ch m + ps BT m

def PoleUniq : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (A1 B1 A2 B2 : Multiset F), (∀ a ∈ A1 + B1 + A2 + B2, a ≠ 0) →
    (∀ m : ℕ, 1 ≤ m → ps A1 m - ps B1 m = ps A2 m - ps B2 m) → A1 + B2 = A2 + B1

def FunFieldHasInfinitelyManyPlaces : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K], B.IsFunField ka K →
    (Set.univ : Set (B.HPlace ka K)).Infinite

def PoleCheb : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (pi : B.HPlace ka K → Kˣ), (∀ V, B.IsUnif V (pi V : K)) →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E), IsUnramifiedOneModCube l W →
  ∀ s : HE.GK K →* (EllAdicAlgClosure l)ˣ, Continuous (fun g => (s g : EllAdicAlgClosure l)) →
    (∀ g, (s g : EllAdicAlgClosure l) ^ 2 = j (Matrix.det (W g : Matrix (Fin 2) (Fin 2) E))) →
    (∀ g, ‖(s g : EllAdicAlgClosure l) - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2) →
  ∀ (f : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ) (et : HE.GK K →* (PadicAlgCl l)ˣ),
    IsHecke f ch → GalOf pi f ch et →
  ∀ (b : EllAdicAlgClosure l) (S : Finset (B.HPlace ka K)), (∀ x, x ∉ S → twistedFrobeniusCharpolyEval pi j W s ch x b = 0) → TauEqFourOnGeometricPart p W

end FunctionFieldLFunctionRoots
end G
end PadicSections
