import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.RootStatements

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open Filter Topology

def ArtinRootsPowerNearOne {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]
    (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (ψ : AddChar ka (PadicAlgCl l)) (pi : B.HPlace ka K → Kˣ) (N : Subgroup (HE.GK K)) [N.Normal]
    [Fintype (HE.GK K ⧸ N)] (C : Subgroup (HE.GK K ⧸ N)) (η : C →* (PadicAlgCl l)ˣ)
    (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ) (e : ℕ)
    (Bp Bm : Multiset (PadicAlgCl l)) : Prop :=
  (∀ m : ℕ, 1 ≤ m →
    tS pi (HeckeConductorPlaces M ch) (fun t => indFun C η (QuotientGroup.mk t)) ch m = ps Bm m - ps Bp m) ∧
  (∀ b ∈ Bp + Bm, ‖b‖ = 1) ∧ (Bp.card : ℤ) - Bm.card = (C.index : ℤ) * cC g M ch ∧
  (∃ k : ℕ, 0 < k ∧ (Bp.prod / (Bm.prod * epC g K0 om ψ pi M ch ^ C.index)) ^ k = 1) ∧
  ∀ b ∈ Bp + Bm, ‖b ^ e - 1‖ < 1

def ArtinRootsNearOneForAllTwists {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]
    (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (ψ : AddChar ka (PadicAlgCl l)) (pi : B.HPlace ka K → Kˣ)
    (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ) (e : ℕ) : Prop :=
  ∀ (k : ℕ) (N : Subgroup (HE.GK K)) [N.Normal] [Fintype (HE.GK K ⧸ N)],
    IsOpen (N : Set (HE.GK K)) →
    (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → ∀ i, HE.InertAt i w → i ∈ N) →
    IsPGroup l (HE.GK K ⧸ N) →
  ∀ (C : Subgroup (HE.GK K ⧸ N)), IsCyclic C → ∀ η : C →* (PadicAlgCl l)ˣ,
    ∃ Bp Bm : Multiset (PadicAlgCl l), ArtinRootsPowerNearOne g K0 om ψ pi N C η M (ch ^ (l ^ k)) e Bp Bm

def UniformRootExponentNearOne : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (ψ : AddChar ka (PadicAlgCl l)) (pi : B.HPlace ka K → Kˣ), FunctionalEquationEnv g K0 om ψ pi →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E) (s : HE.GK K →* (EllAdicAlgClosure l)ˣ), GaloisRepHypotheses p j W s →
  ∀ (M : Finset (B.HPlace ka K)) (x0 : B.HPlace ka K) (ch : Ide ka K →* (PadicAlgCl l)ˣ),
    x0 ∉ M → x0.deg = 1 → IsHecke M ch → TrivAt x0 ch →
  ∀ A : Multiset (PadicAlgCl l), B1P g K0 om ψ pi (y0 j W s) M ch A →
  ∃ e : ℕ, 1 ≤ e ∧ (∀ a ∈ A, ‖a ^ e - 1‖ < 1) ∧
    (∃ Bp Bm : Multiset (PadicAlgCl l),
      (∀ m : ℕ, 1 ≤ m →
        tS pi (HeckeConductorPlaces M ch) (fun _ => (1 : PadicAlgCl l)) ch m = ps Bm m - ps Bp m) ∧
      (∀ b ∈ Bp + Bm, ‖b‖ = 1) ∧ (Bp.card : ℤ) - Bm.card = cC g M ch ∧
      (Bp.prod = epC g K0 om ψ pi M ch * Bm.prod ∨
        Bp.prod = -(epC g K0 om ψ pi M ch * Bm.prod)) ∧
      ∀ b ∈ Bp + Bm, ‖b ^ e - 1‖ < 1) ∧
    ArtinRootsNearOneForAllTwists g K0 om ψ pi M ch e

def ClassFunctionTraceLimit {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]
    (pi : B.HPlace ka K → Kˣ) (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ)
    (e : ℕ) : Prop :=
  ∀ (k : ℕ) (N : Subgroup (HE.GK K)) [N.Normal] [Fintype (HE.GK K ⧸ N)],
    IsOpen (N : Set (HE.GK K)) →
    (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → ∀ i, HE.InertAt i w → i ∈ N) →
    IsPGroup l (HE.GK K ⧸ N) →
  ∀ φ : HE.GK K ⧸ N → PadicAlgCl l, (∀ a b, φ (b * a * b⁻¹) = φ a) → φ 1 = 0 →
    Tendsto (fun n : ℕ => tS pi (HeckeConductorPlaces M ch) (fun t => φ (QuotientGroup.mk t)) (ch ^ (l ^ k))
      (e * l ^ n) / (l : PadicAlgCl l) ^ n) atTop (𝓝 0)

def ClassFunctionTraceLimitOfRoots : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (ψ : AddChar ka (PadicAlgCl l)) (pi : B.HPlace ka K → Kˣ), FunctionalEquationEnv g K0 om ψ pi →
  ∀ (M : Finset (B.HPlace ka K)) (x0 : B.HPlace ka K) (ch : Ide ka K →* (PadicAlgCl l)ˣ),
    x0 ∉ M → x0.deg = 1 → IsHecke M ch → TrivAt x0 ch →
  ∀ e : ℕ, 1 ≤ e → ArtinRootsNearOneForAllTwists g K0 om ψ pi M ch e → ClassFunctionTraceLimit pi M ch e

def TracePrimePowerNearTwo : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime] (K : Type) [Field K]
    (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E) (s : HE.GK K →* (EllAdicAlgClosure l)ˣ), GaloisRepHypotheses p j W s →
    ∀ (t : HE.GK K) (i : ℕ), ‖y0 j W s (t ^ (l ^ i)) - 2‖ ≤ ‖(l : PadicAlgCl l)‖ ^ (2 * i)

def TraceDifferenceLimitZero : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (ψ : AddChar ka (PadicAlgCl l)) (pi : B.HPlace ka K → Kˣ), FunctionalEquationEnv g K0 om ψ pi →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E) (s : HE.GK K →* (EllAdicAlgClosure l)ˣ), GaloisRepHypotheses p j W s →
  ∀ (M : Finset (B.HPlace ka K)) (x0 : B.HPlace ka K) (ch : Ide ka K →* (PadicAlgCl l)ˣ),
    x0 ∉ M → x0.deg = 1 → IsHecke M ch → TrivAt x0 ch →
  ∀ e : ℕ, 1 ≤ e → ClassFunctionTraceLimit pi M ch e →
    Tendsto (fun n : ℕ => (tS pi (HeckeConductorPlaces M ch) (y0 j W s) ch (e * l ^ n) -
      2 * tS pi (HeckeConductorPlaces M ch) (fun _ => (1 : PadicAlgCl l)) ch (e * l ^ n)) /
        (l : PadicAlgCl l) ^ n) atTop (𝓝 0)

end FunctionFieldLFunctionRoots
end G
end PadicSections
