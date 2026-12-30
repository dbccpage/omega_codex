import Gln.AnabelianGeometry.Foundations.LFunctions.GaussSums.Defs
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.RootStatements


noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots
namespace LevelLFunctionRoots

variable [Lvl]

def HeckeLFunctionRoots : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (ψ : AddChar ka (PadicAlgCl l)) (pi : B.HPlace ka K → Kˣ), FunctionalEquationEnv g K0 om ψ pi →
  ∀ (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ), IsHecke M ch →
    ∃ Bp Bm : Multiset (PadicAlgCl l),
      (∀ m : ℕ, 1 ≤ m →
        tS pi (HeckeConductorPlaces M ch) (fun _ => (1 : PadicAlgCl l)) ch m = ps Bm m - ps Bp m ∧
        tS pi (HeckeConductorPlaces M ch) (fun _ => (1 : PadicAlgCl l)) ch⁻¹ m =
          ps (Bm.map fun b => (Nat.card ka : PadicAlgCl l) / b) m -
            ps (Bp.map fun b => (Nat.card ka : PadicAlgCl l) / b) m) ∧
      (∀ b ∈ Bp + Bm, ‖b‖ = 1) ∧ (Bp.card : ℤ) - Bm.card = cC g M ch ∧
      (Bp.prod = epC g K0 om ψ pi M ch * Bm.prod ∨ Bp.prod = -(epC g K0 om ψ pi M ch * Bm.prod)) ∧
      (Bm = 0 ∨ ∃ ze : PadicAlgCl l, Bm = {ze, (Nat.card ka : PadicAlgCl l) * ze} ∧
        ∀ (x : Ide ka K) (D : B.HDiv ka K), IsIdDiv x D → (ch x : PadicAlgCl l) = ze ^ D.deg)

def ArtinInducedLFunctionRoots : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (ψ : AddChar ka (PadicAlgCl l)) (pi : B.HPlace ka K → Kˣ), FunctionalEquationEnv g K0 om ψ pi →
  ∀ (N : Subgroup (HE.GK K)) [N.Normal], IsOpen (N : Set (HE.GK K)) →
    (∀ w : ValuationSubring (HE.Cl K), IsAboveNoPlaceOfSet w → ∀ i, HE.InertAt i w → i ∈ N) →
    ∀ [Fintype (HE.GK K ⧸ N)], IsPGroup l (HE.GK K ⧸ N) →
  ∀ (C : Subgroup (HE.GK K ⧸ N)), IsCyclic C → ∀ η : C →* (PadicAlgCl l)ˣ,
  ∀ (M : Finset (B.HPlace ka K)) (x0 : B.HPlace ka K) (ch : Ide ka K →* (PadicAlgCl l)ˣ),
    x0 ∉ M → x0.deg = 1 → IsHecke M ch → TrivAt x0 ch →
    ∃ Bp Bm : Multiset (PadicAlgCl l),
      (∀ m : ℕ, 1 ≤ m →
        tS pi (HeckeConductorPlaces M ch) (fun g => indFun C η (QuotientGroup.mk g)) ch m = ps Bm m - ps Bp m ∧
        tS pi (HeckeConductorPlaces M ch) (fun g => indFun C η (QuotientGroup.mk g⁻¹)) ch⁻¹ m =
          ps (Bm.map fun b => (Nat.card ka : PadicAlgCl l) / b) m -
            ps (Bp.map fun b => (Nat.card ka : PadicAlgCl l) / b) m) ∧
      (∀ b ∈ Bp + Bm, ‖b‖ = 1) ∧ (Bp.card : ℤ) - Bm.card = (C.index : ℤ) * cC g M ch ∧
      (∃ k : ℕ, 0 < k ∧ (Bp.prod / (Bm.prod * epC g K0 om ψ pi M ch ^ C.index)) ^ k = 1) ∧
      ∃ a : ℕ, ∀ b ∈ Bm, b ^ (orderOf ch * l ^ a) = 1 ∨
        b ^ (orderOf ch * l ^ a) = (Nat.card ka : PadicAlgCl l) ^ (orderOf ch * l ^ a)

end LevelLFunctionRoots
end FunctionFieldLFunctionRoots
end G
end PadicSections
