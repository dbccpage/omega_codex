import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.RootStatements

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def ArtinReductionToFixedField : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (ψ : AddChar ka (PadicAlgCl l)) (pi : B.HPlace ka K → Kˣ), FunctionalEquationEnv g K0 om ψ pi →
  ∀ (N : Subgroup (HE.GK K)) [N.Normal], IsOpen (N : Set (HE.GK K)) →
    (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → ∀ i, HE.InertAt i w → i ∈ N) →
    ∀ [Fintype (HE.GK K ⧸ N)], IsPGroup l (HE.GK K ⧸ N) →
  ∀ (C : Subgroup (HE.GK K ⧸ N)), IsCyclic C → ∀ η : C →* (PadicAlgCl l)ˣ,
  ∀ (M : Finset (B.HPlace ka K)) (x0 : B.HPlace ka K) (ch : Ide ka K →* (PadicAlgCl l)ˣ),
    x0 ∉ M → x0.deg = 1 → IsHecke M ch → TrivAt x0 ch →
    ∃ (ka' K' : Type) (_ : Field ka') (_ : Finite ka') (_ : CharP ka' p) (_ : Field K')
      (_ : Algebra ka' K') (g' : ℤ) (K0' : B.HDiv ka' K') (om' : (B.HPlace ka' K' → K') →ₗ[ka'] ka')
      (ψ' : AddChar ka' (PadicAlgCl l)) (pi' : B.HPlace ka' K' → K'ˣ),
      FunctionalEquationEnv g' K0' om' ψ' pi' ∧
      ∃ (M' : Finset (B.HPlace ka' K')) (ch' : Ide ka' K' →* (PadicAlgCl l)ˣ) (i a : ℕ),
        IsHecke M' ch' ∧ Nat.card ka' = Nat.card ka ^ (l ^ i) ∧
        (∀ m : ℕ, 1 ≤ m →
          tS pi (HeckeConductorPlaces M ch) (fun g => indFun C η (QuotientGroup.mk g)) ch m =
            if l ^ i ∣ m then ((l ^ i : ℕ) : PadicAlgCl l) *
              tS pi' (HeckeConductorPlaces M' ch') (fun _ => (1 : PadicAlgCl l)) ch' (m / l ^ i) else 0) ∧
        (∀ m : ℕ, 1 ≤ m →
          tS pi (HeckeConductorPlaces M ch) (fun g => indFun C η (QuotientGroup.mk g⁻¹)) ch⁻¹ m =
            if l ^ i ∣ m then ((l ^ i : ℕ) : PadicAlgCl l) *
              tS pi' (HeckeConductorPlaces M' ch') (fun _ => (1 : PadicAlgCl l)) ch'⁻¹ (m / l ^ i) else 0) ∧
        ((l ^ i : ℕ) : ℤ) * cC g' M' ch' = (C.index : ℤ) * cC g M ch ∧
        (∃ k : ℕ, 0 < k ∧
          (epC g' K0' om' ψ' pi' M' ch' / epC g K0 om ψ pi M ch ^ C.index) ^ k = 1) ∧
        (∀ x, ch' x ^ (orderOf ch * l ^ a) = 1) ∧
        ∃ (x : Ide ka' K') (D : B.HDiv ka' K'), IsIdDiv x D ∧ D.deg = 1

end FunctionFieldLFunctionRoots
end G
end PadicSections
