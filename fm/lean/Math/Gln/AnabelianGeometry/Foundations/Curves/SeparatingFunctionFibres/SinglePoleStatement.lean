import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

namespace PadicSections
namespace G

def HasPoleOnlyAt {k L : Type} [Field k] [Field L] [Algebra k L] (c : B.HPlace k L) (f : L) (d : ℕ) : Prop :=
  Transcendental k f ∧ (∀ V : B.HPlace k L, V ≠ c → f ∈ V.1) ∧ f ∉ c.1 ∧
  Module.finrank (IntermediateField.adjoin k {f}) L = d

def FibreSumOfTwoFunctions : Prop := ∀ (k L : Type) [Field k] [IsAlgClosed k] [Field L] [Algebra k L],
  B.IsFunField k L → ∀ (c : B.HPlace k L) (f f' : L) (d : ℕ) (th : k), 1 ≤ d →
  HasPoleOnlyAt c f d → HasPoleOnlyAt c f' (d + 1) →
  Algebra.IsSeparable (IntermediateField.adjoin k {f}) L → Algebra.IsSeparable (IntermediateField.adjoin k {f'}) L →
  ∃ (M : Type) (_ : Field M) (_ : Algebra k M) (io io' : L →ₐ[k] M),
    io f + io' f' = algebraMap k M th ∧
    Algebra.adjoin k (Set.range io ∪ Set.range io') = ⊤ ∧
    B.IsFunField k M ∧
    Module.finrank (IntermediateField.adjoin k {io f}) M = d * (d + 1) ∧
    Algebra.IsSeparable (IntermediateField.adjoin k {io f}) M ∧
    (∃ S : B.HPlace k M, (∀ V : B.HPlace k M, V ≠ S → io f ∈ V.1) ∧ io f ∉ S.1) ∧
    ∀ (M' : Type) [Field M'] [Algebra k M'] (j j' : L →ₐ[k] M'), j f + j' f' = algebraMap k M' th →
      ∃! ph : M →ₐ[k] M', ph.comp io = j ∧ ph.comp io' = j'

end G
end PadicSections
