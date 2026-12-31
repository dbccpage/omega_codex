import Mathlib

noncomputable section

namespace PadicSections
namespace G

def Nf0DfChr : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (T : Set (ValuationSubring K)), T.Finite →
    {l : ℕ | l.Prime ∧ ∃ v ∈ T, v.valuation (l : K) < 1}.Finite

end G
end PadicSections
