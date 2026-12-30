import Gln.AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.KummerStatements
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.ConstantsAlgebraicallyClosed
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterLifting.RootsOfUnity

noncomputable section

namespace PadicSections
namespace G

open HE

variable {K : Type} [Field K]

theorem charP_closure_of_algebra (p : ℕ) (ka : Type) [Field ka] [CharP ka p] [Algebra ka K] :
    CharP (Cl K) p := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  exact charP_of_injective_algebraMap (algebraMap K (Cl K)).injective p

theorem mem_kSet_of_mem_closureConstantField {p : ℕ} (hp : p.Prime) [CharP (Cl K) p] {x : Cl K}
    (hx : x ∈ ClosureConstantField (K := K) p) : x ∈ kSet (K := K) p := by
  have := Fact.mk hp
  letI := ZMod.algebra (Cl K) p
  rw [closureConstantField_eq_algebraicClosure hp] at hx
  exact (mem_kSet_iff_isAlgebraic hp x).2 (mem_algebraicClosure_iff.1 hx)

theorem valuation_eq_one_of_mem_closureConstantField {p : ℕ} (hp : p.Prime) [CharP (Cl K) p] (w : ValuationSubring (Cl K))
    {x : Cl K} (hx : x ∈ ClosureConstantField (K := K) p) (h0 : x ≠ 0) : w.valuation x = 1 :=
  valuation_eq_one_of_isFrobeniusPeriodicConstant (p := p) (W := w) x h0 (mem_kSet_of_mem_closureConstantField hp hx) hp.one_lt

theorem mem_valuationSubring_of_mem_closureConstantField {p : ℕ} (hp : p.Prime) [CharP (Cl K) p] (w : ValuationSubring (Cl K))
    {x : Cl K} (hx : x ∈ ClosureConstantField (K := K) p) : x ∈ w := by
  by_cases h0 : x = 0
  · rw [h0]; exact w.zero_mem
  · exact (w.valuation_le_one_iff x).1 (valuation_eq_one_of_mem_closureConstantField hp w hx h0).le

end G
end PadicSections

end
