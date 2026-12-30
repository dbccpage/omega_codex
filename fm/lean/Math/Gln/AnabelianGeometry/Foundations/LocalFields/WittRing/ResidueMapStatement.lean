import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.Statement
import Gln.AnabelianGeometry.Foundations.Assembly.KummerReduction.Algebraicity

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open KummerReductionSourceData

def ResidueMapTeichmullerCompat : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Finite k] [CharP k p] (om : TeichmullerMapData k p), IsAdditiveModMaximalIdeal om →
    ∃ φ : TeichmullerWittSubring k om (Nat.card k) →+* k, Function.Surjective φ ∧
      RingHom.ker φ = Ideal.span {(p : TeichmullerWittSubring k om (Nat.card k))} ∧
      ∀ (a : k) (h : om.om (algebraMap k (AlgebraicClosure k) a) ∈ TeichmullerWittSubring k om (Nat.card k)),
        φ ⟨_, h⟩ = a

end Hzk
end G
end PadicSections
