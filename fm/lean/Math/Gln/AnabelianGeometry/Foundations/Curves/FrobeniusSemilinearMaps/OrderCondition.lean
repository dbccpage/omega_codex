import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.Hypotheses

noncomputable section

namespace PadicSections
namespace G
namespace InverseFrobeniusLinearOrders

def FieldOrderCondition {k0 : Type} [Field k0] [Finite k0] {p : ℕ} [Fact p.Prime] (om : KummerReductionSourceData.TeichmullerMapData k0 p)
    (F : Type) [Field F] [Algebra k0 F] (yF : F) (Fs : Finset k0) (n : ℕ) (fF : F) (ga : ℤ) : Prop :=
  ∃ L : Polynomial (PadicAlgCl p),
    KummerReductionSourceData.Belongs (K := F) k0 om (KummerReductionSourceData.NonUnitPlacesOfTranslates k0 yF Fs) (Nat.card k0) (fF ^ ((Nat.card k0 - 1) / n)) L ∧
    ‖L.coeff (ga.toNat - 1 + Nat.card (KummerReductionSourceData.NonUnitPlacesOfTranslates k0 yF Fs))‖ = 1

theorem ord_iff_fieldOrderCondition {k0 Kt : Type} [Field k0] [Field Kt] [Algebra k0 Kt] {y : Kt} [Finite k0]
    {p : ℕ} [Fact p.Prime] (om : KummerReductionSourceData.TeichmullerMapData k0 p) (C : IntermediateField (RationalBaseField₂ k0 y) Kt)
    (Fs : Finset k0) (n : ℕ) (f : Kt) (ga : ℤ) :
    Ord om C Fs n f ga ↔ ∀ yC ∈ ElementsEqualTo C y, ∀ fC ∈ ElementsEqualTo C f, FieldOrderCondition om C yC Fs n fC ga := Iff.rfl

end InverseFrobeniusLinearOrders
end G
end PadicSections
