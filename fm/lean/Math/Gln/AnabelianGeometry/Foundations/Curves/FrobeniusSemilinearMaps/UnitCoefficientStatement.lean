import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.Statements

noncomputable section

namespace PadicSections
namespace G
namespace InverseFrobeniusLinearOrders

def UnitCoefficientGivesFiniteSpace : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k0 F : Type) [Field k0] [Finite k0] [CharP k0 p] [Field F]
    [Algebra k0 F] (yF th g : F) (Fs : Finset k0) (om : KummerReductionSourceData.TeichmullerMapData k0 p)
    (D : PsiSemilinearData.Dat F (Nat.card k0)) (L : Polynomial (PadicAlgCl p)) (j : ℕ),
    B.IsFunField k0 F → KummerReductionSourceData.IsMonogenicModelData k0 yF Fs th → AddL.IsFrobeniusDecompositionBy D yF → KummerReductionSourceData.IsAdditiveModMaximalIdeal om →
    (∀ v ∈ KummerReductionSourceData.PlacesOverSubfield (K := F) k0, v ∉ KummerReductionSourceData.NonUnitPlacesOfTranslates k0 yF Fs → v.valuation g = 1) →
    KummerReductionSourceData.Belongs (K := F) k0 om (KummerReductionSourceData.NonUnitPlacesOfTranslates k0 yF Fs) (Nat.card k0) g L → ‖L.coeff j‖ = 1 →
    ∃ St : Submodule k0 F, FiniteDimensional k0 St ∧
      (St : Set F) ⊆ Algebra.adjoin k0 {yF, (KummerReductionSourceData.LinearFactorProduct₃ yF Fs)⁻¹, th} ∧
      Set.BijOn (fun c => PsiSemilinearData.psi D (g * c)) St St ∧ j ≤ Module.finrank k0 St

def IntermediateIsFunctionField : Prop :=
  ∀ (k0 Kt : Type) [Field k0] [Field Kt] [Algebra k0 Kt] (y : Kt) (F : IntermediateField (RationalBaseField₂ k0 y) Kt),
    B.IsFunField k0 Kt → Transcendental k0 y → B.IsFunField k0 F

end InverseFrobeniusLinearOrders
end G
end PadicSections
