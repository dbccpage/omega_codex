import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.Statements

noncomputable section

namespace PadicSections
namespace G
namespace InverseFrobeniusLinearOrders

open Polynomial Classical

def KappaOverMarkedFinitePoints : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (k0 Kt : Type) [Field k0] [Finite k0] [CharP k0 p] [Field Kt]
    [Algebra k0 Kt] (y : Kt) (C K1 : IntermediateField (RationalBaseField₂ k0 y) Kt) (n : ℕ) (w w' : Kt) (Si Fs : Finset k0)
    (ga : ℤ) (om : KummerReductionSourceData.TeichmullerMapData k0 p) (D : PsiSemilinearData.Dat Kt (Nat.card k0)) (Dp : PsiSemilinearData.Dat Kt p), FrobeniusDecompositionSetting p k0 Kt y C K1 n w w' Si Fs ga om D Dp →
    ∀ (P : B.HPlace k0 C) (a : k0), a ∈ Si → PlaceLiesOverPoint C a P → ∀ ka : ℤ, KaP p C Dp P ka → ka = 1 - p

def KappaOverInfinity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (k0 Kt : Type) [Field k0] [Finite k0] [CharP k0 p] [Field Kt]
    [Algebra k0 Kt] (y : Kt) (C K1 : IntermediateField (RationalBaseField₂ k0 y) Kt) (n : ℕ) (w w' : Kt) (Si Fs : Finset k0)
    (ga : ℤ) (om : KummerReductionSourceData.TeichmullerMapData k0 p) (D : PsiSemilinearData.Dat Kt (Nat.card k0)) (Dp : PsiSemilinearData.Dat Kt p), FrobeniusDecompositionSetting p k0 Kt y C K1 n w w' Si Fs ga om D Dp →
    ∀ P : B.HPlace k0 C, LiesOverInfinity C P → ∀ ka : ℤ, KaP p C Dp P ka → ka = 0

def KappaBoundOffSupport : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (k0 Kt : Type) [Field k0] [Finite k0] [CharP k0 p] [Field Kt]
    [Algebra k0 Kt] (y : Kt) (C K1 : IntermediateField (RationalBaseField₂ k0 y) Kt) (n : ℕ) (w w' : Kt) (Si Fs : Finset k0)
    (ga : ℤ) (om : KummerReductionSourceData.TeichmullerMapData k0 p) (D : PsiSemilinearData.Dat Kt (Nat.card k0)) (Dp : PsiSemilinearData.Dat Kt p), FrobeniusDecompositionSetting p k0 Kt y C K1 n w w' Si Fs ga om D Dp →
    ∀ P : B.HPlace k0 C, (∀ yC ∈ ElementsEqualTo C y, P.1 ∉ KummerReductionSourceData.NonUnitPlacesOfTranslates k0 yC Fs) → ∀ ka : ℤ, KaP p C Dp P ka →
      1 - (p : ℤ) ≤ ka ∧ ka < 0

end InverseFrobeniusLinearOrders
end G
end PadicSections
