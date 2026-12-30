import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.Statements

noncomputable section

namespace PadicSections
namespace G
namespace InverseFrobeniusLinearOrders

open Polynomial Classical

variable {k0 Kt : Type} [Field k0] [Field Kt] [Algebra k0 Kt] {y : Kt}

def PlacesOverIndicator (C : IntermediateField (RationalBaseField₂ k0 y) Kt) {Si : Finset k0} (A : Finset Si) (P : B.HPlace k0 C) : ℤ :=
  if ∃ a ∈ A, PlaceLiesOverPoint C (a : k0) P then 1 else 0

def Mul : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (k0 Kt : Type) [Field k0] [Finite k0] [CharP k0 p] [Field Kt]
    [Algebra k0 Kt] (y : Kt) (C K1 : IntermediateField (RationalBaseField₂ k0 y) Kt) (n : ℕ) (w w' : Kt) (Si Fs : Finset k0)
    (ga : ℤ) (om : KummerReductionSourceData.TeichmullerMapData k0 p) (D : PsiSemilinearData.Dat Kt (Nat.card k0)) (Dp : PsiSemilinearData.Dat Kt p)
    (de dv : B.HDiv k0 C), FrobeniusDecompositionSetting p k0 Kt y C K1 n w w' Si Fs ga om D Dp → DeP p k0 Kt y C Si Fs Dp de → DvP k0 Kt y C n w dv →
    ∀ (A : Finset Si) (X G : B.HPlace k0 C → ℤ),
      Set.BijOn (fun c => (∏ a ∈ A, (y - algebraMap k0 Kt a)) * c)
        (ShiftedRiemannRochSpace C de (fun P => X P + PlacesOverIndicator C A P - G P)) (ShiftedRiemannRochSpace C de (fun P => X P + A.card * OoD C P - G P))

def FiniteDimensionalAddRationalPlace : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (k0 Kt : Type) [Field k0] [Finite k0] [CharP k0 p] [Field Kt]
    [Algebra k0 Kt] (y : Kt) (C K1 : IntermediateField (RationalBaseField₂ k0 y) Kt) (n : ℕ) (w w' : Kt) (Si Fs : Finset k0)
    (ga : ℤ) (om : KummerReductionSourceData.TeichmullerMapData k0 p) (D : PsiSemilinearData.Dat Kt (Nat.card k0)) (Dp : PsiSemilinearData.Dat Kt p)
    (de dv : B.HDiv k0 C), FrobeniusDecompositionSetting p k0 Kt y C K1 n w w' Si Fs ga om D Dp → DeP p k0 Kt y C Si Fs Dp de → DvP k0 Kt y C n w dv →
    ∀ (E : B.HPlace k0 C → ℤ) (P : B.HPlace k0 C), P.deg = 1 →
      FiniteDimensional k0 (Submodule.span k0 (ShiftedRiemannRochSpace C de E)) →
      FiniteDimensional k0 (Submodule.span k0 (ShiftedRiemannRochSpace C de (E + Pi.single P 1)))

def SSr : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (k0 Kt : Type) [Field k0] [Finite k0] [CharP k0 p] [Field Kt]
    [Algebra k0 Kt] (y : Kt) (C K1 : IntermediateField (RationalBaseField₂ k0 y) Kt) (n : ℕ) (w w' : Kt) (Si Fs : Finset k0)
    (ga : ℤ) (om : KummerReductionSourceData.TeichmullerMapData k0 p) (D : PsiSemilinearData.Dat Kt (Nat.card k0)) (Dp : PsiSemilinearData.Dat Kt p), FrobeniusDecompositionSetting p k0 Kt y C K1 n w w' Si Fs ga om D Dp → ∀ yC ∈ ElementsEqualTo C y,
    (KummerReductionSourceData.NonUnitPlacesOfTranslates k0 yC Fs).Finite ∧ (∀ P : B.HPlace k0 C, P.1 ∈ KummerReductionSourceData.NonUnitPlacesOfTranslates k0 yC Fs → P.deg = 1) ∧
    (∀ P : B.HPlace k0 C, (LiesOverInfinity C P ∨ ∃ a ∈ Si, PlaceLiesOverPoint C a P) → P.1 ∈ KummerReductionSourceData.NonUnitPlacesOfTranslates k0 yC Fs) ∧
    (∀ v ∈ KummerReductionSourceData.NonUnitPlacesOfTranslates k0 yC Fs, ∃ P : B.HPlace k0 C, P.1 = v) ∧
    (∀ (P : B.HPlace k0 C) (a b : k0), a ∈ Si → b ∈ Si → PlaceLiesOverPoint C a P → PlaceLiesOverPoint C b P → a = b) ∧
    ∀ (P : B.HPlace k0 C) (a : k0), a ∈ Si → PlaceLiesOverPoint C a P → ¬ LiesOverInfinity C P

end InverseFrobeniusLinearOrders
end G
end PadicSections
