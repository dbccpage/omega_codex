import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.Statements

noncomputable section

namespace PadicSections
namespace G
namespace InverseFrobeniusLinearOrders

open Classical

variable {k0 Kt : Type} [Field k0] [Field Kt] [Algebra k0 Kt] {y : Kt}

def SupportIndicator (C : IntermediateField (RationalBaseField₂ k0 y) Kt) (Fs : Finset k0) (P : B.HPlace k0 C) : ℤ :=
  if ∀ yC ∈ ElementsEqualTo C y, P.1 ∈ KummerReductionSourceData.NonUnitPlacesOfTranslates k0 yC Fs then 1 else 0

def SemilinearMapRestricts : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (k0 Kt : Type) [Field k0] [Finite k0] [CharP k0 p] [Field Kt]
    [Algebra k0 Kt] (y : Kt) (C K1 : IntermediateField (RationalBaseField₂ k0 y) Kt) (n : ℕ) (w w' : Kt) (Si Fs : Finset k0)
    (ga : ℤ) (om : KummerReductionSourceData.TeichmullerMapData k0 p) (D : PsiSemilinearData.Dat Kt (Nat.card k0)) (Dp : PsiSemilinearData.Dat Kt p), FrobeniusDecompositionSetting p k0 Kt y C K1 n w w' Si Fs ga om D Dp →
    ∀ yC ∈ ElementsEqualTo C y, ∃ DC : PsiSemilinearData.Dat C (Nat.card k0), AddL.IsFrobeniusDecompositionBy DC yC ∧
      ∀ c : C, ((PsiSemilinearData.psi DC c : C) : Kt) = PsiSemilinearData.psi D (c : Kt)

def StIn : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (k0 Kt : Type) [Field k0] [Finite k0] [CharP k0 p] [Field Kt]
    [Algebra k0 Kt] (y : Kt) (C K1 : IntermediateField (RationalBaseField₂ k0 y) Kt) (n : ℕ) (w w' : Kt) (Si Fs : Finset k0)
    (ga : ℤ) (om : KummerReductionSourceData.TeichmullerMapData k0 p) (D : PsiSemilinearData.Dat Kt (Nat.card k0)) (Dp : PsiSemilinearData.Dat Kt p)
    (de dv : B.HDiv k0 C), FrobeniusDecompositionSetting p k0 Kt y C K1 n w w' Si Fs ga om D Dp → DeP p k0 Kt y C Si Fs Dp de → DvP k0 Kt y C n w dv →
    ∀ (yC th : C), (yC : Kt) = y → KummerReductionSourceData.IsMonogenicModelData k0 yC Fs th → ∀ St : Submodule k0 Kt, FiniteDimensional k0 St →
      (∀ b ∈ St, ∃ c ∈ Algebra.adjoin k0 {yC, (KummerReductionSourceData.LinearFactorProduct₃ yC Fs)⁻¹, th}, (c : Kt) = b) →
      Set.BijOn (T0 D n w) St St → (St : Set Kt) ⊆ ShiftedRiemannRochSpace C de (fun P => SupportIndicator C Fs P - dv P)

def DvU : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (k0 Kt : Type) [Field k0] [Finite k0] [CharP k0 p] [Field Kt]
    [Algebra k0 Kt] (y : Kt) (C K1 : IntermediateField (RationalBaseField₂ k0 y) Kt) (n : ℕ) (w w' : Kt) (Si Fs : Finset k0)
    (ga : ℤ) (om : KummerReductionSourceData.TeichmullerMapData k0 p) (D : PsiSemilinearData.Dat Kt (Nat.card k0)) (Dp : PsiSemilinearData.Dat Kt p)
    (dv : B.HDiv k0 C), FrobeniusDecompositionSetting p k0 Kt y C K1 n w w' Si Fs ga om D Dp → DvP k0 Kt y C n w dv →
    dv.deg = 0 ∧ ∀ P : B.HPlace k0 C, (∀ yC ∈ ElementsEqualTo C y, P.1 ∉ KummerReductionSourceData.NonUnitPlacesOfTranslates k0 yC Fs) → dv P = 0

def OperatorStabilizesRiemannRoch : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (k0 Kt : Type) [Field k0] [Finite k0] [CharP k0 p] [Field Kt]
    [Algebra k0 Kt] (y : Kt) (C K1 : IntermediateField (RationalBaseField₂ k0 y) Kt) (n : ℕ) (w w' : Kt) (Si Fs : Finset k0)
    (ga : ℤ) (om : KummerReductionSourceData.TeichmullerMapData k0 p) (D : PsiSemilinearData.Dat Kt (Nat.card k0)) (Dp : PsiSemilinearData.Dat Kt p)
    (de dv : B.HDiv k0 C), FrobeniusDecompositionSetting p k0 Kt y C K1 n w w' Si Fs ga om D Dp → DeP p k0 Kt y C Si Fs Dp de → DvP k0 Kt y C n w dv →
    ∀ E : B.HPlace k0 C → ℤ, IsBetweenZeroAndSupport C Fs E → ∀ c ∈ ShiftedRiemannRochSpace C de (fun P => E P - dv P),
      T0 D n w c ∈ ShiftedRiemannRochSpace C de (fun P => E P - dv P)

end InverseFrobeniusLinearOrders
end G
end PadicSections
