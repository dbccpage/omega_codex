import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.Statements

noncomputable section

namespace PadicSections
namespace G
namespace InverseFrobeniusLinearOrders

open Polynomial Classical

def ExistsKappaAtEachPlace : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (k0 Kt : Type) [Field k0] [Finite k0] [CharP k0 p] [Field Kt]
    [Algebra k0 Kt] (y : Kt) (C K1 : IntermediateField (RationalBaseField₂ k0 y) Kt) (n : ℕ) (w w' : Kt) (Si Fs : Finset k0)
    (ga : ℤ) (om : KummerReductionSourceData.TeichmullerMapData k0 p) (D : PsiSemilinearData.Dat Kt (Nat.card k0)) (Dp : PsiSemilinearData.Dat Kt p), FrobeniusDecompositionSetting p k0 Kt y C K1 n w w' Si Fs ga om D Dp →
    (∀ P : B.HPlace k0 C, ∃ ka : ℤ, KaP p C Dp P ka) ∧ ∀ c ∈ C, PsiSemilinearData.psi Dp c ∈ C

def ExistsRootDivisor : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (k0 Kt : Type) [Field k0] [Finite k0] [CharP k0 p] [Field Kt]
    [Algebra k0 Kt] (y : Kt) (C K1 : IntermediateField (RationalBaseField₂ k0 y) Kt) (n : ℕ) (w w' : Kt) (Si Fs : Finset k0)
    (ga : ℤ) (om : KummerReductionSourceData.TeichmullerMapData k0 p) (D : PsiSemilinearData.Dat Kt (Nat.card k0)) (Dp : PsiSemilinearData.Dat Kt p), FrobeniusDecompositionSetting p k0 Kt y C K1 n w w' Si Fs ga om D Dp →
    ∃ dv : B.HDiv k0 C, DvP k0 Kt y C n w dv ∧ dv.deg = 0 ∧
      ∀ P : B.HPlace k0 C, (∀ yC ∈ ElementsEqualTo C y, P.1 ∉ KummerReductionSourceData.NonUnitPlacesOfTranslates k0 yC Fs) → dv P = 0

def PsQ : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (k0 Kt : Type) [Field k0] [Finite k0] [CharP k0 p] [Field Kt]
    [Algebra k0 Kt] (y : Kt) (C K1 : IntermediateField (RationalBaseField₂ k0 y) Kt) (n : ℕ) (w w' : Kt) (Si Fs : Finset k0)
    (ga : ℤ) (om : KummerReductionSourceData.TeichmullerMapData k0 p),
    (FrobeniusSemilinearHypotheses p k0 Kt y C K1 n w w' Si Fs ga om →
      ∃ (D : PsiSemilinearData.Dat Kt (Nat.card k0)) (Dp : PsiSemilinearData.Dat Kt p), AddL.IsFrobeniusDecompositionBy D y ∧ AddL.IsFrobeniusDecompositionBy Dp y) ∧
    ∀ (D : PsiSemilinearData.Dat Kt (Nat.card k0)) (Dp : PsiSemilinearData.Dat Kt p) (fd : ℕ), FrobeniusDecompositionSetting p k0 Kt y C K1 n w w' Si Fs ga om D Dp → Nat.card k0 = p ^ fd →
      PsiSemilinearData.psi D = (PsiSemilinearData.psi Dp)^[fd] ∧
      ∀ (r : ℕ) (l : DigitwiseSubsetLetter Si fd r),
        WordOperator₂ p D y [l] = fun b => (List.finRange fd).foldl (fun c j => SemilinearMapProductFormula p Dp y (l.1 j) c) b

def AtL : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (k0 Kt : Type) [Field k0] [Finite k0] [CharP k0 p] [Field Kt]
    [Algebra k0 Kt] (y : Kt) (C K1 : IntermediateField (RationalBaseField₂ k0 y) Kt) (n : ℕ) (w w' : Kt) (Si Fs : Finset k0)
    (ga : ℤ) (om : KummerReductionSourceData.TeichmullerMapData k0 p) (D : PsiSemilinearData.Dat Kt (Nat.card k0)) (Dp : PsiSemilinearData.Dat Kt p) (th : Kt), FrobeniusDecompositionSetting p k0 Kt y C K1 n w w' Si Fs ga om D Dp → KummerReductionSourceData.IsMonogenicModelData k0 y Fs th →
    ∀ b : Kt, (b ∈ AffineCoordinateSubalgebra k0 y Fs th ∧ b ∈ MulPreimageSubspace C w) ↔
      ∃ c : C, (c : Kt) = b * w ∧
        ∀ P : B.HPlace k0 C, (∀ yC ∈ ElementsEqualTo C y, P.1 ∉ KummerReductionSourceData.NonUnitPlacesOfTranslates k0 yC Fs) → OrderAtLeast₃ P.1 c 0

def Cnt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (k0 Kt : Type) [Field k0] [Finite k0] [CharP k0 p] [Field Kt]
    [Algebra k0 Kt] (y : Kt) (C K1 : IntermediateField (RationalBaseField₂ k0 y) Kt) (n : ℕ) (w w' : Kt) (Si Fs : Finset k0)
    (ga : ℤ) (om : KummerReductionSourceData.TeichmullerMapData k0 p) (D : PsiSemilinearData.Dat Kt (Nat.card k0)) (Dp : PsiSemilinearData.Dat Kt p), FrobeniusDecompositionSetting p k0 Kt y C K1 n w w' Si Fs ga om D Dp →
    (∀ a ∈ Si, Nat.card {P : B.HPlace k0 C // PlaceLiesOverPoint C a P} = Module.finrank (RationalBaseField₂ k0 y) C ∧
      ∀ P : B.HPlace k0 C, PlaceLiesOverPoint C a P → P.deg = 1) ∧
    Nat.card {P : B.HPlace k0 C // LiesOverInfinity C P} = Module.finrank (RationalBaseField₂ k0 y) C ∧
      ∀ P : B.HPlace k0 C, LiesOverInfinity C P → P.deg = 1

end InverseFrobeniusLinearOrders
end G
end PadicSections
