import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.MainStatement

noncomputable section

namespace PadicSections
namespace G
namespace InverseFrobeniusLinearOrders

open Polynomial Classical

variable {k0 Kt : Type} [Field k0] [Field Kt] [Algebra k0 Kt] {y : Kt}

def LiesOverInfinity (C : IntermediateField (RationalBaseField₂ k0 y) Kt) (P : B.HPlace k0 C) : Prop :=
  ∀ yC ∈ ElementsEqualTo C y, 1 < P.1.valuation yC

def PlaceLiesOverPoint (C : IntermediateField (RationalBaseField₂ k0 y) Kt) (a : k0) (P : B.HPlace k0 C) : Prop :=
  ∀ t ∈ ElementsEqualTo C (y - algebraMap k0 Kt a), P.1.valuation t < 1

def LvS (C : IntermediateField (RationalBaseField₂ k0 y) Kt) (m : B.HPlace k0 C → ℤ) : Set Kt :=
  {x | ∃ c : C, (c : Kt) = x ∧ ∀ P, OrderAtLeast₃ P.1 c (m P)}

def KaP (p : ℕ) [NeZero p] (C : IntermediateField (RationalBaseField₂ k0 y) Kt) (Dp : PsiSemilinearData.Dat Kt p) (P : B.HPlace k0 C)
    (ka : ℤ) : Prop :=
  ∀ j : ℤ, PsiSemilinearData.psi Dp '' {x | ∃ c : C, (c : Kt) = x ∧ OrderAtLeast₃ P.1 c j} =
    {x | ∃ c : C, (c : Kt) = x ∧ OrderAtLeast₃ P.1 c ⌈((j + ka : ℤ) : ℚ) / p⌉}

def DeP (p : ℕ) [NeZero p] (k0 Kt : Type) [Field k0] [Field Kt] [Algebra k0 Kt] (y : Kt)
    (C : IntermediateField (RationalBaseField₂ k0 y) Kt) (Si Fs : Finset k0) (Dp : PsiSemilinearData.Dat Kt p) (de : B.HDiv k0 C) : Prop :=
  ∀ P : B.HPlace k0 C, (∀ yC ∈ ElementsEqualTo C y, P.1 ∉ KummerReductionSourceData.NonUnitPlacesOfTranslates k0 yC Fs → de P = 0) ∧ (∀ a ∈ Si, PlaceLiesOverPoint C a P → de P = 0) ∧
    (LiesOverInfinity C P → de P = 1) ∧ ∀ ka, KaP p C Dp P ka → (p - 1 : ℤ) * (de P - 1) ≤ ka ∧ ka < (p - 1 : ℤ) * de P

def DvP (k0 Kt : Type) [Field k0] [Field Kt] [Algebra k0 Kt] (y : Kt) (C : IntermediateField (RationalBaseField₂ k0 y) Kt)
    (n : ℕ) (w : Kt) (dv : B.HDiv k0 C) : Prop :=
  ∀ P : B.HPlace k0 C, ∀ fC ∈ ElementsEqualTo C (w ^ n), OrdEq P.1 fC (n * dv P)

def ShiftedRiemannRochSpace (C : IntermediateField (RationalBaseField₂ k0 y) Kt) (de : B.HDiv k0 C) (E : B.HPlace k0 C → ℤ) : Set Kt :=
  LvS C (fun P => de P - E P)

def AuxiliaryDivisorExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (k0 Kt : Type) [Field k0] [Finite k0] [CharP k0 p] [Field Kt]
    [Algebra k0 Kt] (y : Kt) (C K1 : IntermediateField (RationalBaseField₂ k0 y) Kt) (n : ℕ) (w w' : Kt) (Si Fs : Finset k0)
    (ga : ℤ) (om : KummerReductionSourceData.TeichmullerMapData k0 p) (D : PsiSemilinearData.Dat Kt (Nat.card k0)) (Dp : PsiSemilinearData.Dat Kt p), FrobeniusDecompositionSetting p k0 Kt y C K1 n w w' Si Fs ga om D Dp → ∃ de : B.HDiv k0 C, DeP p k0 Kt y C Si Fs Dp de

def MembershipByOrderBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (k0 Kt : Type) [Field k0] [Finite k0] [CharP k0 p] [Field Kt]
    [Algebra k0 Kt] (y : Kt) (C K1 : IntermediateField (RationalBaseField₂ k0 y) Kt) (n : ℕ) (w w' : Kt) (Si Fs : Finset k0)
    (ga : ℤ) (om : KummerReductionSourceData.TeichmullerMapData k0 p) (D : PsiSemilinearData.Dat Kt (Nat.card k0)) (Dp : PsiSemilinearData.Dat Kt p)
    (de dv : B.HDiv k0 C), FrobeniusDecompositionSetting p k0 Kt y C K1 n w w' Si Fs ga om D Dp → DeP p k0 Kt y C Si Fs Dp de → DvP k0 Kt y C n w dv →
    ∀ b : Kt, b ∈ OmC D y C w ↔ ∃ c : C, (c : Kt) = b * w ∧ ∀ P, ¬ LiesOverInfinity C P → OrderAtLeast₃ P.1 c (de P + dv P)

def SemilinearMapStep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (k0 Kt : Type) [Field k0] [Finite k0] [CharP k0 p] [Field Kt]
    [Algebra k0 Kt] (y : Kt) (C K1 : IntermediateField (RationalBaseField₂ k0 y) Kt) (n : ℕ) (w w' : Kt) (Si Fs : Finset k0)
    (ga : ℤ) (om : KummerReductionSourceData.TeichmullerMapData k0 p) (D : PsiSemilinearData.Dat Kt (Nat.card k0)) (Dp : PsiSemilinearData.Dat Kt p)
    (de dv : B.HDiv k0 C), FrobeniusDecompositionSetting p k0 Kt y C K1 n w w' Si Fs ga om D Dp → DeP p k0 Kt y C Si Fs Dp de → DvP k0 Kt y C n w dv →
    (∀ E G : B.HPlace k0 C → ℤ, (∀ P, 0 ≤ E P ∧ E P ≤ 1) →
      PsiSemilinearData.psi Dp '' ShiftedRiemannRochSpace C de (fun P => E P - p * G P) ⊆ ShiftedRiemannRochSpace C de (fun P => E P - G P)) ∧
    ∀ (G : B.HPlace k0 C → ℤ) (P : B.HPlace k0 C), (LiesOverInfinity C P ∨ ∃ a ∈ Si, PlaceLiesOverPoint C a P) → ∀ c : C,
      OrdEq P.1 c (de P - 1 + p * G P) → ∀ c' ∈ ElementsEqualTo C (PsiSemilinearData.psi Dp c), OrdEq P.1 c' (de P - 1 + G P)

def Reg : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (k0 Kt : Type) [Field k0] [Finite k0] [CharP k0 p] [Field Kt]
    [Algebra k0 Kt] (y : Kt) (C K1 : IntermediateField (RationalBaseField₂ k0 y) Kt) (n : ℕ) (w w' : Kt) (Si Fs : Finset k0)
    (ga : ℤ) (om : KummerReductionSourceData.TeichmullerMapData k0 p) (D : PsiSemilinearData.Dat Kt (Nat.card k0)) (Dp : PsiSemilinearData.Dat Kt p)
    (de dv : B.HDiv k0 C), FrobeniusDecompositionSetting p k0 Kt y C K1 n w w' Si Fs ga om D Dp → DeP p k0 Kt y C Si Fs Dp de → DvP k0 Kt y C n w dv →
    ∀ G : B.HDiv k0 C, G.deg = 0 → B.LSp G = ⊥ →
      FiniteDimensional k0 (Submodule.span k0 (ShiftedRiemannRochSpace C de (fun P => - G P))) ∧
      (Module.finrank k0 (Submodule.span k0 (ShiftedRiemannRochSpace C de (fun P => - G P))) : ℤ) ≤ ga - 1

def NP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (k0 Kt : Type) [Field k0] [Finite k0] [CharP k0 p] [Field Kt]
    [Algebra k0 Kt] (y : Kt) (C K1 : IntermediateField (RationalBaseField₂ k0 y) Kt) (n : ℕ) (w w' : Kt) (Si Fs : Finset k0)
    (ga : ℤ) (om : KummerReductionSourceData.TeichmullerMapData k0 p) (D : PsiSemilinearData.Dat Kt (Nat.card k0)) (Dp : PsiSemilinearData.Dat Kt p)
    (de dv : B.HDiv k0 C), FrobeniusDecompositionSetting p k0 Kt y C K1 n w w' Si Fs ga om D Dp → DeP p k0 Kt y C Si Fs Dp de → DvP k0 Kt y C n w dv → ∀ i : ℕ, B.LSp ((p ^ i : ℤ) • dv) = ⊥

def RationalPlaceCodimLeOne : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (k0 Kt : Type) [Field k0] [Finite k0] [CharP k0 p] [Field Kt]
    [Algebra k0 Kt] (y : Kt) (C K1 : IntermediateField (RationalBaseField₂ k0 y) Kt) (n : ℕ) (w w' : Kt) (Si Fs : Finset k0)
    (ga : ℤ) (om : KummerReductionSourceData.TeichmullerMapData k0 p) (D : PsiSemilinearData.Dat Kt (Nat.card k0)) (Dp : PsiSemilinearData.Dat Kt p)
    (de dv : B.HDiv k0 C), FrobeniusDecompositionSetting p k0 Kt y C K1 n w w' Si Fs ga om D Dp → DeP p k0 Kt y C Si Fs Dp de → DvP k0 Kt y C n w dv →
    ∀ (E : B.HPlace k0 C → ℤ) (P : B.HPlace k0 C), P.deg = 1 →
      ShiftedRiemannRochSpace C de E ⊆ ShiftedRiemannRochSpace C de (E + Pi.single P 1) ∧
      Module.finrank k0 (Submodule.span k0 (ShiftedRiemannRochSpace C de (E + Pi.single P 1))) ≤
        Module.finrank k0 (Submodule.span k0 (ShiftedRiemannRochSpace C de E)) + 1

def IsBetweenZeroAndSupport (C : IntermediateField (RationalBaseField₂ k0 y) Kt) (Fs : Finset k0) (E : B.HPlace k0 C → ℤ) : Prop :=
  ∀ P : B.HPlace k0 C, 0 ≤ E P ∧ ∀ yC ∈ ElementsEqualTo C y, E P ≤ if P.1 ∈ KummerReductionSourceData.NonUnitPlacesOfTranslates k0 yC Fs then 1 else 0

def T0 {q : ℕ} [NeZero q] (D : PsiSemilinearData.Dat Kt q) (n : ℕ) (w c : Kt) : Kt :=
  PsiSemilinearData.psi D ((w ^ n) ^ ((q - 1) / n) * c)

def Zero : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (k0 Kt : Type) [Field k0] [Finite k0] [CharP k0 p] [Field Kt]
    [Algebra k0 Kt] (y : Kt) (C K1 : IntermediateField (RationalBaseField₂ k0 y) Kt) (n : ℕ) (w w' : Kt) (Si Fs : Finset k0)
    (ga : ℤ) (om : KummerReductionSourceData.TeichmullerMapData k0 p) (D : PsiSemilinearData.Dat Kt (Nat.card k0)) (Dp : PsiSemilinearData.Dat Kt p)
    (de dv : B.HDiv k0 C), FrobeniusDecompositionSetting p k0 Kt y C K1 n w w' Si Fs ga om D Dp → DeP p k0 Kt y C Si Fs Dp de → DvP k0 Kt y C n w dv →
    ∀ E : B.HDiv k0 C, IsBetweenZeroAndSupport C Fs E →
      FiniteDimensional k0 (Submodule.span k0 (ShiftedRiemannRochSpace C de (fun P => E P - dv P))) ∧
      (Module.finrank k0 (Submodule.span k0 (ShiftedRiemannRochSpace C de (fun P => E P - dv P))) : ℤ) = ga - 1 + E.deg ∧
      Set.BijOn (T0 D n w) (ShiftedRiemannRochSpace C de (fun P => E P - dv P)) (ShiftedRiemannRochSpace C de (fun P => E P - dv P))

def X0 (C : IntermediateField (RationalBaseField₂ k0 y) Kt) (Si Fs : Finset k0) (P : B.HPlace k0 C) : ℤ :=
  if (∀ yC ∈ ElementsEqualTo C y, P.1 ∈ KummerReductionSourceData.NonUnitPlacesOfTranslates k0 yC Fs) ∧ ¬ LiesOverInfinity C P ∧ ∀ a ∈ Si, ¬ PlaceLiesOverPoint C a P then 1 else 0

def OoD (C : IntermediateField (RationalBaseField₂ k0 y) Kt) (P : B.HPlace k0 C) : ℤ := if LiesOverInfinity C P then 1 else 0

def SemilinearMapProductFormula (p : ℕ) [NeZero p] (Dp : PsiSemilinearData.Dat Kt p) (y : Kt) {Si : Finset k0} (A : Finset Si) (c : Kt) : Kt :=
  PsiSemilinearData.psi Dp ((∏ a ∈ A, (y - algebraMap k0 Kt a) ^ (p - 1)) * c)

def SemilinearMapBijective : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (k0 Kt : Type) [Field k0] [Finite k0] [CharP k0 p] [Field Kt]
    [Algebra k0 Kt] (y : Kt) (C K1 : IntermediateField (RationalBaseField₂ k0 y) Kt) (n : ℕ) (w w' : Kt) (Si Fs : Finset k0)
    (ga : ℤ) (om : KummerReductionSourceData.TeichmullerMapData k0 p) (D : PsiSemilinearData.Dat Kt (Nat.card k0)) (Dp : PsiSemilinearData.Dat Kt p)
    (de dv : B.HDiv k0 C), FrobeniusDecompositionSetting p k0 Kt y C K1 n w w' Si Fs ga om D Dp → DeP p k0 Kt y C Si Fs Dp de → DvP k0 Kt y C n w dv →
    ∀ (fd r : ℕ), Nat.card k0 = p ^ fd → 12 * p ≤ r → r ≤ 12 * p + 1 → ∀ i : ℕ, 1 ≤ i → i ≤ fd →
    (∀ E : B.HPlace k0 C → ℤ, IsBetweenZeroAndSupport C Fs E →
      Set.BijOn (PsiSemilinearData.psi Dp) (ShiftedRiemannRochSpace C de (fun P => E P - p ^ i * dv P))
        (ShiftedRiemannRochSpace C de (fun P => E P - p ^ (i - 1) * dv P))) ∧
    ∀ (A : Finset Si), (A.card = r ∨ A.card + 1 = r) → ∀ X : B.HPlace k0 C → ℤ, (X = 0 ∨ X = X0 C Si Fs) →
      SemilinearMapProductFormula p Dp y A '' ShiftedRiemannRochSpace C de (fun P => X P + r * OoD C P - p ^ i * dv P) =
        ShiftedRiemannRochSpace C de (fun P => X P + r * OoD C P - p ^ (i - 1) * dv P)

def ScaledRiemannRochSet (C : IntermediateField (RationalBaseField₂ k0 y) Kt) (Si Fs : Finset k0) (de dv : B.HDiv k0 C) (r : ℕ) (w : Kt) :
    Set Kt :=
  (fun c => c / w) '' ShiftedRiemannRochSpace C de (fun P => X0 C Si Fs P + r * OoD C P - dv P)

def FullWordAbsorption : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (k0 Kt : Type) [Field k0] [Finite k0] [CharP k0 p] [Field Kt]
    [Algebra k0 Kt] (y : Kt) (C K1 : IntermediateField (RationalBaseField₂ k0 y) Kt) (n : ℕ) (w w' : Kt) (Si Fs : Finset k0)
    (ga : ℤ) (om : KummerReductionSourceData.TeichmullerMapData k0 p) (D : PsiSemilinearData.Dat Kt (Nat.card k0)) (Dp : PsiSemilinearData.Dat Kt p)
    (de dv : B.HDiv k0 C), FrobeniusDecompositionSetting p k0 Kt y C K1 n w w' Si Fs ga om D Dp → DeP p k0 Kt y C Si Fs Dp de → DvP k0 Kt y C n w dv →
    ∀ (fd r : ℕ) (th : Kt), Nat.card k0 = p ^ fd → 12 * p ≤ r → r ≤ 12 * p + 1 → KummerReductionSourceData.IsMonogenicModelData k0 y Fs th →
    ∀ u : List (DigitwiseSubsetLetter Si fd r), Uses p (Nat.card k0) u →
      (∀ b ∈ AffineCoordinateSubalgebra k0 y Fs th, b ∈ MulPreimageSubspace C w → ∃ N, (WordOperator₂ p D y u)^[N] b ∈ ScaledRiemannRochSet C Si Fs de dv r w) ∧
      ∀ b ∈ OmC D y C w, ∃ N, (WordOperator₂ p D y u)^[N] b ∈ OrderBoundAtInfinitySpace D y C n r w

end InverseFrobeniusLinearOrders
end G
end PadicSections
