import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AffineTowerLinear.SourceModel
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.WordsAndOperators

noncomputable section

namespace PadicSections
namespace G
namespace InverseFrobeniusLinearOrders

open Polynomial

def FrobeniusDecompositionSetting (p : ℕ) [Fact p.Prime] [NeZero p] (k0 Kt : Type) [Field k0] [Finite k0] [CharP k0 p] [Field Kt]
    [Algebra k0 Kt] (y : Kt) (C K1 : IntermediateField (RationalBaseField₂ k0 y) Kt) (n : ℕ) (w w' : Kt) (Si Fs : Finset k0)
    (ga : ℤ) (om : KummerReductionSourceData.TeichmullerMapData k0 p) (D : PsiSemilinearData.Dat Kt (Nat.card k0)) (Dp : PsiSemilinearData.Dat Kt p) : Prop :=
  FrobeniusSemilinearHypotheses p k0 Kt y C K1 n w w' Si Fs ga om ∧ AddL.IsFrobeniusDecompositionBy D y ∧ AddL.IsFrobeniusDecompositionBy Dp y

def OrderAtLeast₃ {F : Type} [Field F] (v : ValuationSubring F) (x : F) (m : ℤ) : Prop :=
  ∀ t, OrdOne v t → v.valuation x ≤ v.valuation t ^ m

def OrdEq {F : Type} [Field F] (v : ValuationSubring F) (x : F) (m : ℤ) : Prop :=
  ∀ t, OrdOne v t → v.valuation x = v.valuation t ^ m

def Tgt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (k0 Kt : Type) [Field k0] [Finite k0] [CharP k0 p] [Field Kt]
    [Algebra k0 Kt] (y : Kt) (C K1 : IntermediateField (RationalBaseField₂ k0 y) Kt) (n : ℕ) (w w' : Kt) (Si Fs : Finset k0)
    (ga : ℤ) (om : KummerReductionSourceData.TeichmullerMapData k0 p) (D : PsiSemilinearData.Dat Kt (Nat.card k0)) (Dp : PsiSemilinearData.Dat Kt p)
    (fd r : ℕ) (th : Kt), FrobeniusDecompositionSetting p k0 Kt y C K1 n w w' Si Fs ga om D Dp → Nat.card k0 = p ^ fd → 12 * p ≤ r → r ≤ 12 * p + 1 →
    KummerReductionSourceData.IsMonogenicModelData k0 y Fs th →
    FiniteDimensional k0 (OrderBoundAtInfinitySpace D y C n r w) ∧
    (Module.finrank k0 (OrderBoundAtInfinitySpace D y C n r w) : ℤ) = ga - 1 + r * Module.finrank (RationalBaseField₂ k0 y) C ∧
    ∃ E0 : Submodule k0 Kt, FiniteDimensional k0 E0 ∧ OrderBoundAtInfinitySpace D y C n r w ≤ E0 ∧
      (∀ b ∈ E0, b ∈ AffineCoordinateSubalgebra k0 y Fs th ∧ b ∈ MulPreimageSubspace C w) ∧
      (∀ yC ∈ ElementsEqualTo C y, (Module.finrank k0 E0 : ℤ) = ga - 1 + r * Module.finrank (RationalBaseField₂ k0 y) C +
        ((Nat.card (KummerReductionSourceData.NonUnitPlacesOfTranslates k0 yC Fs) : ℤ) - Module.finrank (RationalBaseField₂ k0 y) C * (Si.card + 1))) ∧
      (∀ l : DigitwiseSubsetLetter Si fd r, WordOperator₂ p D y [l] '' (OrderBoundAtInfinitySpace D y C n r w : Set Kt) = OrderBoundAtInfinitySpace D y C n r w ∧
        WordOperator₂ p D y [l] '' (E0 : Set Kt) = E0) ∧
      ∀ u : List (DigitwiseSubsetLetter Si fd r), Uses p (Nat.card k0) u →
        (∀ b ∈ AffineCoordinateSubalgebra k0 y Fs th, b ∈ MulPreimageSubspace C w → ∃ N, (WordOperator₂ p D y u)^[N] b ∈ E0) ∧
        ∀ b ∈ OmC D y C w, ∃ N, (WordOperator₂ p D y u)^[N] b ∈ OrderBoundAtInfinitySpace D y C n r w

def Loc : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (K' : Type) [Field K'] [CharP K' p] (Dq : PsiSemilinearData.Dat K' p),
    (∀ x, Dq.si x = x ^ p) → ∀ (v : ValuationSubring K') (t : K'), OrdOne v t →
    (∀ x : K', x ≠ 0 → ∃ j : ℤ, v.valuation x = v.valuation t ^ j) →
    Finite (IsLocalRing.ResidueField v) → ∀ ps' : K' →+ K', (∀ a b, ps' (a ^ p * b) = a * ps' b) →
    ps' ≠ 0 → ∃ ka : ℤ, ∀ j : ℤ, ps' '' {x | OrderAtLeast₃ v x j} = {x | OrderAtLeast₃ v x ⌈((j + ka : ℤ) : ℚ) / p⌉}

def Min : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (k0 Kt : Type) [Field k0] [Finite k0] [CharP k0 p] [Field Kt]
    [Algebra k0 Kt] (y : Kt) (C K1 : IntermediateField (RationalBaseField₂ k0 y) Kt) (n : ℕ) (w w' : Kt) (Si Fs : Finset k0)
    (ga : ℤ) (om : KummerReductionSourceData.TeichmullerMapData k0 p) (D : PsiSemilinearData.Dat Kt (Nat.card k0)) (Dp : PsiSemilinearData.Dat Kt p), FrobeniusDecompositionSetting p k0 Kt y C K1 n w w' Si Fs ga om D Dp →
    (∀ M : Submodule k0 Kt, M ≠ ⊥ → (∀ m ∈ M, m ∈ MulPreimageSubspace C w) →
      (∀ o ∈ C, IsIntegral (Algebra.adjoin k0 {y}) o → ∀ m ∈ M, o * m ∈ M) →
      (∀ m ∈ M, PsiSemilinearData.psi D m ∈ M) → OmC D y C w ≤ M) ∧
    ∀ F : IntermediateField (RationalBaseField₂ k0 y) Kt, FiniteDimensional (RationalBaseField₂ k0 y) F →
    ∀ M : Submodule k0 Kt, M ≠ ⊥ → (∀ m ∈ M, m ∈ F) →
      (∀ o ∈ F, IsIntegral (Algebra.adjoin k0 {y}) o → ∀ m ∈ M, o * m ∈ M) →
      (∀ m ∈ M, PsiSemilinearData.psi D m ∈ M) → Omi D y (F : Set Kt) ≤ M

end InverseFrobeniusLinearOrders
end G
end PadicSections
