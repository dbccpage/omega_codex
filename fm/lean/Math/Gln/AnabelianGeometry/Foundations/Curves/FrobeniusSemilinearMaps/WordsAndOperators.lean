import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AffineTowerLinear.Defs
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.Hypotheses

noncomputable section

namespace PadicSections
namespace G
namespace InverseFrobeniusLinearOrders

open Polynomial

variable {k0 Kt : Type} [Field k0] [Field Kt] [Algebra k0 Kt]

def DigitwiseSubsetLetter (Si : Finset k0) (fd r : ℕ) : Type :=
  {l : Fin fd → Finset Si // ∀ j, (l j).card = r ∨ (l j).card + 1 = r}

variable {Si : Finset k0} {fd r : ℕ}

open Classical in
def dg (p : ℕ) (a : Si) (l : DigitwiseSubsetLetter Si fd r) : ℕ :=
  (p - 1) * ∑ j : Fin fd, if a ∈ l.1 j then p ^ (j : ℕ) else 0

def xu (p q : ℕ) : List (DigitwiseSubsetLetter Si fd r) → Si → ℕ
  | [] => 0
  | l :: u => fun a => dg p a l + q * xu p q u a

def WordPolynomial (p q : ℕ) (u : List (DigitwiseSubsetLetter Si fd r)) : k0[X] :=
  ∏ a : Si, (X - C (a : k0)) ^ xu p q u a

def WordOperator₂ {q : ℕ} [NeZero q] (p : ℕ) (D : PsiSemilinearData.Dat Kt q) (y : Kt) (u : List (DigitwiseSubsetLetter Si fd r)) (b : Kt) : Kt :=
  (PsiSemilinearData.psi D)^[u.length] ((WordPolynomial p q u).eval₂ (algebraMap k0 Kt) y * b)

def Uses (p q : ℕ) (u : List (DigitwiseSubsetLetter Si fd r)) : Prop :=
  (∀ a, 0 < xu p q u a) ∧ ∃ l ∈ u, ∃ j, (l.1 j).card + 1 = r

def IsTypicalDigitWord (p q : ℕ) (u : List (DigitwiseSubsetLetter Si fd r)) : Prop :=
  Uses p q u ∧ (∀ a, xu p q u a < q ^ u.length - 1) ∧ ∃ l ∈ u, ∃ j, (l.1 j).card = r

def Omi {q : ℕ} [NeZero q] (D : PsiSemilinearData.Dat Kt q) (y : Kt) (F : Set Kt) : Submodule k0 Kt :=
  Submodule.span k0 {b | ∃ (M : ℕ) (o : Kt), o ∈ F ∧
    IsIntegral (Algebra.adjoin k0 {y}) o ∧ b = (PsiSemilinearData.psi D)^[M] (o * y)}

def MulPreimageSubspace {y : Kt} (C : IntermediateField (RationalBaseField₂ k0 y) Kt) (w : Kt) : Submodule k0 Kt where
  carrier := {b | b * w ∈ C}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq] at *
    rw [add_mul]; exact C.add_mem ha hb
  zero_mem' := by simp only [Set.mem_setOf_eq, zero_mul]; exact C.zero_mem
  smul_mem' c b hb := by
    simp only [Set.mem_setOf_eq] at *
    have hc : algebraMap k0 Kt c ∈ C := by
      have : algebraMap k0 Kt c = algebraMap (RationalBaseField₂ k0 y) Kt ⟨algebraMap k0 Kt c, (RationalBaseField₂ k0 y).algebraMap_mem c⟩ := rfl
      rw [this]; exact C.algebraMap_mem _
    rw [Algebra.smul_def, mul_assoc]; exact C.mul_mem hc hb

abbrev MulPreimageSubspaceOfSecondField {y : Kt} (K1 : IntermediateField (RationalBaseField₂ k0 y) Kt) (w' : Kt) : Submodule k0 Kt := MulPreimageSubspace K1 w'

def OmC {q : ℕ} [NeZero q] (D : PsiSemilinearData.Dat Kt q) (y : Kt) (C : IntermediateField (RationalBaseField₂ k0 y) Kt) (w : Kt) :
    Submodule k0 Kt :=
  Omi D y (MulPreimageSubspace C w : Set Kt)

def OrderBoundAtInfinity {y : Kt} (C : IntermediateField (RationalBaseField₂ k0 y) Kt) (n r : ℕ) (w f b : Kt) : Prop :=
  ∃ c ∈ ElementsEqualTo C (b * w), ∀ fC ∈ ElementsEqualTo C f, ∀ yC ∈ ElementsEqualTo C y, ∀ v ∈ KummerReductionSourceData.PlacesOverSubfield (K := C) k0, 1 < v.valuation yC →
    v.valuation (c ^ n) ≤ v.valuation yC ^ (n * (r - 1)) * v.valuation fC

def OrderBoundAtInfinitySpace {q : ℕ} [NeZero q] (D : PsiSemilinearData.Dat Kt q) (y : Kt) (C : IntermediateField (RationalBaseField₂ k0 y) Kt) (n r : ℕ)
    (w : Kt) : Submodule k0 Kt :=
  Submodule.span k0 {b | b ∈ OmC D y C w ∧ OrderBoundAtInfinity C n r w (w ^ n) b}

def AffineCoordinateSubalgebra (k0 : Type) [Field k0] [Algebra k0 Kt] (y : Kt) (Fs : Finset k0) (th : Kt) : Subalgebra k0 Kt :=
  Algebra.adjoin k0 {y, (KummerReductionSourceData.LinearFactorProduct₃ y Fs)⁻¹, th}

def WordOperatorFixedSpace {q : ℕ} [NeZero q] (p : ℕ) (D : PsiSemilinearData.Dat Kt q) (y : Kt) (C : IntermediateField (RationalBaseField₂ k0 y) Kt)
    (w : Kt) (Fs : Finset k0) (th : Kt) (w0 : List (DigitwiseSubsetLetter Si fd r)) : Set Kt :=
  {b | b ∈ AffineCoordinateSubalgebra k0 y Fs th ∧ b ∈ MulPreimageSubspace C w ∧ WordOperator₂ p D y w0 b = b}

end InverseFrobeniusLinearOrders
end G
end PadicSections
