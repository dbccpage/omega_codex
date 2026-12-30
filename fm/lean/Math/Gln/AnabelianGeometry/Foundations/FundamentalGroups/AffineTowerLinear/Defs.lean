import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.PsiOperator
import Gln.AnabelianGeometry.Foundations.PadicGroups.NonscalarKernel.Defs
import Gln.AnabelianGeometry.Foundations.Assembly.KummerReduction.Reduction

noncomputable section

namespace PadicSections
namespace G
namespace AddL

open Polynomial

instance addLNeZeroCard (k0 : Type) [Field k0] [Finite k0] : NeZero (Nat.card k0) :=
  ⟨Nat.card_pos.ne'⟩

section Target

variable {k0 : Type} [Field k0]

def lin (R : Type) [Field R] [Algebra k0 R] : Option k0 → RatFunc R
  | some t => RatFunc.X - RatFunc.C (algebraMap k0 R t)
  | none => 1

def io (R : Type) [Field R] [Algebra k0 R] {n : ℕ} (a : Fin n → k0) (b : Fin n → Option k0) (i : Fin n) :
    RatFunc R :=
  lin R (some (a i)) / lin R (b i)

def Pts {n : ℕ} (a : Fin n → k0) (b : Fin n → Option k0) : Prop :=
  ∃ h : 3 ≤ n, Function.Injective (Sum.elim (fun i => some (a i)) b : Fin n ⊕ Fin n → Option k0) ∧
    b ⟨0, by omega⟩ = some 0 ∧ b ⟨1, by omega⟩ = none

def TargetSpan {n : ℕ} (b : Fin n → Option k0) : Submodule k0 (RatFunc k0) :=
  Submodule.span k0 (insert 1 {f | ∃ i : Fin n, 2 ≤ (i : ℕ) ∧ f = RatFunc.X / lin k0 (b i)})

def IsRatFuncFrobeniusDecomposition {R : Type} [Field R] {q : ℕ} (D : PsiSemilinearData.Dat (RatFunc R) q) : Prop :=
  (∀ f, D.si f = f ^ q) ∧ D.y = RatFunc.X

abbrev Letter₂ (n q : ℕ) : Type := Fin n → Fin q

def toN {n q : ℕ} (d : Letter₂ n q) : Fin n → ℕ := fun j => (d j : ℕ)

def ej {n q : ℕ} [NeZero q] (j : Fin n) : Letter₂ n q := Pi.single j 1

variable [Finite k0]

def LetterOperator {n : ℕ} (DV : PsiSemilinearData.Dat (RatFunc k0) (Nat.card k0)) (a : Fin n → k0) (b : Fin n → Option k0)
    (d : Letter₂ n (Nat.card k0)) (f : RatFunc k0) : RatFunc k0 :=
  PsiSemilinearData.T DV (io k0 a b) (toN d) f

def TVw {n : ℕ} (DV : PsiSemilinearData.Dat (RatFunc k0) (Nat.card k0)) (a : Fin n → k0) (b : Fin n → Option k0)
    (u : List (Letter₂ n (Nat.card k0))) (f : RatFunc k0) : RatFunc k0 :=
  PsiSemilinearData.PsiWordAction DV (io k0 a b) (u.map toN) f

def toE {V : Type} [AddCommGroup V] [Module k0 V] (g : V ≃ₗ[k0] V) : Module.End k0 V := g.toLinearMap

def SAx (V : Type) [AddCommGroup V] [Module k0 V] (S : Subgroup (V ≃ₗ[k0] V)) : Prop :=
  FiniteDimensional k0 V ∧ 2 ≤ Module.finrank k0 V ∧ ¬ ringChar k0 ∣ Module.finrank k0 V ∧
  ⁅S, S⁆ = S ∧ Submodule.span k0 (toE '' (S : Set (V ≃ₗ[k0] V))) = ⊤ ∧
  (∀ Z : Submodule k0 (Module.End k0 V), (1 : Module.End k0 V) ∈ Z →
    (∀ g ∈ S, ∀ x ∈ Z, toE g * x * toE g⁻¹ ∈ Z) → Z = Submodule.span k0 {1} ∨ Z = ⊤) ∧
  ∃ P : Subgroup (V ≃ₗ[k0] V), P ≤ S ∧ IsPGroup (ringChar k0) P ∧
    ringChar k0 ^ ((Module.finrank k0 V + 1) * Module.finrank k0 V ^ 3) < Nat.card P

def wordProductAut {n q : ℕ} {V : Type} [AddCommGroup V] [Module k0 V] (tv : Letter₂ n q → (V ≃ₗ[k0] V))
    (u : List (Letter₂ n q)) : V ≃ₗ[k0] V :=
  u.foldl (fun A d => tv d * A) 1

def GoodT {n : ℕ} (DV : PsiSemilinearData.Dat (RatFunc k0) (Nat.card k0)) (a : Fin n → k0) (b : Fin n → Option k0)
    (tv : Letter₂ n (Nat.card k0) → (TargetSpan b ≃ₗ[k0] TargetSpan b)) (S : Subgroup (TargetSpan b ≃ₗ[k0] TargetSpan b)) : Prop :=
  (∀ d (f : TargetSpan b), (tv d f : RatFunc k0) = LetterOperator DV a b d f) ∧ tv 0 = 1 ∧ SAx (TargetSpan b) S ∧
  ∀ j : Fin n, ∃ i : Fin n, ∀ N : Subgroup (TargetSpan b ≃ₗ[k0] TargetSpan b),
    (∀ d, ∀ x ∈ N, tv d * x * (tv d)⁻¹ ∈ N) → tv (ej j) * tv (ej i) * (tv (ej j))⁻¹ * (tv (ej i))⁻¹ ∈ N → S ≤ N

def Good {n : ℕ} (a : Fin n → k0) (b : Fin n → Option k0) : Prop :=
  Pts a b ∧ ∀ DV : PsiSemilinearData.Dat (RatFunc k0) (Nat.card k0), IsRatFuncFrobeniusDecomposition DV →
    ∃ tv S, GoodT DV a b tv S

def xv {n q : ℕ} (u : List (Letter₂ n q)) : Fin n → ℕ := PsiSemilinearData.xw q (u.map toN)

def Inner {n q : ℕ} (w : List (Letter₂ n q)) : Prop :=
  ∀ j, 0 < xv w j ∧ xv w j < q ^ w.length - 1

end Target

end AddL
end G
end PadicSections
