import Mathlib

open scoped commutatorElement

namespace PadicSections
namespace G

def cgLcs (X : Type) (k : ℕ) : Subgroup (FreeGroup X) :=
  (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k

def cgRet {X : Type} [DecidableEq X] (Y : Finset X) : FreeGroup X →* FreeGroup X :=
  FreeGroup.lift (fun x => if x ∈ Y then FreeGroup.of x else 1)

def cgRel (X : Type) (k n : ℕ) : Subgroup (FreeGroup X) :=
  cgLcs X (k + 1) ⊔
    Subgroup.normalClosure {w | ∃ v ∈ cgLcs X k, w = v ^ n}

def CgSupp {X : Type} [DecidableEq X] (k n : ℕ) (y : Finset X) (w : FreeGroup X) : Prop :=
  w ∈ cgLcs X k ∧
    ∀ Y : Finset X, (cgRet Y w)⁻¹ * (if y ⊆ Y then w else 1) ∈ cgRel X k n

def FreeGradedSupportSplitting : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (k n : ℕ),
    (∀ w ∈ cgLcs X k, ∃ f : Finset X → FreeGroup X,
      (∀ y, CgSupp k n y (f y)) ∧
      w⁻¹ * (((Finset.univ : Finset (Finset X)).toList.map f).prod) ∈ cgRel X k n) ∧
    (∀ f : Finset X → FreeGroup X, (∀ y, CgSupp k n y (f y)) →
      ((Finset.univ : Finset (Finset X)).toList.map f).prod ∈ cgRel X k n →
      ∀ y, f y ∈ cgRel X k n) ∧
    (∀ (y : Finset X) (w : FreeGroup X), k + 1 < y.card → CgSupp k n y w → w ∈ cgRel X k n) ∧
    (∀ (x : X) (w : FreeGroup X), 1 ≤ k → CgSupp k n {x} w → w ∈ cgRel X k n)

instance cgLcs_normal (X : Type) (k : ℕ) : (cgLcs X k).Normal := by
  unfold cgLcs; infer_instance

instance cgRel_normal (X : Type) (k n : ℕ) : (cgRel X k n).Normal := by
  unfold cgRel; infer_instance

theorem cgRel_comm (X : Type) (k n : ℕ) (a b : FreeGroup X) (ha : a ∈ cgLcs X k)
    (_hb : b ∈ cgLcs X k) : ⁅a, b⁆ ∈ cgRel X k n := by
  refine Subgroup.mem_sup_left ?_
  show ⁅a, b⁆ ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries (k + 1)
  rw [Subgroup.lowerCentralSeries_succ]
  exact Subgroup.commutator_mem_commutator ha (Subgroup.mem_top b)

abbrev FreeLcsGradedMul (X : Type) (k n : ℕ) : Type :=
  cgLcs X k ⧸ (cgRel X k n).subgroupOf (cgLcs X k)

instance (X : Type) (k n : ℕ) : CommGroup (FreeLcsGradedMul X k n) :=
  { (inferInstance : Group (FreeLcsGradedMul X k n)) with
    mul_comm := by
      intro a b
      induction a using QuotientGroup.induction_on with
      | H a =>
      induction b using QuotientGroup.induction_on with
      | H b =>
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
      show ((a * b)⁻¹ * (b * a) : FreeGroup X) ∈ cgRel X k n
      have h := cgRel_comm X k n b⁻¹ a⁻¹ (inv_mem b.2) (inv_mem a.2)
      have e : ((a * b)⁻¹ * (b * a) : FreeGroup X) = ⁅(b : FreeGroup X)⁻¹, (a : FreeGroup X)⁻¹⁆ := by
        simp [commutatorElement_def, mul_assoc, mul_inv_rev]
      rw [e]; exact h }

abbrev FreeLcsGradedAdd (X : Type) (k n : ℕ) : Type := Additive (FreeLcsGradedMul X k n)

def cgCls {X : Type} {k : ℕ} (n : ℕ) (w : cgLcs X k) : FreeLcsGradedAdd X k n :=
  Additive.ofMul (QuotientGroup.mk w : FreeLcsGradedMul X k n)

def cgBy {X : Type} [DecidableEq X] (k n : ℕ) (y : Finset X) : AddSubgroup (FreeLcsGradedAdd X k n) :=
  AddSubgroup.closure {b | ∃ w : cgLcs X k, CgSupp k n y (w : FreeGroup X) ∧ b = cgCls n w}

def FreeGradedSupportInternalSum : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (k n : ℕ),
    DirectSum.IsInternal (fun y : Finset X => cgBy (X := X) k n y)

def FreeLcsGradedFinite : Prop :=
  ∀ (X : Type) [Finite X] (k n : ℕ), n ≠ 0 → Finite (FreeLcsGradedAdd X k n)

def FreeLcsGradedFunctorial : Prop :=
  ∀ (X X' : Type) (f : X → X') (k n : ℕ),
    (cgLcs X k).map (FreeGroup.map f) ≤ cgLcs X' k ∧
      (cgRel X k n).map (FreeGroup.map f) ≤ cgRel X' k n

def cgRelG (G : Type) [Group G] (k n : ℕ) : Subgroup G :=
  (⊤ : Subgroup G).lowerCentralSeries (k + 1) ⊔
    Subgroup.normalClosure {w | ∃ v ∈ (⊤ : Subgroup G).lowerCentralSeries k, w = v ^ n}

def FreeLcsGradedTorsion : Prop :=
  ∀ (X : Type) (k n : ℕ) (b : FreeLcsGradedAdd X k n), n • b = 0

def FreeSupportMapImage : Prop :=
  ∀ (X X' : Type) [DecidableEq X] [DecidableEq X'] (f : X → X') (k n : ℕ) (y : Finset X)
    (w : FreeGroup X), CgSupp k n y w → CgSupp k n (y.image f) (FreeGroup.map f w)

def FreeHomAgreeOnLowerCentral : Prop :=
  ∀ (X G : Type) [Group G] (φ ψ : FreeGroup X →* G) (k n : ℕ),
    (∀ x : X, (φ (FreeGroup.of x))⁻¹ * ψ (FreeGroup.of x) ∈ cgRelG G 0 n) →
    ∀ w ∈ cgLcs X k, (φ w)⁻¹ * ψ w ∈ cgRelG G k n

end G
end PadicSections
