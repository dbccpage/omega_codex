import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.Specialization

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

namespace ThetaVarietyData

variable (T : ThetaVarietyData K Ω)

def χx (y X : T.M) : Ω := if hy : y ∈ T.Λ then T.χv ⟨y, hy⟩ X else 1

def cx (y : T.M) : Ω := if hy : y ∈ T.Λ then ((T.c ⟨y, hy⟩ : Ωˣ) : Ω) else 1

def Tr (n : ℕ) (A : T.M) (f : T.M → Ω) (X : T.M) : Ω := f (X + A) / T.χx (n • A) X

def ee (n : ℕ) (A B : T.M) : Ω := T.χx (n • A) B / T.χx (n • B) A

def TorsionPreimageSubgroup (n : ℕ) : AddSubgroup T.M where
  carrier := {A | n • A ∈ T.Λ}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, smul_add] at *
    exact T.Λ.add_mem ha hb
  zero_mem' := by simp
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq, smul_neg] at *
    exact T.Λ.neg_mem ha

abbrev TorsionQuotient (n : ℕ) : Type := ↥(T.TorsionPreimageSubgroup n) ⧸ T.Λ.addSubgroupOf (T.TorsionPreimageSubgroup n)


def prod (T T' : ThetaVarietyData K Ω) : ThetaVarietyData K Ω where
  M := T.M × T'.M
  Λ := T.Λ.prod T'.Λ
  ϑ := fun X => T.ϑ X.1 * T'.ϑ X.2
  c := fun y => T.c ⟨y.1.1, (AddSubgroup.mem_prod.1 y.2).1⟩ * T'.c ⟨y.1.2, (AddSubgroup.mem_prod.1 y.2).2⟩
  χ :=
    { toFun := fun y =>
        (T.χ ⟨y.1.1, (AddSubgroup.mem_prod.1 y.2).1⟩).comp (AddMonoidHom.fst T.M T'.M) +
          (T'.χ ⟨y.1.2, (AddSubgroup.mem_prod.1 y.2).2⟩).comp (AddMonoidHom.snd T.M T'.M)
      map_zero' := by
        have e1 : (⟨(0 : T.Λ.prod T'.Λ).1.1, (AddSubgroup.mem_prod.1 (0 : T.Λ.prod T'.Λ).2).1⟩ : T.Λ)
            = 0 := rfl
        have e2 : (⟨(0 : T.Λ.prod T'.Λ).1.2, (AddSubgroup.mem_prod.1 (0 : T.Λ.prod T'.Λ).2).2⟩ : T'.Λ)
            = 0 := rfl
        simp only [e1, e2, map_zero, AddMonoidHom.zero_comp, add_zero]
      map_add' := by
        intro y z
        have e1 : (⟨(y + z).1.1, (AddSubgroup.mem_prod.1 (y + z).2).1⟩ : T.Λ) =
            ⟨y.1.1, (AddSubgroup.mem_prod.1 y.2).1⟩ + ⟨z.1.1, (AddSubgroup.mem_prod.1 z.2).1⟩ := rfl
        have e2 : (⟨(y + z).1.2, (AddSubgroup.mem_prod.1 (y + z).2).2⟩ : T'.Λ) =
            ⟨y.1.2, (AddSubgroup.mem_prod.1 y.2).2⟩ + ⟨z.1.2, (AddSubgroup.mem_prod.1 z.2).2⟩ := rfl
        rw [e1, e2, map_add, map_add, AddMonoidHom.add_comp, AddMonoidHom.add_comp]
        abel }
  fl := fun X => T.fl X.1 ⊔ T'.fl X.2
  red := fun s => AddMonoidHom.prodMap (T.red s) (T'.red s)

end ThetaVarietyData


def ThetaFunctionFirstStatement : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L → ∀ (r : ℕ) (B : Fin r → T.M) (ν : (Fin (r + 1) → ℤ) →₀ ℤ),
    (∀ j, T.IsFixedOverSubfield L (B j)) → (∀ v ∈ ν.support, ¬ (p : ℤ) ∣ v 0) →
    (ν.sum fun v n => n * v 0) = 0 → (ν.sum fun v n => n * v 0 ^ 2) = 0 →
    (∀ j : Fin r, (ν.sum fun v n => n * (v 0 * v j.succ)) = 0) →
    T.IsRationalPeriodicFunction L (fun X => ∏ v ∈ ν.support with ν v < 0, T.ϑ (T.intLinearCombination v (Fin.cons X B)))
      fun X => ν.prod fun v n => T.ϑ (T.intLinearCombination v (Fin.cons X B)) ^ n

def S0a : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L →
    (∀ (n : ℕ) (B : Fin n → T.M), 2 ≤ n → (∀ i, T.IsFixedOverSubfield L (B i)) → T.ThetaTranslateProduct B ∈ T.Sec L n (∑ i, B i)) ∧
    (∀ (n n' : ℕ) (A A' : T.M) (f f' : T.M → Ω), 2 ≤ n → 2 ≤ n' → T.IsFixedOverSubfield L A → T.IsFixedOverSubfield L A' →
      f ∈ T.Sec L n A → f' ∈ T.Sec L n' A' → f * f' ∈ T.Sec L (n + n') (A + A')) ∧
    (∀ (n : ℕ) (A B : T.M) (f : T.M → Ω), 2 ≤ n → T.IsFixedOverSubfield L A → T.IsFixedOverSubfield L B → f ∈ T.Sec L n A →
      (fun X => f X * T.ϑ (X + B)) ∈ T.Sec L (n + 1) (A + B)) ∧
    ∀ (n : ℕ) (A : T.M) (F : Finset T.M), 2 ≤ n → T.IsFixedOverSubfield L A →
      ∃ B : Fin n → T.M, (∀ i, T.IsFixedOverSubfield L (B i)) ∧ ∑ i, B i = A ∧ ∀ X ∈ F, T.ThetaTranslateProduct B X ≠ 0

def S0b : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L → ∀ (n : ℕ) (A : T.M) (f : T.M → Ω), 2 ≤ n → T.IsFixedOverSubfield L A →
    f ∈ T.Sec L n A →
    (f ≠ 0 → ∀ X, T.Gen h L X → f X ≠ 0) ∧
    (∀ L' : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L' → L ≤ L' → f ∈ T.Sec L' n A) ∧
    (∀ (s : Sp Ω) X, s.IsSpecializationOver L → f X = 0 → f (T.red s X) = 0) ∧
    ∀ f' ∈ T.Sec L n A, T.IsRationalPeriodicFunction L f' (f / f')

def S0c : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L →
    (∀ (n : ℕ) (A B : T.M) (f : T.M → Ω), 2 ≤ n → T.IsFixedOverSubfield L A → T.IsFixedOverSubfield L B → f ∈ T.Sec L n A →
      (fun X => f (X + B)) ∈ T.Sec L n (A + n • B) ∧
      (∀ y ∈ T.Λ, T.IsFixedOverSubfield L y → (fun X => T.χx y X * f X) ∈ T.Sec L n (A + y)) ∧
      (fun X => f (-X)) ∈ T.Sec L n (-A) ∧
      ∀ X, ∀ y ∈ T.Λ, f (X + y) = T.cx y ^ n * T.χx y (n • X + A) * f X) ∧
    ∀ (m : ℕ) (A : T.M), 2 ≤ m → ¬ p ∣ m → T.IsFixedOverSubfield L A →
      (fun X => T.ϑ (m • X + A)) ∈ T.Sec L (m ^ 2) (m • A)

def Dv : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ m : ℕ, ¬ p ∣ m → (∀ X : T.M, ∃ Y : T.M, m • Y - X ∈ T.Λ) ∧ Finite (T.TorsionQuotient m) ∧ ∀ A ∈ T.TorsionPreimageSubgroup m, T.fl A ≤ k0 K k Ω

def ThetaFunctionThirdStatement : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L → ∀ (m : ℕ) (A : T.M) (f : T.M → Ω), 2 ≤ m → ¬ p ∣ m →
    T.IsFixedOverSubfield L A → f ∈ T.Sec L (m ^ 2) (m • A) →
    (∀ B ∈ T.TorsionPreimageSubgroup m, T.IsFixedOverSubfield L B → T.Tr (m ^ 2) B f = (T.cx (m • B) * T.χx (m • B) A) • f) →
    ∃ a ∈ L, ∀ X, f X = a * T.ϑ (m • X + A)


def S2 : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ n : ℕ, ¬ p ∣ n →
    (∀ A A' B, A ∈ T.TorsionPreimageSubgroup n → A' ∈ T.TorsionPreimageSubgroup n → B ∈ T.TorsionPreimageSubgroup n →
      T.ee n (A + A') B = T.ee n A B * T.ee n A' B ∧ T.ee n B (A + A') = T.ee n B A * T.ee n B A') ∧
    (∀ A B, A ∈ T.TorsionPreimageSubgroup n → B ∈ T.Λ → T.ee n A B = 1 ∧ T.ee n B A = 1) ∧
    (∀ A B, A ∈ T.TorsionPreimageSubgroup n → B ∈ T.TorsionPreimageSubgroup n → T.ee n A B ^ n = 1) ∧
    (∀ A ∈ T.TorsionPreimageSubgroup n, T.ee n A A = 1) ∧
    (∀ (σ : Ω ≃ₐ[K] Ω) A B, A ∈ T.TorsionPreimageSubgroup n → B ∈ T.TorsionPreimageSubgroup n → σ (T.ee n A B) = T.ee n (σ • A) (σ • B)) ∧
    (∀ (m : ℕ) A B, A ∈ T.TorsionPreimageSubgroup (m * n) → B ∈ T.TorsionPreimageSubgroup n → T.ee (m * n) A B = T.ee n (m • A) B) ∧
    (∀ A ∈ T.TorsionPreimageSubgroup n, (∀ B ∈ T.TorsionPreimageSubgroup n, T.ee n A B = 1) → A ∈ T.Λ) ∧
    ∃ ε : ℤˣ, ∀ A B (f : T.M → Ω), A ∈ T.TorsionPreimageSubgroup n → B ∈ T.TorsionPreimageSubgroup n →
      T.Tr n A (T.Tr n B f) = T.ee n B A ^ (ε : ℤ) • T.Tr n B (T.Tr n A f)

def S3 : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L → ∀ (m : ℕ) (A : T.M), 2 ≤ m → ¬ p ∣ m → T.IsFixedOverSubfield L A →
    ∀ b : T.TorsionQuotient m → T.M,
      (∀ x, ∃ hb : b x ∈ T.TorsionPreimageSubgroup m, (QuotientAddGroup.mk (⟨b x, hb⟩ : T.TorsionPreimageSubgroup m) : T.TorsionQuotient m) = x) →
      (∀ x, T.IsFixedOverSubfield (k0 K k Ω) (b x)) →
      LinearIndependent L (fun x X => T.ϑ (m • X + A + b x) / T.χx (m • b x) X) ∧
        Submodule.span L (Set.range fun x X => T.ϑ (m • X + A + b x) / T.χx (m • b x) X) =
          Submodule.span L (T.Sec L (m ^ 2) (m • A))

def ThetaFunctionFourthStatement : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ m ∈ ({2, 3} : Finset ℕ), ¬ p ∣ m →
    ∃ (N : ℕ) (ψ : Fin N → T.M → Ω), (∀ j, ψ j ∈ T.Sec (k0 K k Ω) (m ^ 2) 0) ∧
      (∀ X, ∃ j, ψ j X ≠ 0) ∧ ∀ X Y (a : Ω), (∀ j, ψ j Y = a * ψ j X) → Y - X ∈ T.Λ

def ThetaFunctionFifthStatement : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ m : ℕ, ¬ p ∣ m → Nat.card (T.TorsionQuotient m) = m ^ (2 * h)

def S1 : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L → ∀ (n : ℕ) (A : T.M) (f : T.M → Ω), 2 ≤ n → T.IsFixedOverSubfield L A →
    f ∈ T.Sec L n A → f ≠ 0 →
    ∀ (t : T.M) (η : T.M →+ Additive Ωˣ) (a : Ωˣ),
      (∀ X, f (X + t) = (a : Ω) * ((Additive.toMul (η X) : Ωˣ) : Ω) * f X) →
      n • t ∈ T.Λ ∧ ∀ X, ((Additive.toMul (η X) : Ωˣ) : Ω) = T.χx (n • t) X

def ThetaProductStatement : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h h' : ℕ) (T T' : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
    T'.IsThetaVariety p k h' → (ThetaVarietyData.prod T T').IsThetaVariety p k (h + h')


def S0d : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L → ∀ (n : ℕ) (A : T.M), 2 ≤ n → T.IsFixedOverSubfield L A →
    0 ∈ T.Sec L n A ∧ (∀ f f', f ∈ T.Sec L n A → f' ∈ T.Sec L n A → f + f' ∈ T.Sec L n A) ∧
      ∀ a ∈ L, ∀ f ∈ T.Sec L n A, (a : Ω) • f ∈ T.Sec L n A

def C0 : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω →
    IsAlgClosedFiniteTrdeg (k0 K k Ω) ∧
    (∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L → k0 K k Ω ≤ L ∧
      ∀ a : Ω, (∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) → σ a = a) → a ∈ L) ∧
    (∀ L L' : IntermediateField K Ω, Algebra.trdeg K L < Cardinal.aleph0 →
      Algebra.trdeg K L' < Cardinal.aleph0 →
      ∃ L'' : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L'' ∧ L ⊔ L' ≤ L'' ∧ ∀ a ∈ L'', IsAlgebraic ↥(L ⊔ L') a) ∧
    ∀ (L : IntermediateField K Ω) (a : Ω), (∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) → σ a = a) →
      IsSeparable L a → a ∈ L

end PadicSections.G.ThetaVarieties
