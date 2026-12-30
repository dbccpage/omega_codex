import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part12

noncomputable section

open Classical

open scoped TensorProduct

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section WU

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

open scoped TensorProduct

def RationalTensorSubgroup (C₁ C₂ : Cv K Ω) (L : IntermediateField K Ω) : AddSubgroup (TensorFunctionField C₁ C₂) :=
  AddSubgroup.closure {t | ∃ f ∈ C₁.FunctionSubfieldOver L, ∃ f' ∈ C₂.FunctionSubfieldOver L, t = f ⊗ₜ[Ω] f'}

namespace Sf

variable {T : ThetaVarietyData K Ω} {C₁ C₂ : Cv K Ω} (S : Sf T C₁ C₂)

def ev : TensorFunctionField C₁ C₂ →ₗ[Ω] Ω :=
  if hh : ∃ e : TensorFunctionField C₁ C₂ →ₗ[Ω] Ω, ∀ (f : C₁.F) (f' : C₂.F),
      e (f ⊗ₜ[Ω] f') = C₁.cf S.P₁ (un C₁ S.P₁) 0 f * C₂.cf S.P₂ (un C₂ S.P₂) 0 f' then Classical.choose hh
  else 0

def IsGenericFamilyDatum (h : ℕ) (L0 : IntermediateField K Ω) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)) (n : ℕ)
    (L : IntermediateField K Ω) (Ψ : S.X → Ω) : Prop :=
  IsAlgClosedFiniteTrdeg L ∧ G2 C₁ C₂ L S.P₁ S.P₂ ∧ ∃ (a : T.M) (D : C₁.Dv × C₂.Dv) (e₁ : T.M → C₁.F) (e₂ : T.M → C₂.F)
    (c₁ : C₁.CurvePlace₂ → T.M → Ωˣ) (c₂ : C₂.CurvePlace₂ → T.M → Ωˣ) (B : Fin n → T.M) (t : TensorFunctionField C₁ C₂),
    T.Gen h L0 a ∧ T.IsFixedOverSubfield L a ∧ (∀ j, T.IsFixedOverSubfield L (B j)) ∧ Kvc C₁ T S.π₁ a D.1 e₁ c₁ ∧
    Kvc C₂ T S.π₂ a D.2 e₂ c₂ ∧ (∀ b, T.IsFixedOverSubfield L b → e₁ b ∈ C₁.FunctionSubfieldOver L ∧ e₂ b ∈ C₂.FunctionSubfieldOver L) ∧
    t ∈ U a D ∧ t ∈ RationalTensorSubgroup C₁ C₂ L ∧ ∑ j, B j = n • S.b₀ - S.m • a ∧
    ∀ (x : S.X) (y₁ y₂ : T.M), ZarhinThetaJacobians.cl T y₁ = S.π₁ S.P₁ → ZarhinThetaJacobians.cl T y₂ = S.π₂ S.P₂ → y₁ + y₂ = S.m • S.rep x →
      Ψ x = S.ev t / ((c₁ S.P₁ y₁ : Ω) * (c₂ S.P₂ y₂ : Ω)) * T.ThetaTranslateProduct B (S.rep x) /
        T.ϑ (S.rep x + S.b₀) ^ n

def IsAdmissibleFunctionSubspace (h : ℕ) (L0 : IntermediateField K Ω) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)) (n : ℕ)
    (N : Submodule L0 (S.X → Ω)) : Prop :=
  (∀ γ ∈ N, S.IsEquivariantFamily₃ L0 γ) ∧ ∀ (L : IntermediateField K Ω) (Ψ : S.X → Ω), S.IsGenericFamilyDatum h L0 U n L Ψ →
    Ψ ∈ Submodule.span L (N : Set (S.X → Ω))

def NN (h : ℕ) (L0 : IntermediateField K Ω) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)) (n : ℕ) :
    Submodule L0 (S.X → Ω) :=
  sInf {N | S.IsAdmissibleFunctionSubspace h L0 U n N}

end Sf

end WU

def L2 : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂), S.IsAdmissible₂ k p → ∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L →
    G2 C₁ C₂ L S.P₁ S.P₂ → ∀ (π : Ω →ₗ[(k0 K k Ω)] (k0 K k Ω)) (r : ℕ) (c : Fin r → Ω) (γ : Fin r → Ω),
      (∀ i, c i ∈ L) → (∀ i, IsAlgebraic (S.E₀ (k0 K k Ω)) (γ i)) →
      ∑ i, c i * γ i = 0 → ∑ i, (π (c i) : Ω) * γ i = 0

def TensorSubspaceFirstProperty : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∃ 𝔅 : Finset T.M, (∀ β ∈ 𝔅, T.IsFixedOverSubfield (k0 K k Ω) β) ∧ ∀ (L : IntermediateField K Ω) (n : ℕ) (B z : Fin (n + 1) → T.M),
    IsAlgClosedFiniteTrdeg L → (∀ j, T.IsFixedOverSubfield L (B j) ∧ T.IsFixedOverSubfield L (z j)) →
    T.ThetaTranslateProduct B ∈ Submodule.span L {f | ∃ B' : Fin (n + 1) → T.M, (∀ j, j ≠ 0 → B' j - z j ∈ 𝔅) ∧
      ∑ j, B' j = ∑ j, B j ∧ f = T.ThetaTranslateProduct B'}

def N0a : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)), S.IsAdmissible₂ k p →
    Gd p h (k0 K k Ω) S.Δ₁ S.Δ₂ T S.π₁ S.π₂ U →
  ∀ n : ℕ, 1 ≤ n → S.IsAdmissibleFunctionSubspace h (k0 K k Ω) U n (S.NN h (k0 K k Ω) U n) ∧ Module.Finite (k0 K k Ω) (S.NN h (k0 K k Ω) U n)

def TensorSubspaceSecondProperty : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω), C₁.IsCurveModel → C₂.IsCurveModel → ∀ (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C₁ T π₁ → Mor k C₂ T π₂ →
  ∀ U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂), Gd p h (k0 K k Ω) Δ₁ Δ₂ T π₁ π₂ U →
  ∃ c : ℕ, ∀ S : Sf T C₁ C₂, S.Δ₁ = Δ₁ → S.Δ₂ = Δ₂ → S.π₁ = π₁ → S.π₂ = π₂ → S.IsAdmissible₂ k p → 2 ≤ S.m →
    ∀ (a : T.M) (D : C₁.Dv × C₂.Dv), T.Gen h (k0 K k Ω) a → K2 T π₁ π₂ a D →
      Module.finrank (k0 K k Ω) (S.NN h (k0 K k Ω) U 1) ≤ Module.finrank Ω (U a D) * (S.m ^ 2 + c) ^ h

def N0b : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)), S.IsAdmissible₂ k p →
    Gd p h (k0 K k Ω) S.Δ₁ S.Δ₂ T S.π₁ S.π₂ U →
  ∀ n : ℕ, 1 ≤ n → ∀ γ ∈ S.NN h (k0 K k Ω) U n, S.IsRegularSection (k0 K k Ω) γ

def N0c : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)), S.IsAdmissible₂ k p →
    Gd p h (k0 K k Ω) S.Δ₁ S.Δ₂ T S.π₁ S.π₂ U →
  (∀ n : ℕ, 1 ≤ n → S.NN h (k0 K k Ω) U n ≤ S.NN h (k0 K k Ω) U (n + 1)) ∧
  (∀ n : ℕ, 1 ≤ n → ∀ B : Fin 3 → T.M, (∀ i, T.IsFixedOverSubfield (k0 K k Ω) (B i)) → ∑ i, B i = 3 • S.b₀ →
    ∀ γ ∈ S.NN h (k0 K k Ω) U n,
      (fun x => T.ThetaTranslateProduct B (S.rep x) / T.ϑ (S.rep x + S.b₀) ^ 3 * γ x) ∈ S.NN h (k0 K k Ω) U (n + 3)) ∧
  ∀ x : S.X, ∃ γ ∈ S.NN h (k0 K k Ω) U 1, γ x ≠ 0

def TensorSubspaceThirdProperty : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂), S.IsAdmissible₂ k p → ∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L →
    G2 C₁ C₂ L S.P₁ S.P₂ → ∀ t ∈ RationalTensorSubgroup C₁ C₂ L, ∀ (r : ℕ) (γ γ' : Fin r → S.X → Ω) (c : Fin r → Ω) (g : Ω)
      (x : S.X), (∀ i, S.IsEquivariantFamily₃ (k0 K k Ω) (γ i)) → (∀ i, S.C p (k0 K k Ω) (γ i) (γ' i)) → (∀ i, c i ∈ L) →
      g ∈ L ⊔ S.E (k0 K k Ω) x → ∑ i, c i ^ p * γ i x = g ^ p * S.ev t →
      ∑ i, c i * γ' i x = g * S.ev (C2 p S.Δ₁ S.Δ₂ t)

def TensorSubspaceFourthProperty : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)), S.IsAdmissible₂ k p →
    Gd p h (k0 K k Ω) S.Δ₁ S.Δ₂ T S.π₁ S.π₂ U →
  T8 T p h (k0 K k Ω) → ∀ n : ℕ, 1 ≤ n → S.Onto p (k0 K k Ω) (S.NN h (k0 K k Ω) U (p * n)) (S.NN h (k0 K k Ω) U n)

def CurveJacobianStatementB : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C : Cv K Ω) (S : Sf T C C) (U : T.M → C.Dv × C.Dv → Submodule Ω (TensorFunctionField C C)),
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → S.m = 1 → T.ϑ S.b₀ ≠ 0 →
    Gd p h (k0 K k Ω) S.Δ₁ S.Δ₂ T S.π₁ S.π₂ U →
  ∀ ks : C.F → Ω, (∀ q ∈ B.LSp (2 • S.Δ₁.K₀), ∀ q' ∈ B.LSp (2 • S.Δ₁.K₀), ks (q + q') = ks q + ks q') →
    (∀ (c : Ω), ∀ q ∈ B.LSp (2 • S.Δ₁.K₀), ks (c • q) = c * ks q) →
    (∀ q ∈ B.LSp (2 • S.Δ₁.K₀), q ∈ C.FunctionSubfieldOver (k0 K k Ω) → ks q ∈ k0 K k Ω) →
    (∀ (a : T.M) (D : C.Dv), T.Gen h (k0 K k Ω) a → HasThetaPullbackDatum C T S.π₁ a D →
      ∀ t ∈ U a (D, -D), ks (LinearMap.mul' Ω C.F t) = 0) →
  ∀ n : ℕ, 1 ≤ n → ∀ γ ∈ S.NN h (k0 K k Ω) U n, ∃ q ∈ B.LSp (2 • S.Δ₁.K₀), q ∈ C.FunctionSubfieldOver (k0 K k Ω) ∧ ks q = 0 ∧
    ∀ (x : S.X) (s : Sp Ω), s.IsSpecializationOver (C.ptF (k0 K k Ω) S.P₂) → PlaceSpecializesTo C (k0 K k Ω) s S.P₁ S.P₂ → s.SpecializesTo₂ (γ x) (C.vl S.P₂ q)

def CurveJacobianStatementC : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂), S.IsAdmissible₂ k p → ∀ (τ : T.M) (D : C₁.Dv × C₂.Dv) (e₁ : T.M → C₁.F)
    (e₂ : T.M → C₂.F) (c₁ : C₁.CurvePlace₂ → T.M → Ωˣ) (c₂ : C₂.CurvePlace₂ → T.M → Ωˣ), τ ∈ T.TorsionPreimageSubgroup S.m → T.IsFixedOverSubfield (k0 K k Ω) τ →
    Kvc C₁ T S.π₁ τ D.1 e₁ c₁ → Kvc C₂ T S.π₂ τ D.2 e₂ c₂ →
    (∀ b, T.IsFixedOverSubfield (k0 K k Ω) b → e₁ b ∈ C₁.FunctionSubfieldOver (k0 K k Ω) ∧ e₂ b ∈ C₂.FunctionSubfieldOver (k0 K k Ω)) →
    ∃ κ : S.X → Ω, S.IsEquivariantFamily₃ (k0 K k Ω) κ ∧
      (∀ (x : S.X) (y₁ y₂ : T.M), ZarhinThetaJacobians.cl T y₁ = S.π₁ S.P₁ → ZarhinThetaJacobians.cl T y₂ = S.π₂ S.P₂ →
        y₁ + y₂ = S.m • S.rep x →
        κ x * ((c₁ S.P₁ y₁ : Ω) * (c₂ S.P₂ y₂ : Ω) * T.χx (S.m • τ) (S.rep x)) = 1) ∧
      (∀ t ∈ TensorDifferentials S.Δ₁ S.Δ₂ D, t ∈ RationalTensorSubgroup C₁ C₂ (k0 K k Ω) → S.IsRegularSection (k0 K k Ω) fun x => κ x * S.ev t) ∧
      ∀ x x' : S.X, κ x' = T.ee S.m (S.rep x' - S.rep x) τ * κ x

section W8

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

def T8d (T : ThetaVarietyData K Ω) (p : ℕ) (L0 : IntermediateField K Ω) (a : T.M) {N : ℕ} (B : Fin N → Fin p → T.M)
    (X₀ : T.M) (r : Fin N → Ω) : Prop :=
  T.IsFixedOverSubfield L0 X₀ ∧ T.ϑ (X₀ + a) ≠ 0 ∧
    (∀ i, ∑ j, B i j = p • a ∧ (∀ j : Fin p, j.val ≠ 0 → T.IsFixedOverSubfield L0 (B i j)) ∧ T.ThetaTranslateProduct (B i) X₀ ≠ 0 ∧
      r i ∈ L0 ⊔ IntermediateField.adjoin K {x : Ω | ∃ c ∈ T.fl a, x = c ^ p}) ∧
    (∀ X : T.M, (T.ϑ (X + a) / T.ϑ (X₀ + a)) ^ p = ∑ i, r i * (T.ThetaTranslateProduct (B i) X / T.ThetaTranslateProduct (B i) X₀)) ∧
    ∀ B' : Fin p → T.M, ∑ j, B' j = p • a →
      T.ThetaTranslateProduct B' ∈ Submodule.span Ω (Set.range fun i => T.ThetaTranslateProduct (B i))

end W8

def T8a : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ T : ThetaVarietyData K Ω, C.IsJacobianOf (k0 K k Ω) T → T.IsThetaVariety p k C.g → ∀ a : T.M, T.Gen C.g (k0 K k Ω) a →
  ∀ (l : Ω →ₗ[↥(k0 K k Ω ⊔ T.fl (p • a))] ↥(k0 K k Ω ⊔ T.fl (p • a))) (N : ℕ) (B : Fin N → Fin p → T.M) (X₀ : T.M) (r : Fin N → Ω),
    T8d T p (k0 K k Ω) a B X₀ r → (∀ i, l (r i) = 0) → ∀ c ∈ (k0 K k Ω ⊔ IntermediateField.adjoin K {x : Ω | ∃ c ∈ T.fl a, x = c ^ p}), l c = 0

def T8b : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ T : ThetaVarietyData K Ω, C.IsJacobianOf (k0 K k Ω) T → T.IsThetaVariety p k C.g → ∀ a : T.M, T.Gen C.g (k0 K k Ω) a →
  ∃ (N : ℕ) (B : Fin N → Fin p → T.M) (X₀ : T.M) (r : Fin N → Ω), T8d T p (k0 K k Ω) a B X₀ r ∧
    LinearIndependent Ω (fun i => T.ThetaTranslateProduct (B i)) ∧ N ≤ p ^ C.g

def T8c : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ a : T.M, T.Gen h (k0 K k Ω) a →
    0 < IntermediateField.relfinrank (k0 K k Ω ⊔ IntermediateField.adjoin K {x : Ω | ∃ c ∈ T.fl a, x = c ^ p}) (k0 K k Ω ⊔ T.fl a) ∧
      IntermediateField.relfinrank (k0 K k Ω ⊔ IntermediateField.adjoin K {x : Ω | ∃ c ∈ T.fl a, x = c ^ p}) (k0 K k Ω ⊔ T.fl a) ≤ p ^ h

end PadicSections.G.Mv
