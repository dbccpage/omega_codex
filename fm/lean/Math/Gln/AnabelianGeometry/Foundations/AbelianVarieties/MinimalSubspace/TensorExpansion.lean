import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MinimalSubspace.ShapesFinitelyManyClasses

noncomputable section

open Classical

open scoped TensorProduct

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace ThetaSectionEvaluation

def TensorExpansion : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω), C₁.IsCurveModel → C₂.IsCurveModel → ∀ (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C₁ T π₁ → Mor k C₂ T π₂ →
  ∀ U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂), Gd p h (k0 K k Ω) Δ₁ Δ₂ T π₁ π₂ U →
  ∃ (R J n₀ : ℕ) (A : T.M) (b₁ b₂ : Fin R → T.M) (r₁ : Fin R → C₁.F) (r₂ : Fin R → C₂.F)
    (f : Fin J → Fin R → T.M → Ω) (w : T.M → Ω),
    2 ≤ n₀ ∧ T.IsFixedOverSubfield (k0 K k Ω) A ∧ (∀ i, T.IsFixedOverSubfield (k0 K k Ω) (b₁ i) ∧ T.IsFixedOverSubfield (k0 K k Ω) (b₂ i)) ∧
    (∀ i, r₁ i ∈ C₁.FunctionSubfieldOver (k0 K k Ω) ∧ r₂ i ∈ C₂.FunctionSubfieldOver (k0 K k Ω)) ∧
    (∀ j i, f j i ∈ T.Sec (k0 K k Ω) n₀ (A - b₁ i - b₂ i)) ∧
    (∀ i (V : C₁.CurvePlace₂) (y : T.M), ¬ C₁.IsRationalPointOver (k0 K k Ω) V → π₁ V = ZarhinThetaJacobians.cl T y → T.ϑ (y + b₁ i) ≠ 0) ∧
    (∀ i (V : C₂.CurvePlace₂) (y : T.M), ¬ C₂.IsRationalPointOver (k0 K k Ω) V → π₂ V = ZarhinThetaJacobians.cl T y → T.ϑ (y + b₂ i) ≠ 0) ∧
    (∀ (L : IntermediateField K Ω) (a : T.M), IsAlgClosedFiniteTrdeg L → T.Gen h (k0 K k Ω) a → T.IsFixedOverSubfield L a → w a ∈ L ∧ w a ≠ 0) ∧
    (∀ (a : T.M) (D : C₁.Dv × C₂.Dv), T.Gen h (k0 K k Ω) a → K2 T π₁ π₂ a D → J ≤ Module.finrank Ω (U a D)) ∧
    ∀ (L : IntermediateField K Ω), IsAlgClosedFiniteTrdeg L → ∀ (a : T.M) (D : C₁.Dv × C₂.Dv) (e₁ : T.M → C₁.F) (e₂ : T.M → C₂.F)
      (c₁ : C₁.CurvePlace₂ → T.M → Ωˣ) (c₂ : C₂.CurvePlace₂ → T.M → Ωˣ), T.Gen h (k0 K k Ω) a → T.IsFixedOverSubfield L a →
      Kvc C₁ T π₁ a D.1 e₁ c₁ → Kvc C₂ T π₂ a D.2 e₂ c₂ →
      (∀ b, T.IsFixedOverSubfield L b → e₁ b ∈ C₁.FunctionSubfieldOver L ∧ e₂ b ∈ C₂.FunctionSubfieldOver L) → ∀ t ∈ U a D, t ∈ RationalTensorSubgroup C₁ C₂ L →
      ∃ c : Fin J → Ω, (∀ j, c j ∈ L) ∧
        w a • t = ∑ j, c j • ∑ i, f j i a • ((r₁ i * e₁ (b₁ i)) ⊗ₜ[Ω] (r₂ i * e₂ (b₂ i)))

def EvK : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂), S.IsAdmissible₂ k p → ∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L →
    G2 C₁ C₂ L S.P₁ S.P₂ → ∀ (a : T.M) (D : C₁.Dv × C₂.Dv) (e₁ : T.M → C₁.F) (e₂ : T.M → C₂.F)
    (c₁ : C₁.CurvePlace₂ → T.M → Ωˣ) (c₂ : C₂.CurvePlace₂ → T.M → Ωˣ), T.Gen h (k0 K k Ω) a → T.IsFixedOverSubfield L a →
    Kvc C₁ T S.π₁ a D.1 e₁ c₁ → Kvc C₂ T S.π₂ a D.2 e₂ c₂ →
    (∀ b, T.IsFixedOverSubfield L b → e₁ b ∈ C₁.FunctionSubfieldOver L ∧ e₂ b ∈ C₂.FunctionSubfieldOver L) →
  ∀ (b b' : T.M) (r : C₁.F) (r' : C₂.F), T.IsFixedOverSubfield (k0 K k Ω) b → T.IsFixedOverSubfield (k0 K k Ω) b' →
    r ∈ C₁.FunctionSubfieldOver (k0 K k Ω) → r' ∈ C₂.FunctionSubfieldOver (k0 K k Ω) →
    (∀ (V : C₁.CurvePlace₂) (y : T.M), ¬ C₁.IsRationalPointOver (k0 K k Ω) V → S.π₁ V = ZarhinThetaJacobians.cl T y → T.ϑ (y + b) ≠ 0) →
    (∀ (V : C₂.CurvePlace₂) (y : T.M), ¬ C₂.IsRationalPointOver (k0 K k Ω) V → S.π₂ V = ZarhinThetaJacobians.cl T y → T.ϑ (y + b') ≠ 0) →
  ∀ (y₁ y₂ : T.M), ZarhinThetaJacobians.cl T y₁ = S.π₁ S.P₁ → ZarhinThetaJacobians.cl T y₂ = S.π₂ S.P₂ →
    S.ev ((r * e₁ b) ⊗ₜ[Ω] (r' * e₂ b')) = (c₁ S.P₁ y₁ : Ω) * (c₂ S.P₂ y₂ : Ω) *
      (C₁.vl S.P₁ r * C₂.vl S.P₂ r') * (T.ϑ (y₁ + a + b) / T.ϑ (y₁ + b)) * (T.ϑ (y₂ + a + b') / T.ϑ (y₂ + b'))

section G

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω} {C₁ C₂ : Cv K Ω}

def Bsh (S : Sf T C₁ C₂) (n : ℕ) (a : T.M) (s : Fin n → T.M) : Fin n → T.M := fun j =>
  if j.val = 0 then n • S.b₀ - S.m • a - ∑ i, (if i.val = 0 then 0 else s i) else s j

def y1 (S : Sf T C₁ C₂) (x : S.X) : T.M := Classical.choose (ThetaFormShape.ys S x)

def y2 (S : Sf T C₁ C₂) (x : S.X) : T.M := Classical.choose (Classical.choose_spec (ThetaFormShape.ys S x))

theorem y12 (S : Sf T C₁ C₂) (x : S.X) : ZarhinThetaJacobians.cl T (y1 S x) = S.π₁ S.P₁ ∧ ZarhinThetaJacobians.cl T (y2 S x) = S.π₂ S.P₂ ∧
    y1 S x + y2 S x = S.m • S.rep x :=
  Classical.choose_spec (Classical.choose_spec (ThetaFormShape.ys S x))

def ThetaPartOfExpansion (S : Sf T C₁ C₂) {R J : ℕ} (b₁ b₂ : Fin R → T.M) (r₁ : Fin R → C₁.F) (r₂ : Fin R → C₂.F)
    (f : Fin J → Fin R → T.M → Ω) (j : Fin J) (y₁ y₂ a : T.M) : Ω :=
  ∑ i, C₁.vl S.P₁ (r₁ i) * C₂.vl S.P₂ (r₂ i) * f j i a * (T.ϑ (y₁ + a + b₁ i) / T.ϑ (y₁ + b₁ i)) *
    (T.ϑ (y₂ + a + b₂ i) / T.ϑ (y₂ + b₂ i))

def TensorExpansionFunction (S : Sf T C₁ C₂) {R J : ℕ} (b₁ b₂ : Fin R → T.M) (r₁ : Fin R → C₁.F) (r₂ : Fin R → C₂.F)
    (f : Fin J → Fin R → T.M → Ω) (n : ℕ) (s : Fin n → T.M) (j : Fin J) (x : S.X) (a : T.M) : Ω :=
  ThetaPartOfExpansion S b₁ b₂ r₁ r₂ f j (y1 S x) (y2 S x) a * T.ThetaTranslateProduct (Bsh S n a s) (S.rep x) / T.ϑ (S.rep x + S.b₀) ^ n

end G

def ShapeFunctionIsSection : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂), S.IsAdmissible₂ k p →
  ∀ (R J n₀ : ℕ) (A : T.M) (b₁ b₂ : Fin R → T.M) (r₁ : Fin R → C₁.F) (r₂ : Fin R → C₂.F)
    (f : Fin J → Fin R → T.M → Ω), 2 ≤ n₀ → T.IsFixedOverSubfield (k0 K k Ω) A →
    (∀ i, T.IsFixedOverSubfield (k0 K k Ω) (b₁ i) ∧ T.IsFixedOverSubfield (k0 K k Ω) (b₂ i)) →
    (∀ i, r₁ i ∈ C₁.FunctionSubfieldOver (k0 K k Ω) ∧ r₂ i ∈ C₂.FunctionSubfieldOver (k0 K k Ω)) →
    (∀ j i, f j i ∈ T.Sec (k0 K k Ω) n₀ (A - b₁ i - b₂ i)) →
  ∀ (n : ℕ), 1 ≤ n → ∀ s : Fin n → T.M, (∀ i, T.IsFixedOverSubfield (k0 K k Ω) (s i)) →
    ∃ A₀ : T.M, T.IsFixedOverSubfield (k0 K k Ω) A₀ ∧ ∀ j x, ∃ L' : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L' ∧
      TensorExpansionFunction S b₁ b₂ r₁ r₂ f n s j x ∈ T.Sec L' (S.m ^ 2 + n₀ + 2) A₀

def EqG : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂), S.IsAdmissible₂ k p →
  ∀ (R J n₀ : ℕ) (A : T.M) (b₁ b₂ : Fin R → T.M) (r₁ : Fin R → C₁.F) (r₂ : Fin R → C₂.F)
    (f : Fin J → Fin R → T.M → Ω), 2 ≤ n₀ → T.IsFixedOverSubfield (k0 K k Ω) A →
    (∀ i, T.IsFixedOverSubfield (k0 K k Ω) (b₁ i) ∧ T.IsFixedOverSubfield (k0 K k Ω) (b₂ i)) →
    (∀ i, r₁ i ∈ C₁.FunctionSubfieldOver (k0 K k Ω) ∧ r₂ i ∈ C₂.FunctionSubfieldOver (k0 K k Ω)) →
    (∀ j i, f j i ∈ T.Sec (k0 K k Ω) n₀ (A - b₁ i - b₂ i)) →
    (∀ i (V : C₁.CurvePlace₂) (y : T.M), ¬ C₁.IsRationalPointOver (k0 K k Ω) V → S.π₁ V = ZarhinThetaJacobians.cl T y → T.ϑ (y + b₁ i) ≠ 0) →
    (∀ i (V : C₂.CurvePlace₂) (y : T.M), ¬ C₂.IsRationalPointOver (k0 K k Ω) V → S.π₂ V = ZarhinThetaJacobians.cl T y → T.ϑ (y + b₂ i) ≠ 0) →
  ∀ (n : ℕ), 1 ≤ n → ∀ s : Fin n → T.M, (∀ i, T.IsFixedOverSubfield (k0 K k Ω) (s i)) →
    ∀ j (β : T.M), T.IsFixedOverSubfield (k0 K k Ω) β → S.IsEquivariantFamily₃ (k0 K k Ω) (fun x => TensorExpansionFunction S b₁ b₂ r₁ r₂ f n s j x β)

end ThetaSectionEvaluation

end PadicSections.G.Mv
