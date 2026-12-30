import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MinimalSubspace.SectionBasisStatement

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace ThetaFormShape

def FoS : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)), S.IsAdmissible₂ k p →
    Gd p h (k0 K k Ω) S.Δ₁ S.Δ₂ T S.π₁ S.π₂ U →
  ∀ n : ℕ, 1 ≤ n → ∀ 𝔅 : Finset T.M, (∀ β ∈ 𝔅, T.IsFixedOverSubfield (k0 K k Ω) β) →
  ∃ (N : ℕ) (A₀ : T.M) (r : ℕ) (G : Fin r → S.X → T.M → Ω), 2 ≤ N ∧ T.IsFixedOverSubfield (k0 K k Ω) A₀ ∧
    (∀ i x, ∃ L' : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L' ∧ G i x ∈ T.Sec L' N A₀) ∧
    (∀ i (β : T.M), T.IsFixedOverSubfield (k0 K k Ω) β → S.IsEquivariantFamily₃ (k0 K k Ω) (fun x => G i x β)) ∧
    ∀ (L : IntermediateField K Ω), IsAlgClosedFiniteTrdeg L → G2 C₁ C₂ L S.P₁ S.P₂ →
    ∀ (a : T.M) (D : C₁.Dv × C₂.Dv) (e₁ : T.M → C₁.F) (e₂ : T.M → C₂.F)
      (c₁ : C₁.CurvePlace₂ → T.M → Ωˣ) (c₂ : C₂.CurvePlace₂ → T.M → Ωˣ) (B : Fin n → T.M) (t : TensorFunctionField C₁ C₂),
      T.Gen h (k0 K k Ω) a → T.IsFixedOverSubfield L a → (∀ j, T.IsFixedOverSubfield L (B j)) → (∀ j, j.val ≠ 0 → B j ∈ 𝔅) →
      Kvc C₁ T S.π₁ a D.1 e₁ c₁ → Kvc C₂ T S.π₂ a D.2 e₂ c₂ →
      (∀ b, T.IsFixedOverSubfield L b → e₁ b ∈ C₁.FunctionSubfieldOver L ∧ e₂ b ∈ C₂.FunctionSubfieldOver L) →
      t ∈ U a D → t ∈ RationalTensorSubgroup C₁ C₂ L → ∑ j, B j = n • S.b₀ - S.m • a →
      ∃ c : Fin r → Ω, (∀ i, c i ∈ L) ∧ ∀ (x : S.X) (y₁ y₂ : T.M), ZarhinThetaJacobians.cl T y₁ = S.π₁ S.P₁ →
        ZarhinThetaJacobians.cl T y₂ = S.π₂ S.P₂ → y₁ + y₂ = S.m • S.rep x →
        S.ev t / ((c₁ S.P₁ y₁ : Ω) * (c₂ S.P₂ y₂ : Ω)) * T.ThetaTranslateProduct B (S.rep x) / T.ϑ (S.rep x + S.b₀) ^ n =
          ∑ i, c i * G i x a

theorem fixedBy_sub₂ {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω} (L : IntermediateField K Ω)
    {a b : T.M} (ha : T.IsFixedOverSubfield L a) (hb : T.IsFixedOverSubfield L b) : T.IsFixedOverSubfield L (a - b) := fun σ hσ => by
  rw [smul_sub, ha σ hσ, hb σ hσ]

theorem fixedBy_sum {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω} (L : IntermediateField K Ω)
    {n : ℕ} (B : Fin n → T.M) (hB : ∀ j, T.IsFixedOverSubfield L (B j)) : T.IsFixedOverSubfield L (∑ j, B j) := fun σ hσ => by
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => hB j σ hσ

theorem ys {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω} {C₁ C₂ : Cv K Ω}
    (S : Sf T C₁ C₂) (x : S.X) : ∃ y₁ y₂ : T.M, ZarhinThetaJacobians.cl T y₁ = S.π₁ S.P₁ ∧ ZarhinThetaJacobians.cl T y₂ = S.π₂ S.P₂ ∧
      y₁ + y₂ = S.m • S.rep x := by
  obtain ⟨y₁, hy₁⟩ := QuotientAddGroup.mk_surjective (S.π₁ S.P₁)
  refine ⟨y₁, S.m • S.rep x - y₁, hy₁, ?_, by abel⟩
  have hx : ZarhinThetaJacobians.cl T (S.rep x) = x.1 := Quotient.out_eq x.1
  have h2 := x.2
  change (QuotientAddGroup.mk (S.m • S.rep x - y₁) : ZarhinThetaJacobians.ThetaQuotientGroup T) = _
  rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_nsmul]
  change S.m • ZarhinThetaJacobians.cl T (S.rep x) - ZarhinThetaJacobians.cl T y₁ = _
  rw [hx, show ZarhinThetaJacobians.cl T y₁ = S.π₁ S.P₁ from hy₁, h2]
  abel

end ThetaFormShape

end PadicSections.G.Mv
