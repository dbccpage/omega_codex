import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierThetaSections.GeneratorLift
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.GenericPoint
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationByP.Reduction

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def TelescopedSectionsRational : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)), S.IsAdmissible₂ k p →
    Gd p h (k0 K k Ω) S.Δ₁ S.Δ₂ T S.π₁ S.π₂ U → ∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L →
    G2 C₁ C₂ L S.P₁ S.P₂ → ∀ (a : T.M) (D : C₁.Dv × C₂.Dv) (e₁ : T.M → C₁.F) (e₂ : T.M → C₂.F)
    (c₁ : C₁.CurvePlace₂ → T.M → Ωˣ) (c₂ : C₂.CurvePlace₂ → T.M → Ωˣ), T.Gen h (k0 K k Ω) a → T.IsFixedOverSubfield L a →
    Kvc C₁ T S.π₁ a D.1 e₁ c₁ → Kvc C₂ T S.π₂ a D.2 e₂ c₂ →
    (∀ b, T.IsFixedOverSubfield L b → e₁ b ∈ C₁.FunctionSubfieldOver L ∧ e₂ b ∈ C₂.FunctionSubfieldOver L) →
    ∃ (e₁' : T.M → C₁.F) (e₂' : T.M → C₂.F),
      Kvc C₁ T S.π₁ (p • a) (p • D.1) e₁' (fun V y => c₁ V y ^ p) ∧
      Kvc C₂ T S.π₂ (p • a) (p • D.2) e₂' (fun V y => c₂ V y ^ p) ∧
      ∀ b, T.IsFixedOverSubfield L b → e₁' b ∈ C₁.FunctionSubfieldOver L ∧ e₂' b ∈ C₂.FunctionSubfieldOver L

def SectionIsCartierCombination : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)), S.IsAdmissible₂ k p →
    Gd p h (k0 K k Ω) S.Δ₁ S.Δ₂ T S.π₁ S.π₂ U → ∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L →
    G2 C₁ C₂ L S.P₁ S.P₂ → ∀ (a : T.M) (D : C₁.Dv × C₂.Dv) (e₁ : T.M → C₁.F) (e₂ : T.M → C₂.F)
    (c₁ : C₁.CurvePlace₂ → T.M → Ωˣ) (c₂ : C₂.CurvePlace₂ → T.M → Ωˣ), T.Gen h (k0 K k Ω) a → T.IsFixedOverSubfield L a →
    Kvc C₁ T S.π₁ a D.1 e₁ c₁ → Kvc C₂ T S.π₂ a D.2 e₂ c₂ →
    (∀ b, T.IsFixedOverSubfield L b → e₁ b ∈ C₁.FunctionSubfieldOver L ∧ e₂ b ∈ C₂.FunctionSubfieldOver L) →
    ∀ t ∈ U a D, t ∈ RationalTensorSubgroup C₁ C₂ L →
    ∃ (r : ℕ) (l : Fin r → L) (t' : Fin r → TensorFunctionField C₁ C₂),
      (∀ i, t' i ∈ U (p • a) (p • D) ∧ t' i ∈ RationalTensorSubgroup C₁ C₂ L) ∧
      t = ∑ i, (l i : Ω) • C2 p S.Δ₁ S.Δ₂ (t' i)

def ThetaFactorRational : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)), S.IsAdmissible₂ k p →
    Gd p h (k0 K k Ω) S.Δ₁ S.Δ₂ T S.π₁ S.π₂ U → ∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L →
    G2 C₁ C₂ L S.P₁ S.P₂ → ∀ (n : ℕ), 1 ≤ n → ∀ (a : T.M) (D : C₁.Dv × C₂.Dv) (e₁ : T.M → C₁.F)
    (e₂ : T.M → C₂.F) (c₁ : C₁.CurvePlace₂ → T.M → Ωˣ) (c₂ : C₂.CurvePlace₂ → T.M → Ωˣ) (B : Fin n → T.M),
    T.Gen h (k0 K k Ω) a → T.IsFixedOverSubfield L a → (∀ j, T.IsFixedOverSubfield L (B j)) →
    Kvc C₁ T S.π₁ a D.1 e₁ c₁ → Kvc C₂ T S.π₂ a D.2 e₂ c₂ →
    (∀ b, T.IsFixedOverSubfield L b → e₁ b ∈ C₁.FunctionSubfieldOver L ∧ e₂ b ∈ C₂.FunctionSubfieldOver L) → ∑ j, B j = n • S.b₀ - S.m • a →
    ∃ g : S.X → Ω, (∀ x, g x ∈ L ⊔ S.E (k0 K k Ω) x) ∧
      ∀ (x : S.X) (y₁ y₂ : T.M), ZarhinThetaJacobians.cl T y₁ = S.π₁ S.P₁ → ZarhinThetaJacobians.cl T y₂ = S.π₂ S.P₂ →
        y₁ + y₂ = S.m • S.rep x →
        g x = T.ThetaTranslateProduct B (S.rep x) / ((c₁ S.P₁ y₁ : Ω) * (c₂ S.P₂ y₂ : Ω) * T.ϑ (S.rep x + S.b₀) ^ n)

theorem exists_lifts_add_eq_smul_rep {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω} {C₁ C₂ : Cv K Ω}
    (S : Sf T C₁ C₂) (x : S.X) : ∃ y₁ y₂ : T.M, ZarhinThetaJacobians.cl T y₁ = S.π₁ S.P₁ ∧ ZarhinThetaJacobians.cl T y₂ = S.π₂ S.P₂ ∧
      y₁ + y₂ = S.m • S.rep x := by
  obtain ⟨y₁, hy₁⟩ := QuotientAddGroup.mk_surjective (S.π₁ S.P₁)
  refine ⟨y₁, S.m • S.rep x - y₁, hy₁, ?_, by abel⟩
  have hx : (ZarhinThetaJacobians.cl T (S.rep x)) = x.1 := QuotientAddGroup.out_eq' x.1
  show (QuotientAddGroup.mk (S.m • S.rep x - y₁) : ZarhinThetaJacobians.ThetaQuotientGroup T) = _
  rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_nsmul]
  change S.m • ZarhinThetaJacobians.cl T (S.rep x) - ZarhinThetaJacobians.cl T y₁ = _
  rw [hx, x.2, show ZarhinThetaJacobians.cl T y₁ = S.π₁ S.P₁ from hy₁]
  abel

theorem sum_finProdFinEquiv_snd {M : Type} [AddCommMonoid M] (p n : ℕ) (B : Fin n → M) :
    ∑ j : Fin (p * n), B (finProdFinEquiv.symm j).2 = p • ∑ j, B j := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp

theorem prod_finProdFinEquiv_snd {M : Type} [CommMonoid M] (p n : ℕ) (B : Fin n → M) :
    ∏ j : Fin (p * n), B (finProdFinEquiv.symm j).2 = (∏ j, B j) ^ p := by
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  simp

theorem generatorIsCartierCombination_of_parts (hPp : MultiplicationByIntegerProperty) (h1 : TelescopedSectionsRational) (h2 : SectionIsCartierCombination) (h3 : ThetaFactorRational) :
    GeneratorIsCartierCombination := by
  intro p K k Ω _ _ _ _ _ _ _ hp hum h T hT C₁ C₂ S U hS hG h8 n hn L Ψ' hΨ'
  obtain ⟨hCl, hG2, a, D, e₁, e₂, c₁, c₂, B, t, hgen, hFa, hFB, hk₁, hk₂, hFL, htU, htL, hsum,
    hform⟩ := hΨ'
  obtain ⟨g, hgmem, hg⟩ := h3 p K k Ω hp hum h T hT C₁ C₂ S U hS hG L hCl hG2 n hn a D e₁ e₂ c₁ c₂ B
    hgen hFa hFB hk₁ hk₂ hFL hsum
  obtain ⟨e₁', e₂', hk₁', hk₂', hFL'⟩ := h1 p K k Ω hp hum h T hT C₁ C₂ S U hS hG L hCl hG2 a D e₁ e₂
    c₁ c₂ hgen hFa hk₁ hk₂ hFL
  obtain ⟨r, l, t', ht', rfl⟩ := h2 p K k Ω hp hum h T hT C₁ C₂ S U hS hG L hCl hG2 a D e₁ e₂ c₁ c₂
    hgen hFa hk₁ hk₂ hFL t htU htL
  have hgen' : T.Gen h (k0 K k Ω) (p • a) :=
    PadicSections.G.DegreeGenericProof.degreeGenericPoint_of hPp p K k Ω hp hum h T hT a hgen
  refine ⟨r, l, fun _ => g, t', fun i => (ht' i).2, fun _ x => hgmem x, fun i => ?_, ?_⟩
  · refine ⟨hCl, hG2, p • a, p • D, e₁', e₂', fun V y => c₁ V y ^ p, fun V y => c₂ V y ^ p,
      fun j => B (finProdFinEquiv.symm j).2, t' i, hgen', fixedPoint_nsmul T L a p hFa,
      fun j => hFB _, hk₁', hk₂', hFL', (ht' i).1, (ht' i).2, ?_, ?_⟩
    · rw [sum_finProdFinEquiv_snd, hsum, smul_sub, smul_smul, smul_comm p S.m a]
    · intro x y₁ y₂ h₁ h₂ h₁₂
      show g x ^ p * S.ev (t' i) = S.ev (t' i) / (((c₁ S.P₁ y₁ ^ p : Ωˣ) : Ω) * ((c₂ S.P₂ y₂ ^ p : Ωˣ) : Ω)) * T.ThetaTranslateProduct (fun j : Fin (p * n) => B (finProdFinEquiv.symm j).2) (S.rep x) / T.ϑ (S.rep x + S.b₀) ^ (p * n)
      rw [hg x y₁ y₂ h₁ h₂ h₁₂]
      have hD : T.ThetaTranslateProduct (fun j : Fin (p * n) => B (finProdFinEquiv.symm j).2) (S.rep x) =
          T.ThetaTranslateProduct B (S.rep x) ^ p := prod_finProdFinEquiv_snd p n (fun j => T.ϑ (S.rep x + B j))
      rw [hD, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, pow_mul', div_pow, mul_pow, mul_pow]
      ring
  · funext x
    obtain ⟨y₁, y₂, h₁, h₂, h₁₂⟩ := exists_lifts_add_eq_smul_rep S x
    rw [hform x y₁ y₂ h₁ h₂ h₁₂, map_sum, Finset.sum_apply]
    show _ = ∑ i, l i • (g x * S.ev (C2 p S.Δ₁ S.Δ₂ (t' i)))
    rw [hg x y₁ y₂ h₁ h₂ h₁₂]
    simp only [map_smul, smul_eq_mul, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [IntermediateField.smul_def]
    ring

end PadicSections.G.Mv
