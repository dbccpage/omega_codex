import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part10

noncomputable section

open Classical

namespace PadicSections.G.PBasisExpansionStatement

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def P : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂), S.IsAdmissible₂ k p → ∀ (x : S.X) (y : Ω), y ∈ S.E (k0 K k Ω) x →
    ∃ a : ℕ → ℕ → Ω, (∀ i j, a i j ∈ S.E (k0 K k Ω) x) ∧
      y = ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range p, a i j ^ p * S.t₁ ^ i * S.t₂ ^ j

def U : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂), S.IsAdmissible₂ k p → ∀ (x : S.X) (a b : ℕ → ℕ → Ω), (∀ i j, a i j ∈ S.E (k0 K k Ω) x) →
    (∀ i j, b i j ∈ S.E (k0 K k Ω) x) →
    ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range p, a i j ^ p * S.t₁ ^ i * S.t₂ ^ j =
      ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range p, b i j ^ p * S.t₁ ^ i * S.t₂ ^ j →
    ∀ i j, i < p → j < p → a i j = b i j

def Q : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂), S.IsAdmissible₂ k p → ∀ (σ : Ω ≃ₐ[K] Ω) (x x' : S.X), (∀ c ∈ S.E₀ (k0 K k Ω), σ c = c) →
    x'.1 = ZarhinThetaJacobians.cl T (σ • S.rep x) → ∀ c ∈ S.E (k0 K k Ω) x, σ c ∈ S.E (k0 K k Ω) x'

def R : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂), S.IsAdmissible₂ k p → S.t₁ ∈ S.E₀ (k0 K k Ω) ∧ S.t₂ ∈ S.E₀ (k0 K k Ω)

theorem glue (hP : P) (hU : U) (hQ : Q) (hR : R) : CEx := by
  intro p K k Ω _ _ _ _ _ _ _ hp hUm h T hT C₁ C₂ S hS
  have : CharP K p := hUm.1
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have := Fact.mk hp
  have hp1 : p - 1 < p := Nat.sub_lt hp.pos one_pos
  refine ⟨?_, ?_, ?_⟩
  · intro γ hγ
    choose a ha hsum using fun x => hP p K k Ω hp hUm h T hT C₁ C₂ S hS x (γ x) (hγ.1 x)
    refine ⟨fun x => a x (p - 1) (p - 1), ⟨fun x => ⟨a x, ha x, hsum x, rfl⟩, fun x => ha x _ _, ?_⟩, ?_⟩
    · intro σ x x' hσ hx'
      have key := hγ.2 σ x x' hσ hx'
      have hRt := hR p K k Ω hp hUm h T hT C₁ C₂ S hS
      have e2 : γ x' = ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range p,
          (σ (a x i j)) ^ p * S.t₁ ^ i * S.t₂ ^ j := by
        rw [key, hsum x]
        simp only [map_sum, map_mul, map_pow, hσ _ hRt.1, hσ _ hRt.2]
      exact hU p K k Ω hp hUm h T hT C₁ C₂ S hS x' (a x') (fun i j => σ (a x i j)) (ha x')
        (fun i j => hQ p K k Ω hp hUm h T hT C₁ C₂ S hS σ x x' hσ hx' _ (ha x i j))
        ((hsum x').symm.trans e2) (p - 1) (p - 1) hp1 hp1
    · rintro γ'' ⟨hC, _⟩
      funext x
      obtain ⟨b, hb, hbs, hb'⟩ := hC x
      rw [hb']
      exact hU p K k Ω hp hUm h T hT C₁ C₂ S hS x b (a x) hb (ha x) (hbs.symm.trans (hsum x))
        _ _ hp1 hp1
  · intro γ₁ γ₂ γ₁' γ₂' h1 h2 x
    obtain ⟨a, ha, hs, ha'⟩ := h1 x
    obtain ⟨b, hb, hs', hb'⟩ := h2 x
    refine ⟨fun i j => a i j + b i j, fun i j => add_mem (ha i j) (hb i j), ?_, ?_⟩
    · simp only [Pi.add_apply, hs, hs', add_pow_char, add_mul, Finset.sum_add_distrib]
    · simp [ha', hb']
  · intro g γ γ' hg hC x
    obtain ⟨a, ha, hs, ha'⟩ := hC x
    refine ⟨fun i j => g x * a i j, fun i j => mul_mem (hg.1 x) (ha i j), ?_, by simp [ha']⟩
    simp only [hs, Finset.mul_sum, mul_pow, mul_assoc]

end PadicSections.G.PBasisExpansionStatement
