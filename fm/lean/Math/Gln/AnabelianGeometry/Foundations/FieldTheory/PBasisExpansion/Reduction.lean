import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.PBasisExpansion.Part02

noncomputable section

open Classical

namespace PadicSections.G.PBasisExpansionReduction

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def Sep : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂), S.IsAdmissible₂ k p → ∀ (x : S.X), ∀ c ∈ S.E (k0 K k Ω) x, IsSeparable (S.E₀ (k0 K k Ω)) c

def Tr : Prop :=
  ∀ (p : ℕ) (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω], p.Prime → CharP Ω p →
  ∀ (F E : IntermediateField K Ω), F ≤ E → (∀ c ∈ E, IsSeparable F c) →
  ∀ (ι : Type) [Fintype ι] (b : ι → Ω), (∀ i, b i ∈ F) →
  (∀ y ∈ F, ∃ a : ι → Ω, (∀ i, a i ∈ F) ∧ y = ∑ i, a i ^ p * b i) →
  (∀ a : ι → Ω, (∀ i, a i ∈ F) → ∑ i, a i ^ p * b i = 0 → ∀ i, a i = 0) →
  (∀ y ∈ E, ∃ a : ι → Ω, (∀ i, a i ∈ E) ∧ y = ∑ i, a i ^ p * b i) ∧
  (∀ a : ι → Ω, (∀ i, a i ∈ E) → ∑ i, a i ^ p * b i = 0 → ∀ i, a i = 0)

def BivariateMonomialsFormPBasis : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂), S.IsAdmissible₂ k p →
  (∀ y ∈ S.E₀ (k0 K k Ω), ∃ a : Fin p × Fin p → Ω, (∀ ij, a ij ∈ S.E₀ (k0 K k Ω)) ∧
      y = ∑ ij, a ij ^ p * (S.t₁ ^ (ij.1 : ℕ) * S.t₂ ^ (ij.2 : ℕ))) ∧
  (∀ a : Fin p × Fin p → Ω, (∀ ij, a ij ∈ S.E₀ (k0 K k Ω)) →
      ∑ ij, a ij ^ p * (S.t₁ ^ (ij.1 : ℕ) * S.t₂ ^ (ij.2 : ℕ)) = 0 → ∀ ij, a ij = 0)

theorem sum_conv {Ω : Type} [Field Ω] (p : ℕ) (t₁ t₂ : Ω) (a : ℕ → ℕ → Ω) :
    ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range p, a i j ^ p * t₁ ^ i * t₂ ^ j =
      ∑ ij : Fin p × Fin p, a ij.1 ij.2 ^ p * (t₁ ^ (ij.1 : ℕ) * t₂ ^ (ij.2 : ℕ)) := by
  rw [Fintype.sum_prod_type, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem pBasis_expansion_pair_of_parts (hSep : Sep) (hTr : Tr) (hBs : BivariateMonomialsFormPBasis) (hR : PadicSections.G.PBasisExpansionStatement.R) :
    PadicSections.G.PBasisExpansionStatement.P ∧ PadicSections.G.PBasisExpansionStatement.U := by
  have key : ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
      [Algebra K Ω] [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω),
      T.IsThetaVariety p k h → ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂), S.IsAdmissible₂ k p → ∀ x : S.X,
      CharP Ω p ∧
      (∀ y ∈ S.E (k0 K k Ω) x, ∃ a : Fin p × Fin p → Ω, (∀ ij, a ij ∈ S.E (k0 K k Ω) x) ∧
        y = ∑ ij, a ij ^ p * (S.t₁ ^ (ij.1 : ℕ) * S.t₂ ^ (ij.2 : ℕ))) ∧
      (∀ a : Fin p × Fin p → Ω, (∀ ij, a ij ∈ S.E (k0 K k Ω) x) →
        ∑ ij, a ij ^ p * (S.t₁ ^ (ij.1 : ℕ) * S.t₂ ^ (ij.2 : ℕ)) = 0 → ∀ ij, a ij = 0) := by
    intro p K k Ω _ _ _ _ _ _ _ hp hUm h T hT C₁ C₂ S hS x
    have : CharP K p := hUm.1
    have hc : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
    obtain ⟨hB1, hB2⟩ := hBs p K k Ω hp hUm h T hT C₁ C₂ S hS
    have hRt : S.t₁ ∈ S.E₀ (k0 K k Ω) ∧ S.t₂ ∈ S.E₀ (k0 K k Ω) :=
      hR p K k Ω hp hUm h T hT C₁ C₂ S hS
    exact ⟨hc, hTr p K Ω hp hc (S.E₀ (k0 K k Ω)) (S.E (k0 K k Ω) x) le_sup_left
      (hSep p K k Ω hp hUm h T hT C₁ C₂ S hS x) (Fin p × Fin p) _
      (fun ij => mul_mem (pow_mem hRt.1 _) (pow_mem hRt.2 _)) hB1 hB2⟩
  constructor
  · intro p K k Ω _ _ _ _ _ _ _ hp hUm h T hT C₁ C₂ S hS x y hy
    obtain ⟨-, hE, -⟩ := key p K k Ω hp hUm h T hT C₁ C₂ S hS x
    obtain ⟨a, ha, rfl⟩ := hE y hy
    refine ⟨fun i j => if hij : i < p ∧ j < p then a (⟨i, hij.1⟩, ⟨j, hij.2⟩) else 0, ?_, ?_⟩
    · intro i j
      dsimp only
      split_ifs
      · exact ha _
      · exact zero_mem _
    · rw [sum_conv]
      refine Finset.sum_congr rfl fun ij _ => ?_
      rw [dif_pos ⟨ij.1.isLt, ij.2.isLt⟩]
  · intro p K k Ω _ _ _ _ _ _ _ hp hUm h T hT C₁ C₂ S hS x a b ha hb heq i j hi hj
    obtain ⟨hc, -, hU⟩ := key p K k Ω hp hUm h T hT C₁ C₂ S hS x
    have := Fact.mk hp
    have h0 := hU (fun ij => a ij.1 ij.2 - b ij.1 ij.2) (fun ij => sub_mem (ha _ _) (hb _ _)) ?_
      (⟨i, hi⟩, ⟨j, hj⟩)
    · exact sub_eq_zero.mp h0
    · rw [sum_conv, sum_conv, ← sub_eq_zero, ← Finset.sum_sub_distrib] at heq
      rw [← heq]
      refine Finset.sum_congr rfl fun ij _ => ?_
      rw [sub_pow_char]
      ring

end PadicSections.G.PBasisExpansionReduction
