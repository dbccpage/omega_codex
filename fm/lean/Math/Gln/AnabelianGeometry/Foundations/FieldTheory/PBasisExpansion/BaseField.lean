import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.PBasisExpansion.TransferUniqueness

noncomputable section

open Classical

namespace PadicSections.G.PBasisExpansionBaseField

open PadicSections.G.ThetaVarieties PadicSections.G.Mv IntermediateField

def SeparableOverRationalFunctions : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂), S.IsAdmissible₂ k p → ∀ c ∈ S.E₀ (k0 K k Ω),
    IsSeparable (adjoin K (((k0 K k Ω : IntermediateField K Ω) : Set Ω) ∪ {S.t₁, S.t₂})) c

def SuccessivelyTranscendental : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂), S.IsAdmissible₂ k p → Transcendental (k0 K k Ω) S.t₂ ∧ Transcendental (adjoin (k0 K k Ω) {S.t₂}) S.t₁

def MonomialsPBasis : Prop :=
  ∀ (p : ℕ) (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω], p.Prime → CharP Ω p →
  ∀ (L : IntermediateField K Ω), (∀ c ∈ L, ∃ d ∈ L, d ^ p = c) → ∀ u v : Ω,
  Transcendental L v → Transcendental (adjoin L {v}) u →
  (∀ y ∈ adjoin K ((L : Set Ω) ∪ {u, v}), ∃ a : Fin p × Fin p → Ω,
      (∀ ij, a ij ∈ adjoin K ((L : Set Ω) ∪ {u, v})) ∧
      y = ∑ ij, a ij ^ p * (u ^ (ij.1 : ℕ) * v ^ (ij.2 : ℕ))) ∧
  (∀ a : Fin p × Fin p → Ω, (∀ ij, a ij ∈ adjoin K ((L : Set Ω) ∪ {u, v})) →
      ∑ ij, a ij ^ p * (u ^ (ij.1 : ℕ) * v ^ (ij.2 : ℕ)) = 0 → ∀ ij, a ij = 0)

theorem k0_perfect {p : ℕ} (hp : p.Prime) {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hU : IsUniversalDomain p K k Ω) :
    ∀ c ∈ k0 K k Ω, ∃ d ∈ k0 K k Ω, d ^ p = c := by
  intro c hc
  obtain ⟨e, rfl⟩ := hc
  have : IsAlgClosed k := hU.2.1.isAlgClosed
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq e hp.pos
  exact ⟨_, ⟨d, rfl⟩, by rw [← map_pow, hd]⟩

theorem monomials_pBasis_of_separable_of_transcendental (hSp : SeparableOverRationalFunctions) (hIn : SuccessivelyTranscendental) (hRf : MonomialsPBasis) (hR : PadicSections.G.PBasisExpansionStatement.R) :
    PadicSections.G.PBasisExpansionReduction.BivariateMonomialsFormPBasis := by
  intro p K k Ω _ _ _ _ _ _ _ hp hUm h T hT C₁ C₂ S hS
  have : CharP K p := hUm.1
  have hc : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  set L := k0 K k Ω
  obtain ⟨hR1, hR2⟩ := hR p K k Ω hp hUm h T hT C₁ C₂ S hS
  obtain ⟨hI2, hI1⟩ := hIn p K k Ω hp hUm h T hT C₁ C₂ S hS
  obtain ⟨hB1, hB2⟩ := hRf p K Ω hp hc L (k0_perfect hp hUm) S.t₁ S.t₂ hI2 hI1
  have hLE : L ≤ S.E₀ L := fun c hc' =>
    (le_sup_left : C₁.ptF L S.P₁ ≤ S.E₀ L) (subset_adjoin K _ (Or.inl hc'))
  have hFE : adjoin K ((L : Set Ω) ∪ {S.t₁, S.t₂}) ≤ S.E₀ L := by
    rw [adjoin_le_iff]
    rintro c (hc' | hc' | hc')
    · exact hLE hc'
    · rw [hc']; exact hR1
    · rw [Set.mem_singleton_iff] at hc'; rw [hc']; exact hR2
  have ht1 : S.t₁ ∈ adjoin K ((L : Set Ω) ∪ {S.t₁, S.t₂}) :=
    subset_adjoin K _ (Set.mem_union_right _ (Set.mem_insert _ _))
  have ht2 : S.t₂ ∈ adjoin K ((L : Set Ω) ∪ {S.t₁, S.t₂}) :=
    subset_adjoin K _ (Set.mem_union_right _ (Set.mem_insert_of_mem _ rfl))
  have hb : ∀ ij : Fin p × Fin p, S.t₁ ^ (ij.1 : ℕ) * S.t₂ ^ (ij.2 : ℕ) ∈
      adjoin K ((L : Set Ω) ∪ {S.t₁, S.t₂}) := fun ij =>
    mul_mem (pow_mem ht1 _) (pow_mem ht2 _)
  exact PadicSections.G.TransferUniqueness.tr_holds p K Ω hp hc _ (S.E₀ L) hFE
    (hSp p K k Ω hp hUm h T hT C₁ C₂ S hS) (Fin p × Fin p) _ hb hB1 hB2

end PadicSections.G.PBasisExpansionBaseField
