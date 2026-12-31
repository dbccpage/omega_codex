import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierGenerators.ProjectedRelation
import Gln.AnabelianGeometry.Foundations.FieldTheory.PBasisExpansion.Separability

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem prod_mem_span_intermediateField {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (M E : IntermediateField K Ω)
    {ι : Type} (d : ι → Ω) (s : Finset ι) (hd : ∀ j ∈ s, d j ∈ Submodule.span M (E : Set Ω)) :
    ∏ j ∈ s, d j ∈ Submodule.span M (E : Set Ω) := by
  induction s using Finset.induction_on with
  | empty => simpa using Submodule.subset_span (one_mem E)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_mem_span_intermediateField M E (hd a (Finset.mem_insert_self a s))
      (ih fun j hj => hd j (Finset.mem_insert_of_mem hj))

theorem relationsSurviveProjection_of_premise (hL2 : L2) : RelationsSurviveProjection := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C₁ C₂ S hS M L' hkM hML hCl hG2 π ι _ c μ x hc hμ hrel
  set E := S.E (k0 K k Ω) x
  have h0E : k0 K k Ω ≤ E := by
    intro a ha
    have : a ∈ C₁.ptF (k0 K k Ω) S.P₁ := IntermediateField.subset_adjoin K _ (Or.inl ha)
    show a ∈ S.E (k0 K k Ω) x
    unfold Sf.E Sf.E₀
    exact (le_sup_left.trans le_sup_left : C₁.ptF (k0 K k Ω) S.P₁ ≤ _) this
  have hfree : ∀ (r : ℕ) (b : Fin r → Ω), (∀ j, b j ∈ E) → LinearIndependent (k0 K k Ω) b →
      ∀ c : Fin r → Ω, (∀ j, c j ∈ L') → ∑ j, c j * b j = 0 → ∀ j, c j = 0 := by
    intro r b hb hli c hc hrel j
    by_contra hcj
    obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero (k0 K k Ω) hcj
    have halg : ∀ i, IsAlgebraic (S.E₀ (k0 K k Ω)) (b i) := fun i =>
      (PadicSections.G.FieldOfSumSeparable.sep_holds p K k Ω hp hU h T hT C₁ C₂ S hS x (b i) (hb i)).isIntegral.isAlgebraic
    have h1 := hL2 p K k Ω hp hU h T hT C₁ C₂ S hS L' hCl hG2 l r c b hc halg hrel
    have h2 : ∑ i, l (c i) • b i = 0 := by
      simp only [intermediateField_smul_eq_mul]; exact h1
    exact hl (Fintype.linearIndependent_iff.1 hli _ h2 j)
  choose ν d hν hd hd0 hμe using fun i => exists_div_span_of_mem_sup M E (hμ i)
  set D := ∏ i, d i with hD
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hd0 i
  have hν' : ∀ i, D * μ i ∈ Submodule.span M (E : Set Ω) := by
    intro i
    have e : D * μ i = ν i * ∏ j ∈ Finset.univ.erase i, d j := by
      rw [hD, ← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i), hμe i]
      field_simp [hd0 i]
    rw [e]
    exact mul_mem_span_intermediateField M E (hν i) (prod_mem_span_intermediateField M E d _ fun j _ => hd j)
  have hrel' : ∑ i, c i * (D * μ i) = 0 := by
    have : ∑ i, c i * (D * μ i) = D * ∑ i, c i * μ i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [this, hrel, mul_zero]
  have hcore := sum_proj_mul_eq_zero_of_relation (k0 K k Ω) M L' E hkM hML h0E hfree π c (fun i => D * μ i) hc hν' hrel'
  have : ∑ i, ((π (c i) : M) : Ω) * (D * μ i) = D * ∑ i, ((π (c i) : M) : Ω) * μ i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
  rw [this] at hcore
  exact (mul_eq_zero.1 hcore).resolve_left hD0

end PadicSections.G.Mv
