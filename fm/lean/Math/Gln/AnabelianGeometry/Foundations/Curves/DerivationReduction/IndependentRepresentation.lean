import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationReduction.QuotientRepresentation
import Gln.AnabelianGeometry.Foundations.Curves.LinearDescent.LinearProjection

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem exists_linearIndependent_sum_smul_eq {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hLD : PlaceDivisorFirstStatement) (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (E L' : IntermediateField K Ω) (hLE : L' ≤ E) :
    ∀ (n : ℕ) (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ (a : ι → Ω) (x : ι → C.F),
    (∀ i, a i ∈ E) → (∀ i, x i ∈ C.FunctionSubfieldOver L') →
    ∃ (ι' : Type) (_ : Fintype ι') (a' : ι' → Ω) (x' : ι' → C.F), (∀ i, a' i ∈ E) ∧
      (∀ i, x' i ∈ C.FunctionSubfieldOver L') ∧ LinearIndependent Ω x' ∧ ∑ i, a i • x i = ∑ i, a' i • x' i := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ι _ hcard a x ha hx
  by_cases hli : LinearIndependent Ω x
  · exact ⟨ι, inferInstance, a, x, ha, hx, hli, rfl⟩
  rw [Fintype.linearIndependent_iff] at hli
  push Not at hli
  obtain ⟨g, hg0, i₀, hgi⟩ := hli
  obtain ⟨π₀, hπ₀⟩ := exists_linearMap_apply_one_eq_one L'
  let π : Ω →ₗ[L'] L' := π₀ ∘ₗ LinearMap.mulLeft L' (g i₀)⁻¹
  have hπ : π (g i₀) = 1 := by
    simp only [π, LinearMap.comp_apply, LinearMap.mulLeft_apply, inv_mul_cancel₀ hgi, hπ₀]
  have hν := sum_projection_smul_eq_zero hLD hp hU C hC L' π g x hx hg0
  set ν : ι → Ω := fun i => ((π (g i) : L') : Ω) with hνdef
  have hνi : ν i₀ = 1 := by simp [ν, hπ]
  have hνL : ∀ i, ν i ∈ L' := fun i => (π (g i)).2
  have hsum : ∑ i, a i • x i = ∑ i, (a i - a i₀ * ν i) • x i := by
    have : ∑ i, (a i - a i₀ * ν i) • x i = ∑ i, a i • x i - a i₀ • ∑ i, ν i • x i := by
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [sub_smul, mul_smul]
    rw [this, hν, smul_zero, sub_zero]
  have hsplit : ∑ i, (a i - a i₀ * ν i) • x i =
      ∑ j : {i // i ≠ i₀}, (a j - a i₀ * ν j) • x j := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i₀, hνi, mul_one, sub_self, zero_smul, zero_add]
  have hlt : Fintype.card {i // i ≠ i₀} < n := by
    rw [← hcard]; exact Fintype.card_subtype_lt (p := fun i => i ≠ i₀) (x := i₀) (by simp)
  obtain ⟨ι', _, a', x', ha', hx', hli', heq⟩ := ih _ hlt {i // i ≠ i₀} rfl
    (fun j => a j - a i₀ * ν j) (fun j => x j)
    (fun j => E.sub_mem (ha j) (E.mul_mem (ha i₀) (hLE (hνL j)))) (fun j => hx j)
  exact ⟨ι', inferInstance, a', x', ha', hx', hli', by rw [hsum, hsplit, heq]⟩

end PadicSections.G.Mv
