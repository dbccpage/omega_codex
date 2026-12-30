import Mathlib

noncomputable section

open Classical

namespace PadicSections.G.MultiplierSubspaceDescent

variable {K Ω F : Type} [Field K] [Field Ω] [Field F] [Algebra K Ω] [Algebra Ω F]

theorem descent (L : IntermediateField K Ω) (A : Subfield F)
    (hLA : ∀ c ∈ L, algebraMap Ω F c ∈ A)
    (hLD : ∀ (π : Ω →ₗ[L] L) (n : ℕ) (a : Fin n → Ω) (x : Fin n → F),
      (∀ i, x i ∈ A) → ∑ i, a i • x i = 0 → ∑ i, ((π (a i) : L) : Ω) • x i = 0)
    (U W : Submodule Ω F) (hU : U = Submodule.span Ω ((U : Set F) ∩ A))
    {n : ℕ} (h : Fin n → F) (hA : ∀ i, h i ∈ A) (i₀ : Fin n) (hi₀ : h i₀ ≠ 0)
    (hW : ∀ f, f ∈ W ↔ ∀ i, f * h i ∈ U) :
    W = Submodule.span Ω ((W : Set F) ∩ A) := by
  apply le_antisymm
  · intro f hf
    have hspan : ∀ i, f * h i ∈ Submodule.span Ω ((U : Set F) ∩ A) := by
      intro i; rw [← hU]; exact (hW f).1 hf i
    obtain ⟨N, c, x, hx⟩ := Submodule.mem_span_set'.1 (hspan i₀)
    set y : Fin N → F := fun j => (x j : F) / h i₀ with hydef
    have hyA : ∀ j, y j ∈ A := fun j => A.div_mem (x j).2.2 (hA i₀)
    have hfy : f = ∑ j, c j • y j := by
      rw [show (∑ j, c j • y j) = (∑ j, c j • (x j : F)) / h i₀ by
        simp only [hydef, Finset.sum_div, smul_div_assoc], hx, mul_div_cancel_right₀ _ hi₀]
    let S : Submodule L Ω := Submodule.span L (Set.range c)
    have hcS : ∀ j, c j ∈ S := fun j => Submodule.subset_span ⟨j, rfl⟩
    have : Module.Finite L S := FiniteDimensional.span_of_finite L (Set.finite_range c)
    have : Module.Free L S := Module.Free.of_divisionRing L S
    let b := Module.finBasis L S
    have hπ : ∀ k, ∃ π : Ω →ₗ[L] L, π.comp S.subtype = b.coord k :=
      fun k => LinearMap.exists_extend (b.coord k)
    choose π hπ using hπ
    have hc : ∀ j, c j = ∑ k, ((π k (c j) : L) : Ω) * (b k : Ω) := by
      intro j
      have hr : ∀ k, π k (c j) = b.repr ⟨c j, hcS j⟩ k := fun k => by
        have e := LinearMap.congr_fun (hπ k) ⟨c j, hcS j⟩
        simpa using e
      have e2 := congrArg (fun v : S => (v : Ω)) (b.sum_repr ⟨c j, hcS j⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at e2
      conv_lhs => rw [← e2]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hr k, Algebra.smul_def]; rfl
    let z : Fin (Module.finrank L S) → F := fun k => ∑ j, ((π k (c j) : L) : Ω) • y j
    have hzA : ∀ k, z k ∈ A := fun k => A.sum_mem fun j _ => by
      rw [Algebra.smul_def]; exact A.mul_mem (hLA _ (π k (c j)).2) (hyA j)
    have hfz : f = ∑ k, (b k : Ω) • z k := by
      rw [hfy]
      simp only [z, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      conv_lhs => rw [hc j]
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun k _ => by rw [mul_comm]
    have hzW : ∀ k, z k ∈ W := by
      intro k
      rw [hW]
      intro i
      obtain ⟨M, b', u, hu⟩ := Submodule.mem_span_set'.1 (hspan i)
      have key := hLD (π k) (N + M) (Fin.append c (fun m => -b' m))
        (Fin.append (fun j => y j * h i) (fun m => (u m : F))) ?_ ?_
      · rw [Fin.sum_univ_add] at key
        simp only [Fin.append_left, Fin.append_right, map_neg, NegMemClass.coe_neg, neg_smul,
          Finset.sum_neg_distrib] at key
        have heq : z k * h i = ∑ m, ((π k (b' m) : L) : Ω) • (u m : F) := by
          simp only [z, Finset.sum_mul, smul_mul_assoc]
          exact add_neg_eq_zero.1 key
        rw [heq]
        exact U.sum_mem fun m _ => U.smul_mem _ (u m).2.1
      · intro i'
        refine Fin.addCases (fun j => ?_) (fun m => ?_) i'
        · simp only [Fin.append_left]; exact A.mul_mem (hyA j) (hA i)
        · simp only [Fin.append_right]; exact (u m).2.2
      · rw [Fin.sum_univ_add]
        simp only [Fin.append_left, Fin.append_right, neg_smul, Finset.sum_neg_distrib]
        rw [show (∑ j, c j • (y j * h i)) = f * h i by
          rw [hfy, Finset.sum_mul]; simp only [smul_mul_assoc], ← hu, add_neg_cancel]
    rw [hfz]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨hzW k, hzA k⟩)
  · rw [Submodule.span_le]
    exact Set.inter_subset_left

end PadicSections.G.MultiplierSubspaceDescent
