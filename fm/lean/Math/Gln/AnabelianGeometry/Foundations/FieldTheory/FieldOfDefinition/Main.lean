import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors
import Gln.AnabelianGeometry.Foundations.FieldTheory.FieldOfDefinition.MinimalField

noncomputable section
open Classical

namespace PadicSections.G.ThetaVarieties

open MinimalFieldOfDefinition in
theorem fd_of : SubspaceFieldOfDefinition := by
  intro K Ω _ _ _ n U
  obtain ⟨P, hP, hex⟩ := exists_min U
  choose! u hu h1 h2 using hex
  have hsum : ∀ x ∈ U, x = ∑ j ∈ P, x j • u j := by
    intro x hx
    refine uniq hP hx (U.sum_mem fun j hj => U.smul_mem _ (hu j hj)) fun i hi => ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i, h1 i hi, mul_one]
    · intro j hj hji; rw [h2 j hj i hi (Ne.symm hji), mul_zero]
    · intro h; exact absurd hi h
  have hval : ∀ j ∈ P, ∀ i ∈ P, u j i = if i = j then 1 else 0 := by
    intro j hj i hi
    split_ifs with h
    · subst h; exact h1 i hj
    · exact h2 j hj i hi h
  refine ⟨(P ×ˢ Finset.univ).image (fun p => u p.1 p.2), fun L => ⟨fun hU => ?_, fun hS => ?_⟩,
    fun σ hσ a ha => ?_⟩
  · obtain ⟨π, hπ⟩ := proj_exists K L
    have hπm : ∀ a c : Ω, c ∈ L → ((π (a * c) : L) : Ω) = (π a : Ω) * c := by
      intro a c hc
      have : a * c = (⟨c, hc⟩ : L) • a := by
        rw [Algebra.smul_def, mul_comm]; rfl
      rw [this, map_smul, smul_eq_mul, IntermediateField.coe_mul, mul_comm]
    have hPi : ∀ x ∈ U, (fun i => ((π (x i) : L) : Ω)) ∈ U := by
      intro x hx
      rw [hU] at hx
      obtain ⟨m, f, g, hfg⟩ := Submodule.mem_span_set'.1 hx
      have : (fun i => ((π (x i) : L) : Ω)) = ∑ k, ((π (f k) : L) : Ω) • (g k : Fin n → Ω) := by
        funext i
        rw [← hfg]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum,
          IntermediateField.coe_sum]
        refine Finset.sum_congr rfl fun k _ => hπm _ _ ((g k).2.2 i)
      rw [this]
      exact U.sum_mem fun k _ => U.smul_mem _ (g k).2.1
    intro a ha
    obtain ⟨⟨j, i⟩, hp, rfl⟩ := Finset.mem_image.1 ha
    have hj : j ∈ P := (Finset.mem_product.1 hp).1
    have heq : (fun i => ((π (u j i) : L) : Ω)) = u j := by
      refine uniq hP (hPi _ (hu j hj)) (hu j hj) fun i' hi' => ?_
      rw [hval j hj i' hi']
      split_ifs
      · have := hπ 1; simp only [IntermediateField.coe_one] at this; simp [this]
      · have := hπ 0; simp only [IntermediateField.coe_zero] at this; simp [this]
    show u j i ∈ L
    rw [← congrFun heq i]
    exact (π (u j i)).2
  · refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 fun x hx => hx.1)
    rw [hsum x hx]
    refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ⟨hu j hj, fun i => ?_⟩)
    exact hS (Finset.mem_image.2 ⟨(j, i), Finset.mem_product.2 ⟨hj, Finset.mem_univ _⟩, rfl⟩)
  · obtain ⟨⟨j, i⟩, hp, rfl⟩ := Finset.mem_image.1 ha
    have hj : j ∈ P := (Finset.mem_product.1 hp).1
    have heq : (fun i => σ (u j i)) = u j := by
      refine uniq hP (hσ _ (hu j hj)) (hu j hj) fun i' hi' => ?_
      show σ (u j i') = u j i'
      rw [hval j hj i' hi']
      split_ifs <;> simp
    exact congrFun heq i

end PadicSections.G.ThetaVarieties
