import Mathlib
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
namespace ArtinGaloisProofs.p2
open PiTensorProduct

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]

theorem stab_all (X : Submodule ℂ (⨂[ℂ] i, M i))
    (hX : ∀ i (T : M i →ₗ[ℂ] M i), ∀ y ∈ X, PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i T) y ∈ X)
    (f : ∀ i, M i →ₗ[ℂ] M i) : ∀ y ∈ X, PiTensorProduct.map f y ∈ X := by
  classical
  have key : ∀ s : Finset ι, ∀ f : ∀ i, M i →ₗ[ℂ] M i, (∀ i ∉ s, f i = LinearMap.id) →
      ∀ y ∈ X, PiTensorProduct.map f y ∈ X := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro f hf y hy
      have : f = fun _ => LinearMap.id := funext fun i => hf i (Finset.notMem_empty i)
      subst this
      rw [PiTensorProduct.map_id]; exact hy
    | insert a s ha ih =>
      intro f hf y hy
      let g : ∀ i, M i →ₗ[ℂ] M i := Function.update f a LinearMap.id
      have hg : ∀ i ∉ s, g i = LinearMap.id := by
        intro i hi
        by_cases hia : i = a
        · subst hia; simp [g]
        · simp only [g, Function.update_of_ne hia]
          exact hf i (by simp [hia, hi])
      let u : ∀ i, M i →ₗ[ℂ] M i := Function.update (fun j => (LinearMap.id : M j →ₗ[ℂ] M j)) a (f a)
      have hfe : f = fun i => u i ∘ₗ g i := by
        funext i
        by_cases hia : i = a
        · subst hia; simp [g, u]
        · simp [g, u, Function.update_of_ne hia]
      rw [hfe, PiTensorProduct.map_comp, LinearMap.comp_apply]
      exact hX a (f a) _ (ih g hg y hy)
  exact key Finset.univ f (fun i hi => absurd (Finset.mem_univ i) hi)

theorem tens_irr [∀ i, FiniteDimensional ℂ (M i)] (X : Submodule ℂ (⨂[ℂ] i, M i))
    (hX : ∀ i (T : M i →ₗ[ℂ] M i), ∀ y ∈ X, PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i T) y ∈ X) :
    X = ⊥ ∨ X = ⊤ := by
  classical
  by_cases h0 : X = ⊥
  · exact Or.inl h0
  right
  obtain ⟨x, hxX, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  let b : ∀ i, Module.Basis (Fin (Module.finrank ℂ (M i))) ℂ (M i) := fun i => Module.finBasis ℂ (M i)
  let Bs := Basis.piTensorProduct b
  obtain ⟨p, hp⟩ : ∃ p, Bs.repr x p ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hx0 (Bs.repr.injective (by ext q; simp [hc q]))
  have htp : ∀ m : ∀ i, M i, tprod ℂ m ∈ X := by
    intro m
    let f : ∀ i, M i →ₗ[ℂ] M i := fun i => ((b i).coord (p i)).smulRight (m i)
    have hf : PiTensorProduct.map f x = Bs.repr x p • tprod ℂ m := by
      conv_lhs => rw [← Bs.linearCombination_repr x]
      rw [Finsupp.linearCombination_apply, map_finsuppSum]
      rw [Finsupp.sum_eq_single p]
      · rw [map_smul, Basis.piTensorProduct_apply, PiTensorProduct.map_tprod]
        congr 1
        have : (fun i => f i (b i (p i))) = fun i => m i := by
          funext i; simp [f]
        rw [this]
      · intro q _ hq
        rw [map_smul, Basis.piTensorProduct_apply, PiTensorProduct.map_tprod]
        obtain ⟨i, hi⟩ : ∃ i, q i ≠ p i := by
          by_contra hc; push Not at hc; exact hq (funext hc)
        have : (fun j => f j (b j (q j))) = Function.update (fun j => f j (b j (q j))) i 0 := by
          funext j
          by_cases hj : j = i
          · subst hj; simp [f, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, hi]
          · simp [Function.update_of_ne hj]
        rw [this, MultilinearMap.map_update_zero, smul_zero]
      · intro _; simp
    have hmem := stab_all X hX f x hxX
    rw [hf] at hmem
    have := X.smul_mem (Bs.repr x p)⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ hp, one_smul] at this
  rw [eq_top_iff, ← PiTensorProduct.span_tprod_eq_top, Submodule.span_le]
  rintro _ ⟨m, rfl⟩
  exact htp m

theorem finrank_tens [∀ i, FiniteDimensional ℂ (M i)] :
    Module.finrank ℂ (⨂[ℂ] i, M i) = ∏ i, Module.finrank ℂ (M i) := by
  classical
  let b : ∀ i, Module.Basis (Fin (Module.finrank ℂ (M i))) ℂ (M i) := fun i => Module.finBasis ℂ (M i)
  rw [Module.finrank_eq_card_basis (Basis.piTensorProduct b), Fintype.card_pi]
  simp

omit [Fintype ι] in
theorem tens_subsingleton (i0 : ι) [Subsingleton (M i0)] : Subsingleton (⨂[ℂ] i, M i) := by
  classical
  refine ⟨fun a b => ?_⟩
  have h : ∀ z : ⨂[ℂ] i, M i, z = 0 := by
    intro z
    induction z using PiTensorProduct.induction_on with
    | smul_tprod r m =>
      have : m = Function.update m i0 0 := by
        funext j; by_cases hj : j = i0
        · subst hj; simp [Subsingleton.elim (m j) 0]
        · simp [Function.update_of_ne hj]
      rw [this, MultilinearMap.map_update_zero, smul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  rw [h a, h b]
end

end ArtinGaloisProofs.p2
