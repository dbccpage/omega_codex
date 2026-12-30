import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
set_option autoImplicit false
open scoped InnerProductSpace
noncomputable section
namespace ArtinGaloisProofs.LocalKernelBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem gsT (V : ℕ → Submodule ℂ H) (hV : Monotone V) (hf : ∀ k, FiniteDimensional ℂ (V k)) (n : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (b : ι → H) (j : ι → ℕ), Orthonormal ℂ b ∧ (∀ a, j a < n ∧ b a ∈ V (j a)) ∧
      ∀ k < n, V k = Submodule.span ℂ (b '' {a | j a ≤ k}) := by
  classical
  induction n with
  | zero =>
    refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, ?_, fun a => a.elim, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    rw [orthonormal_iff_ite]; intro a; exact a.elim
  | succ n ih =>
    obtain ⟨ι, hι, b, j, hon, hj, hsp⟩ := ih
    set W : Submodule ℂ H := Submodule.span ℂ (Set.range b) with hW
    haveI : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range b)
    have hWV : W ≤ V n := by
      rw [hW, Submodule.span_le]; rintro _ ⟨a, rfl⟩; exact hV (hj a).1.le (hj a).2
    set D : Submodule ℂ H := Wᗮ ⊓ V n with hD
    have : FiniteDimensional ℂ D := by haveI := hf n; exact Submodule.finiteDimensional_of_le inf_le_right
    let c := stdOrthonormalBasis ℂ D
    refine ⟨ι ⊕ Fin (Module.finrank ℂ D), inferInstance, Sum.elim b (fun i => (c i : H)),
      Sum.elim j (fun _ => n), ?_, ?_, ?_⟩
    · rw [orthonormal_iff_ite]
      have hc := (orthonormal_iff_ite.mp c.orthonormal)
      have hb := (orthonormal_iff_ite.mp hon)
      have cross : ∀ a i, ⟪b a, (c i : H)⟫_ℂ = 0 := fun a i =>
        Submodule.inner_right_of_mem_orthogonal (show b a ∈ W from Submodule.subset_span (Set.mem_range_self a)) (c i).2.1
      rintro (a | i) (a' | i')
      · simpa using hb a a'
      · simpa using cross a i'
      · simp only [Sum.elim_inr, Sum.elim_inl, reduceCtorEq, if_false]
        rw [← inner_conj_symm, cross a' i, map_zero]
      · simpa [Submodule.coe_inner] using hc i i'
    · rintro (a | i)
      · exact ⟨Nat.lt_succ_of_lt (hj a).1, (hj a).2⟩
      · exact ⟨Nat.lt_succ_self n, (c i).2.2⟩
    · intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · rw [hsp k hk]; congr 1; ext x
        simp only [Set.mem_image, Set.mem_setOf_eq, Sum.exists, Sum.elim_inl, Sum.elim_inr]
        constructor
        · rintro ⟨a, h1, h2⟩; exact Or.inl ⟨a, h1, h2⟩
        · rintro (⟨a, h1, h2⟩ | ⟨i, h1, h2⟩)
          · exact ⟨a, h1, h2⟩
          · exact absurd h1 (not_le.mpr hk)
      · have himg : (Sum.elim b (fun i => (c i : H))) '' {a | Sum.elim j (fun _ => k) a ≤ k} =
            Set.range b ∪ Set.range (fun i => (c i : H)) := by
          rw [← Set.Sum.elim_range, ← Set.image_univ]; congr 1; ext a
          rcases a with a | a
          · simpa using (hj a).1.le
          · simp
        rw [himg, Submodule.span_union, ← hW]
        have hspc : Submodule.span ℂ (Set.range (fun i => (c i : H))) = D := by
          have : Set.range (fun i => (c i : H)) = D.subtype '' Set.range c := by
            rw [← Set.range_comp]; rfl
          rw [this, Submodule.span_image]
          have h2 : Submodule.span ℂ (Set.range c) = ⊤ := by simpa using c.toBasis.span_eq
          rw [h2, Submodule.map_subtype_top]
        rw [hspc, hD, Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hWV]

theorem gs (V : ℕ → Submodule ℂ H) (hV : Monotone V) (hf : ∀ k, FiniteDimensional ℂ (V k)) (L : ℕ) :
    ∃ (d : ℕ) (b : Fin d → H) (j : Fin d → ℕ), Orthonormal ℂ b ∧ (∀ a, j a ≤ L ∧ b a ∈ V (j a)) ∧
      ∀ k ≤ L, V k = Submodule.span ℂ (b '' {a | j a ≤ k}) := by
  obtain ⟨ι, hι, b, j, hon, hj, hsp⟩ := gsT V hV hf (L + 1)
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, b ∘ e.symm, j ∘ e.symm, hon.comp _ e.symm.injective,
    fun a => ⟨Nat.lt_succ_iff.mp (hj _).1, (hj _).2⟩, fun k hk => ?_⟩
  rw [hsp k (Nat.lt_succ_of_le hk)]; congr 1; ext x
  simp only [Set.mem_image, Set.mem_setOf_eq, Function.comp_apply]
  constructor
  · rintro ⟨a, h1, rfl⟩; exact ⟨e a, by simpa using h1, by simp⟩
  · rintro ⟨a, h1, rfl⟩; exact ⟨e.symm a, h1, rfl⟩

end ArtinGaloisProofs.LocalKernelBound
