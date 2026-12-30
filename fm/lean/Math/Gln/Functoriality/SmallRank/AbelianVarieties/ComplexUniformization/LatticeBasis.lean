import Mathlib
noncomputable section
namespace UnitaryShimuraModels.UniformisationSurjectivity
variable {B : Type} [AddCommGroup B] [Module ℚ B] [FiniteDimensional ℚ B]
theorem lat_basis (L : Submodule ℤ B) (hf : L.FG) (ht : ∀ y : B, ∃ n : ℕ, 0 < n ∧ n • y ∈ L) :
    Module.finrank ℤ L = Module.finrank ℚ B ∧
    ∃ u : Module.Basis (Fin (Module.finrank ℚ B)) ℚ B, Submodule.span ℤ (Set.range u) = L := by
  have : Module.Finite ℤ L := Module.Finite.iff_fg.2 hf
  have hB : IsAddTorsionFree B := ⟨fun n hn a b h => by
    have h' : (n : ℚ) • a = (n : ℚ) • b := by simpa [Nat.cast_smul_eq_nsmul] using h
    exact smul_right_injective _ (by exact_mod_cast hn) h'⟩
  have : Module.IsTorsionFree ℤ B := Module.isTorsionFree_int_iff_isAddTorsionFree.2 hB
  have : Module.Free ℤ L := inferInstance
  let b := Module.finBasis ℤ L
  let f : Fin (Module.finrank ℤ L) → B := fun i => (b i : B)
  have hi : LinearIndependent ℤ f := b.linearIndependent.map' L.subtype (Submodule.ker_subtype L)
  have hq : LinearIndependent ℚ f := (LinearIndependent.iff_fractionRing ℤ ℚ).1 hi
  have hL : Submodule.span ℤ (Set.range f) = L := by
    calc Submodule.span ℤ (Set.range f) = Submodule.map L.subtype (Submodule.span ℤ (Set.range b)) := by
          rw [Submodule.map_span, ← Set.range_comp]; rfl
      _ = Submodule.map L.subtype ⊤ := by rw [b.span_eq]
      _ = L := by simp
  have hs : ⊤ ≤ Submodule.span ℚ (Set.range f) := by
    intro y _
    obtain ⟨n, hn, hy⟩ := ht y
    rw [← hL] at hy
    have h1 : n • y ∈ Submodule.span ℚ (Set.range f) :=
      Submodule.span_le_restrictScalars ℤ ℚ (Set.range f) hy
    have h2 := Submodule.smul_mem _ ((n : ℚ)⁻¹) h1
    rwa [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at h2
  let u := Module.Basis.mk hq hs
  have hc : Module.finrank ℤ L = Module.finrank ℚ B := by
    rw [Module.finrank_eq_card_basis u]; simp
  refine ⟨hc, u.reindex (finCongr hc), ?_⟩
  rw [Module.Basis.range_reindex, show Set.range u = Set.range f from by simp [u], hL]
end UnitaryShimuraModels.UniformisationSurjectivity
