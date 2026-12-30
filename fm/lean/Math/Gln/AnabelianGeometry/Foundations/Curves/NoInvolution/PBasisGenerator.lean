import Mathlib

noncomputable section

open Classical Polynomial

namespace PadicSections.G.Mv

namespace PBasisGenerator

variable {Ω : Type} [Field Ω] (p : ℕ) [hp : Fact p.Prime] [ExpChar Ω p]

theorem gen_x (A : Subfield Ω) (t : Ω)
    (hspan : ∀ a ∈ A, ∃ b : Fin p → Ω, (∀ i, b i ∈ A) ∧ a = ∑ i, b i ^ p * t ^ (i : ℕ))
    (ht : t ∈ A) (x : Ω) (hxA : x ∈ A) (hx : ∀ y ∈ A, y ^ p ≠ x) :
    A = Subfield.closure ((A.map (frobenius Ω p) : Set Ω) ∪ {x}) := by
  set S := A.map (frobenius Ω p) with hS
  have hSA : S ≤ A := by
    rintro _ ⟨a, ha, rfl⟩
    rw [frobenius_def]
    exact pow_mem ha p
  let AI : IntermediateField S Ω := A.toIntermediateField (fun y => hSA y.2)
  let f : Fin p → Ω := fun i => t ^ (i : ℕ)
  have hle : AI.toSubalgebra.toSubmodule ≤ Submodule.span S (Set.range f) := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := hspan a ha
    refine Submodule.sum_mem _ (fun i _ => ?_)
    have hbi : b i ^ p ∈ S := ⟨b i, hb i, by rw [frobenius_def]⟩
    have : b i ^ p * t ^ (i : ℕ) = (⟨b i ^ p, hbi⟩ : S) • f i := by
      rw [Algebra.smul_def]; rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hfd : FiniteDimensional S (Submodule.span S (Set.range f)) :=
    FiniteDimensional.span_of_finite S (Set.finite_range f)
  have hfdA : FiniteDimensional S AI := Submodule.finiteDimensional_of_le hle
  have hrk : Module.finrank S AI ≤ p := by
    have h1 : Module.finrank S AI.toSubalgebra.toSubmodule ≤
        Module.finrank S (Submodule.span S (Set.range f)) := Submodule.finrank_mono hle
    have h2 := finrank_range_le_card (R := S) f
    simp only [Fintype.card_fin] at h2
    exact h1.trans h2
  have hxp : x ^ p ∈ S := ⟨x, hxA, by rw [frobenius_def]⟩
  let c : S := ⟨x ^ p, hxp⟩
  have hirr : Irreducible (X ^ p - C c) := by
    apply X_pow_sub_C_irreducible_of_prime hp.out
    intro b hb
    have hb' : (b : Ω) ^ p = x ^ p := by
      have := congrArg Subtype.val hb
      simpa using this
    have hbx : (b : Ω) = x := by
      apply frobenius_inj Ω p
      rw [frobenius_def, frobenius_def, hb']
    obtain ⟨y, hy, hyb⟩ := b.2
    exact hx y hy (by rw [← frobenius_def, hyb, hbx])
  have haev : aeval x (X ^ p - C c) = 0 := by
    simp only [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_eq_zero.2 rfl
  have hmon : (X ^ p - C c).Monic := monic_X_pow_sub_C c hp.out.ne_zero
  have hint : IsIntegral S x := ⟨_, hmon, haev⟩
  have hmin : X ^ p - C c = minpoly S x := minpoly.eq_of_irreducible_of_monic hirr haev hmon
  have hdeg : Module.finrank S (IntermediateField.adjoin S {x}) = p := by
    rw [IntermediateField.adjoin.finrank hint, ← hmin, natDegree_X_pow_sub_C]
  have hxle : IntermediateField.adjoin S {x} ≤ AI := by
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    rw [hy]; exact hxA
  have heq := IntermediateField.eq_of_le_of_finrank_le hxle (by rw [hdeg]; exact hrk)
  have e1 : (IntermediateField.adjoin S {x}).toSubfield = A := by rw [heq]; rfl
  rw [← e1, IntermediateField.adjoin_toSubfield]
  congr 2
  ext y
  constructor
  · rintro ⟨z, rfl⟩; exact z.2
  · intro hy; exact ⟨⟨y, hy⟩, rfl⟩

end PBasisGenerator

end PadicSections.G.Mv
