import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part01

noncomputable section

open Classical

namespace PadicSections.G.FrobeniusSpanRoots

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem charP_of {p : ℕ} (K F : Type) [Field K] [Field F] [Algebra K F] [CharP K p] : CharP F p :=
  charP_of_injective_algebraMap (algebraMap K F).injective p

def rt {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (p : ℕ) (hp : p.Prime) [CharP Ω p]
    (E : IntermediateField K Ω) : IntermediateField K Ω where
  carrier := {a | a ^ p ∈ E}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, mul_pow] at *
    exact E.mul_mem ha hb
  one_mem' := by simp only [Set.mem_ofPred_eq, one_pow]; exact E.one_mem
  add_mem' := by
    intro a b ha hb
    have := Fact.mk hp
    simp only [Set.mem_ofPred_eq, add_pow_char] at *
    exact E.add_mem ha hb
  zero_mem' := by simp only [Set.mem_ofPred_eq, zero_pow hp.ne_zero]; exact E.zero_mem
  algebraMap_mem' := by
    intro c
    simp only [Set.mem_ofPred_eq, ← map_pow]
    exact E.algebraMap_mem _
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq, inv_pow] at *
    exact E.inv_mem ha

theorem mem_pthRootField_iff {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (p : ℕ) (hp : p.Prime) [CharP Ω p]
    (E : IntermediateField K Ω) (a : Ω) : a ∈ rt p hp E ↔ a ^ p ∈ E := Iff.rfl

theorem frob_span {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (p : ℕ) (hp : p.Prime) [CharP F p]
    (hΩ : ∀ c : Ω, ∃ d : Ω, d ^ p = c) (S : Set F) (x : F)
    (hx : x ^ p ∈ Submodule.span Ω ((fun e => e ^ p) '' S)) : x ∈ Submodule.span Ω S := by
  have := Fact.mk hp
  have key : ∀ z ∈ Submodule.span Ω ((fun e => e ^ p) '' S), ∃ y ∈ Submodule.span Ω S, z = y ^ p := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨e, he, rfl⟩ := hz
      exact ⟨e, Submodule.subset_span he, rfl⟩
    | zero => exact ⟨0, Submodule.zero_mem _, (zero_pow hp.ne_zero).symm⟩
    | add z w _ _ hz hw =>
      obtain ⟨y, hy, rfl⟩ := hz
      obtain ⟨y', hy', rfl⟩ := hw
      exact ⟨y + y', Submodule.add_mem _ hy hy', (add_pow_char y y' p).symm⟩
    | smul c z _ hz =>
      obtain ⟨y, hy, rfl⟩ := hz
      obtain ⟨d, rfl⟩ := hΩ c
      refine ⟨d • y, Submodule.smul_mem _ d hy, ?_⟩
      rw [Algebra.smul_def, Algebra.smul_def, mul_pow, map_pow]
  obtain ⟨y, hy, he⟩ := key _ hx
  have : x = y := (frobenius_inj F p) he
  exact this ▸ hy

end PadicSections.G.FrobeniusSpanRoots
