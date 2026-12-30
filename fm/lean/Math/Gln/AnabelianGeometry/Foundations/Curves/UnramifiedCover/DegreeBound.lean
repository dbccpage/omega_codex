import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCover.FixedFieldSpan

noncomputable section

open Classical

namespace PadicSections.G.Mv

open Module

theorem finiteDimensional_finrank_le_of_closure {A L : Type} [Field A] [Field L] [Algebra A L] {n : ℕ} (v : Fin n → L) (T : Set L)
    (hT : ∀ t ∈ T, t ∈ Submodule.span A (Set.range v))
    (hmul : ∀ i k, v i * v k ∈ Submodule.span A (Set.range v))
    (h1 : (1 : L) ∈ Submodule.span A (Set.range v))
    (hgen : ∀ x : L, x ∈ Subfield.closure (Set.range (algebraMap A L) ∪ T)) :
    FiniteDimensional A L ∧ finrank A L ≤ n := by
  set S := Submodule.span A (Set.range v) with hS
  have hSS : S * S ≤ S := by
    rw [hS, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨a, ⟨i, rfl⟩, b, ⟨k, rfl⟩, rfl⟩
    exact hmul i k
  have hm : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S := fun a ha b hb => hSS (Submodule.mul_mem_mul ha hb)
  let S' : Subalgebra A L :=
    { carrier := S
      mul_mem' := fun ha hb => hm _ ha _ hb
      one_mem' := h1
      add_mem' := fun ha hb => S.add_mem ha hb
      zero_mem' := S.zero_mem
      algebraMap_mem' := fun a => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact S.smul_mem a h1 }
  have hfg : S'.toSubmodule.FG := Submodule.fg_span (Set.finite_range v)
  have hinv : ∀ x ∈ S, x⁻¹ ∈ S := by
    intro x hx
    have hint : IsIntegral A x := IsIntegral.of_mem_of_fg S' hfg x hx
    exact S'.inv_mem_of_algebraic (x := ⟨x, hx⟩) hint.isAlgebraic
  let SF : Subfield L :=
    { S'.toSubring with
      inv_mem' := fun x hx => hinv x hx }
  have hall : ∀ x : L, x ∈ S := by
    intro x
    have hle : Subfield.closure (Set.range (algebraMap A L) ∪ T) ≤ SF := by
      rw [Subfield.closure_le]
      rintro y (⟨a, rfl⟩ | hy)
      · exact S'.algebraMap_mem a
      · exact hT y hy
    exact hle (hgen x)
  have htop : S = ⊤ := eq_top_iff.mpr fun x _ => hall x
  have hfin : FiniteDimensional A L := by
    rw [FiniteDimensional, Module.finite_def, ← htop]
    exact Submodule.fg_span (Set.finite_range v)
  refine ⟨hfin, ?_⟩
  have h3 : finrank A S ≤ n := by
    have h2 := finrank_range_le_card (R := A) (b := v)
    unfold Set.finrank at h2
    simpa [hS] using h2
  rw [htop, finrank_top] at h3
  exact h3

end PadicSections.G.Mv
