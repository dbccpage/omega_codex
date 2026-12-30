import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

namespace PadicSections.G.CurveTranscendenceDegree

open Polynomial

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem trdeg_le_one (h : PadicSections.B.IsFunField Ω F) : Algebra.trdeg Ω F ≤ 1 := by
  obtain ⟨-, ⟨x, -, hx⟩, -⟩ := h
  have : Algebra.IsAlgebraic (Algebra.adjoin Ω {x}) F :=
    (IntermediateField.isAlgebraic_adjoin_iff_top).1 hx
  have h2 := Algebra.IsAlgebraic.trdeg_le_cardinalMk Ω ({x} : Set F)
  simpa using h2

theorem transc (h : PadicSections.B.IsFunField Ω F) {y : F} (hy : y ∉ Set.range (algebraMap Ω F)) :
    Transcendental Ω y := fun ha => hy (h.2.2 y ha)

theorem dep (h : PadicSections.B.IsFunField Ω F) {y : F} (hy : Transcendental Ω y) (z : F) :
    ∃ (n : ℕ) (p : ℕ → Polynomial Ω), (∃ i ≤ n, p i ≠ 0) ∧
      ∑ i ∈ Finset.range (n + 1), aeval y (p i) * z ^ i = 0 := by
  have hyi : AlgebraicIndependent Ω (fun _ : Unit => y) :=
    (algebraicIndependent_unique_type_iff).2 hy
  have hz : IsAlgebraic (Algebra.adjoin Ω (Set.range fun _ : Unit => y)) z := by
    by_contra hz
    have h2 := (AlgebraicIndependent.option_iff (R := Ω) (x := fun _ : Unit => y) (a := z)).2
      ⟨hyi, hz⟩
    have h3 := h2.cardinalMk_le_trdeg
    have h1 := trdeg_le_one h
    have h4 := h3.trans h1
    simp at h4
  obtain ⟨q, hq0, hq⟩ := hz
  have hc : ∀ i, ∃ p : Polynomial Ω, aeval y p = (q.coeff i : F) := by
    intro i
    have hm : (q.coeff i : F) ∈ Algebra.adjoin Ω ({y} : Set F) :=
      Algebra.adjoin_mono (by rintro _ ⟨_, rfl⟩; rfl) (q.coeff i).2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hm
    obtain ⟨p, hp⟩ := hm
    exact ⟨p, hp⟩
  choose p hp using hc
  refine ⟨q.natDegree, p, ⟨q.natDegree, le_rfl, ?_⟩, ?_⟩
  · intro h0
    apply hq0
    have h1 : (q.leadingCoeff : F) = 0 := by rw [Polynomial.leadingCoeff, ← hp, h0, map_zero]
    exact leadingCoeff_eq_zero.1 (by exact_mod_cast h1)
  · rw [aeval_eq_sum_range] at hq
    rw [← hq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hp, Subalgebra.smul_def]
    rfl

end PadicSections.G.CurveTranscendenceDegree
