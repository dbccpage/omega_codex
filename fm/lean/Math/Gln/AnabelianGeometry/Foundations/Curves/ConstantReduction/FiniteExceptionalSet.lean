import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.NontrivialValuation
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.QuotientRepresentation

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem constantReduction_exists_finset_of_ne_zero {k L κ F : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Field κ]
    [IsAlgClosed κ] [Field F] [Algebra k κ] [Algebra κ F] [Algebra L F]
    (hL : B.IsFunField k L) (hF : B.IsFunField κ F) (htr : Algebra.trdeg k κ = 1)
    (hcomp : ∀ a, algebraMap L F (algebraMap k L a) = algebraMap κ F (algebraMap k κ a))
    (htop : Subfield.closure (Set.range (algebraMap L F) ∪ Set.range (algebraMap κ F)) = ⊤)
    (f : F) (hf : f ≠ 0) : ∃ S : Finset κ, 0 ∉ S ∧ ∀ w u rd rp, IsConstantReduction (k := k) (L := L) w u rd rp →
      (∀ a ∈ S, w.valuation a = 1) → u.valuation f = 1 := by
  set b := Module.Basis.ofVectorSpace k L
  obtain ⟨p, q, hpq⟩ := exists_eq_div_basis_combination hcomp htop b f
  set P := p.sum fun i a => algebraMap κ F a * algebraMap L F (b i) with hP
  set Q := q.sum fun i a => algebraMap κ F a * algebraMap L F (b i) with hQ
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hpq
    exact hf hpq
  have hQ0 : Q ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hpq
    exact hf hpq
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hP0 (by rw [hP, Finsupp.sum_zero_index])
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hQ0 (by rw [hQ, Finsupp.sum_zero_index])
  refine ⟨p.support.image p ∪ q.support.image q, ?_, ?_⟩
  · intro h0
    rcases Finset.mem_union.1 h0 with h0 | h0
    · obtain ⟨i, hi, he⟩ := Finset.mem_image.1 h0
      exact (Finsupp.mem_support_iff.1 hi) he
    · obtain ⟨i, hi, he⟩ := Finset.mem_image.1 h0
      exact (Finsupp.mem_support_iff.1 hi) he
  · intro w u rd rp h hS
    have hw := constantReductionRing_ne_top hL hF htr hcomp h
    obtain ⟨hu, hloc, hLr, -⟩ := h
    have h1 := sum_const_mul_mem_and_valuation_eq_one w u rd hw htr hu hloc hLr hcomp b p.support p
      (Finsupp.support_nonempty_iff.2 hp0)
      (fun i hi => hS _ (Finset.mem_union_left _ (Finset.mem_image_of_mem p hi)))
    have h2 := sum_const_mul_mem_and_valuation_eq_one w u rd hw htr hu hloc hLr hcomp b q.support q
      (Finsupp.support_nonempty_iff.2 hq0)
      (fun i hi => hS _ (Finset.mem_union_right _ (Finset.mem_image_of_mem q hi)))
    rw [hpq, map_div₀]
    rw [show P = ∑ i ∈ p.support, algebraMap κ F (p i) * algebraMap L F (b i) from rfl,
      show Q = ∑ i ∈ q.support, algebraMap κ F (q i) * algebraMap L F (b i) from rfl, h1.2, h2.2,
      div_one]

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
