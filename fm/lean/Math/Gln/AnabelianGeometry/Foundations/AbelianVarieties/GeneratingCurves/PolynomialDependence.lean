import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.AlgebraicDependence
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.UnitOfPlace

noncomputable section

open Classical Polynomial

namespace PadicSections.G.AlgebraicOverParameter

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem alg_t (hF : PadicSections.B.IsFunField Ω F) {t : F} (ht : Transcendental Ω t) (z : F) :
    IsAlgebraic (IntermediateField.adjoin Ω {t}) z := by
  obtain ⟨n, p, ⟨i0, hi0, hp0⟩, hsum⟩ := PadicSections.G.CurveTranscendenceDegree.dep hF ht z
  set q : F[X] := ∑ i ∈ Finset.range (n + 1), C (aeval t (p i)) * X ^ i with hq
  have hcoeff : ∀ j, q.coeff j = if j ∈ Finset.range (n + 1) then aeval t (p j) else 0 := by
    intro j
    rw [hq, finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  have hm : ∀ r : Polynomial Ω, aeval t r ∈ IntermediateField.adjoin Ω {t} := fun r => by
    induction r using Polynomial.induction_on with
    | C a => rw [aeval_C]; exact IntermediateField.algebraMap_mem _ a
    | add f g hf hg => rw [map_add]; exact add_mem hf hg
    | monomial n a h =>
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
      exact mul_mem h (IntermediateField.subset_adjoin _ _ rfl)
  refine PadicSections.G.ThetaVarieties.isAlgebraic_of_coeff_mem_of_aeval_eq_zero (IntermediateField.adjoin Ω {t}) (p := q) (fun j => ?_) ?_ ?_
  · rw [hcoeff]
    split_ifs
    · exact hm (p j)
    · exact IntermediateField.zero_mem _
  · intro h0
    have h1 := congrArg (fun r : F[X] => r.coeff i0) h0
    simp only [hcoeff, coeff_zero, Finset.mem_range.2 (Nat.lt_succ_of_le hi0), if_true] at h1
    exact ht ⟨p i0, hp0, h1⟩
  · rw [hq, map_sum]
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, aeval_C, map_pow, aeval_X]
    rfl


theorem fin_t (hF : PadicSections.B.IsFunField Ω F) {t : F} (ht : Transcendental Ω t) :
    FiniteDimensional (IntermediateField.adjoin Ω {t}) F := by
  set A := IntermediateField.adjoin Ω {t}
  obtain ⟨S, hS⟩ := hF.1
  have hfd : FiniteDimensional A (IntermediateField.adjoin A (S : Set F)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (alg_t hF ht x).isIntegral
  have e : IntermediateField.adjoin A (S : Set F) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have h1 : y ∈ IntermediateField.adjoin Ω (S : Set F) := by rw [hS]; trivial
    have h2 : IntermediateField.adjoin Ω (S : Set F) ≤
        (IntermediateField.adjoin A (S : Set F)).restrictScalars Ω :=
      IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin A _)
    exact h2 h1
  rw [e] at hfd
  exact (IntermediateField.topEquiv (F := A) (E := F)).toLinearEquiv.finiteDimensional

theorem dep_t (hF : PadicSections.B.IsFunField Ω F) {t : F} (ht : Transcendental Ω t) :
    ∃ N : ℕ, ∀ (ι : Type) [Fintype ι] (x : ι → F), N < Fintype.card ι →
      ∃ p : ι → Polynomial Ω, (∃ i, aeval t (p i) ≠ 0) ∧ ∑ i, aeval t (p i) * x i = 0 := by
  set A := IntermediateField.adjoin Ω {t}
  have := fin_t hF ht
  refine ⟨Module.finrank A F, fun ι _ x hcard => ?_⟩
  have hnli : ¬ LinearIndependent A x := fun h => absurd h.fintype_card_le_finrank (not_le.2 hcard)
  obtain ⟨g, hg, i0, hi0⟩ := Fintype.not_linearIndependent_iff.1 hnli
  have hrs : ∀ i, ∃ r s : Polynomial Ω, ((g i : A) : F) = aeval t r / aeval t s ∧ aeval t s ≠ 0 := by
    intro i
    by_cases h0 : g i = 0
    · exact ⟨0, 1, by simp [h0], by simp⟩
    · obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff Ω _).1 (g i).2
      refine ⟨r, s, hrs, fun hs => h0 ?_⟩
      apply Subtype.ext
      rw [hrs, hs, div_zero]; rfl
  choose r s hr hs0 using hrs
  set D : F := ∏ j, aeval t (s j) with hD
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hs0 j
  have key : ∀ i, aeval t (r i * ∏ j ∈ Finset.univ.erase i, s j) = ((g i : A) : F) * D := by
    intro i
    rw [map_mul, map_prod, hD, ← Finset.mul_prod_erase Finset.univ (fun j => aeval t (s j))
      (Finset.mem_univ i), hr i, div_mul_eq_mul_div, eq_div_iff (hs0 i)]
    ring
  refine ⟨fun i => r i * ∏ j ∈ Finset.univ.erase i, s j, ⟨i0, ?_⟩, ?_⟩
  · rw [key]
    refine mul_ne_zero ?_ hD0
    intro h; exact hi0 (Subtype.ext h)
  · simp only [key]
    have : ∑ i, ((g i : A) : F) * D * x i = D * ∑ i, g i • x i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def]
      simp only [IntermediateField.algebraMap_apply]
      ring
    rw [this, hg, mul_zero]

end PadicSections.G.AlgebraicOverParameter
