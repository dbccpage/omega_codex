import Gln.AnabelianGeometry.Foundations.MagnusRankThree.AdaptedNormalWords.Surjectivity
import Gln.AnabelianGeometry.Foundations.MagnusExpansion.NormalWordBasis

namespace PadicSections
namespace MagnusRankThree

open MagnusFiltration Classical

theorem wordCoeff_wordCombToFreeAlgebra {X : Type} (f : IntWordComb X) (e : List X) : wordCoeff (wordCombToFreeAlgebra f) e = f e := by
  rw [wordCombToFreeAlgebra, Finsupp.sum, WordCoefficientFiltration.wordCoeff_sum₃]
  simp_rw [WordCoefficientFiltration.wordCoeff_smul₄, WordCoefficientFiltration.wordCoeff_freeAlgebraWord, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.mp h).symm

theorem fin_eq_of_dvd_sub {m : ℕ} (a b : Fin m) (h : (m : ℤ) ∣ (a : ℤ) - (b : ℤ)) : a = b := by
  have := Int.eq_zero_of_abs_lt_dvd h (abs_sub_lt_iff.mpr ⟨by omega, by omega⟩)
  exact Fin.ext (by omega)

section
variable (p : ℕ) [Fact p.Prime] (g : ℕ) (hg : 1 ≤ g) (w n : ℕ)

noncomputable def ShortNormalWords : Finset (List (SL g)) :=
  (List.finite_length_lt (SL g) n).toFinset.filter (fun l => SNormal hg l ∧ w * l.length < n)

abbrev NormalWordCoeffs : Type := (l : ShortNormalWords g hg w n) → Fin (p ^ (n - w * l.1.length))

noncomputable def NormalCoeffLift (t : NormalWordCoeffs p g hg w n) : IntWordComb (SL g) :=
  ∑ l : ShortNormalWords g hg w n, Finsupp.single l.1 ((t l : ℕ) : ℤ)

theorem mem_shortNormalWords_iff (hw : 1 ≤ w) (l : List (SL g)) :
    l ∈ ShortNormalWords g hg w n ↔ SNormal hg l ∧ w * l.length < n := by
  rw [ShortNormalWords, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  constructor
  · exact fun h => h.2
  · intro h; refine ⟨?_, h⟩
    have := Nat.le_mul_of_pos_left l.length (show 0 < w by omega); omega

theorem normalCoeffLift_apply (t : NormalWordCoeffs p g hg w n) (l : List (SL g)) :
    NormalCoeffLift p g hg w n t l =
      if h : l ∈ ShortNormalWords g hg w n then ((t ⟨l, h⟩ : ℕ) : ℤ) else 0 := by
  rw [NormalCoeffLift, Finsupp.finsetSum_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨l, h⟩]
    · simp
    · intro b _ hb
      rw [Finsupp.single_apply, if_neg]
      intro h'; exact hb (Subtype.ext h')
    · simp
  · refine Finset.sum_eq_zero fun b _ => ?_
    rw [Finsupp.single_apply, if_neg]
    rintro rfl; exact h b.2


theorem mk_normalCoeffLift_injective (hp : 5 ≤ p) (hw : 1 ≤ w) :
    Function.Injective (fun t : NormalWordCoeffs p g hg w n => SurfaceWordRing.mk p g w n (wordCombToFreeAlgebra (NormalCoeffLift p g hg w n t))) := by
  intro t t' h
  simp only at h
  have h0 : SurfaceWordRing.mk p g w n (wordCombToFreeAlgebra (NormalCoeffLift p g hg w n t - NormalCoeffLift p g hg w n t')) = 0 := by
    rw [wordCombToFreeAlgebra_sub, map_sub, h, sub_self]
  have hN := (s2Norm p hp g hg w n hw).2 _ (by
    intro e he
    rw [wordCoeff_wordCombToFreeAlgebra, Finsupp.sub_apply, normalCoeffLift_apply, normalCoeffLift_apply, dif_neg, dif_neg,
      sub_zero] <;> exact fun h => he ((mem_shortNormalWords_iff g hg w n hw e).mp h).1) h0
  funext l
  apply fin_eq_of_dvd_sub
  have := hN l.1
  rw [wordCoeff_wordCombToFreeAlgebra, Finsupp.sub_apply, normalCoeffLift_apply, normalCoeffLift_apply, dif_pos l.2,
    dif_pos l.2] at this
  push_cast
  exact this

noncomputable def NormalCoeffReduction (s : IntWordComb (SL g)) : NormalWordCoeffs p g hg w n := fun l =>
  ⟨(s l.1 % ((p ^ (n - w * l.1.length) : ℕ) : ℤ)).toNat, by
    have hpos : (0 : ℤ) < ((p ^ (n - w * l.1.length) : ℕ) : ℤ) := by
      exact_mod_cast pow_pos (Fact.out : p.Prime).pos _
    have h1 := Int.emod_lt_of_pos (s l.1) hpos
    have h2 := Int.emod_nonneg (s l.1) hpos.ne'
    omega⟩

theorem normalCoeffLift_reduction_sub_mem (hw : 1 ≤ w) (s : IntWordComb (SL g)) (hs : ∀ l ∈ s.support, SNormal hg l) :
    NormalCoeffLift p g hg w n (NormalCoeffReduction p g hg w n s) - s ∈ WordWeightFiltration p (fun _ : SL g => w) n := by
  intro l
  have hw' : listWeight (fun _ : SL g => w) l = w * l.length := by simp [listWeight, mul_comm]
  rw [hw', Finsupp.sub_apply, normalCoeffLift_apply]
  split_ifs with h
  · have hpos : (0 : ℤ) < ((p ^ (n - w * l.length) : ℕ) : ℤ) := by
      exact_mod_cast pow_pos (Fact.out : p.Prime).pos _
    simp only [NormalCoeffReduction]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')]
    refine ⟨-(s l / ((p ^ (n - w * l.length) : ℕ) : ℤ)), ?_⟩
    rw [Int.emod_def]; push_cast; ring
  · rw [zero_sub, dvd_neg]
    by_cases hl : n ≤ w * l.length
    · rw [show n - w * l.length = 0 by omega, pow_zero]; exact one_dvd _
    · have : s l = 0 := by
        by_contra h'
        exact h ((mem_shortNormalWords_iff g hg w n hw l).mpr ⟨hs l (Finsupp.mem_support_iff.mpr h'), by omega⟩)
      rw [this]; exact dvd_zero _
end

end MagnusRankThree
end PadicSections
