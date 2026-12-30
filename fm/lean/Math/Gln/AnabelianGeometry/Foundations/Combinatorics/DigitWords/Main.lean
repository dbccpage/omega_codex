import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitWords.Statements
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitWords.BlockContradiction
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitWords.CarrySequence
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitWords.ListBlocks

namespace PadicSections
namespace G
namespace Hzk

theorem K4_holds : K4 := by
  intro I _ q hq Sl hSl hsp s l hl
  have key : ∀ r, ∃ d ∈ Sl, ∃ d' ∈ Sl, ∃ M : ℕ,
      (∑ i, l r i * (d i : ℤ)) ≠ ∑ i, l r i * (d' i : ℤ) ∧
      ((q : ℤ) - 1) * (∑ i, |l r i|) + |∑ i, l r i * (d i : ℤ)| < (q : ℤ) ^ M := by
    intro r
    obtain ⟨d, hd, d', hd', hne⟩ := exists_linear_form_ne_of_span_sub_eq_top Sl hsp (l r) (hl r)
    obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt
      (((q : ℤ) - 1) * (∑ i, |l r i|) + |∑ i, l r i * (d i : ℤ)|) (by omega : (1 : ℤ) < q)
    exact ⟨d, hd, d', hd', M, hne, hM⟩
  choose D hD D' hD' MM hne hMM using key
  let blk : Fin s → List (I → ℕ) := fun r =>
    List.replicate (MM r) (D r) ++ D' r :: List.replicate (MM r) (D r)
  refine ⟨(List.finRange s).flatMap blk, ?_, ?_⟩
  · intro d hd
    rw [List.mem_flatMap] at hd
    obtain ⟨r, _, hr⟩ := hd
    simp only [blk, List.mem_append, List.mem_cons, List.mem_replicate] at hr
    rcases hr with h | h | h
    · exact h.2 ▸ hD r
    · exact h ▸ hD' r
    · exact h.2 ▸ hD r
  · intro w hw hinf r hdiv
    have hinf2 : blk r <:+: w := (isInfix_of_mem_list_blocks blk _ r (List.mem_finRange r)).trans hinf
    obtain ⟨s1, t1, hst⟩ := hinf2
    simp only [blk] at hst
    obtain ⟨b1, b2, b3⟩ := getD_append_replicate_cons_replicate (MM r) (D r) (D' r) 0 s1 t1
    rw [hst] at b1 b2 b3
    have hlenw : w.length = s1.length + (2 * MM r + 1) + t1.length := by
      rw [← hst]; simp; omega
    let a : ℕ → ℤ := fun j => ∑ i, l r i * ((w.getD j 0) i : ℤ)
    have hsum : ∑ i, l r i * digitWordIntValue q w i = ∑ j ∈ Finset.range w.length, a j * (q : ℤ) ^ j := by
      unfold digitWordIntValue
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range (fun j => a j * (q : ℤ) ^ j)]
      apply Finset.sum_congr rfl
      intro pos _
      simp only [a, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [List.getD_eq_getElem (hn := pos.2), List.get_eq_getElem]
      ring
    rw [hsum] at hdiv
    have ha : ∀ j, |a j| ≤ (∑ i, |l r i|) * ((q : ℤ) - 1) := fun j =>
      abs_linear_form_le_of_digit_lt q (l r) _ (getD_apply_lt_of_digit_lt q (by omega) Sl hSl w hw j)
    obtain ⟨e, he, hrec⟩ := exists_bounded_carry_seq_of_dvd_digit_sum (q : ℤ) (by exact_mod_cast hq) w.length (by omega) a _ ha hdiv
    exact false_of_carryRecurrence_block (q : ℤ) (∑ i, l r i * (D r i : ℤ)) (∑ i, l r i * (D' r i : ℤ))
      (∑ i, |l r i|) e a w.length s1.length (MM r) (by exact_mod_cast hq) (hne r) he hrec
      (hMM r) (by omega)
      (fun j hj => by simp only [a, b1 j hj])
      (by simp only [a, b2])
      (fun j hj => by simp only [a, b3 j hj])

end Hzk
end G
end PadicSections
