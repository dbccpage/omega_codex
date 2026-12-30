import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodTriples.MovingLemmas
import Gln.AnabelianGeometry.Foundations.Curves.GoodTriples.VaryingFirstEntry
import Gln.AnabelianGeometry.Foundations.Curves.GoodTriples.MovingAssembly
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionOfPlaces.CommonPoleBound

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem divisor_combination_absorb_second_entry {k F : Type} [Field k] [Field F] [Algebra k F] (a b c : ℤ)
    (D P G Q E : HDiv k F) :
    a • D + b • P - c • (Q + G) + b • (0 : HDiv k F) - c • E = a • D + b • P - c • (Q + (E + G)) := by
  simp only [smul_add, smul_zero, sub_zero]; abel

theorem second_slot_move_of (p l n : ℕ)
    (hJ0 : ∀ (k F : Type) [Field k] [Field F] [Algebra k F], IsOddCharFunctionField p k F → ExactFormBihomogeneousLocus k F p)
    (hW4 : GeneralReducedMember p) : SecondSlotMove p l n := by
  intro k F _ _ _ hS g hg P Q D G S hG0 hdeg hgood
  classical
  haveI : FiniteDimensional k (LSp G) := (hg.1 G).1
  have hp0 : 0 < p := hS.2.2.1.pos
  let N := Module.finrank k (LSp G)
  let b : Module.Basis (Fin N) k (LSp G) := Module.finBasis k (LSp G)
  let a : Fin N → F := fun i => (b i : F)
  have h1 : (1 : F) ∈ LSp G := PadicSections.K.RPlaceX_one_mem fun W => by simpa using hG0 W
  let s0 : Fin N → k := fun i => b.repr ⟨1, h1⟩ i
  have hs0 : LinearSystemMember a s0 = 1 := linearCombination_repr_one b h1
  obtain ⟨j0, hj0⟩ : ∃ j, s0 j ≠ 0 := by
    by_contra hc
    push_neg at hc
    have : LinearSystemMember a s0 = 0 := by simp [LinearSystemMember, hc]
    rw [hs0] at this; exact one_ne_zero this
  let I := (Finset.range n).filter (fun i => 0 < i ∧ ¬ l ∣ i)
  have key : ∀ i, i ∈ I → ∃ h : MvPolynomial (Fin 1 ⊕ Fin N) k,
      MvPolynomial.eval (Sum.elim (fun _ => (1 : k)) s0) h ≠ 0 ∧
      ∀ (x : Fin N → k) (E : HDiv k F), LinearSystemMember a x ≠ 0 → IsDivOf k F (LinearSystemMember a x) E →
        MvPolynomial.eval (Sum.elim (fun _ => (1 : k)) x) h ≠ 0 →
        ¬ HasExactFormDivisorGe (((p * i : ℕ) : ℤ) • D + ((p * i / n : ℕ) : ℤ) • P -
          ((p * i / n + 1 : ℕ) : ℤ) • (Q + (E + G))) := by
    intro i hi
    simp only [I, Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨HH, -, hE⟩ := hJ0 k F hS (((p * i : ℕ) : ℤ) • D + ((p * i / n : ℕ) : ℤ) • P -
      ((p * i / n + 1 : ℕ) : ℤ) • (Q + G)) (p * i / n) (mul_div_lt_of_pos_of_lt hp0 hi.1) 1 N (fun _ => (1 : F)) a
    have hb1 := linearCombination_const_one (k := k) (F := F)
    have h0 := hE (fun _ => 1) s0 0 0 (by rw [hb1]; exact one_ne_zero) (by rw [hs0]; exact one_ne_zero)
      (by rw [hb1]; exact isDivOf_one_zero₆ k F) (by rw [hs0]; exact isDivOf_one_zero₆ k F)
    have hg0 := hgood i hi.2.1 hi.1 hi.2.2
    have hnot : ¬ ∀ h ∈ HH, MvPolynomial.eval (Sum.elim (fun _ => (1 : k)) s0) h = 0 := by
      rw [← h0]; simpa using hg0
    push_neg at hnot
    obtain ⟨h, hh, hne⟩ := hnot
    refine ⟨h, hne, fun x E hx hxE hne' => ?_⟩
    have h2 := hE (fun _ => 1) x 0 E (by rw [hb1]; exact one_ne_zero) hx
      (by rw [hb1]; exact isDivOf_one_zero₆ k F) hxE
    rw [divisor_combination_absorb_second_entry] at h2
    rw [h2]
    exact fun hall => hne' (hall h hh)
  choose! hf hf0 hfE using key
  let Φ : MvPolynomial (Fin N) k := MvPolynomial.X j0 * ∏ i ∈ I,
    MvPolynomial.bind₁ (Sum.elim (fun j => MvPolynomial.C ((fun _ => (1 : k)) j)) MvPolynomial.X) (hf i)
  have hevΦ : ∀ x, MvPolynomial.eval x Φ = x j0 * ∏ i ∈ I,
      MvPolynomial.eval (Sum.elim (fun _ => (1 : k)) x) (hf i) := by
    intro x
    simp only [Φ, map_mul, map_prod, MvPolynomial.eval_X, eval_bind_sumElim_C_X]
  have hΦ : Φ ≠ 0 := by
    intro h0
    have := hevΦ s0
    rw [h0, map_zero] at this
    exact (mul_ne_zero hj0 (Finset.prod_ne_zero_iff.2 fun i hi => hf0 i hi)) this.symm
  obtain ⟨x, E, hx, hdiv, hred, hoff⟩ := hW4 k F hS g hg G hdeg N b Φ hΦ S
  rw [hevΦ] at hx
  have hxj : x j0 ≠ 0 := left_ne_zero_of_mul hx
  have hxp := right_ne_zero_of_mul hx
  have hne : LinearSystemMember a x ≠ 0 := basis_combination_ne_zero_of_coord_ne_zero b hxj
  have hdiv' : IsDivOf k F (LinearSystemMember a x) E := by rw [JLin_basis_eq_coe_sum]; exact hdiv
  refine ⟨E + G, ?_, hred, hoff, ?_⟩
  · rw [add_sub_cancel_right]; exact ⟨_, hne, hdiv'⟩
  · intro i hi0 hin hl
    have hiI : i ∈ I := by simp [I, hi0, hin, hl]
    exact hfE i hiI x E hne hdiv' (Finset.prod_ne_zero_iff.1 hxp i hiI)

end G
end PadicSections

end
