import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Forms.Theta.Zhang
open Algebra

variable {k K A B ι : Type} [Field k] [Field K] [Algebra k K] {L : IntermediateField k K}

theorem card_le_trdeg {L : Type} [Field L] [Algebra k L] [Algebra L K] [IsScalarTower k L K]
    {x : ι → K} (hx : AlgebraicIndependent k x) (h : ∀ i, IsAlgebraic L (x i)) :
    Cardinal.mk ι ≤ trdeg k L := by
  let y (i) : algebraicClosure L K := ⟨x i, mem_algebraicClosure_iff.2 (h i)⟩
  have hy : AlgebraicIndependent k y := by
    apply AlgebraicIndependent.of_comp ((algebraicClosure L K).val.restrictScalars k)
    exact hx
  have := hy.cardinalMk_le_trdeg
  rwa [← trdeg_add_eq k L, trdeg_eq_zero (R := L), add_zero] at this

theorem finTrdeg_of_isAlgebraic {E : IntermediateField k K} (hL : L.FG) (h : ∀ x ∈ E, IsAlgebraic L x) :
    FinTrdeg k E := by
  have := IntermediateField.essFiniteType_iff.2 hL
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k E
  rw [finTrdeg_iff_trdeg, ← hs.cardinalMk_eq_trdeg]
  exact (card_le_trdeg (hs.1.map' E.val.injective) fun x => h _ x.1.2).trans_lt (trdeg_lt_aleph0 k L)

theorem trdeg_add_one_le [CommRing A] [IsDomain A] [Algebra k A] [Field B] [Algebra k B] (π : A →ₐ[k] B)
    (hπ : Function.Surjective π) {a : A} (ha : a ≠ 0) (h : π a = 0) : trdeg k B + 1 ≤ trdeg k A := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' k B
  obtain ⟨x, rfl⟩ := hπ.comp_left x
  rw [← hx.cardinalMk_eq_trdeg, ← Cardinal.mk_option]
  refine (((hx.1.of_comp π).option_iff_transcendental a).2 fun H => ?_).cardinalMk_le_trdeg
  obtain ⟨⟨r, hr⟩, h0, b, hb⟩ := H.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero ha)
  obtain ⟨P, rfl⟩ := (adjoin_range_eq_range_aeval k x).le hr
  obtain rfl := hx.1.eq_zero_of_aeval_eq_zero P
    ((MvPolynomial.comp_aeval_apply _ π P).symm.trans ((congrArg π hb).trans (by simp [h])))
  exact h0 (Subtype.ext (by simp))

end MainClauses.AnabelianReciprocity.Forms.Theta.Zhang
