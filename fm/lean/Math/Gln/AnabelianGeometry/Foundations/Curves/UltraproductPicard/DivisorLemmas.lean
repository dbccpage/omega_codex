import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections
namespace G
namespace DivisorDegreeElementary

open B

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem inRiemannRoch_of_mem {D : HDiv K F} {f : F} (h : f ∈ LSp D) : InL D f := by
  let M : Submodule K F :=
    { carrier := {f | InL D f}
      zero_mem' := by
        show InL D 0
        intro V t _
        simp
      add_mem' := by
        intro a b ha hb
        show InL D (a + b)
        intro V t ht
        exact (V.1.valuation.map_add a b).trans (max_le (ha V t ht) (hb V t ht))
      smul_mem' := by
        intro c a ha
        show InL D (c • a)
        intro V t ht
        rw [Algebra.smul_def, map_mul]
        have hc : V.1.valuation (algebraMap K F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
        exact (mul_le_of_le_one_left' hc).trans (ha V t ht) }
  have hle : LSp D ≤ M := Submodule.span_le.2 (fun x hx => hx)
  exact hle h

theorem unif_pos {V : HPlace K F} {t : F} (ht : IsUnif V t) : 0 < V.1.valuation t :=
  zero_lt_iff.2 (Voc_unif_ne_zero V ht)

theorem isDivOf_of_inRiemannRoch {f : F} {D : HDiv K F} (hf : f ≠ 0) (h1 : InL (-D) f) (h2 : InL D f⁻¹) :
    IsDivOf K F f D := by
  intro V t ht
  have a := h1 V t ht
  have b := h2 V t ht
  rw [Finsupp.neg_apply, neg_neg] at a
  rw [map_inv₀, zpow_neg] at b
  have h0 : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  have hf0 : V.1.valuation f ≠ 0 := (Valuation.ne_zero_iff _).2 hf
  refine le_antisymm a ?_
  exact (inv_le_inv₀ (zero_lt_iff.2 hf0) (zero_lt_iff.2 (zpow_ne_zero _ h0))).1 b

theorem inRiemannRoch_of_isDivOf {f : F} {D : HDiv K F} (h : IsDivOf K F f D) : InL (-D) f ∧ InL D f⁻¹ := by
  refine ⟨fun V t ht => ?_, fun V t ht => ?_⟩
  · rw [Finsupp.neg_apply, neg_neg, h V t ht]
  · rw [map_inv₀, h V t ht, zpow_neg]

theorem add_effective_of_inRiemannRoch {f : F} {D E : HDiv K F} (h1 : InL D f) (h2 : IsDivOf K F f E)
    (hV : ∀ V : HPlace K F, ∃ t : F, IsUnif V t) (V : HPlace K F) : 0 ≤ (D + E) V := by
  obtain ⟨t, ht⟩ := hV V
  have a := h1 V t ht
  rw [h2 V t ht, zpow_le_zpow_iff_right_of_lt_one₀ (unif_pos ht) ht.1] at a
  rw [Finsupp.add_apply]
  omega

theorem deg_eq_sum (h : ∀ V : HPlace K F, V.deg = 1) (D : HDiv K F) :
    HDiv.deg D = D.sum (fun _ n => n) := by
  simp only [HDiv.deg, h, Nat.cast_one, mul_one]

open Classical in
theorem eff_decomp : ∀ (m : ℕ) (E : HDiv K F), (∀ V, 0 ≤ E V) → E.sum (fun _ n => n) = m →
    ∃ Q : Fin m → HPlace K F, E = ∑ j, Finsupp.single (Q j) 1 := by
  intro m
  induction m with
  | zero =>
    intro E hE hs
    refine ⟨Fin.elim0, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    ext V
    by_contra hV
    have hmem : V ∈ E.support := Finsupp.mem_support_iff.2 hV
    rw [Finsupp.sum] at hs
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hE x)).1 (by exact_mod_cast hs) V hmem
    exact hV this
  | succ m ih =>
    intro E hE hs
    have hne : E ≠ 0 := by
      rintro rfl
      simp at hs
      omega
    obtain ⟨V, hV⟩ : ∃ V, E V ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hne (Finsupp.ext hc)
    have hV1 : 1 ≤ E V := by
      have := hE V
      omega
    have hE' : ∀ W, 0 ≤ (E - Finsupp.single V 1 : HDiv K F) W := by
      intro W
      rw [Finsupp.sub_apply]
      by_cases hW : V = W
      · subst hW
        rw [Finsupp.single_eq_same]
        omega
      · rw [Finsupp.single_apply, if_neg hW]
        have := hE W
        omega
    have hs' : (E - Finsupp.single V 1 : HDiv K F).sum (fun _ n => n) = (m : ℤ) := by
      rw [Finsupp.sum_sub_index (fun _ _ _ => rfl), Finsupp.sum_single_index rfl, hs]
      push_cast
      ring
    obtain ⟨Q, hQ⟩ := ih _ hE' hs'
    refine ⟨Fin.cons V Q, ?_⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [← hQ]
    abel

end DivisorDegreeElementary
end G
end PadicSections
