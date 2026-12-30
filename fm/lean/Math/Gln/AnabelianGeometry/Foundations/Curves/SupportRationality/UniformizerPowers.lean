import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties.RiemannRochSpaceMembership₂

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem mem_riemannRochSpace_iff_inL₅ {D : B.HDiv Ω F} {f : F} : f ∈ B.LSp D ↔ B.InL D f := by
  constructor
  · intro hf
    induction hf using Submodule.span_induction with
    | mem x h => exact h
    | zero =>
      intro V t ht
      rw [map_zero]
      exact zero_le
    | add x y _ _ hx hy =>
      intro V t ht
      exact (Valuation.map_add _ _ _).trans (max_le (hx V t ht) (hy V t ht))
    | smul a x _ hx =>
      intro V t ht
      rw [Algebra.smul_def, map_mul]
      have h1 : V.1.valuation (algebraMap Ω F a) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 a)
      exact (mul_le_of_le_one_left' h1).trans (hx V t ht)
  · intro h
    exact Submodule.subset_span h

theorem valuation_pos_of_isUnif₈ {V : B.HPlace Ω F} {t : F} (ht : B.IsUnif V t) : 0 < V.1.valuation t :=
  zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)

theorem inL_mul_iff_inL_add_of_isDivOf {D Df : B.HDiv Ω F} {f : F} (hD : B.IsDivOf Ω F f Df) (h : F) :
    B.InL D (f * h) ↔ B.InL (D + Df) h := by
  unfold B.InL
  refine forall_congr' fun V => forall_congr' fun t => forall_congr' fun ht => ?_
  have h0 := valuation_pos_of_isUnif₈ ht
  have hne := B.Voc_unif_ne_zero V ht
  rw [map_mul, hD V t ht, Finsupp.add_apply, neg_add, zpow_add₀ hne, zpow_neg (V.1.valuation t) (Df V),
    le_mul_inv_iff₀ (zpow_pos h0 _), mul_comm]

theorem valuation_zpow_le_zpow_iff_of_isUnif₃ {V : B.HPlace Ω F} {t : F} (ht : B.IsUnif V t) {m n : ℤ} :
    V.1.valuation t ^ m ≤ V.1.valuation t ^ n ↔ n ≤ m :=
  zpow_le_zpow_iff_right_of_lt_one₀ (valuation_pos_of_isUnif₈ ht) ht.1

end PadicSections.G.ThetaVarieties.RiemannRochSpaceMembership₂
