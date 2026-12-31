import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.NegativeDegree

universe u

namespace PadicSections
namespace Y

open PadicSections.B

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem deg_eq_zero_of_isDivOf₅ {g : ℤ} (hG : IsGenus k F g) {f : F} (hf0 : f ≠ 0) {P : HDiv k F}
    (hP : IsDivOf k F f P) : P.deg = 0 := by
  have h1 : InL (-P) f := fun V t ht => by rw [hP V t ht, Finsupp.neg_apply, neg_neg]
  have h2 : InL P f⁻¹ := fun V t ht => by rw [map_inv₀, hP V t ht, zpow_neg]
  rcases lt_trichotomy P.deg 0 with h | h | h
  · exact (not_mem_riemannRochSpace_of_deg_neg hG (by omega) (inv_ne_zero hf0) h2).elim
  · exact h
  · exact (not_mem_riemannRochSpace_of_deg_neg hG (by rw [divisor_deg_neg]; omega) hf0 h1).elim

theorem M_L0 {g : ℤ} (hG : IsGenus k F g) (hdeg : ∀ P : HPlace k F, 1 ≤ (P.deg : ℤ))
    {E : HDiv k F} (hE : E.deg = 0) (hnp : E ∉ Prin k F) : Module.finrank k (LSp E) = 0 := by
  classical
  have := (hG.1 E).1
  by_contra h0
  have : Nontrivial (LSp E) := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero h0)
  obtain ⟨x, hx⟩ := exists_ne (0 : LSp E)
  have hf0 : (x : F) ≠ 0 := fun h => hx (Subtype.ext h)
  have hf := Loc_inL x.2
  apply hnp
  have hdiv : IsDivOf k F (x : F) (-E) := by
    intro V t ht
    rw [Finsupp.neg_apply]
    refine le_antisymm (hf V t ht) ?_
    by_contra hlt
    push Not at hlt
    have ht0 : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
    apply not_mem_riemannRochSpace_of_deg_neg hG (E := E - Finsupp.single V 1) ?_ hf0 ?_
    · rw [divisor_deg_sub, Loc_deg_single, hE]
      have := hdeg V
      omega
    · intro W s hs
      by_cases hW : W = V
      · subst hW
        have hst : W.1.valuation s = W.1.valuation t :=
          le_antisymm (ht.2 s hs.1) (hs.2 t ht.1)
        rw [hst, Finsupp.sub_apply, Finsupp.single_eq_same]
        have hlt' : W.1.valuation ((x : F) * t ^ (E W)) < 1 := by
          rw [map_mul, map_zpow₀]
          calc W.1.valuation (x : F) * W.1.valuation t ^ (E W)
              < W.1.valuation t ^ (-(E W)) * W.1.valuation t ^ (E W) :=
                mul_lt_mul_of_pos_right hlt (zero_lt_iff.2 (zpow_ne_zero _ ht0))
            _ = 1 := by rw [← zpow_add₀ ht0, neg_add_cancel, zpow_zero]
        have hu := ht.2 _ hlt'
        rw [map_mul, map_zpow₀] at hu
        calc W.1.valuation (x : F)
            = W.1.valuation (x : F) * W.1.valuation t ^ (E W) * W.1.valuation t ^ (-(E W)) := by
              rw [mul_assoc, ← zpow_add₀ ht0, add_neg_cancel, zpow_zero, mul_one]
          _ ≤ W.1.valuation t * W.1.valuation t ^ (-(E W)) := by gcongr
          _ = W.1.valuation t ^ (-(E W - 1)) := by
              rw [← zpow_one_add₀ ht0]; congr 1; ring
      · have e : (E - Finsupp.single V 1 : HDiv k F) W = E W := by
          simp [Finsupp.sub_apply, Ne.symm hW]
        rw [e]
        exact hf W s hs
  exact (Prin k F).neg_mem_iff.1 ⟨(x : F), hf0, hdiv⟩

end Y
end PadicSections
