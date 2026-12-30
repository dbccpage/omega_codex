import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.ReducedPlaceRing

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {k L κ F : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Field κ] [IsAlgClosed κ]
  [Field F] [Algebra k κ] [Algebra κ F] [Algebra L F]

theorem reducedPlace_ne_top (hF : B.IsFunField κ F) (hL : B.IsFunField k L) (htr : Algebra.trdeg k κ = 1)
    (hcomp : ∀ a, algebraMap L F (algebraMap k L a) = algebraMap κ F (algebraMap k κ a))
    (w : ValuationSubring κ) (hw : w ≠ ⊤) (hk : ∀ c : k, algebraMap k κ c ∈ w) (x : B.HPlace κ F) :
    reducedPlaceSubring (L := L) hF w x ≠ ⊤ := by
  intro htop
  have hall : ∀ f : L, algebraMap L F f ∈ x.1 ∧ vl x (algebraMap L F f) ∈ w := by
    intro f
    have : f ∈ (⊤ : ValuationSubring L) := trivial
    rw [← htop] at this
    exact this
  obtain ⟨t, htt, -⟩ := hL.2.1
  obtain ⟨c, hc⟩ := exists_valuation_sub_const_lt_one_of_trdeg_one w hw hk htr _ (hall t).2
  have hs0 : t - algebraMap k L c ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    exact htt (h ▸ isAlgebraic_algebraMap c)
  have hvs : vl x (algebraMap L F (t - algebraMap k L c)) = vl x (algebraMap L F t) - algebraMap k κ c := by
    apply vl_eq_of_isFunField_of_valuation_lt_one hF
    rw [show algebraMap L F (t - algebraMap k L c) - algebraMap κ F (vl x (algebraMap L F t) - algebraMap k κ c)
        = algebraMap L F t - algebraMap κ F (vl x (algebraMap L F t)) by rw [map_sub, map_sub, hcomp]; ring]
    exact valuation_sub_vl_lt_one hF x _ (hall t).1
  set s := t - algebraMap k L c with hsdef
  have hm : vl x (algebraMap L F s) * vl x (algebraMap L F s⁻¹) = 1 := by
    rw [← vl_mul_of_isFunField hF x _ _ (hall s).1 (hall s⁻¹).1, ← map_mul, mul_inv_cancel₀ hs0, map_one,
      ← map_one (algebraMap κ F), ConstantResidueValue.placeValue_algebraMap₅]
  have h1 : w.valuation (vl x (algebraMap L F s)) < 1 := by rw [hvs]; exact hc
  have h2 : w.valuation (vl x (algebraMap L F s⁻¹)) ≤ 1 := (w.valuation_le_one_iff _).2 (hall _).2
  have h3 := congrArg w.valuation hm
  rw [map_mul, map_one] at h3
  have : w.valuation (vl x (algebraMap L F s)) * w.valuation (vl x (algebraMap L F s⁻¹)) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' h2) h1
  rw [h3] at this
  exact lt_irrefl _ this

def reducedPlace (hF : B.IsFunField κ F) (hL : B.IsFunField k L) (htr : Algebra.trdeg k κ = 1)
    (hcomp : ∀ a, algebraMap L F (algebraMap k L a) = algebraMap κ F (algebraMap k κ a))
    (w : ValuationSubring κ) (hw : w ≠ ⊤) (hk : ∀ c : k, algebraMap k κ c ∈ w) (x : B.HPlace κ F) :
    B.HPlace k L :=
  ⟨reducedPlaceSubring hF w x, fun c => by
    show algebraMap L F (algebraMap k L c) ∈ x.1 ∧ vl x (algebraMap L F (algebraMap k L c)) ∈ w
    rw [hcomp, ConstantResidueValue.placeValue_algebraMap₅]
    exact ⟨x.2.1 _, hk c⟩, reducedPlace_ne_top hF hL htr hcomp w hw hk x⟩

theorem reducedPlace_mem (hF : B.IsFunField κ F) (hL : B.IsFunField k L) (htr : Algebra.trdeg k κ = 1)
    (hcomp : ∀ a, algebraMap L F (algebraMap k L a) = algebraMap κ F (algebraMap k κ a))
    (w : ValuationSubring κ) (hw : w ≠ ⊤) (hk : ∀ c : k, algebraMap k κ c ∈ w) (x : B.HPlace κ F)
    (f : L) : f ∈ (reducedPlace hF hL htr hcomp w hw hk x).1 ↔
      algebraMap L F f ∈ x.1 ∧ vl x (algebraMap L F f) ∈ w := Iff.rfl

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
