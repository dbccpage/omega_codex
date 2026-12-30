import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Main03
import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.ValueMultiplicative
import Gln.AnabelianGeometry.Foundations.Valuations.Places.TrivialOnAlgebraic
import Gln.AnabelianGeometry.Foundations.FunctionFields.QuotientCurve.PlaceSeparation

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

def genericPointReducesToPlace : Prop := ForAllConstantFieldExtensions fun k L κ F _ _ _ _ _ _ _ _ => ∀ (P : B.HPlace κ F) (Q : B.HPlace k L),
  (∀ f : L, algebraMap L F f ∈ P.1) → ∃ (w : ValuationSubring κ) (u : ValuationSubring F)
    (rd : u →+* L) (rp : B.HPlace κ F → B.HPlace k L), IsConstantReduction (k := k) (L := L) w u rd rp ∧ rp P = Q

section
variable {κ F : Type} [Field κ] [IsAlgClosed κ] [Field F] [Algebra κ F]

theorem placeValue_add (hF : B.IsFunField κ F) (P : B.HPlace κ F) (f g : F) (hf : f ∈ P.1)
    (hg : g ∈ P.1) : vl P (f + g) = vl P f + vl P g := by
  apply vl_eq_of_isFunField_of_valuation_lt_one hF
  have h1 := valuation_sub_vl_lt_one hF P f hf
  have h2 := valuation_sub_vl_lt_one hF P g hg
  have e : f + g - algebraMap κ F (vl P f + vl P g) =
      (f - algebraMap κ F (vl P f)) + (g - algebraMap κ F (vl P g)) := by rw [map_add]; ring
  rw [e]
  exact (Valuation.map_add _ _ _).trans_lt (max_lt h1 h2)

def placeResidueOnSubfield {L : Type} [Field L] [Algebra L F] (hF : B.IsFunField κ F) (P : B.HPlace κ F)
    (hoff : ∀ f : L, algebraMap L F f ∈ P.1) : L →+* κ where
  toFun f := vl P (algebraMap L F f)
  map_one' := by rw [map_one]; exact vl_eq_of_isFunField_of_valuation_lt_one hF P 1 1 (by simp)
  map_mul' a b := by rw [map_mul]; exact vl_mul_of_isFunField hF P _ _ (hoff a) (hoff b)
  map_zero' := by rw [map_zero]; exact vl_eq_of_isFunField_of_valuation_lt_one hF P 0 0 (by simp)
  map_add' a b := by rw [map_add]; exact placeValue_add hF P _ _ (hoff a) (hoff b)

end

theorem genericPointReducesToPlace_holds : genericPointReducesToPlace := by
  intro k L κ F _ _ _ _ _ _ _ _ _ _ hL hF htr hcomp htop hex P Q hoff
  obtain ⟨-, huL, hdL, -, -, -, -⟩ := PadicSections.V.CBaseT_base k L hL
  obtain ⟨w, hw⟩ := PadicSections.G.ValuationExtensionAlgebraic.ext_val (placeResidueOnSubfield hF P hoff) Q.1
  have hwt : w ≠ ⊤ := by
    intro htop'
    obtain ⟨z, hz⟩ : ∃ z : L, z ∉ Q.1 := by
      by_contra hno
      push Not at hno
      exact Q.2.2 (eq_top_iff.2 fun z _ => hno z)
    exact hz ((hw z).1 (htop' ▸ trivial))
  have hk : ∀ c : k, algebraMap k κ c ∈ w := by
    intro c
    have h1 := (hw (algebraMap k L c)).2 (Q.2.1 c)
    have h2 : placeResidueOnSubfield hF P hoff (algebraMap k L c) = algebraMap k κ c := by
      show vl P (algebraMap L F (algebraMap k L c)) = algebraMap k κ c
      rw [hcomp]
      exact vl_eq_of_isFunField_of_valuation_lt_one hF P _ _ (by simp)
    rwa [h2] at h1
  obtain ⟨u, rd, rp, hRd⟩ := (constantReduction_holds k L κ F hL hF htr hcomp htop hex).1 w hwt hk
  refine ⟨w, u, rd, rp, hRd, ?_⟩
  apply PadicSections.H.YFixQuotA3.eq_of_le huL hdL
  intro f hf
  obtain ⟨-, -, -, -, h5, -, -⟩ := hRd
  exact (hw f).1 (h5 P f hf).2

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
