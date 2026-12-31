import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.Statements
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.DivisorStatements
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceLemmas.ValueNonzero
import Gln.AnabelianGeometry.Foundations.Ordinarity.RationalClasses.RiemannRochSpaces

universe u

namespace PadicSections
namespace O
open PadicSections.B

section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem eq_zero_of_nonneg_of_deg_eq_zero₂ (hD1 : ∀ V : HPlace k F, V.deg = 1) (X : HDiv k F)
    (hpos : ∀ V, 0 ≤ X V) (hX : X.deg = 0) : X = 0 := by
  classical
  unfold HDiv.deg at hX
  rw [Finsupp.sum] at hX
  simp only [hD1, Nat.cast_one, mul_one] at hX
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun V _ => hpos V)).1 hX
  ext V
  by_contra hV
  exact (Finsupp.mem_support_iff.1 (Finsupp.mem_support_iff.2 hV)) (h V (Finsupp.mem_support_iff.2 hV))

end

theorem differentialSpaceDimOfHasDiv_holds (q : ℕ) : DifferentialSpaceDimOfHasDiv.{u} q := by
  intro k F _ _ _ _ _ hq hk hF g hg hg2 hgq m hEx hRR hPD D hD0 hDn
  obtain ⟨hfd, hrk⟩ := hRR k F hq hk hF g hg hg2 hgq m D
  refine ⟨hfd, ?_⟩
  have hU : ∀ V : HPlace k F, ∃ t : F, IsUnif V t := fun V =>
    exists_isUnif_of_frobeniusModel q hPD k F hq hk hF g hg hg2 hgq m V
  have hD1 : ∀ V : HPlace k F, V.deg = 1 := PadicSections.V.CPDeg1_all k F hF
  have hbot : LSp (-D) = ⊥ := by
    unfold LSp
    rw [Submodule.span_eq_bot]
    intro f hf
    by_contra hf0
    obtain ⟨E, hE⟩ := hEx k F hq hF f hf0
    have hEdeg := hPD k F hq hk hF g hg hg2 hgq m f E hf0 hE
    have hle : ∀ V, 0 ≤ (E - D) V := by
      intro V
      have := add_nonneg_of_isDivOf_of_inL hU hE hf V
      simp only [Finsupp.neg_apply, Finsupp.coe_sub, Pi.sub_apply] at this ⊢
      linarith
    have hdeg : (E - D).deg = 0 := by
      show degHom k F (E - D) = 0
      rw [map_sub]
      show HDiv.deg E - HDiv.deg D = 0
      rw [hEdeg, hD0, sub_self]
    have h0 := eq_zero_of_nonneg_of_deg_eq_zero₂ hD1 (E - D) hle hdeg
    have hED : E = D := sub_eq_zero.1 h0
    exact hDn (hED ▸ ⟨f, hf0, hE⟩)
  rw [hrk, hbot, finrank_bot, hD0]
  simp

end O
end PadicSections
