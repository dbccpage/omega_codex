import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.PlaceOfEmbeddingLemmas
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.SeparableStep
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.PlaceExistence02
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.SeparatingElement

namespace PadicSections.G.LtL_X1_C2c

open PadicSections.B

theorem clause2 {κ F K L : Type} [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K]
    [Algebra K L] [Algebra F L] [IsAlgClosed κ] [IsAlgClosed K] (hF : IsFunField κ F) (hL : IsFunField K L)
    (hE : PadicSections.V.IsConstantFieldExtension κ F K L)
    (hc : ∀ c, algebraMap F L (algebraMap κ F c) = algebraMap K L (algebraMap κ K c)) :
    ∀ ι : F →ₐ[κ] K, ∃! Q : HPlace K L, ∀ z, PadicSections.G.ArtinSchreierPicard.Val Q (algebraMap F L z) (ι z) := by
  intro ι
  obtain ⟨Q, hQ⟩ := PadicSections.G.LtL_X1_C2e.exists_place hE hc hF ι
  refine ⟨Q, hQ, fun Q' hQ' => ?_⟩
  obtain ⟨s, hst, -, hsep⟩ := PadicSections.G.LocalCurveModels.existsSeparatingTranscendental_holds κ F inferInstance hF
  have htr := PadicSections.G.ConstantExtensionFunctionField₂.trans_map hE s hst
  have ht0 : algebraMap F L s - algebraMap K L (ι s) ≠ 0 := by
    intro h
    apply htr
    exact ⟨Polynomial.X - Polynomial.C (ι s), Polynomial.X_sub_C_ne_zero _, by simp [sub_eq_zero.mp h]⟩
  exact PadicSections.G.LtL_X1_C2u.uniq hE hc hL ht0 (PadicSections.G.LtL_X1_C2s.sep_step ι hE hc s hsep)
    (fun Q hQ => hQ s) (fun z => hQ' z) (fun z => hQ z)

end PadicSections.G.LtL_X1_C2c
