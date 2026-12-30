import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TorsionFaithful.Statement
import Gln.AnabelianGeometry.Foundations.Curves.QuotientGenus.OrbitPolynomial
import Gln.AnabelianGeometry.Foundations.Curves.QuotientGenus.TranscendenceDegree
import Gln.AnabelianGeometry.Foundations.Curves.QuotientGenus.FinitelyGenerated
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.GeometricInstance

namespace PadicSections
namespace G

open PadicSections.B Polynomial

theorem isAlgebraic_autFixedField {k F : Type} [Field k] [Field F] [Algebra k F] (r : ℕ) (hr : 0 < r)
    (s : ConstantPreservingAut₃ k F) (hs : e2OverK s) (hsr : ∀ y : F, (e2PowK s r).σ y = y) (y : F) :
    IsAlgebraic (autFixedField₂ s hs) y := by
  have hy : (s.σ : F → F)^[r] y = y := by rw [← e2PowK_apply]; exact hsr y
  obtain ⟨p, hpm, hp0, hfix⟩ := exists_monic_fixed_coeff_of_iterate_eq s.σ r hr y hy
  have hlifts : p ∈ lifts (algebraMap (autFixedField₂ s hs) F) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨p.coeff n, hfix n⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_degree_eq_and_monic hlifts hpm
  refine ⟨q, hqm.ne_zero, ?_⟩
  rw [aeval_def, eval₂_eq_eval_map, hq, hp0]

theorem fixedFieldIsFunctionField_holds : FiniteOrderFixedFieldIsFunctionField := by
  intro k F _ _ _ _ r hff hr s hs hsr
  have : Algebra.IsAlgebraic (autFixedField₂ s hs) F := ⟨isAlgebraic_autFixedField r hr s hs hsr⟩
  obtain ⟨hfg, ⟨x, hx, halg⟩, hcl⟩ := hff
  obtain ⟨z, hzt, hzalg, hzF⟩ := exists_transcendental_isAlgebraic_subfield (E := autFixedField₂ s hs) x hx halg
  have hclK : ∀ a : autFixedField₂ s hs, IsAlgebraic k a → a ∈ Set.range (algebraMap k (autFixedField₂ s hs)) := by
    intro a ha
    have ha' : IsAlgebraic k (algebraMap (autFixedField₂ s hs) F a) :=
      (isAlgebraic_algebraMap_iff (FaithfulSMul.algebraMap_injective (autFixedField₂ s hs) F)).mpr ha
    obtain ⟨c, hc⟩ := hcl _ ha'
    exact ⟨c, Subtype.ext hc⟩
  have hfun : IsFunField k (autFixedField₂ s hs) :=
    ⟨intermediateField_fg_of_isAlgebraic_adjoin (autFixedField₂ s hs) hfg (algebraMap (autFixedField₂ s hs) F z) z.2 hzF, ⟨z, hzt, hzalg⟩, hclK⟩
  obtain ⟨g, hg⟩ := PadicSections.K.exists_isGenus_of_isFunField k (autFixedField₂ s hs) hfun
  exact ⟨hfun, g, hg⟩

end G
end PadicSections
