import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierRankReduction.DegreeZero
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalDescent.CoordinateUniformizer
import Gln.AnabelianGeometry.Foundations.Curves.DerivationProperties.Main
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.Main
import Gln.AnabelianGeometry.Foundations.Curves.RationalPlaces.Values
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Jacobian
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.ConstantField
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierThetaSections.Part01

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem canonicalDivisorReductionStable_holds : CanonicalDivisorReductionStable := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ s u rd rp hs hRj
  have hL := baseConstantField_closed_of_universal hU
  have hfix : ∀ V ∈ Δ.K₀.support, rp V = V := by
    intro V hV
    have hne : Δ.K₀ V ≠ 0 := Finsupp.mem_support_iff.1 hV
    have hng : ¬ C.IsGenericPointOver (k0 K k Ω) V := fun hg => by
      obtain ⟨_, _, _, h0⟩ := exists_uniformizer_deriv_unit_at_genericPoint hp hU derivationStatementTwo_holds C hC Δ V hg
      exact hne h0
    have hPt : C.IsRationalPointOver (k0 K k Ω) V := by
      rw [placeDivisorSecondStatement_holds p K k Ω hp hU C hC (k0 K k Ω) V]
      intro f hf hfV
      have hGv := (genericValuesStatement_holds p K k Ω hp hU C hC (k0 K k Ω)).2 V
      have halg := hGv.2.2.1 hng (C.vl V f)
        (IntermediateField.subset_adjoin _ _
          (Or.inr ⟨f, Subfield.subset_closure (Or.inl hf), hfV, rfl⟩))
      exact PadicSections.G.BaseAlgebraicClosureImage.mem_of_int (k0 K k Ω) hL.1 halg.isIntegral
    exact (PadicSections.G.JacobianConstruction.j8 p K k Ω hp hU C hC s u rd rp hs hRj).2.1 (k0 K k Ω) V hs hL hPt
  calc Finsupp.mapDomain rp Δ.K₀ = Finsupp.mapDomain id Δ.K₀ := Finsupp.mapDomain_congr hfix
    _ = Δ.K₀ := Finsupp.mapDomain_id

end PadicSections.G.Mv
