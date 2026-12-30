import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Coboundary.PadicPairingVanishing

namespace AbsoluteGrothendieck.ConfigurationProductFibres.K
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ConfigurationProductFibres
noncomputable section
variable (p : ℕ) [hp : Fact p.Prime]

theorem orthogonalityTransferNormalOpen_holds : OrthogonalityTransferNormalOpen p := by
  intro F _ _ _ _ _ _ W U hP hW hU hUn hUW g g' a b a' b' hS hS' y y' hy hy' H l hl hdual
  obtain ⟨ℓ, hℓ, hdℓ⟩ := exists_surfaceForm_eq_eval p hS' hy'
  obtain ⟨_⟩ := nonempty_fintype_quotient_subgroupOf (U := W) hU
  obtain ⟨ε, hε⟩ := intersectionProjectionFormula_holds p F hP W U hW hU hUW g g' a b a' b' hS hS'
  have e := hε l ℓ hl hℓ
  have hyW : y ∈ W := hUW hy
  have hcor : homCorestriction p W U ℓ y = 0 := by
    rw [show y = ((⟨y, hyW⟩ : W) : F) from rfl, homCorestriction_apply]
    apply Finset.sum_eq_zero
    intro q _
    have hq : (⟨y, hyW⟩ : W)⁻¹ • q = q := by
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      rw [smul_mk_subgroupOf]
      conv_rhs => rw [← QuotientGroup.out_eq' q]
      apply QuotientGroup.eq.mpr
      rw [Subgroup.mem_subgroupOf]
      simp only [mul_inv_rev, inv_inv, Subgroup.coe_mul, Subgroup.coe_inv]
      have := (inv_mul_mul_mem_iff_of_normal hUn ((q.out : W) : F) y).mpr hy
      simpa [mul_assoc] using this
    rw [hq]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    exact (H _).2.2.1 ℓ hℓ hdℓ
  rw [hdual _ (homCorestriction_isHom p hU hℓ), hcor, mul_zero, surfaceForm_eq_neg_swap,
    hdℓ _ (padicHom_restrict_of_le p hUW hl), neg_eq_zero] at e
  exact e

end
end AbsoluteGrothendieck.ConfigurationProductFibres.K
