import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorDescent.Sections
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCovers.InvariantPullback
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.PullbackDegree
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.Degree
import Gln.AnabelianGeometry.Foundations.FunctionFields.Genus.DivisorExistence

noncomputable section

namespace PadicSections
namespace G
namespace UnramifiedGaloisCover

open B V K DivisorAutomorphismAction DivisorThetaGroup ThetaGroupSections

theorem t1_holds : FirstAuxiliaryTheorem := by
  intro k F F' _ _ _ _ _ _ _ _ hF hF' c hcomm M h hh hcase
  have hfin := c.hfin
  have hgal := c.hgal
  obtain ⟨s, hsp, hsm⟩ : ∃ s : (F' ≃ₐ[F] F') → DivisorPairGroup k F M, (∀ σ, piE F M (s σ) = σ) ∧
      ∀ σ τ, s (σ * τ) = s σ * s τ := by
    rcases hcase with hom | ⟨τ₀, hg⟩
    · exact sec_comm hF' hh hcomm hom
    · exact sec_cyclic hF' c.hfin hh τ₀ hg
  let f : (F' ≃ₐ[F] F') → F'ˣ := fun σ => (s σ).1.left
  have hright : ∀ σ, (s σ).1.right = σ := hsp
  have hcoc : groupCohomology.IsMulCocycle₁ f := by
    intro g g'
    apply Units.ext
    show (((s (g * g')).1.left : F'ˣ) : F') = _
    rw [hsm]
    show ((s g).1.left : F') * ((phi F F' (s g).1.right (s g').1.left : F'ˣ) : F') = _
    rw [phi_apply, hright, mul_comm]
    rfl
  obtain ⟨β, hβ⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units f hcoc
  obtain ⟨Dβ, hDβ⟩ := PadicSections.H.exists_divisor_of_ne_zero k F' hF' (β : F') β.ne_zero
  have hinv : ∀ σ : F' ≃ₐ[F] F', HDiv.push (ConstantPreservingAut₄ σ) (M - Dβ) = M - Dβ := by
    intro σ
    have h1 := (mem_divisorPairGroup (s σ).1).1 (s σ).2
    rw [hright] at h1
    have h2 := isDivOf_mul (isDivOf_map σ hDβ) (isDivOf_inv hDβ)
    have e1 : ((f σ : F'ˣ) : F') = σ (β : F') * (β : F')⁻¹ := by
      rw [← hβ σ, Units.val_div_eq_div_val, div_eq_mul_inv]
      rfl
    have e2 : ((s σ).1.left : F') = σ (β : F') * (β : F')⁻¹ := e1
    rw [e2] at h1
    have e := isDivOf_unique hF' h1 h2
    rw [← sub_eq_add_neg] at e
    rw [map_sub, sub_eq_sub_iff_sub_eq_sub]
    exact e
  obtain ⟨Z, hZ⟩ := UnramifiedGaloisCover.invPull_holds k F F' hF hF' c (M - Dβ) hinv
  have hP : Dβ ∈ Prin k F' := ⟨β, β.ne_zero, hDβ⟩
  refine ⟨⟨Z, ?_⟩, ?_⟩
  · rw [← hZ, sub_sub_cancel]
    exact hP
  · have hM : M = c.pull Z + Dβ := by rw [← hZ, sub_add_cancel]
    have hd : HDiv.deg M = HDiv.deg (c.pull Z) + HDiv.deg Dβ := by
      rw [hM]
      exact (degHom k F').map_add _ _
    rw [hd, PadicSections.G.principalDivisorDegreeZeroAlgClosed_holds k F' hF' Dβ hP, add_zero,
      PadicSections.G.CoverDegreePullback.degPull k F F' hF hF' c Z]
    exact Dvd.intro _ rfl

end UnramifiedGaloisCover
end G
end PadicSections
