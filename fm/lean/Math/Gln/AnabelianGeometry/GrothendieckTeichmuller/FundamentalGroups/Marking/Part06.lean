import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.Marking.Statement

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.MarkingUniqueness
open Polynomial

private theorem conj_mem_geometricGalois (σ : Qb ≃ₐ[ℚ] Qb) (a : RatFuncAbsoluteGaloisGroup) (ha : ∀ c : Qb, a c = σ c) (g : GeometricGaloisGroup₂) :
    a * g.1 * a⁻¹ ∈ GeometricGaloisGroup₂ := by
  intro c
  have h1 : a⁻¹ (c : RatFuncClosure₂) = ((σ.symm c : Qb) : RatFuncClosure₂) := by
    rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, ha, AlgEquiv.apply_symm_apply]
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, h1, g.2 (σ.symm c), ha, AlgEquiv.apply_symm_apply]

theorem mk_m6 : M6 := by
  intro π π' c σ e hπ hc ⟨a, ha, hind⟩
  obtain ⟨b, hb⟩ := hπ (c⁻¹ * e c)
  refine ⟨b.1 * a, fun z => ?_, fun g g' hg => ?_⟩
  · rw [AlgEquiv.mul_apply, ha]
    exact b.2 (σ z)
  · let h : GeometricGaloisGroup₂ := ⟨a * g.1 * a⁻¹, conj_mem_geometricGalois σ a ha g⟩
    have hh : π h = e (π g) := hind g h rfl
    have hg' : g' = b * h * b⁻¹ := by
      apply Subtype.ext
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, h, hg, mul_inv_rev]
      group
    rw [hc, hc, hg', map_mul, map_mul, map_inv, hh, hb, map_mul, map_mul, map_inv]
    group
