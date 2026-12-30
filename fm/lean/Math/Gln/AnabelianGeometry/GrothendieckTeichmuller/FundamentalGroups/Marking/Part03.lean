import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.Marking.Statement

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.MarkingUniqueness
open Polynomial

private theorem exists_algEquiv_map_eq_conj (j : Qb →+* ℂ) (hj : Set.range j = GaloisActionOnCovers.kk) :
    ∃ σ : Qb ≃ₐ[ℚ] Qb, ∀ c, j (σ c) = starRingEnd ℂ (j c) := by
  have h : ∀ c : Qb, ∃ d : Qb, j d = starRingEnd ℂ (j c) := fun c => by
    have h1 : j c ∈ (GaloisActionOnCovers.kk : Set ℂ) := hj ▸ ⟨c, rfl⟩
    have h2 : IsAlgebraic ℚ (j c) := mem_algebraicClosure_iff.1 h1
    have h3 : starRingEnd ℂ (j c) ∈ (GaloisActionOnCovers.kk : Set ℂ) :=
      mem_algebraicClosure_iff.2 (h2.algHom (starRingEnd ℂ).toRatAlgHom)
    rw [← hj] at h3
    exact h3
  choose s hs using h
  have inv : ∀ c, s (s c) = c := fun c => j.injective (by rw [hs, hs, Complex.conj_conj])
  let e : Qb ≃+* Qb :=
    { toFun := s, invFun := s, left_inv := inv, right_inv := inv
      map_mul' := fun x y => j.injective (by rw [hs, map_mul, map_mul, map_mul, hs, hs])
      map_add' := fun x y => j.injective (by rw [hs, map_add, map_add, map_add, hs, hs]) }
  exact ⟨AlgEquiv.ofRingEquiv (f := e) (fun q => by
    rw [eq_ratCast (algebraMap ℚ Qb) q, map_ratCast]), hs⟩

private theorem inv_apply_const_eq_symm {σ : Qb ≃ₐ[ℚ] Qb} {a : RatFuncAbsoluteGaloisGroup} (ha : ∀ c : Qb, a c = σ c) (c : Qb) :
    a⁻¹ c = σ.symm c := by
  refine (AlgEquiv.symm_apply_eq a).2 ?_
  rw [ha, σ.apply_symm_apply]

theorem mk_l3 : l3 := by
  intro av j π π' α h h' hα
  obtain ⟨σ, hσ⟩ := exists_algEquiv_map_eq_conj j (av.2.2.2.2.2.1 j).1
  obtain ⟨a, ha, hg⟩ := h.cj σ hσ
  obtain ⟨a', ha', hg'⟩ := h'.cj σ hσ
  have hb : a' * a⁻¹ ∈ GeometricGaloisGroup₂ := fun c => by
    rw [AlgEquiv.mul_apply, inv_apply_const_eq_symm ha, ha', σ.apply_symm_apply]
  refine ⟨(π' ⟨_, hb⟩)⁻¹, fun w => ?_⟩
  obtain ⟨g, rfl⟩ := h.onto w
  have hk : a * g.1 * a⁻¹ ∈ GeometricGaloisGroup₂ := fun c => by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, inv_apply_const_eq_symm ha, g.2, ha, σ.apply_symm_apply]
  have e1 : π ⟨_, hk⟩ = io (π g) := hg g _ rfl
  have e2 : π' (⟨_, hb⟩ * ⟨_, hk⟩ * (⟨_, hb⟩ : GeometricGaloisGroup₂)⁻¹) = io (π' g) := hg' g _ (by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group)
  rw [← e1, ← hα, ← hα, ← e2, map_mul, map_mul, map_inv]
  group

end PadicSections.GrothendieckTeichmullerTheory.MarkingUniqueness
