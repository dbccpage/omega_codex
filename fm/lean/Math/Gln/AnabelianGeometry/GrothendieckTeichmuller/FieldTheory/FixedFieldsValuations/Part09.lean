import Gln.AnabelianGeometry.GrothendieckTeichmuller.FieldTheory.FixedFieldsValuations.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

theorem b2_invarianceImplication : invarianceImplication := fun av _ _ _ _ _ _ h =>
  ⟨fun a => ⟨h.1, fun Y _ p hp f hf r s a1 a2 a3 w hw => h.2 Y p hp f hf r s a1 a2 a3 _ (av.2.2.1 a w hw)⟩,
    fun _ e => ⟨h.1, fun Y _ p hp f hf r s a1 a2 a3 w hw k =>
      (e w hw).trans (h.2 Y p hp f hf r s a1 a2 a3 w hw k)⟩⟩

theorem b2_belyiImplication : belyiImplication := by
  rintro be j π σ σ' e hm ⟨a, a1, a2⟩ ⟨b, b1, b2⟩
  have := be (a * b⁻¹) fun g g' h => by
    have hk : b⁻¹ * g.1 * b ∈ GeometricGaloisGroup₂ := fun c => by
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, b1, g.2, ← b1]
      exact b.symm_apply_apply _
    rw [← hm.ker, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
    exact (b2 ⟨_, hk⟩ g (by group)).trans (a2 ⟨_, hk⟩ g' (by rw [h]; group)).symm
  ext c
  have h := this (σ' c)
  rw [AlgEquiv.mul_apply, ← b1, show b⁻¹ (b c) = c from b.symm_apply_apply _, a1, b1] at h
  exact h

theorem galoisAlgebraStatement2_holds : galoisAlgebraStatement2 := by
  intro h1 h2 Z hZ
  obtain ⟨f, f0, hf⟩ := h1 Z hZ
  have fin : {z : Qb | aeval z (derivative f) = 0}.Finite :=
    ((derivative f).rootSet_finite Qb).subset fun z hz => mem_rootSet.2
      ⟨fun e => f0.ne' (natDegree_eq_zero_of_derivative_eq_zero e), hz⟩
  obtain ⟨g, g0, hg⟩ := h2 _ ((hZ.union fin).image fun z => aeval z f) (by
    rintro _ ⟨z, hz, rfl⟩; exact hf z hz)
  refine ⟨g.comp f, by rw [natDegree_comp]; positivity, fun z hz => ?_⟩
  rw [aeval_comp]
  rw [derivative_comp, map_mul, mul_eq_zero, aeval_comp] at hz
  rcases hz with h | h | h
  exacts [hg _ (Or.inl ⟨z, Or.inl h, rfl⟩), hg _ (Or.inl ⟨z, Or.inr h, rfl⟩), hg _ (Or.inr h)]

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
