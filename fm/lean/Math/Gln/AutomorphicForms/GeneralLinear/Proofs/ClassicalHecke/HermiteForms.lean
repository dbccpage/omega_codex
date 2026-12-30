import Gln.AutomorphicForms.GeneralLinear.ClassicalHecke.HermiteNormalForms

open NumberField Complex RamanujanSelberg Matrix
open scoped ComplexConjugate Classical MatrixGroups

noncomputable section
namespace GeneralLinearForms.Proofs₂.HermiteFormTriangularity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms GeneralLinearForms.ClassicalHecke

theorem main : HermiteFormTriangularDet := by
  intro n m C hC
  obtain ⟨-, hp, hT⟩ := Finset.mem_filter.1 hC
  have hdet : ∀ (A : Type) [CommRing A], (cst A C).det = (m : A) := by
    intro A _
    have hb : (cst A C).BlockTriangular id := by
      intro a b hab
      simp only [cst, of_apply]
      rw [(hT a b).1 hab, Nat.cast_zero]
    rw [Matrix.det_of_upperTriangular hb, ← hp, Nat.cast_prod]
    rfl
  refine ⟨fun A _ => ⟨⟨fun a b hab => ?_, fun a => rfl⟩, hdet A⟩, fun hm => ⟨?_, fun a => ⟨?_, ?_⟩⟩⟩
  · simp only [cst, of_apply]
    rw [(hT a b).1 hab, Nat.cast_zero]
  · have hu : IsUnit (of fun a b => (C a b : ℝ)) := by
      rw [Matrix.isUnit_iff_isUnit_det]
      have := hdet ℝ
      unfold cst at this
      rw [this]
      exact isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 hm)
    unfold realGLOfMatrix
    rw [dif_pos hu]
    rfl
  · rw [Nat.pos_iff_ne_zero]
    intro h0
    exact hm (hp ▸ Finset.prod_eq_zero (Finset.mem_univ a) h0)
  · rw [← hp]
    exact Finset.dvd_prod_of_mem (fun a => C a a) (Finset.mem_univ a)

end GeneralLinearForms.Proofs₂.HermiteFormTriangularity
