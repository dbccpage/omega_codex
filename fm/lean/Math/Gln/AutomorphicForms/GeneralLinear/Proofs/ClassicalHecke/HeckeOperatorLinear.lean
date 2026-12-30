import Gln.AutomorphicForms.GeneralLinear.ClassicalHecke.HermiteNormalForms

open NumberField Complex RamanujanSelberg Matrix
open scoped ComplexConjugate Classical MatrixGroups

namespace GeneralLinearForms.Proofs₂.HeckeOperatorLinear₃
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms GeneralLinearForms.ClassicalHecke

theorem main : HermiteFormTriangularDet → HeckeOperatorLinear := by
  intro hh n N χ m
  refine ⟨fun a ψ ψ' => ?_, fun hm ψ => ?_⟩
  · funext g
    simp only [Tm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun C _ => ?_
    ring
  · funext g
    have key : ∀ C ∈ HermiteNormalForms (n + 1) m, pl ψ (realGLOfMatrix C * g) = if 0 < g.val.det then ψ (realGLOfMatrix C * g) else 0 := by
      intro C hC
      obtain ⟨h1, h2⟩ := hh (n + 1) m C hC
      have hd : (realGLOfMatrix C).val.det = (m : ℝ) := by rw [(h2 hm).1]; exact (h1 ℝ).2
      have hpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
      have : (0 < (realGLOfMatrix C * g).val.det) ↔ 0 < g.val.det := by
        rw [Units.val_mul, Matrix.det_mul, hd]
        exact mul_pos_iff_of_pos_left hpos
      simp only [pl, this]
    unfold Tm
    rw [Finset.sum_congr rfl fun C hC => by rw [key C hC]]
    by_cases hg : 0 < g.val.det
    · simp [pl, hg, Tm]
    · simp [pl, hg]

end GeneralLinearForms.Proofs₂.HeckeOperatorLinear₃
