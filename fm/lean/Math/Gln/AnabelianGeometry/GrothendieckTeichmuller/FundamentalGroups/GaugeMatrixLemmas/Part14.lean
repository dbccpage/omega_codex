import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrixLemmas.Part16
import Gln.AnabelianGeometry.GrothendieckTeichmuller.GroupTheory.ArtinCoxeter.Part03

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem qn6_of_b0_k4_co (_l : BaseFacts) (hB0 : B0) (hK4 : K4) (hCO : UniformizationAuxStatement) : TwistNameFact6 := by
  rintro m B f K _ x u c y y' ⟨-, hc, -, h4⟩ e
  refine ⟨fun w q q' a a' => ?_, fun j s t a a' => ⟨a.1, a', fun z0 hz0 z1 zc => ?_⟩⟩
  · have p' := ProfiniteBraidAction.isT_mem a'.2.1
    have := h4 u y (ProfiniteBraidAction.isT_mem a.2.1)
    rw [e, (hK4 f.toEl K x u y' p').2.2.2 (by
      rw [(f.omega_compatibility K x u).2 _ p' _ p', a'.2.2, ← hCO.2.1]; simp [oo, hCO.1, Matrix.vecMul_neg]),
      a.2.2, a'.2.2, oo, oo, hCO.1, hCO.1] at this
    have := (hCO.2.2.1 _ _ _ _ this).2
    rw [Matrix.zero_vecMul, zero_add, add_zero, Matrix.smul_vecMul] at this
    exact funext fun k => funext fun p => by simpa using congrFun (congrFun this k) p
  · obtain ⟨b, k, -⟩ := hB0 m B f.sys _ _ c hc
    obtain ⟨z, hz, rfl⟩ := b.surjOn hz0
    have p := ProfiniteBraidAction.isT_mem a.2.1
    have tm : ∀ a b, tr B c c (a * b) = tr B c c a * tr B c c b := fun a b => by
      simp only [tr, map_mul]; group
    have r := a.2.2 z hz ((k _ _ z hz).1 z1) (b.injOn (mul_mem hz p) (mul_mem p hz) (by
      rw [tm, tm, e]; exact ProfiniteBraidAction.comm_lp zc m))
    have c1 : aff f.g0 0 * oo s (t ᵥ* f.g0) = oo s t * aff f.g0 0 := by
      simp only [oo, hCO.1, Matrix.smul_vecMul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.zero_vecMul, zero_add, add_zero]
    obtain ⟨g, hg⟩ := f.hg.1.exists_left_inv
    have c2 : aff g 0 * aff f.g0 0 = 1 := by rw [hCO.1, hg, ← hCO.2.1]; simp
    refine (IsUnit.of_mul_eq_one _ (mul_eq_one_comm.1 c2)).mul_left_cancel ?_
    rw [← mul_assoc, c1, mul_assoc, h4 u z hz, ← mul_assoc, r, ← mul_assoc, h4 j z hz, mul_assoc,
      mul_assoc, c1]

end PadicSections.GrothendieckTeichmullerTheory.R
