import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DivisorPushforward.LegendreEquation
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
namespace LtL_E2_F
open LtL_E2_A LtL_E2_E WeierstrassCurve.Affine
variable {K : Type} [Field K] (a : K)

theorem w_const [IsAlgClosed K] (hIz : H.PointMapFibreStatement) {F' N : Type} [Field F'] [Algebra K F'] [Field N] [Algebra K N]
    (hF' : IsFunField K F') (t : F') (ht : IntermediateField.adjoin K {t} = ⊤) (hN : IsFunField K N) (ha : IsLegendreParameter a)
    (j : F' →ₐ[K] N) (r : ℕ)
    (hfx : ∀ z : N, (∀ g : N ≃ₐ[K] N, (∀ y, g (j y) = j y) → g z = z) → z ^ ringExpChar K ^ r ∈ j.range)
    (w : PtL a N) (hw : ∀ g : N ≃ₐ[K] N, (∀ y, g (j y) = j y) → H.mp a g.toAlgHom w = w) : ¬ IsNonconstantPoint a w := by
  rcases w with _ | ⟨x, y, h⟩
  · intro hn; apply hn; exact ⟨0, ct_zero₂⟩
  have hfix : ∀ g : N ≃ₐ[K] N, (∀ y, g (j y) = j y) → g x = x ∧ g y = y :=
    fun g hg => fix_coords a g.toAlgHom h (hw g hg)
  obtain ⟨X0, hX0⟩ := (AlgHom.mem_range j).1 (hfx x fun g hg => (hfix g hg).1)
  obtain ⟨Y0, hY0⟩ := (AlgHom.mem_range j).1 (hfx y fun g hg => (hfix g hg).2)
  have : ExpChar K (ringExpChar K) := ringExpChar.expChar K
  have : ExpChar N (ringExpChar K) := expChar_of_injective_algebraMap (algebraMap K N).injective (ringExpChar K)
  have heq := legendre_equation_of_nonsingular₂ h
  have e2 : (y ^ ringExpChar K ^ r) ^ 2 = x ^ ringExpChar K ^ r * (x ^ ringExpChar K ^ r - 1) *
      (x ^ ringExpChar K ^ r - algebraMap K N (a ^ ringExpChar K ^ r)) := by
    have : (y ^ 2) ^ ringExpChar K ^ r = (x * (x - 1) * (x - algebraMap K N a)) ^ ringExpChar K ^ r := by rw [heq]
    rw [← pow_mul, mul_comm 2, pow_mul, mul_pow, mul_pow, sub_pow_expChar_pow, sub_pow_expChar_pow, one_pow,
      ← map_pow] at this
    exact this
  rw [← hX0, ← hY0, ← j.commutes, ← map_one j, ← map_sub, ← map_sub, ← map_pow, ← map_mul, ← map_mul] at e2
  have eF := j.toRingHom.injective e2
  have hb : IsLegendreParameter (a ^ ringExpChar K ^ r) := by
    refine ⟨ha.1, pow_ne_zero _ ha.2.1, fun h1 => ha.2.2 ((iterateFrobenius K (ringExpChar K) r).injective ?_)⟩
    rw [map_one, iterateFrobenius_def]; exact h1
  have hbF : IsLegendreParameter (algebraMap K F' (a ^ ringExpChar K ^ r)) := legendreParameter_map _ hb
  have hns := legendre_nonsingular_of_equation₃ hbF eF
  have hnc := (hIz K F' (a ^ ringExpChar K ^ r) hF' hb (.some X0 Y0 hns)).2.1 t ht
  unfold IsNonconstantPoint at hnc
  rw [not_not] at hnc
  obtain ⟨P, hP⟩ := hnc
  rcases P with _ | ⟨c, d, hcd⟩
  · change ct _ (0 : Pt _) = _ at hP
    rw [ct_zero₂] at hP; cases hP
  obtain ⟨h', e'⟩ := LtL_existsEquivariantCorrespondence_im_some (algebraMap K F') (a := a ^ ringExpChar K ^ r) rfl hcd
  unfold ct at hP
  rw [e'] at hP
  simp only [Point.some.injEq] at hP
  have hq : 0 < ringExpChar K ^ r := pow_pos (expChar_pos K (ringExpChar K)) r
  have halg : ∀ (z : N) (c0 : K), z ^ ringExpChar K ^ r = algebraMap K N c0 → IsAlgebraic K z := by
    intro z c0 hz
    refine ⟨X ^ ringExpChar K ^ r - C c0, X_pow_sub_C_ne_zero hq c0, ?_⟩
    simp [hz]
  have hxq : x ^ ringExpChar K ^ r = algebraMap K N c := by rw [← hX0, ← hP.1, j.commutes]
  have hyq : y ^ ringExpChar K ^ r = algebraMap K N d := by rw [← hY0, ← hP.2, j.commutes]
  obtain ⟨x', rfl⟩ := hN.2.2 x (halg x c hxq)
  obtain ⟨y', rfl⟩ := hN.2.2 y (halg y d hyq)
  have eK : y' ^ 2 = x' * (x' - 1) * (x' - a) := by
    apply (algebraMap K N).injective
    rw [map_pow, map_mul, map_mul, map_sub, map_sub, map_one]
    exact heq
  have h'' := legendre_nonsingular_of_equation₃ ha eK
  intro hn; apply hn
  refine ⟨.some x' y' h'', ?_⟩
  obtain ⟨h3, e3⟩ := LtL_existsEquivariantCorrespondence_im_some (algebraMap K N) (a := a) rfl h''
  unfold ct; rw [e3]

end LtL_E2_F
end PadicSections.G.LocalCurveModels
