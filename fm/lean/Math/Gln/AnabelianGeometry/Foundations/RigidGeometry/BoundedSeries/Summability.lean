import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

section Y0bG
theorem placeVal_add {K L : Type} [Field K] [Field L] [Algebra K L] {V : HPlace K L} {x y : L} {c d : K}
    (hx : Val V x c) (hy : Val V y d) : Val V (x + y) (c + d) := by
  show V.1.valuation _ < 1
  have : x + y - algebraMap K L (c + d) = (x - algebraMap K L c) + (y - algebraMap K L d) := by rw [map_add]; ring
  rw [this]
  exact lt_of_le_of_lt (V.1.valuation.map_add _ _) (max_lt hx hy)

theorem placeVal_smul {K L : Type} [Field K] [Field L] [Algebra K L] {V : HPlace K L} {x : L} {c : K} (e : K)
    (hx : Val V x c) : Val V (e • x) (e * c) := by
  show V.1.valuation _ < 1
  have : e • x - algebraMap K L (e * c) = algebraMap K L e * (x - algebraMap K L c) := by rw [Algebra.smul_def, map_mul]; ring
  rw [this, map_mul]
  have he : V.1.valuation (algebraMap K L e) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 e)
  exact lt_of_le_of_lt (mul_le_of_le_one_left' he) hx

theorem placeVal_zero {K L : Type} [Field K] [Field L] [Algebra K L] (V : HPlace K L) : Val V 0 0 := by
  show V.1.valuation _ < 1
  simp

theorem summable_mul_pow_of_bounded {B : Type} [NormedField B] [CompleteSpace B] {g : ℕ → B} {C : ℝ} (hg : ∀ n, ‖g n‖ ≤ C) {z : B}
    (hz : ‖z‖ < 1) : Summable fun n => g n * z ^ n := by
  refine Summable.of_norm_bounded (g := fun n => C * ‖z‖ ^ n) ((summable_geometric_of_lt_one (norm_nonneg _) hz).mul_left C) ?_
  intro n
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (hg n) (pow_nonneg (norm_nonneg _) _)
end Y0bG
end PadicSections.G.LocalCurveModels
