import Gln.AutomorphicForms.GeneralLinear.Group01.Part01
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Extensions.RelativeTrace

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DirichletNormCharacter
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Rq

variable {k : Type} [Field k] [NumberField k]

theorem norm_mixedEmbedding_eq_norm (x : k) : Algebra.norm ℝ (mixedEmbedding k x) = ((Algebra.norm ℚ x : ℚ) : ℝ) := by
  rw [Algebra.norm_eq_matrix_det (mixedEmbedding.latticeBasis k), Algebra.norm_eq_matrix_det (integralBasis k),
    ← eq_ratCast (algebraMap ℚ ℝ), RingHom.map_det]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul,
    mixedEmbedding.latticeBasis_apply, ← map_mul, GeneralLinearForms.Proofs₂.QuadraticExtensionData.mixedEmbedding_eq_sum_latticeBasis, Module.Basis.repr_sum_self]
  simp

theorem norm_pos' (ξ : k) (h0 : ξ ≠ 0) (hs : IsSquare (mixedEmbedding k ξ)) : 0 < Algebra.norm ℚ ξ := by
  obtain ⟨η, hη⟩ := hs
  have h1 : (0 : ℝ) ≤ ((Algebra.norm ℚ ξ : ℚ) : ℝ) := by
    rw [← norm_mixedEmbedding_eq_norm, hη, map_mul]; exact mul_self_nonneg _
  have h2 : Algebra.norm ℚ ξ ≠ 0 := Algebra.norm_ne_zero_iff.mpr h0
  exact lt_of_le_of_ne (by exact_mod_cast h1) h2.symm

theorem norm_congr (m : ℕ) (x y w : 𝓞 k) (h : x = y + m * w) :
    ((Algebra.norm ℤ x : ℤ) : ZMod m) = ((Algebra.norm ℤ y : ℤ) : ZMod m) := by
  have b := RingOfIntegers.basis k
  rw [Algebra.norm_eq_matrix_det b, Algebra.norm_eq_matrix_det b, ← eq_intCast (Int.castRingHom (ZMod m)),
    ← eq_intCast (Int.castRingHom (ZMod m)), RingHom.map_det, RingHom.map_det, h, map_add, map_add, map_mul, map_mul,
    map_natCast, map_natCast]
  have : ((m : ℕ) : Matrix (Module.Free.ChooseBasisIndex ℤ (𝓞 k)) (Module.Free.ChooseBasisIndex ℤ (𝓞 k)) (ZMod m)) = 0 := by
    rw [← map_natCast (algebraMap (ZMod m) _), ZMod.natCast_self, map_zero]
  rw [this, zero_mul, add_zero]

theorem abs_congr (m : ℕ) (a b : ℤ) (h : (a : ZMod m) = (b : ZMod m)) (hp : 0 < a * b) :
    ((a.natAbs : ℕ) : ZMod m) = ((b.natAbs : ℕ) : ZMod m) := by
  rcases lt_or_gt_of_ne (show a ≠ 0 by rintro rfl; simp at hp) with ha | ha
  · have hb : b < 0 := by nlinarith
    have e1 : ((a.natAbs : ℕ) : ℤ) = -a := by omega
    have e2 : ((b.natAbs : ℕ) : ℤ) = -b := by omega
    rw [← Int.cast_natCast, ← Int.cast_natCast (b.natAbs), e1, e2, Int.cast_neg, Int.cast_neg, h]
  · have hb : 0 < b := by nlinarith
    have e1 : ((a.natAbs : ℕ) : ℤ) = a := by omega
    have e2 : ((b.natAbs : ℕ) : ℤ) = b := by omega
    rw [← Int.cast_natCast, ← Int.cast_natCast (b.natAbs), e1, e2, h]

theorem abs_unit (m : ℕ) (a : ℤ) (h : (a : ZMod m) = 1) : IsUnit ((a.natAbs : ℕ) : ZMod m) := by
  rcases Int.natAbs_eq a with e | e
  · have : ((a.natAbs : ℕ) : ZMod m) = 1 := by rw [← Int.cast_natCast, ← e, h]
    rw [this]; exact isUnit_one
  · have : ((a.natAbs : ℕ) : ZMod m) = -1 := by
      have e' : ((a.natAbs : ℕ) : ℤ) = -a := by omega
      rw [← Int.cast_natCast, e', Int.cast_neg, h]
    rw [this]; exact isUnit_one.neg

end GeneralLinearForms.Proofs₂.DirichletNormCharacter
