import Gln.GaussianModel.AbcAndZeta.ModuloPrime.SpectralMeasure.Defs
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.Arc.CharactersOverArc
later_mathlib

open Set MetricLattice CompleteMetricLattice
open scoped NNReal

namespace ModP

open Indicator Profile

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] (W : GaussianModel K) [W.IsModP p]
  (h : ℝ≥0) [NeZero h]

local notation "φ" => fun u : ℝ => NNReal.toReal (p ^ u / h)

theorem exists_spectralMeasure : ∃ S : SpectralMeasure W p, S.scale = h := by
  have one_lt : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt
  have measurable : Measurable φ := by fun_prop
  let e (n) := (isEquidistributed_arcPart p W n).hom measurable
  have val_eq (n U) : val (e n U) = n * (Real.mulHaar.restrict (Ioc (1 / h) (p / h))).real U := by
    rw [Real.mulHaar_restrict_real (b := h) one_lt (NeZero.pos h)]
    simpa [mass, val_eq_norm_sq, norm_one_sq, mul_assoc] using!
      (isEquidistributed_arcPart p W n).val_outerPart (measurable U.2)
  refine ⟨{
    scale := h
    part := e
    val_part := val_eq
    restrict_part_le g U := restrict_outerPart_le g _
    step_leastSaturating {n θ Y} pos killed := ?_ }, rfl⟩
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, p ^ s = θ :=
    ⟨_, NNReal.eq (Real.rpow_logb (one_pos.trans one_lt) one_lt.ne' pos)⟩
  have half : φ ⁻¹' Ici ((p ^ s : ℝ≥0) / h) = Ici s := Set.ext fun u => by
    simp [div_le_div_iff_of_pos_right, NeZero.pos, Real.rpow_le_rpow_left_iff one_lt]
  calc (Y.family.leastSaturating p).step (p ^ s)
    _ = keepArc p s 1 Y := by simp [keepArc]
    _ = outerPart (arcPart p W _) (Ici s) ⊓ Y := keepArc_eq_outerPart_inf killed
    _ = e n ⟨Ici ((p ^ s : ℝ≥0) / h), measurableSet_Ici⟩ ⊓ Y := by
      rw [← half]
      rfl

end ModP
