import Gln.GaussianModel.FiniteCovers.CostFunction.CellwiseGates
import Gln.GaussianModel.FiniteCovers.CostFunction.FineFunctions
import Gln.GaussianModel.FiniteCovers.InfinitePlace.Plane
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

noncomputable section
namespace FiniteCoverTheory.Cost
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives MeasureTheory Set Filter
open scoped ComplexConjugate

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow}

def halfIntervalBump : ContDiffBump (1 / 4 : ℝ) := ⟨1 / 4, 3 / 10, by norm_num, by norm_num⟩

def targetProfileOn (H : OpenSubgroup Z) : Z → ℝ := (H : Set Z).indicator fun z => halfIntervalBump (Z.pos z)

theorem targetProfileOn_ne_zero {H : OpenSubgroup Z} {z} : targetProfileOn H z ≠ 0 ↔ z ∈ H ∧ Z.pos z ∈ Ioo (-1 / 20) (11 / 20) := by
  have := Set.ext_iff.1 halfIntervalBump.support_eq (Z.pos z)
  rw [Real.ball_eq_Ioo, Function.mem_support] at this
  rw [targetProfileOn, indicator_apply_ne_zero, mem_inter_iff, Function.mem_support, this]; norm_num [halfIntervalBump]

theorem targetProfileOn_eq_one {H : OpenSubgroup Z} {z} (h : z ∈ H) (p : Z.pos z ∈ Icc 0 (1 / 2)) : targetProfileOn H z = 1 :=
  (indicator_of_mem h _).trans (halfIntervalBump.one_of_mem_closedBall (by rw [Real.closedBall_eq_Icc]; norm_num [halfIntervalBump]; exact p))

theorem targetProfileOn_le_one (H : OpenSubgroup Z) (z) : targetProfileOn H z ≤ 1 := indicator_apply_le' (fun _ => halfIntervalBump.le_one) fun _ => zero_le_one
theorem targetProfileOn_nonneg (H : OpenSubgroup Z) (z) : 0 ≤ targetProfileOn H z := indicator_apply_nonneg fun _ => halfIntervalBump.nonneg
theorem continuous_targetProfileOn (H : OpenSubgroup Z) : Continuous (targetProfileOn H) := H.isClopen.continuous_indicator (halfIntervalBump.continuous.comp Z.continuous_pos)

theorem isOpenProfile_targetProfileOn (H : OpenSubgroup Z) : IsOpenProfile (targetProfileOn H) :=
  ⟨targetProfileOn_nonneg H, (continuous_targetProfileOn H).lowerSemicontinuous, ⟨1, forall_mem_range.2 (targetProfileOn_le_one H)⟩,
    .intro (Z.isCompact_preimage_pos (isCompact_Icc (a := -1 / 20) (b := 11 / 20))) fun _ n => by_contra fun e => n (Ioo_subset_Icc_self (targetProfileOn_ne_zero.1 e).2)⟩

theorem targetProfileOn_le_slab (H : OpenSubgroup Z) : targetProfileOn H ≤ constIndicatorProfile 1 (Z.pos ⁻¹' Ioo (-1 / 20) (11 / 20)) := fun z =>
  le_indicator_apply (fun _ => targetProfileOn_le_one H z) fun n => (by_contra fun e => n (targetProfileOn_ne_zero.1 e).2 : targetProfileOn H z = 0).le

theorem mass_targetProfileOn (H : OpenSubgroup Z) : mass (targetProfileOn H) ∈ Ioc 0 1 := by
  refine ⟨(continuous_targetProfileOn H).integral_pos_of_hasCompactSupport_nonneg_nonzero (isOpenProfile_targetProfileOn H).compact (targetProfileOn_nonneg H) (x := 1)
    (targetProfileOn_ne_zero.2 ⟨H.one_mem, by norm_num⟩), ?_⟩
  have m : MeasurableSet (Z.pos ⁻¹' Ioo (-1 / 20) (11 / 20)) := Z.continuous_pos.measurable measurableSet_Ioo
  refine (integral_mono_of_nonneg (.of_forall (targetProfileOn_nonneg H)) ((integrableOn_const (C := (1 : ℝ)) ?_).integrable_indicator m)
    (.of_forall (targetProfileOn_le_slab H))).trans ?_
  · simp [Z.measurePreserving_pos.measure_preimage nullMeasurableSet_Ioo]
  · rw [integral_indicator_const _ m, Z.measurePreserving_pos.measureReal_preimage nullMeasurableSet_Ioo]; norm_num

structure Target (P : Plane L Z) extends P.Gauss where
  noDiffusion : HasNoDiffusionPart P.energy P.ι
  rate : HasRate P.D P.θ
  w : ℕ
  le_w : 4 ≤ w
  kernel : ∃ C : ℝ, ∀ l ≥ 1, h1 ⊥ (P.K w (targetProfileOn H)) l ≤ C / l
  jets : ∃ C : ℝ, ∀ X : Jets (P.K w (targetProfileOn H)), Bdl X.1 → ht (P.K w (targetProfileOn H)) - ht X.1 ≤ C * rk X ^ (2 / 3 : ℝ)

namespace Target
variable {P : Plane L Z} (T : Target P)

@[simps] def B : P.Band := ⟨T.w, targetProfileOn T.H, isOpenProfile_targetProfileOn _, (mass_targetProfileOn _).1,
  (mass_targetProfileOn _).2.trans_lt (by exact_mod_cast (by have := T.le_w; omega : 1 < T.w))⟩

def cost (X : T.B.J) : ℝ := ht X.1 - (1 - rk X) * ht T.B.K

abbrev _root_.FiniteCoverTheory.Cost.Idx (a : ℕ) := Fin (a + 1) × Fin (a + 1)

def _root_.FiniteCoverTheory.Cost.monom {a : ℕ} (ζ : ℂ) (k : Idx a) : ℂ := ζ ^ k.1.1 * conj ζ ^ k.2.1

structure IsPolynomial (a : ℕ) (N : ℝ) (φ : Z → ℝ) : Prop where
  bound (z) : |Z.pos z| ≤ 3 → |φ z| ≤ N
  lipschitz (y z) : |Z.pos y| ≤ 3 → |Z.pos z| ≤ 3 → |φ y - φ z| ≤ N * dist y z
  coset : ∀ z ∈ T.H, ∀ g ∈ T.H, ∃ A : Idx a → ℂ, ∀ u : ℂˣ, φ (z * (g * P.ι u * g⁻¹)) = ∑ k, monom u.1⁻¹ k * A k

end Target
end FiniteCoverTheory.Cost
