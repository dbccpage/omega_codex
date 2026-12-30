import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Operator.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.BoundedMatrices.MatrixAlgebra
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.DifferenceQuotients.VectorNorms

namespace AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Arch MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

section C0

variable {J : Type}

theorem op_c0_bdd {v : J → ℂ_[p]} (hv : tendstoZeroCofinite p v) :
    BddAbove (Set.range fun j => ‖v j‖) :=
  (tendsto_norm_zero.comp hv).bddAbove_range_of_cofinite

theorem op_le_vnorm {v : J → ℂ_[p]} (hv : tendstoZeroCofinite p v) (j : J) :
    ‖v j‖ ≤ vectorSupNorm p v :=
  le_ciSup (op_c0_bdd hv) j

theorem op_vnorm_nonneg (v : J → ℂ_[p]) : 0 ≤ vectorSupNorm p v :=
  Real.iSup_nonneg fun _ => norm_nonneg _

theorem op_vnorm_le {v : J → ℂ_[p]} {C : ℝ} (hC : 0 ≤ C) (h : ∀ j, ‖v j‖ ≤ C) :
    vectorSupNorm p v ≤ C :=
  Real.iSup_le h hC

theorem op_c0_add {v w : J → ℂ_[p]} (hv : tendstoZeroCofinite p v) (hw : tendstoZeroCofinite p w) :
    tendstoZeroCofinite p (v + w) := by
  have := hv.add hw
  rwa [add_zero] at this

theorem op_c0_smul (a : ℂ_[p]) {v : J → ℂ_[p]} (hv : tendstoZeroCofinite p v) :
    tendstoZeroCofinite p (a • v) := by
  have := hv.const_mul a
  rwa [mul_zero] at this

theorem op_c0_neg {v : J → ℂ_[p]} (hv : tendstoZeroCofinite p v) : tendstoZeroCofinite p (-v) := by
  have := hv.neg
  rwa [neg_zero] at this

theorem op_c0_sub {v w : J → ℂ_[p]} (hv : tendstoZeroCofinite p v) (hw : tendstoZeroCofinite p w) :
    tendstoZeroCofinite p (v - w) := by
  rw [sub_eq_add_neg]; exact op_c0_add hv (op_c0_neg hw)

theorem op_c0_zero : tendstoZeroCofinite p (0 : J → ℂ_[p]) := tendsto_const_nhds

theorem op_c0_sum {ι : Type} (s : Finset ι) {v : ι → J → ℂ_[p]}
    (hv : ∀ l ∈ s, tendstoZeroCofinite p (v l)) : tendstoZeroCofinite p (∑ l ∈ s, v l) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact op_c0_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact op_c0_add (hv a (Finset.mem_insert_self a s))
      (ih fun l hl => hv l (Finset.mem_insert_of_mem hl))

theorem op_c0_fin {v : J → ℂ_[p]} (s : Set J) (hs : s.Finite) (h : ∀ j ∉ s, v j = 0) :
    tendstoZeroCofinite p v := by
  unfold tendstoZeroCofinite
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [eventually_cofinite]
  refine hs.subset fun j hj => ?_
  by_contra hjs
  apply hj
  rw [h j hjs, dist_self]
  exact hε

def equalColumnsMatrix (v : J → ℂ_[p]) : J → J → ℂ_[p] := fun i _ => v i

theorem equalColumnsMatrix_isMat {v : J → ℂ_[p]} (hv : tendstoZeroCofinite p v) : isNullColMatrix (equalColumnsMatrix v) := by
  obtain ⟨C, hC⟩ := op_c0_bdd hv
  exact isMat_mk C (fun i _ => hC ⟨i, rfl⟩) fun _ => hv

theorem op_app_eq (Th : J → J → ℂ_[p]) (v : J → ℂ_[p]) (j : J) :
    infiniteMatrixMulVec p Th v = fun i => tsumMatrixMul Th (equalColumnsMatrix v) i j := rfl

theorem op_app_summable {Th : J → J → ℂ_[p]} (hTh : isNullColMatrix Th) {v : J → ℂ_[p]}
    (hv : tendstoZeroCofinite p v) (i : J) : Summable fun k => Th i k * v k :=
  summable_entry_mul_of_isNullColMatrix hTh (equalColumnsMatrix_isMat hv) i i

theorem op_app_c0 [Nonempty J] {Th : J → J → ℂ_[p]} (hTh : isNullColMatrix Th) {v : J → ℂ_[p]}
    (hv : tendstoZeroCofinite p v) :
    tendstoZeroCofinite p (infiniteMatrixMulVec p Th v) ∧
      vectorSupNorm p (infiniteMatrixMulVec p Th v) ≤ matrixSupNorm Th * vectorSupNorm p v := by
  obtain ⟨j⟩ := ‹Nonempty J›
  have hM := isMat_mul hTh (equalColumnsMatrix_isMat hv)
  refine ⟨?_, ?_⟩
  · rw [op_app_eq Th v j]; exact isNullColMatrix_tendsto_column hM j
  · apply op_vnorm_le (mul_nonneg (matrixSupNorm_nonneg _) (op_vnorm_nonneg _))
    intro i
    rw [op_app_eq Th v j]
    exact norm_tsumMatrixMul_apply_le (matrixSupNorm_nonneg _) (op_vnorm_nonneg _)
      (norm_entry_le_matrixSupNorm hTh) (fun k _ => op_le_vnorm hv k) i j

theorem op_app_add {Th : J → J → ℂ_[p]} (hTh : isNullColMatrix Th) {v w : J → ℂ_[p]}
    (hv : tendstoZeroCofinite p v) (hw : tendstoZeroCofinite p w) :
    infiniteMatrixMulVec p Th (v + w) = infiniteMatrixMulVec p Th v + infiniteMatrixMulVec p Th w := by
  funext i
  simp only [infiniteMatrixMulVec, Pi.add_apply, mul_add]
  exact (op_app_summable hTh hv i).tsum_add (op_app_summable hTh hw i)

theorem op_app_smul (Th : J → J → ℂ_[p]) (a : ℂ_[p]) (v : J → ℂ_[p]) :
    infiniteMatrixMulVec p Th (a • v) = a • infiniteMatrixMulVec p Th v := by
  funext i
  simp only [infiniteMatrixMulVec, Pi.smul_apply, smul_eq_mul]
  rw [← tsum_mul_left]
  congr 1
  funext k
  ring

theorem op_app_sub {Th : J → J → ℂ_[p]} (hTh : isNullColMatrix Th) {v w : J → ℂ_[p]}
    (hv : tendstoZeroCofinite p v) (hw : tendstoZeroCofinite p w) :
    infiniteMatrixMulVec p Th (v - w) = infiniteMatrixMulVec p Th v - infiniteMatrixMulVec p Th w := by
  have h := op_app_add hTh (op_c0_sub hv hw) hw
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem op_app_sum {ι : Type} {Th : J → J → ℂ_[p]} (hTh : isNullColMatrix Th) (s : Finset ι)
    {v : ι → J → ℂ_[p]} (hv : ∀ l ∈ s, tendstoZeroCofinite p (v l)) :
    infiniteMatrixMulVec p Th (∑ l ∈ s, v l) = ∑ l ∈ s, infiniteMatrixMulVec p Th (v l) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    have := op_app_smul Th 0 (0 : J → ℂ_[p])
    rwa [zero_smul, zero_smul] at this
  | insert a s ha ih =>
    have hs : ∀ l ∈ s, tendstoZeroCofinite p (v l) := fun l hl => hv l (Finset.mem_insert_of_mem hl)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      op_app_add hTh (hv a (Finset.mem_insert_self a s)) (op_c0_sum s hs), ih hs]

end C0

section Dict

variable {R : ℕ}

theorem coeff_seqToPowerSeries_eq_mul_inv (c : ℂ_[p]) (v : Fin R × ℕ → ℂ_[p]) (i : Fin R) (m : Fin 1 →₀ ℕ) :
    MvPowerSeries.coeff m (seqToPowerSeries p c v i : MvPowerSeries (Fin 1) ℂ_[p]) =
      v (i, m 0) * (c ^ m 0)⁻¹ := rfl

theorem seqToPowerSeries_map_add (c : ℂ_[p]) (v w : Fin R × ℕ → ℂ_[p]) :
    seqToPowerSeries p c (v + w) = seqToPowerSeries p c v + seqToPowerSeries p c w := by
  funext i
  refine MvPowerSeries.ext fun m => ?_
  show (v + w) (i, m 0) * (c ^ m 0)⁻¹ = v (i, m 0) * (c ^ m 0)⁻¹ + w (i, m 0) * (c ^ m 0)⁻¹
  rw [Pi.add_apply, add_mul]

theorem seqToPowerSeries_smul_apply (c a : ℂ_[p]) (v : Fin R × ℕ → ℂ_[p]) (i : Fin R) :
    seqToPowerSeries p c (a • v) i = MvPowerSeries.C a * seqToPowerSeries p c v i := by
  refine MvPowerSeries.ext fun m => ?_
  rw [MvPowerSeries.coeff_C_mul]
  show (a • v) (i, m 0) * (c ^ m 0)⁻¹ = a * (v (i, m 0) * (c ^ m 0)⁻¹)
  rw [Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem seqToPowerSeries_map_zero (c : ℂ_[p]) : seqToPowerSeries p c (0 : Fin R × ℕ → ℂ_[p]) = 0 := by
  funext i
  refine MvPowerSeries.ext fun m => ?_
  show (0 : Fin R × ℕ → ℂ_[p]) (i, m 0) * (c ^ m 0)⁻¹ = 0
  rw [Pi.zero_apply, zero_mul]

theorem seqToPowerSeries_map_sub (c : ℂ_[p]) (v w : Fin R × ℕ → ℂ_[p]) :
    seqToPowerSeries p c (v - w) = seqToPowerSeries p c v - seqToPowerSeries p c w := by
  have h := seqToPowerSeries_map_add c (v - w) w
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem seqToPowerSeries_sum {ι : Type} (c : ℂ_[p]) (s : Finset ι) (v : ι → Fin R × ℕ → ℂ_[p]) :
    seqToPowerSeries p c (∑ l ∈ s, v l) = ∑ l ∈ s, seqToPowerSeries p c (v l) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, seqToPowerSeries_map_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, seqToPowerSeries_map_add, ih]

theorem eq_of_seqToPowerSeries_eq {c : ℂ_[p]} (hc : c ≠ 0) {v w : Fin R × ℕ → ℂ_[p]}
    (h : seqToPowerSeries p c v = seqToPowerSeries p c w) : v = w := by
  funext b
  obtain ⟨i, l⟩ := b
  have h1 := congrArg (fun f => MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) l)
    (f i : MvPowerSeries (Fin 1) ℂ_[p])) h
  simp only [coeff_seqToPowerSeries_eq_mul_inv, Finsupp.single_eq_same] at h1
  exact mul_right_cancel₀ (inv_ne_zero (pow_ne_zero _ hc)) h1

end Dict

end

end AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator
