import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Operator.BoundedDerivative

namespace AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Arch MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {R : ℕ}

variable (p) in
def logEulerDerivVec (hp3 : 3 ≤ p) (f : Fin R → (rankOneBaseCp p).PS) : Fin R → (rankOneBaseCp p).PS :=
  fun i => (multFormalGroupFunctions p hp3).sF * (multFormalGroupFunctions p hp3).ds (f i)

variable (p) in
def senOperatorDefect (hp3 : 3 ≤ p) (c : ℂ_[p]) (Th : Fin R × ℕ → Fin R × ℕ → ℂ_[p])
    (v : Fin R × ℕ → ℂ_[p]) : Fin R → (rankOneBaseCp p).PS :=
  seqToPowerSeries p c (infiniteMatrixMulVec p Th v) -
    (logEulerDerivVec p hp3 (seqToPowerSeries p c v) + (columnSeriesMatrix p c Th).mulVec (seqToPowerSeries p c v))

theorem ds_C_mul (hp3 : 3 ≤ p) (a : ℂ_[p]) (f : (rankOneBaseCp p).PS) :
    (multFormalGroupFunctions p hp3).ds (MvPowerSeries.C a * f) = MvPowerSeries.C a * (multFormalGroupFunctions p hp3).ds f := by
  rw [← MvPowerSeries.smul_eq_C_mul, ← MvPowerSeries.smul_eq_C_mul]
  exact (multFormalGroupFunctions p hp3).ds.map_smul a f

theorem senOperatorDefect_add (hp3 : 3 ≤ p) (c : ℂ_[p]) {Th : Fin R × ℕ → Fin R × ℕ → ℂ_[p]}
    (hTh : isNullColMatrix Th) {v w : Fin R × ℕ → ℂ_[p]} (hv : tendstoZeroCofinite p v) (hw : tendstoZeroCofinite p w) :
    senOperatorDefect p hp3 c Th (v + w) = senOperatorDefect p hp3 c Th v + senOperatorDefect p hp3 c Th w := by
  unfold senOperatorDefect
  rw [op_app_add hTh hv hw, seqToPowerSeries_map_add, seqToPowerSeries_map_add, Matrix.mulVec_add]
  funext i
  simp only [logEulerDerivVec, Pi.add_apply, Pi.sub_apply, map_add, mul_add]
  ring

theorem senOperatorDefect_smul (hp3 : 3 ≤ p) (c : ℂ_[p]) (Th : Fin R × ℕ → Fin R × ℕ → ℂ_[p])
    (a : ℂ_[p]) (v : Fin R × ℕ → ℂ_[p]) :
    senOperatorDefect p hp3 c Th (a • v) = fun i => MvPowerSeries.C a * senOperatorDefect p hp3 c Th v i := by
  have hd : ∀ u : Fin R × ℕ → ℂ_[p], seqToPowerSeries p c (a • u) =
      fun i => MvPowerSeries.C a * seqToPowerSeries p c u i := fun u => funext fun i =>
    seqToPowerSeries_smul_apply c a u i
  unfold senOperatorDefect
  rw [op_app_smul, hd, hd, op_mulVec_mul]
  funext i
  simp only [logEulerDerivVec, Pi.add_apply, Pi.sub_apply, ds_C_mul]
  ring

theorem senOperatorDefect_zero (hp3 : 3 ≤ p) (c : ℂ_[p]) (Th : Fin R × ℕ → Fin R × ℕ → ℂ_[p]) :
    senOperatorDefect p hp3 c Th 0 = 0 := by
  have h := senOperatorDefect_smul hp3 c Th 0 0
  rw [zero_smul] at h
  rw [h]
  funext i
  simp

theorem senOperatorDefect_sub (hp3 : 3 ≤ p) (c : ℂ_[p]) {Th : Fin R × ℕ → Fin R × ℕ → ℂ_[p]}
    (hTh : isNullColMatrix Th) {v w : Fin R × ℕ → ℂ_[p]} (hv : tendstoZeroCofinite p v) (hw : tendstoZeroCofinite p w) :
    senOperatorDefect p hp3 c Th (v - w) = senOperatorDefect p hp3 c Th v - senOperatorDefect p hp3 c Th w := by
  have h := senOperatorDefect_add hp3 c hTh (op_c0_sub hv hw) hw
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem senOperatorDefect_sum {ι : Type} (hp3 : 3 ≤ p) (c : ℂ_[p]) {Th : Fin R × ℕ → Fin R × ℕ → ℂ_[p]}
    (hTh : isNullColMatrix Th) (s : Finset ι) {v : ι → Fin R × ℕ → ℂ_[p]}
    (hv : ∀ l ∈ s, tendstoZeroCofinite p (v l)) :
    senOperatorDefect p hp3 c Th (∑ l ∈ s, v l) = ∑ l ∈ s, senOperatorDefect p hp3 c Th (v l) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, senOperatorDefect_zero]
  | insert a s ha ih =>
    have hs : ∀ l ∈ s, tendstoZeroCofinite p (v l) := fun l hl => hv l (Finset.mem_insert_of_mem hl)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      senOperatorDefect_add hp3 c hTh (hv a (Finset.mem_insert_self a s)) (op_c0_sum s hs), ih hs]

end

end AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator
