import Aleph.«1.1.0.0.97.LggrIDecomposition»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/LggrISignedBalance.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

namespace WitnessedDifference.LggrISignedBalance
open WitnessedDifference LggrIMetricDefinitions LggrIMetricDefinitions.Source LggrICountGap.Source LggrIZeroGate.Source
open PaperAE004 hiding EvalTriple isGlobalGreenTriple

theorem source_signed_balance_from_omega (samples : List EvalTriple) :
    deltaSum samples = (classCount isPGDTriple samples : Int) - (classCount isNGDTriple samples : Int) := by
  rw [LggrICountGap.source_delta_sum,source_class_count samples _ _ source_pgd,source_class_count samples _ _ source_ngd]
  exact EvaluatorGluingDefect.sumDelta_eq_pgd_minus_ngd (samples.map toOmega)

theorem source_zero_balance_from_omega (samples : List EvalTriple) :
    deltaSum samples = 0 ↔ classCount isNGDTriple samples = classCount isPGDTriple samples := by
  rw [LggrICountGap.source_delta_sum,source_class_count samples _ _ source_ngd,source_class_count samples _ _ source_pgd]
  exact EvaluatorGluingDefect.sumDelta_zero_iff_balance (samples.map toOmega)

namespace Source
theorem deltaSum_cons (x : EvalTriple) (xs : List EvalTriple) :
    deltaSum (x :: xs) = deltaEval x.e1 x.e2 x.eg + deltaSum xs := by
  rfl

theorem localPassCount_cons (x : EvalTriple) (xs : List EvalTriple) :
    localPassCount (x :: xs) =
      (if isLocalGreenTriple x then 1 else 0) + localPassCount xs := by
  rfl

theorem globalPassCount_cons (x : EvalTriple) (xs : List EvalTriple) :
    globalPassCount (x :: xs) =
      (if isGlobalGreenTriple x then 1 else 0) + globalPassCount xs := by
  rfl

theorem pointwise_delta_eq_pgd_minus_ngd_indicator (t : EvalTriple) :
    deltaEval t.e1 t.e2 t.eg =
      (if isPGDTriple t then (1 : Int) else 0) -
        (if isNGDTriple t then (1 : Int) else 0) := by
  rcases t with ⟨e1, e2, eg⟩
  cases e1 <;> cases e2 <;> cases eg <;> decide

theorem pointwise_global_minus_local_indicator_eq_delta (t : EvalTriple) :
    (if isGlobalGreenTriple t then (1 : Int) else 0) -
        (if isLocalGreenTriple t then (1 : Int) else 0) =
      deltaEval t.e1 t.e2 t.eg := by
  rcases t with ⟨e1, e2, eg⟩
  cases e1 <;> cases e2 <;> cases eg <;> decide

theorem delta_sum_eq_pgd_count_minus_ngd_count
    (samples : List EvalTriple) :
    deltaSum samples =
      (classCount isPGDTriple samples : Int) -
        (classCount isNGDTriple samples : Int) :=
  WitnessedDifference.LggrISignedBalance.source_signed_balance_from_omega samples

theorem global_minus_local_count_eq_delta_sum
    (samples : List EvalTriple) :
    (globalPassCount samples : Int) - (localPassCount samples : Int) =
      deltaSum samples :=
  WitnessedDifference.LggrICountGap.E2_count_gap_eq_delta_sum samples

theorem global_minus_local_count_eq_pgd_minus_ngd
    (samples : List EvalTriple) :
    (globalPassCount samples : Int) - (localPassCount samples : Int) =
      (classCount isPGDTriple samples : Int) -
        (classCount isNGDTriple samples : Int) := by
  rw [
    global_minus_local_count_eq_delta_sum,
    delta_sum_eq_pgd_count_minus_ngd_count
  ]

theorem zero_signed_delta_iff_ngd_pgd_counts_balance
    (samples : List EvalTriple) :
    deltaSum samples = 0 ↔
      classCount isNGDTriple samples = classCount isPGDTriple samples := by
  rw [delta_sum_eq_pgd_count_minus_ngd_count]
  constructor <;> intro h <;> omega

theorem global_count_eq_local_count_iff_ngd_pgd_counts_balance
    (samples : List EvalTriple) :
    globalPassCount samples = localPassCount samples ↔
      classCount isNGDTriple samples = classCount isPGDTriple samples := by
  have hbalance := global_minus_local_count_eq_pgd_minus_ngd samples
  constructor
  · intro h
    have hzero :
        (globalPassCount samples : Int) - (localPassCount samples : Int) = 0 := by
      omega
    rw [hbalance] at hzero
    omega
  · intro h
    have hzero :
        (classCount isPGDTriple samples : Int) -
            (classCount isNGDTriple samples : Int) = 0 := by
      omega
    rw [← hbalance] at hzero
    omega
end Source
open Source
theorem E8_signed_defect_balance (samples : List EvalTriple) :
    deltaSum samples = (classCount isPGDTriple samples : Int) - (classCount isNGDTriple samples : Int) :=
  delta_sum_eq_pgd_count_minus_ngd_count samples
end WitnessedDifference.LggrISignedBalance
