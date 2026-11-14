import WitnessedDifference.LggrITwoRateDashboard
namespace E10HistoricalPrereqs
open WitnessedDifference LggrIMetricDefinitions.Source LggrICountGap.Source LggrIZeroGate.Source PaperAE004
theorem pointwise_egd_iff_ngd_or_pgd (t : EvalTriple) :
    isEGDTriple t = true ↔ isNGDTriple t = true ∨ isPGDTriple t = true := by
  rcases t with ⟨e1, e2, eg⟩
  cases e1 <;> cases e2 <;> cases eg <;> decide

theorem egd_count_eq_ngd_plus_pgd (samples : List EvalTriple) :
    egdCount samples =
      classCount isNGDTriple samples + classCount isPGDTriple samples := by
  induction samples with
  | nil =>
      rfl
  | cons x xs ih =>
      have ih' : classCount isEGDTriple xs =
          classCount isNGDTriple xs + classCount isPGDTriple xs := by
        simpa [egdCount] using ih
      rcases x with ⟨e1, e2, eg⟩
      cases e1 <;> cases e2 <;> cases eg <;>
        simp [
          egdCount,
          classCount,
          isEGDTriple,
          isNGDTriple,
          isPGDTriple,
          isNGD,
          isPGD,
          deltaEval,
          localProduct,
          b2i,
          Nat.add_assoc,
          Nat.add_left_comm
        ]
      all_goals omega

theorem egd_zdr_count_partition (samples : List EvalTriple) :
    egdCount samples + classCount isZDRTriple samples = samples.length := by
  induction samples with
  | nil =>
      rfl
  | cons x xs ih =>
      have ih' :
          classCount isEGDTriple xs + classCount isZDRTriple xs = xs.length := by
        simpa [egdCount] using ih
      rcases x with ⟨e1, e2, eg⟩
      cases e1 <;> cases e2 <;> cases eg <;>
        simp [
          egdCount,
          classCount,
          isEGDTriple,
          isNGDTriple,
          isPGDTriple,
          isZDRTriple,
          isNGD,
          isPGD,
          isZDR,
          deltaEval,
          localProduct,
          b2i,
          Nat.add_assoc,
          Nat.add_left_comm
        ]
      all_goals omega

theorem egd_count_eq_length_minus_zdr_count (samples : List EvalTriple) :
    egdCount samples = samples.length - classCount isZDRTriple samples := by
  have h := egd_zdr_count_partition samples
  omega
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
        (classCount isNGDTriple samples : Int) := by
  induction samples with
  | nil =>
      rfl
  | cons x xs ih =>
      calc
        deltaSum (x :: xs)
            = deltaEval x.e1 x.e2 x.eg + deltaSum xs := by
              rw [deltaSum_cons]
        _ = ((if isPGDTriple x then (1 : Int) else 0) -
                (if isNGDTriple x then (1 : Int) else 0)) +
              ((classCount isPGDTriple xs : Int) -
                (classCount isNGDTriple xs : Int)) := by
              rw [pointwise_delta_eq_pgd_minus_ngd_indicator, ih]
        _ = (classCount isPGDTriple (x :: xs) : Int) -
              (classCount isNGDTriple (x :: xs) : Int) := by
              rcases x with ⟨e1, e2, eg⟩
              cases e1 <;> cases e2 <;> cases eg <;>
                simp [
                  classCount,
                  isNGDTriple,
                  isPGDTriple,
                  isNGD,
                  isPGD,
                  deltaEval,
                  localProduct,
                  b2i
                ]
              all_goals omega

theorem global_minus_local_count_eq_delta_sum
    (samples : List EvalTriple) :
    (globalPassCount samples : Int) - (localPassCount samples : Int) =
      deltaSum samples := by
  induction samples with
  | nil =>
      rfl
  | cons x xs ih =>
      calc
        (globalPassCount (x :: xs) : Int) -
            (localPassCount (x :: xs) : Int)
            =
              ((if isGlobalGreenTriple x then (1 : Int) else 0) +
                  (globalPassCount xs : Int)) -
                ((if isLocalGreenTriple x then (1 : Int) else 0) +
                  (localPassCount xs : Int)) := by
              rw [globalPassCount_cons, localPassCount_cons]
              rcases x with ⟨e1, e2, eg⟩
              cases e1 <;> cases e2 <;> cases eg <;>
                simp [isGlobalGreenTriple, isLocalGreenTriple, localProduct, b2i]
        _ = ((if isGlobalGreenTriple x then (1 : Int) else 0) -
                (if isLocalGreenTriple x then (1 : Int) else 0)) +
              ((globalPassCount xs : Int) - (localPassCount xs : Int)) := by
              omega
        _ = deltaEval x.e1 x.e2 x.eg + deltaSum xs := by
              rw [pointwise_global_minus_local_indicator_eq_delta, ih]
        _ = deltaSum (x :: xs) := by
              rw [deltaSum_cons]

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
end E10HistoricalPrereqs
namespace E10HistoricalAudit
open WitnessedDifference LggrIMetricDefinitions.Source LggrICountGap.Source LggrIZeroGate.Source PaperAE004 E10HistoricalPrereqs
theorem egd_plus_delta_eq_twice_pgd_count (samples : List EvalTriple) :
    (egdCount samples : Int) + deltaSum samples =
      2 * (classCount isPGDTriple samples : Int) := by
  have hE := egd_count_eq_ngd_plus_pgd samples
  have hD := delta_sum_eq_pgd_count_minus_ngd_count samples
  omega

theorem egd_minus_delta_eq_twice_ngd_count (samples : List EvalTriple) :
    (egdCount samples : Int) - deltaSum samples =
      2 * (classCount isNGDTriple samples : Int) := by
  have hE := egd_count_eq_ngd_plus_pgd samples
  have hD := delta_sum_eq_pgd_count_minus_ngd_count samples
  omega

theorem same_egd_and_delta_sum_imply_same_ngd_pgd_counts
    (xs ys : List EvalTriple)
    (hE : egdCount xs = egdCount ys)
    (hD : deltaSum xs = deltaSum ys) :
    classCount isNGDTriple xs = classCount isNGDTriple ys ∧
      classCount isPGDTriple xs = classCount isPGDTriple ys := by
  have hPxs := egd_plus_delta_eq_twice_pgd_count xs
  have hPys := egd_plus_delta_eq_twice_pgd_count ys
  have hNxs := egd_minus_delta_eq_twice_ngd_count xs
  have hNys := egd_minus_delta_eq_twice_ngd_count ys
  constructor <;> omega

theorem same_length_egd_and_delta_sum_imply_same_defect_partition
    (xs ys : List EvalTriple)
    (hLen : xs.length = ys.length)
    (hE : egdCount xs = egdCount ys)
    (hD : deltaSum xs = deltaSum ys) :
    classCount isNGDTriple xs = classCount isNGDTriple ys ∧
      classCount isPGDTriple xs = classCount isPGDTriple ys ∧
      classCount isZDRTriple xs = classCount isZDRTriple ys := by
  have hNP := same_egd_and_delta_sum_imply_same_ngd_pgd_counts xs ys hE hD
  have hZxs := egd_zdr_count_partition xs
  have hZys := egd_zdr_count_partition ys
  constructor
  · exact hNP.left
  · constructor
    · exact hNP.right
    · omega
theorem E10_defect_moment_reconstruction (samples : List EvalTriple) :
    (classCount isEGDTriple samples : Int) + deltaSum samples = 2 * (classCount isPGDTriple samples : Int) ∧
    (classCount isEGDTriple samples : Int) - deltaSum samples = 2 * (classCount isNGDTriple samples : Int) :=
  ⟨egd_plus_delta_eq_twice_pgd_count samples, egd_minus_delta_eq_twice_ngd_count samples⟩
#print axioms egd_plus_delta_eq_twice_pgd_count
#print axioms egd_minus_delta_eq_twice_ngd_count
#print axioms same_egd_and_delta_sum_imply_same_ngd_pgd_counts
#print axioms same_length_egd_and_delta_sum_imply_same_defect_partition
#print axioms E10_defect_moment_reconstruction
end E10HistoricalAudit
