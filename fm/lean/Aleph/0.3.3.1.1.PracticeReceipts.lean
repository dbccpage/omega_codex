import Aleph.«0.3.0.3.0.FinitePractice»
import Aleph.«0.3.1.0.0.MemoryRecall»
import Aleph.«0.3.0.4.0.PoolRefusal»
import Aleph.«0.3.1.3.0.RecordedReceipts»

/-!
# Replaying the memory and pool receipts

The memory run stores the correction after each question and consults the
earliest previously encountered occasion with the current report. The pool
run applies the original one-feature learner to the ordered input stream.
Repeated refused pairs contribute one retained residual per distinct pair.
-/

namespace Aleph.PracticeReceipts

structure MemoryRun where
  practice : FinitePractice.State := FinitePractice.bare
  memory : List (Fin 4 × Nat) := []
  wrong : Nat := 0
  refusals : Nat := 0

def ask (lesson : FinitePractice.Lesson) (run : MemoryRun) (x : Fin 4) : MemoryRun :=
  let nextMemory := run.memory ++ [(x, FinitePractice.parity x)]
  match MemoryRecall.«recall» ⟨FinitePractice.report run.practice⟩ run.memory x with
  | none => {run with memory := nextMemory, refusals := run.refusals + 1}
  | some (a, answer) =>
    { run with
      practice := FinitePractice.learn lesson run.practice (a, x)
      memory := nextMemory
      wrong := run.wrong + (if answer = FinitePractice.parity x then 0 else 1) }

def memoryReceipt (lesson : FinitePractice.Lesson) (questions : List (Fin 4)) :
    RecordedReceipts.Receipt :=
  let done := questions.foldl (ask lesson) {}
  { occasions := questions.length, wrongReplies := done.wrong, refusals := done.refusals,
    mistakesRetained := done.practice.ledger.length,
    obstructionsBefore := FinitePractice.obstructions FinitePractice.bare FinitePractice.world4,
    obstructionsAfter := FinitePractice.obstructions done.practice FinitePractice.world4 }

theorem replayed_memory :
    memoryReceipt FinitePractice.byNeed FinitePractice.twoPasses = RecordedReceipts.counted 1 1 ∧
    memoryReceipt FinitePractice.byIdentity FinitePractice.twoPasses = RecordedReceipts.counted 3 3 ∧
    memoryReceipt FinitePractice.poolLesson FinitePractice.twoPasses = RecordedReceipts.counted 2 2 := by
  decide

def recordedVerdict : PoolRefusal.PoolVerdict → RecordedReceipts.PoolVerdict
  | .confirmed => .confirmed
  | .resolved => .resolved
  | .refused => .refused

abbrev PoolState := PoolRefusal.PoolAleph (Fin 4)

def runPool (s : PoolState) (stream : List (Fin 4 × Fin 4)) :
    List RecordedReceipts.PoolVerdict × PoolState :=
  match stream with
  | [] => ([], s)
  | e :: more =>
    let pool := [FinitePractice.isZero]
    let verdict := PoolRefusal.poolVerdict FinitePractice.parity pool s e
    let next := PoolRefusal.poolLearn FinitePractice.parity pool s e
    let (verdicts, done) := runPool next more
    (recordedVerdict verdict :: verdicts, done)

def poolStart : PoolState := ⟨⟨[], []⟩, []⟩

def active (s : PoolState) : Nat :=
  FinitePractice.obstructions ⟨s.self.features, s.self.ledger⟩ FinitePractice.world4

/-- The five recorded questions leave four active directed errors, but only
two distinct refused pairs have actually entered the residual store. -/
theorem replayed_pool_stream :
    let (verdicts, done) := runPool poolStart RecordedReceipts.poolStream
    verdicts = RecordedReceipts.poolStreamPositions.map RecordedReceipts.poolVerdictAt ∧
      done.self.ledger.length = 1 ∧ done.residual.length = 2 ∧
      active poolStart = 8 ∧ active done = 4 := by decide

/-- Finishing the census of all ordered pairs registers the other two residuals
and gives the four fields of the recorded residual row. -/
theorem replayed_pool_census :
    let pairs := FinitePractice.pairsWith FinitePractice.world4 FinitePractice.world4
    let (_, done) := runPool poolStart (RecordedReceipts.poolStream ++ pairs)
    (done.self.ledger.length, done.residual.length, active poolStart, active done) =
      RecordedReceipts.poolResidual := by decide

#print axioms replayed_memory
#print axioms replayed_pool_stream
#print axioms replayed_pool_census

end Aleph.PracticeReceipts
