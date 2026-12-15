import Aleph.«1.1.0.0.99.LggrIDefectMoments»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/LggrINgdExposure.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

namespace WitnessedDifference.LggrINgdExposure
open WitnessedDifference LggrIMetricDefinitions LggrIMetricDefinitions.Source LggrICountGap.Source LggrIZeroGate.Source LggrIDecomposition.Source LggrISignedBalance.Source
open PaperAE004 hiding EvalTriple isGlobalGreenTriple
namespace Source
def isLocalAndGlobalGreenTriple (t : EvalTriple) : Bool :=
  isLocalGreenTriple t && isGlobalGreenTriple t

def localAndGlobalGreenCount (samples : List EvalTriple) : Nat :=
  classCount isLocalAndGlobalGreenTriple samples

theorem pointwise_local_green_iff_lgg_or_ngd (t : EvalTriple) :
    isLocalGreenTriple t = true ↔
      isLocalAndGlobalGreenTriple t = true ∨ isNGDTriple t = true := by
  rcases t with ⟨e1, e2, eg⟩
  cases e1 <;> cases e2 <;> cases eg <;> decide

theorem local_pass_count_eq_lgg_count_plus_ngd_count
    (samples : List EvalTriple) :
    localPassCount samples =
      localAndGlobalGreenCount samples + classCount isNGDTriple samples := by
  induction samples with
  | nil => rfl
  | cons x xs ih =>
      have hx : (if isLocalGreenTriple x then 1 else 0) =
          (if isLocalAndGlobalGreenTriple x then 1 else 0) +
          (if isNGDTriple x then 1 else 0) := by
        rcases x with ⟨a,b,c⟩
        cases a <;> cases b <;> cases c <;> decide
      change (if isLocalGreenTriple x then 1 else 0) + localPassCount xs =
        ((if isLocalAndGlobalGreenTriple x then 1 else 0) + localAndGlobalGreenCount xs) +
        ((if isNGDTriple x then 1 else 0) + classCount isNGDTriple xs)
      omega

theorem ngd_count_le_local_pass_count (samples : List EvalTriple) :
    classCount isNGDTriple samples ≤ localPassCount samples := by
  have h := local_pass_count_eq_lgg_count_plus_ngd_count samples
  omega

theorem local_pass_count_zero_implies_ngd_count_zero
    (samples : List EvalTriple) :
    localPassCount samples = 0 → classCount isNGDTriple samples = 0 := by
  intro hzero
  have h := local_pass_count_eq_lgg_count_plus_ngd_count samples
  omega

theorem ngd_count_positive_implies_local_pass_count_positive
    (samples : List EvalTriple) :
    0 < classCount isNGDTriple samples → 0 < localPassCount samples := by
  intro hpos
  have h := ngd_count_le_local_pass_count samples
  omega
end Source
open Source
theorem E11_ngd_bounded_by_local_pass_count (samples : List EvalTriple) :
    classCount isNGDTriple samples ≤ localPassCount samples :=
  ngd_count_le_local_pass_count samples

theorem source_bound_from_omega (samples : List EvalTriple) :
    classCount isNGDTriple samples ≤ localPassCount samples := by
  rw [LggrICountGap.source_local_count,source_class_count _ _ _ source_ngd]
  exact EvaluatorGluingDefect.ngd_le_local_passes (samples.map toOmega)

theorem source_lgg (t : EvalTriple) :
    isLocalAndGlobalGreenTriple t =
      (EvaluatorGluingDefect.loc (toOmega t) && EvaluatorGluingDefect.gpass (toOmega t)) := by
  rcases t with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> rfl

theorem source_lgg_count (samples : List EvalTriple) :
    localAndGlobalGreenCount samples =
      EvaluatorGluingDefect.cnt (fun t => EvaluatorGluingDefect.loc t && EvaluatorGluingDefect.gpass t)
        (samples.map toOmega) :=
  source_class_count samples _ _ source_lgg

end WitnessedDifference.LggrINgdExposure
