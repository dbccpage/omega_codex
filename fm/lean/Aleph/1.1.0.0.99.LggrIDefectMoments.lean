import Aleph.«1.1.0.0.111.LggrISignedBalance»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/LggrIDefectMoments.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

namespace WitnessedDifference.LggrIDefectMoments
open WitnessedDifference LggrIMetricDefinitions LggrIMetricDefinitions.Source LggrICountGap.Source LggrIZeroGate.Source LggrIDecomposition.Source LggrISignedBalance.Source
open PaperAE004 hiding EvalTriple isGlobalGreenTriple
namespace Source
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
end Source
open Source
theorem E10_defect_moment_reconstruction (samples : List EvalTriple) :
    (classCount isEGDTriple samples : Int) + deltaSum samples = 2 * (classCount isPGDTriple samples : Int) ∧
    (classCount isEGDTriple samples : Int) - deltaSum samples = 2 * (classCount isNGDTriple samples : Int) :=
  ⟨egd_plus_delta_eq_twice_pgd_count samples, egd_minus_delta_eq_twice_ngd_count samples⟩

theorem source_moments_from_omega (samples : List EvalTriple) :
    (egdCount samples : Int) + deltaSum samples = 2 * (classCount isPGDTriple samples : Int) ∧
    (egdCount samples : Int) - deltaSum samples = 2 * (classCount isNGDTriple samples : Int) := by
  constructor
  · rw [LggrIZeroGate.source_egd_count,LggrICountGap.source_delta_sum,source_class_count _ _ _ source_pgd]
    exact EvaluatorGluingDefect.egd_add_sumDelta (samples.map toOmega)
  · rw [LggrIZeroGate.source_egd_count,LggrICountGap.source_delta_sum,source_class_count _ _ _ source_ngd]
    exact EvaluatorGluingDefect.egd_sub_sumDelta (samples.map toOmega)

theorem source_half_recovery (samples : List EvalTriple) :
    ((egdCount samples : Int) + deltaSum samples) / 2 = (classCount isPGDTriple samples : Int) ∧
    ((egdCount samples : Int) - deltaSum samples) / 2 = (classCount isNGDTriple samples : Int) := by
  have h := source_moments_from_omega samples
  constructor
  · rw [h.1]; exact Int.mul_ediv_cancel_left _ (by decide)
  · rw [h.2]; exact Int.mul_ediv_cancel_left _ (by decide)

theorem source_moment_admissibility (samples : List EvalTriple) :
    egdCount samples ≤ samples.length ∧
    -(egdCount samples : Int) ≤ deltaSum samples ∧
    deltaSum samples ≤ (egdCount samples : Int) ∧
    ((egdCount samples : Int) + deltaSum samples) % 2 = 0 ∧
    ((egdCount samples : Int) - deltaSum samples) % 2 = 0 := by
  have h := source_moments_from_omega samples
  have hz := LggrIDecomposition.Source.egd_zdr_count_partition samples
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · rw [h.1]; exact Int.mul_emod_right _ _
  · rw [h.2]; exact Int.mul_emod_right _ _

theorem guarded_moment_reconstruction (n e : Nat) (d : Int)
    (hlen : e ≤ n) (hlo : -(e : Int) ≤ d) (hhi : d ≤ (e : Int))
    (hpar : ((e : Int) + d) % 2 = 0) :
    0 ≤ ((e : Int) + d) / 2 ∧
    0 ≤ ((e : Int) - d) / 2 ∧
    ((e : Int) + d) / 2 + ((e : Int) - d) / 2 = (e : Int) ∧
    ((e : Int) + d) / 2 - ((e : Int) - d) / 2 = d ∧
    (n - e) + e = n := by
  suffices finish : ∀ p : Int, 2 * p = (e : Int) + d →
      0 ≤ p ∧ 0 ≤ ((e : Int) - d) / 2 ∧
      p + ((e : Int) - d) / 2 = (e : Int) ∧
      p - ((e : Int) - d) / 2 = d ∧ (n - e) + e = n by
    exact finish _ (Int.mul_ediv_cancel_of_emod_eq_zero hpar)
  clear hpar
  intro p hp
  have heq : (e : Int) - d = 2 * ((e : Int) - p) := by omega
  simp only [heq, Int.mul_ediv_cancel_left (a := 2) ((e : Int) - p) (by decide)]
  exact ⟨by omega, by omega, by omega, by omega, Nat.sub_add_cancel hlen⟩

end WitnessedDifference.LggrIDefectMoments
