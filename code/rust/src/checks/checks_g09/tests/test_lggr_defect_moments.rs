//! E10 complete source proof, exact fixture and actual Lean mutation custody.
use codex_check_common::recorded_path;
use checks_g09::lean_mutation::{Harness, Mutation};
use codex_check_common::{repo_root, sha256_hex};
const H: Harness = Harness {
    prebuild: Some("WitnessedDifference.LggrIDefectMoments"),
    ..Harness::new(
        "lean4/WitnessedDifference/LggrIDefectMoments.lean",
        "LggrE10Mutant.lean",
    )
};
const MUTATIONS: &[Mutation] = &[
    ("source_plus_sign", "theorem egd_plus_delta_eq_twice_pgd_count (samples : List EvalTriple) :\n    (egdCount samples : Int) + deltaSum samples =\n      2 * (classCount isPGDTriple samples : Int) := by\n  have hE := egd_count_eq_ngd_plus_pgd samples\n  have hD := delta_sum_eq_pgd_count_minus_ngd_count samples\n  omega", "theorem egd_plus_delta_eq_twice_pgd_count (samples : List EvalTriple) :\n    (egdCount samples : Int) - deltaSum samples =\n      2 * (classCount isPGDTriple samples : Int) := by\n  have hE := egd_count_eq_ngd_plus_pgd samples\n  have hD := delta_sum_eq_pgd_count_minus_ngd_count samples\n  omega"),
    ("source_minus_sign", "theorem egd_minus_delta_eq_twice_ngd_count (samples : List EvalTriple) :\n    (egdCount samples : Int) - deltaSum samples =\n      2 * (classCount isNGDTriple samples : Int) := by\n  have hE := egd_count_eq_ngd_plus_pgd samples\n  have hD := delta_sum_eq_pgd_count_minus_ngd_count samples\n  omega", "theorem egd_minus_delta_eq_twice_ngd_count (samples : List EvalTriple) :\n    (egdCount samples : Int) + deltaSum samples =\n      2 * (classCount isNGDTriple samples : Int) := by\n  have hE := egd_count_eq_ngd_plus_pgd samples\n  have hD := delta_sum_eq_pgd_count_minus_ngd_count samples\n  omega"),
    ("source_uniqueness_missing_signed", "theorem same_egd_and_delta_sum_imply_same_ngd_pgd_counts\n    (xs ys : List EvalTriple)\n    (hE : egdCount xs = egdCount ys)\n    (hD : deltaSum xs = deltaSum ys) :\n    classCount isNGDTriple xs = classCount isNGDTriple ys ∧\n      classCount isPGDTriple xs = classCount isPGDTriple ys := by\n  have hPxs := egd_plus_delta_eq_twice_pgd_count xs\n  have hPys := egd_plus_delta_eq_twice_pgd_count ys\n  have hNxs := egd_minus_delta_eq_twice_ngd_count xs\n  have hNys := egd_minus_delta_eq_twice_ngd_count ys\n  constructor <;> omega", "theorem same_egd_and_delta_sum_imply_same_ngd_pgd_counts\n    (xs ys : List EvalTriple)\n    (hE : egdCount xs = egdCount ys)\n    (hD : deltaSum xs = deltaSum xs) :\n    classCount isNGDTriple xs = classCount isNGDTriple ys ∧\n      classCount isPGDTriple xs = classCount isPGDTriple ys := by\n  have hPxs := egd_plus_delta_eq_twice_pgd_count xs\n  have hPys := egd_plus_delta_eq_twice_pgd_count ys\n  have hNxs := egd_minus_delta_eq_twice_ngd_count xs\n  have hNys := egd_minus_delta_eq_twice_ngd_count ys\n  constructor <;> omega"),
    ("source_zdr_missing_length", "theorem same_length_egd_and_delta_sum_imply_same_defect_partition\n    (xs ys : List EvalTriple)\n    (hLen : xs.length = ys.length)\n    (hE : egdCount xs = egdCount ys)\n    (hD : deltaSum xs = deltaSum ys) :\n    classCount isNGDTriple xs = classCount isNGDTriple ys ∧\n      classCount isPGDTriple xs = classCount isPGDTriple ys ∧\n      classCount isZDRTriple xs = classCount isZDRTriple ys := by\n  have hNP := same_egd_and_delta_sum_imply_same_ngd_pgd_counts xs ys hE hD\n  have hZxs := egd_zdr_count_partition xs\n  have hZys := egd_zdr_count_partition ys\n  constructor\n  · exact hNP.left\n  · constructor\n    · exact hNP.right\n    · omega", "theorem same_length_egd_and_delta_sum_imply_same_defect_partition\n    (xs ys : List EvalTriple)\n    (hLen : xs.length = xs.length)\n    (hE : egdCount xs = egdCount ys)\n    (hD : deltaSum xs = deltaSum ys) :\n    classCount isNGDTriple xs = classCount isNGDTriple ys ∧\n      classCount isPGDTriple xs = classCount isPGDTriple ys ∧\n      classCount isZDRTriple xs = classCount isZDRTriple ys := by\n  have hNP := same_egd_and_delta_sum_imply_same_ngd_pgd_counts xs ys hE hD\n  have hZxs := egd_zdr_count_partition xs\n  have hZys := egd_zdr_count_partition ys\n  constructor\n  · exact hNP.left\n  · constructor\n    · exact hNP.right\n    · omega"),
    ("root_PGD", "theorem E10_defect_moment_reconstruction (samples : List EvalTriple) :\n    (classCount isEGDTriple samples : Int) + deltaSum samples = 2 * (classCount isPGDTriple samples : Int) ∧\n    (classCount isEGDTriple samples : Int) - deltaSum samples = 2 * (classCount isNGDTriple samples : Int) :=\n  ⟨egd_plus_delta_eq_twice_pgd_count samples, egd_minus_delta_eq_twice_ngd_count samples⟩", "theorem E10_defect_moment_reconstruction (samples : List EvalTriple) :\n    (classCount isEGDTriple samples : Int) + deltaSum samples = 3 * (classCount isPGDTriple samples : Int) ∧\n    (classCount isEGDTriple samples : Int) - deltaSum samples = 2 * (classCount isNGDTriple samples : Int) :=\n  ⟨egd_plus_delta_eq_twice_pgd_count samples, egd_minus_delta_eq_twice_ngd_count samples⟩"),
    ("root_NGD", "theorem E10_defect_moment_reconstruction (samples : List EvalTriple) :\n    (classCount isEGDTriple samples : Int) + deltaSum samples = 2 * (classCount isPGDTriple samples : Int) ∧\n    (classCount isEGDTriple samples : Int) - deltaSum samples = 2 * (classCount isNGDTriple samples : Int) :=\n  ⟨egd_plus_delta_eq_twice_pgd_count samples, egd_minus_delta_eq_twice_ngd_count samples⟩", "theorem E10_defect_moment_reconstruction (samples : List EvalTriple) :\n    (classCount isEGDTriple samples : Int) + deltaSum samples = 2 * (classCount isPGDTriple samples : Int) ∧\n    (classCount isEGDTriple samples : Int) - deltaSum samples = 3 * (classCount isNGDTriple samples : Int) :=\n  ⟨egd_plus_delta_eq_twice_pgd_count samples, egd_minus_delta_eq_twice_ngd_count samples⟩"),
    ("omega_PGD", "theorem source_moments_from_omega (samples : List EvalTriple) :\n    (egdCount samples : Int) + deltaSum samples = 2 * (classCount isPGDTriple samples : Int) ∧\n    (egdCount samples : Int) - deltaSum samples = 2 * (classCount isNGDTriple samples : Int) := by\n  constructor\n  · rw [LggrIZeroGate.source_egd_count,LggrICountGap.source_delta_sum,source_class_count _ _ _ source_pgd]\n    exact EvaluatorGluingDefect.egd_add_sumDelta (samples.map toOmega)\n  · rw [LggrIZeroGate.source_egd_count,LggrICountGap.source_delta_sum,source_class_count _ _ _ source_ngd]\n    exact EvaluatorGluingDefect.egd_sub_sumDelta (samples.map toOmega)", "theorem source_moments_from_omega (samples : List EvalTriple) :\n    (egdCount samples : Int) + deltaSum samples = 3 * (classCount isPGDTriple samples : Int) ∧\n    (egdCount samples : Int) - deltaSum samples = 2 * (classCount isNGDTriple samples : Int) := by\n  constructor\n  · rw [LggrIZeroGate.source_egd_count,LggrICountGap.source_delta_sum,source_class_count _ _ _ source_pgd]\n    exact EvaluatorGluingDefect.egd_add_sumDelta (samples.map toOmega)\n  · rw [LggrIZeroGate.source_egd_count,LggrICountGap.source_delta_sum,source_class_count _ _ _ source_ngd]\n    exact EvaluatorGluingDefect.egd_sub_sumDelta (samples.map toOmega)"),
    ("omega_NGD", "theorem source_moments_from_omega (samples : List EvalTriple) :\n    (egdCount samples : Int) + deltaSum samples = 2 * (classCount isPGDTriple samples : Int) ∧\n    (egdCount samples : Int) - deltaSum samples = 2 * (classCount isNGDTriple samples : Int) := by\n  constructor\n  · rw [LggrIZeroGate.source_egd_count,LggrICountGap.source_delta_sum,source_class_count _ _ _ source_pgd]\n    exact EvaluatorGluingDefect.egd_add_sumDelta (samples.map toOmega)\n  · rw [LggrIZeroGate.source_egd_count,LggrICountGap.source_delta_sum,source_class_count _ _ _ source_ngd]\n    exact EvaluatorGluingDefect.egd_sub_sumDelta (samples.map toOmega)", "theorem source_moments_from_omega (samples : List EvalTriple) :\n    (egdCount samples : Int) + deltaSum samples = 2 * (classCount isPGDTriple samples : Int) ∧\n    (egdCount samples : Int) - deltaSum samples = 3 * (classCount isNGDTriple samples : Int) := by\n  constructor\n  · rw [LggrIZeroGate.source_egd_count,LggrICountGap.source_delta_sum,source_class_count _ _ _ source_pgd]\n    exact EvaluatorGluingDefect.egd_add_sumDelta (samples.map toOmega)\n  · rw [LggrIZeroGate.source_egd_count,LggrICountGap.source_delta_sum,source_class_count _ _ _ source_ngd]\n    exact EvaluatorGluingDefect.egd_sub_sumDelta (samples.map toOmega)"),
    ("half_plus", "theorem source_half_recovery (samples : List EvalTriple) :\n    ((egdCount samples : Int) + deltaSum samples) / 2 = (classCount isPGDTriple samples : Int) ∧\n    ((egdCount samples : Int) - deltaSum samples) / 2 = (classCount isNGDTriple samples : Int) := by\n  have h := source_moments_from_omega samples\n  constructor\n  · rw [h.1]; exact Int.mul_ediv_cancel_left _ (by decide)\n  · rw [h.2]; exact Int.mul_ediv_cancel_left _ (by decide)", "theorem source_half_recovery (samples : List EvalTriple) :\n    ((egdCount samples : Int) + deltaSum samples) / 3 = (classCount isPGDTriple samples : Int) ∧\n    ((egdCount samples : Int) - deltaSum samples) / 2 = (classCount isNGDTriple samples : Int) := by\n  have h := source_moments_from_omega samples\n  constructor\n  · rw [h.1]; exact Int.mul_ediv_cancel_left _ (by decide)\n  · rw [h.2]; exact Int.mul_ediv_cancel_left _ (by decide)"),
    ("half_minus", "theorem source_half_recovery (samples : List EvalTriple) :\n    ((egdCount samples : Int) + deltaSum samples) / 2 = (classCount isPGDTriple samples : Int) ∧\n    ((egdCount samples : Int) - deltaSum samples) / 2 = (classCount isNGDTriple samples : Int) := by\n  have h := source_moments_from_omega samples\n  constructor\n  · rw [h.1]; exact Int.mul_ediv_cancel_left _ (by decide)\n  · rw [h.2]; exact Int.mul_ediv_cancel_left _ (by decide)", "theorem source_half_recovery (samples : List EvalTriple) :\n    ((egdCount samples : Int) + deltaSum samples) / 2 = (classCount isPGDTriple samples : Int) ∧\n    ((egdCount samples : Int) - deltaSum samples) / 3 = (classCount isNGDTriple samples : Int) := by\n  have h := source_moments_from_omega samples\n  constructor\n  · rw [h.1]; exact Int.mul_ediv_cancel_left _ (by decide)\n  · rw [h.2]; exact Int.mul_ediv_cancel_left _ (by decide)"),
    ("strict_length", "theorem source_moment_admissibility (samples : List EvalTriple) :\n    egdCount samples ≤ samples.length ∧\n    -(egdCount samples : Int) ≤ deltaSum samples ∧\n    deltaSum samples ≤ (egdCount samples : Int) ∧\n    ((egdCount samples : Int) + deltaSum samples) % 2 = 0 ∧\n    ((egdCount samples : Int) - deltaSum samples) % 2 = 0 := by\n  have h := source_moments_from_omega samples\n  have hz := LggrIDecomposition.Source.egd_zdr_count_partition samples\n  refine ⟨by omega, by omega, by omega, ?_, ?_⟩\n  · rw [h.1]; exact Int.mul_emod_right _ _\n  · rw [h.2]; exact Int.mul_emod_right _ _", "theorem source_moment_admissibility (samples : List EvalTriple) :\n    egdCount samples < samples.length ∧\n    -(egdCount samples : Int) ≤ deltaSum samples ∧\n    deltaSum samples ≤ (egdCount samples : Int) ∧\n    ((egdCount samples : Int) + deltaSum samples) % 2 = 0 ∧\n    ((egdCount samples : Int) - deltaSum samples) % 2 = 0 := by\n  have h := source_moments_from_omega samples\n  have hz := LggrIDecomposition.Source.egd_zdr_count_partition samples\n  refine ⟨by omega, by omega, by omega, ?_, ?_⟩\n  · rw [h.1]; exact Int.mul_emod_right _ _\n  · rw [h.2]; exact Int.mul_emod_right _ _"),
    ("odd_parity", "theorem source_moment_admissibility (samples : List EvalTriple) :\n    egdCount samples ≤ samples.length ∧\n    -(egdCount samples : Int) ≤ deltaSum samples ∧\n    deltaSum samples ≤ (egdCount samples : Int) ∧\n    ((egdCount samples : Int) + deltaSum samples) % 2 = 0 ∧\n    ((egdCount samples : Int) - deltaSum samples) % 2 = 0 := by\n  have h := source_moments_from_omega samples\n  have hz := LggrIDecomposition.Source.egd_zdr_count_partition samples\n  refine ⟨by omega, by omega, by omega, ?_, ?_⟩\n  · rw [h.1]; exact Int.mul_emod_right _ _\n  · rw [h.2]; exact Int.mul_emod_right _ _", "theorem source_moment_admissibility (samples : List EvalTriple) :\n    egdCount samples ≤ samples.length ∧\n    -(egdCount samples : Int) ≤ deltaSum samples ∧\n    deltaSum samples ≤ (egdCount samples : Int) ∧\n    ((egdCount samples : Int) + deltaSum samples) % 2 = 1 ∧\n    ((egdCount samples : Int) - deltaSum samples) % 2 = 0 := by\n  have h := source_moments_from_omega samples\n  have hz := LggrIDecomposition.Source.egd_zdr_count_partition samples\n  refine ⟨by omega, by omega, by omega, ?_, ?_⟩\n  · rw [h.1]; exact Int.mul_emod_right _ _\n  · rw [h.2]; exact Int.mul_emod_right _ _"),
    ("guard_parity", "theorem guarded_moment_reconstruction (n e : Nat) (d : Int)\n    (hlen : e ≤ n) (hlo : -(e : Int) ≤ d) (hhi : d ≤ (e : Int))\n    (hpar : ((e : Int) + d) % 2 = 0) :\n    0 ≤ ((e : Int) + d) / 2 ∧\n    0 ≤ ((e : Int) - d) / 2 ∧\n    ((e : Int) + d) / 2 + ((e : Int) - d) / 2 = (e : Int) ∧\n    ((e : Int) + d) / 2 - ((e : Int) - d) / 2 = d ∧\n    (n - e) + e = n := by\n  suffices finish : ∀ p : Int, 2 * p = (e : Int) + d →\n      0 ≤ p ∧ 0 ≤ ((e : Int) - d) / 2 ∧\n      p + ((e : Int) - d) / 2 = (e : Int) ∧\n      p - ((e : Int) - d) / 2 = d ∧ (n - e) + e = n by\n    exact finish _ (Int.mul_ediv_cancel_of_emod_eq_zero hpar)\n  clear hpar\n  intro p hp\n  have heq : (e : Int) - d = 2 * ((e : Int) - p) := by omega\n  simp only [heq, Int.mul_ediv_cancel_left (a := 2) ((e : Int) - p) (by decide)]\n  exact ⟨by omega, by omega, by omega, by omega, Nat.sub_add_cancel hlen⟩", "theorem guarded_moment_reconstruction (n e : Nat) (d : Int)\n    (hlen : e ≤ n) (hlo : -(e : Int) ≤ d) (hhi : d ≤ (e : Int))\n    (hpar : ((e : Int) + d) % 2 = 1) :\n    0 ≤ ((e : Int) + d) / 2 ∧\n    0 ≤ ((e : Int) - d) / 2 ∧\n    ((e : Int) + d) / 2 + ((e : Int) - d) / 2 = (e : Int) ∧\n    ((e : Int) + d) / 2 - ((e : Int) - d) / 2 = d ∧\n    (n - e) + e = n := by\n  suffices finish : ∀ p : Int, 2 * p = (e : Int) + d →\n      0 ≤ p ∧ 0 ≤ ((e : Int) - d) / 2 ∧\n      p + ((e : Int) - d) / 2 = (e : Int) ∧\n      p - ((e : Int) - d) / 2 = d ∧ (n - e) + e = n by\n    exact finish _ (Int.mul_ediv_cancel_of_emod_eq_zero hpar)\n  clear hpar\n  intro p hp\n  have heq : (e : Int) - d = 2 * ((e : Int) - p) := by omega\n  simp only [heq, Int.mul_ediv_cancel_left (a := 2) ((e : Int) - p) (by decide)]\n  exact ⟨by omega, by omega, by omega, by omega, Nat.sub_add_cancel hlen⟩"),
    ("guard_length", "theorem guarded_moment_reconstruction (n e : Nat) (d : Int)\n    (hlen : e ≤ n) (hlo : -(e : Int) ≤ d) (hhi : d ≤ (e : Int))\n    (hpar : ((e : Int) + d) % 2 = 0) :\n    0 ≤ ((e : Int) + d) / 2 ∧\n    0 ≤ ((e : Int) - d) / 2 ∧\n    ((e : Int) + d) / 2 + ((e : Int) - d) / 2 = (e : Int) ∧\n    ((e : Int) + d) / 2 - ((e : Int) - d) / 2 = d ∧\n    (n - e) + e = n := by\n  suffices finish : ∀ p : Int, 2 * p = (e : Int) + d →\n      0 ≤ p ∧ 0 ≤ ((e : Int) - d) / 2 ∧\n      p + ((e : Int) - d) / 2 = (e : Int) ∧\n      p - ((e : Int) - d) / 2 = d ∧ (n - e) + e = n by\n    exact finish _ (Int.mul_ediv_cancel_of_emod_eq_zero hpar)\n  clear hpar\n  intro p hp\n  have heq : (e : Int) - d = 2 * ((e : Int) - p) := by omega\n  simp only [heq, Int.mul_ediv_cancel_left (a := 2) ((e : Int) - p) (by decide)]\n  exact ⟨by omega, by omega, by omega, by omega, Nat.sub_add_cancel hlen⟩", "theorem guarded_moment_reconstruction (n e : Nat) (d : Int)\n    (hlen : n ≤ e) (hlo : -(e : Int) ≤ d) (hhi : d ≤ (e : Int))\n    (hpar : ((e : Int) + d) % 2 = 0) :\n    0 ≤ ((e : Int) + d) / 2 ∧\n    0 ≤ ((e : Int) - d) / 2 ∧\n    ((e : Int) + d) / 2 + ((e : Int) - d) / 2 = (e : Int) ∧\n    ((e : Int) + d) / 2 - ((e : Int) - d) / 2 = d ∧\n    (n - e) + e = n := by\n  suffices finish : ∀ p : Int, 2 * p = (e : Int) + d →\n      0 ≤ p ∧ 0 ≤ ((e : Int) - d) / 2 ∧\n      p + ((e : Int) - d) / 2 = (e : Int) ∧\n      p - ((e : Int) - d) / 2 = d ∧ (n - e) + e = n by\n    exact finish _ (Int.mul_ediv_cancel_of_emod_eq_zero hpar)\n  clear hpar\n  intro p hp\n  have heq : (e : Int) - d = 2 * ((e : Int) - p) := by omega\n  simp only [heq, Int.mul_ediv_cancel_left (a := 2) ((e : Int) - p) (by decide)]\n  exact ⟨by omega, by omega, by omega, by omega, Nat.sub_add_cancel hlen⟩"),
    ("guard_lower_bound", "theorem guarded_moment_reconstruction (n e : Nat) (d : Int)\n    (hlen : e ≤ n) (hlo : -(e : Int) ≤ d) (hhi : d ≤ (e : Int))\n    (hpar : ((e : Int) + d) % 2 = 0) :\n    0 ≤ ((e : Int) + d) / 2 ∧\n    0 ≤ ((e : Int) - d) / 2 ∧\n    ((e : Int) + d) / 2 + ((e : Int) - d) / 2 = (e : Int) ∧\n    ((e : Int) + d) / 2 - ((e : Int) - d) / 2 = d ∧\n    (n - e) + e = n := by\n  suffices finish : ∀ p : Int, 2 * p = (e : Int) + d →\n      0 ≤ p ∧ 0 ≤ ((e : Int) - d) / 2 ∧\n      p + ((e : Int) - d) / 2 = (e : Int) ∧\n      p - ((e : Int) - d) / 2 = d ∧ (n - e) + e = n by\n    exact finish _ (Int.mul_ediv_cancel_of_emod_eq_zero hpar)\n  clear hpar\n  intro p hp\n  have heq : (e : Int) - d = 2 * ((e : Int) - p) := by omega\n  simp only [heq, Int.mul_ediv_cancel_left (a := 2) ((e : Int) - p) (by decide)]\n  exact ⟨by omega, by omega, by omega, by omega, Nat.sub_add_cancel hlen⟩", "theorem guarded_moment_reconstruction (n e : Nat) (d : Int)\n    (hlen : e ≤ n) (hlo : d ≤ -(e : Int)) (hhi : d ≤ (e : Int))\n    (hpar : ((e : Int) + d) % 2 = 0) :\n    0 ≤ ((e : Int) + d) / 2 ∧\n    0 ≤ ((e : Int) - d) / 2 ∧\n    ((e : Int) + d) / 2 + ((e : Int) - d) / 2 = (e : Int) ∧\n    ((e : Int) + d) / 2 - ((e : Int) - d) / 2 = d ∧\n    (n - e) + e = n := by\n  suffices finish : ∀ p : Int, 2 * p = (e : Int) + d →\n      0 ≤ p ∧ 0 ≤ ((e : Int) - d) / 2 ∧\n      p + ((e : Int) - d) / 2 = (e : Int) ∧\n      p - ((e : Int) - d) / 2 = d ∧ (n - e) + e = n by\n    exact finish _ (Int.mul_ediv_cancel_of_emod_eq_zero hpar)\n  clear hpar\n  intro p hp\n  have heq : (e : Int) - d = 2 * ((e : Int) - p) := by omega\n  simp only [heq, Int.mul_ediv_cancel_left (a := 2) ((e : Int) - p) (by decide)]\n  exact ⟨by omega, by omega, by omega, by omega, Nat.sub_add_cancel hlen⟩"),
    ("guard_upper_bound", "theorem guarded_moment_reconstruction (n e : Nat) (d : Int)\n    (hlen : e ≤ n) (hlo : -(e : Int) ≤ d) (hhi : d ≤ (e : Int))\n    (hpar : ((e : Int) + d) % 2 = 0) :\n    0 ≤ ((e : Int) + d) / 2 ∧\n    0 ≤ ((e : Int) - d) / 2 ∧\n    ((e : Int) + d) / 2 + ((e : Int) - d) / 2 = (e : Int) ∧\n    ((e : Int) + d) / 2 - ((e : Int) - d) / 2 = d ∧\n    (n - e) + e = n := by\n  suffices finish : ∀ p : Int, 2 * p = (e : Int) + d →\n      0 ≤ p ∧ 0 ≤ ((e : Int) - d) / 2 ∧\n      p + ((e : Int) - d) / 2 = (e : Int) ∧\n      p - ((e : Int) - d) / 2 = d ∧ (n - e) + e = n by\n    exact finish _ (Int.mul_ediv_cancel_of_emod_eq_zero hpar)\n  clear hpar\n  intro p hp\n  have heq : (e : Int) - d = 2 * ((e : Int) - p) := by omega\n  simp only [heq, Int.mul_ediv_cancel_left (a := 2) ((e : Int) - p) (by decide)]\n  exact ⟨by omega, by omega, by omega, by omega, Nat.sub_add_cancel hlen⟩", "theorem guarded_moment_reconstruction (n e : Nat) (d : Int)\n    (hlen : e ≤ n) (hlo : -(e : Int) ≤ d) (hhi : (e : Int) ≤ d)\n    (hpar : ((e : Int) + d) % 2 = 0) :\n    0 ≤ ((e : Int) + d) / 2 ∧\n    0 ≤ ((e : Int) - d) / 2 ∧\n    ((e : Int) + d) / 2 + ((e : Int) - d) / 2 = (e : Int) ∧\n    ((e : Int) + d) / 2 - ((e : Int) - d) / 2 = d ∧\n    (n - e) + e = n := by\n  suffices finish : ∀ p : Int, 2 * p = (e : Int) + d →\n      0 ≤ p ∧ 0 ≤ ((e : Int) - d) / 2 ∧\n      p + ((e : Int) - d) / 2 = (e : Int) ∧\n      p - ((e : Int) - d) / 2 = d ∧ (n - e) + e = n by\n    exact finish _ (Int.mul_ediv_cancel_of_emod_eq_zero hpar)\n  clear hpar\n  intro p hp\n  have heq : (e : Int) - d = 2 * ((e : Int) - p) := by omega\n  simp only [heq, Int.mul_ediv_cancel_left (a := 2) ((e : Int) - p) (by decide)]\n  exact ⟨by omega, by omega, by omega, by omega, Nat.sub_add_cancel hlen⟩"),
];
#[test]
fn e10_anchors() {
    H.assert_table_well_formed(MUTATIONS)
}
#[test]
fn e10_original_compiles() {
    H.assert_original_compiles()
}
#[test]
fn e10_false_variants_fail() {
    H.assert_mutations_fail(MUTATIONS)
}
#[test]
fn e10_exact_source_and_fixture_custody() {
    let root = repo_root();
    let m: serde_json::Value = serde_json::from_slice(
        &std::fs::read(
            root.join("operations/cicd/receipts/hypothesis_h_review/lggr_relocation/lggr_defect_moments_source_custody.json"),
        )
        .unwrap(),
    )
    .unwrap();
    assert_eq!(
        m["source_commit"],
        "5a132051a6ca5f44eed0d3e72c964d524b04208f"
    );
    let norm = |p: &str| {
        std::fs::read_to_string(recorded_path(&root, p))
            .unwrap()
            .replace("\r\n", "\n")
    };
    for p in m["preserved_files"].as_array().unwrap() {
        assert_eq!(
            sha256_hex(&std::fs::read(recorded_path(&root, p["destination"].as_str().unwrap())).unwrap()),
            p["sha256"].as_str().unwrap()
        );
    }
    let target = norm("lean4/WitnessedDifference/LggrIDefectMoments.lean");
    for b in m["reused_source_blocks"].as_array().unwrap() {
        let s = b["text_lf"].as_str().unwrap();
        assert_eq!(sha256_hex(s.as_bytes()), b["sha256_lf"].as_str().unwrap());
        assert!(norm(b["source_destination"].as_str().unwrap()).contains(s));
        assert!(target.contains(s));
    }
    for key in [
        "checked_inputs",
        "remote_source_matches",
        "bridge_source_matches",
    ] {
        for p in m[key].as_array().unwrap() {
            assert_eq!(
                sha256_hex(norm(p["path"].as_str().unwrap()).as_bytes()),
                p["sha256_lf"].as_str().unwrap()
            );
        }
    }
    let old = &m["earlier_omega_root"];
    assert_eq!(
        sha256_hex(&std::fs::read(recorded_path(&root, old["path"].as_str().unwrap())).unwrap()),
        old["sha256"].as_str().unwrap()
    );
    assert!(target.contains("EvaluatorGluingDefect.egd_add_sumDelta"));
    assert!(target.contains("EvaluatorGluingDefect.egd_sub_sumDelta"));
    let audit = &m["archived_source_audit"];
    for b in audit["preserved_blocks"].as_array().unwrap() {
        let s = b["text_lf"].as_str().unwrap();
        assert_eq!(sha256_hex(s.as_bytes()), b["sha256_lf"].as_str().unwrap());
        assert!(norm(b["source_destination"].as_str().unwrap()).contains(s));
        assert!(norm(audit["replay_source"].as_str().unwrap()).contains(s));
    }
    for fixture in m["comparison_fixtures"].as_array().unwrap() {
        assert_eq!(
            sha256_hex(&std::fs::read(recorded_path(&root, fixture["path"].as_str().unwrap())).unwrap()),
            fixture["sha256_raw"].as_str().unwrap()
        );
    }
    let receipt: serde_json::Value = serde_json::from_slice(
        &std::fs::read(root.join("dag/derivations/09_information/der_9114/evidence/lean.json"))
            .unwrap(),
    )
    .unwrap();
    assert_eq!(receipt["theorems_checked"], 9);
    for deps in receipt["dependencies"].as_object().unwrap().values() {
        assert!(deps
            .as_array()
            .unwrap()
            .iter()
            .all(|d| d == "propext" || d == "Quot.sound"));
    }
    assert_eq!(m["lggr_deletion_eligible"], false);
}
