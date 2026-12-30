import Gln.ArtinConjecture.GaloisFields.LFunctions.MeanValues.MeanHolomorphy
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.CauchySchwarzBound.TracePowerBound
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.MeanCutContour
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies

theorem mono_add {B : Places} (a : B.P → ℂ) (μ μ' : B.P →₀ ℕ) : mono a (μ + μ') = mono a μ * mono a μ' := by
  unfold mono; exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem len_add {B : Places} (μ μ' : B.P →₀ ℕ) : len (μ + μ') = len μ * len μ' := by
  unfold len; exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem one_le_len {B : Places} (hq : ∀ v, 1 ≤ B.q v) (μ : B.P →₀ ℕ) : 1 ≤ len μ := by
  unfold len Finsupp.prod
  exact Finset.one_le_prod' fun p _ => Nat.one_le_pow _ _ (pow_pos (hq _) _)

variable {B : Base} (W : TowerWithFamilies B) (i : W.Fam)

theorem mono_meas (μ : B.P →₀ ℕ) : Measurable fun g => mono (fun p => W.x i p g) μ := by
  unfold mono Finsupp.prod
  exact Finset.measurable_prod _ fun p _ => (ArtinGaloisProofs.A6Mean.x_meas W i p).pow_const _

theorem mono_bdd (μ : B.P →₀ ℕ) : ∃ M, ∀ g, ‖mono (fun p => W.x i p g) μ‖ ≤ M := by
  refine ⟨∏ p ∈ μ.support, (2 * W.n + 2 : ℝ) ^ μ p, fun g => ?_⟩
  unfold mono Finsupp.prod
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p _ => by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (ArtinGaloisProofs.hCS.x_le W i p g) _

theorem measurable_and_bounded_of_mem_lengthFiltration {l : ℝ} {f : W.K → ℂ} (hf : f ∈ W.LenK i l) : Measurable f ∧ ∃ M, ∀ g, ‖f g‖ ≤ M := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨μ, -, -, rfl⟩ := hf
    exact ⟨mono_meas W i μ, mono_bdd W i μ⟩
  | zero => exact ⟨measurable_const, 0, fun g => by simp⟩
  | add f f' _ _ h h' =>
    obtain ⟨hm, M, hM⟩ := h
    obtain ⟨hm', M', hM'⟩ := h'
    exact ⟨hm.add hm', M + M', fun g => (norm_add_le _ _).trans (add_le_add (hM g) (hM' g))⟩
  | smul s f _ h =>
    obtain ⟨hm, M, hM⟩ := h
    refine ⟨hm.const_smul s, ‖s‖ * M, fun g => ?_⟩
    rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (hM g) (norm_nonneg _)

theorem lengthFiltration_mono₂ {l l' : ℝ} (h : l ≤ l') : W.LenK i l ≤ W.LenK i l' :=
  Submodule.span_mono fun _ ⟨μ, hS, hl, hf⟩ => ⟨μ, hS, hl.trans h, hf⟩

theorem one_mem_lengthFiltration_one : (1 : W.K → ℂ) ∈ W.LenK i 1 :=
  Submodule.subset_span ⟨0, by simp, by simp [len], by funext g; simp [mono]⟩

theorem mul_mem_lengthFiltration_mul {l l' : ℝ} (hl : 0 ≤ l) (hl' : 0 ≤ l') {f f' : W.K → ℂ} (hf : f ∈ W.LenK i l)
    (hf' : f' ∈ W.LenK i l') : f * f' ∈ W.LenK i (l * l') := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨μ, hS, hlμ, rfl⟩ := hf
    induction hf' using Submodule.span_induction with
    | mem f' hf' =>
      obtain ⟨μ', hS', hlμ', rfl⟩ := hf'
      refine Submodule.subset_span ⟨μ + μ', fun p hp => ?_, ?_, ?_⟩
      · rcases Finset.mem_union.1 (Finsupp.support_add hp) with h | h
        exacts [hS p h, hS' p h]
      · rw [len_add]; push_cast; exact mul_le_mul hlμ hlμ' (by positivity) hl
      · funext g; simp only [Pi.mul_apply, mono_add]
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul s a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ s ha
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul s a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ s ha

end ArtinGaloisProofs.MeanCutContour
