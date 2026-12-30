import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.EulerProductMeans.Exponent
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.FactorizationOverPlaces
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.GaussianLocalMoments

variable {B : Base}

theorem tail_small {f : B.P → ℝ} (hf : Summable f) (hf0 : ∀ p, 0 ≤ f p) (δ : ℝ) (hδ : 0 < δ) :
    ∃ T : ℕ, ∀ T' : ℕ, T ≤ T' → ∑' p, (if (T' : ℝ) < nm p then f p else 0) ≤ δ := by
  obtain ⟨E, hE⟩ : ∃ E : Finset B.P, ∑' p, f p - δ < ∑ p ∈ E, f p :=
    (hf.hasSum.eventually (lt_mem_nhds (by linarith))).exists
  refine ⟨E.sup nm, fun T' hT' => ?_⟩
  have hg : Summable fun p => if (T' : ℝ) < nm p then f p else 0 :=
    Summable.of_nonneg_of_le (fun p => by split_ifs <;> simp [hf0 p]) (fun p => by split_ifs <;> simp [hf0 p]) hf
  have hh : Summable fun p => if (T' : ℝ) < nm p then 0 else f p :=
    Summable.of_nonneg_of_le (fun p => by split_ifs <;> simp [hf0 p]) (fun p => by split_ifs <;> simp [hf0 p]) hf
  have hsum : ∑' p, f p = ∑' p, (if (T' : ℝ) < nm p then f p else 0) + ∑' p, (if (T' : ℝ) < nm p then 0 else f p) := by
    rw [← Summable.tsum_add hg hh]
    exact tsum_congr fun p => by split_ifs <;> simp
  have hE' : ∑ p ∈ E, f p ≤ ∑' p, (if (T' : ℝ) < nm p then 0 else f p) := by
    calc ∑ p ∈ E, f p = ∑ p ∈ E, (if (T' : ℝ) < nm p then 0 else f p) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have : nm p ≤ T' := (Finset.le_sup (f := nm) hp).trans hT'
          rw [if_neg (by rw [not_lt]; exact_mod_cast this)]
      _ ≤ _ := hh.sum_le_tsum E fun p _ => by split_ifs <;> simp [hf0 p]
  linarith

theorem one_le_place_norm (hAx : B.toPlaces.HasBoundedNormMultiplicity) (p : B.P) : (1 : ℝ) ≤ nm p := by
  have h1 := q_place_le_norm p
  have h2 := hAx.1 (pl p)
  exact_mod_cast (show 1 ≤ nm p by omega)

theorem majorant_le_const (hAx : B.toPlaces.HasBoundedNormMultiplicity) (v : B.V) {M ϑ : ℝ} (hM : 0 ≤ M) (hϑ : 0 < ϑ) (p : B.P) : om v M ϑ p ≤ M := by
  unfold om
  split_ifs
  · exact mul_le_of_le_one_right hM (Real.rpow_le_one_of_one_le_of_nonpos (one_le_place_norm hAx p) (by linarith))
  · exact hM

theorem loc_part_le (v : B.V) {M ϑ : ℝ} (a : B.P → ℂ) (ha : ∀ p, ‖a p‖ ≤ M * (nm p : ℝ) ^ (-ϑ / 2))
    (hM : 0 ≤ M) (t : ℝ) (p : B.P) : ‖loc v (part 0 t a) p‖ ≤ om v M ϑ p := by
  unfold loc om part
  split_ifs <;> simp_all
  positivity

end ArtinGaloisProofs.FactorizationOverPlaces
