import Mathlib
import Gln.ForMathlib.Compatibility.Lemmas
set_option autoImplicit false
open Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.z6eul

theorem tendsto_eval_fin {ι : Type} {Y : ι → Type} (i : ι) :
    Tendsto (fun F : ∀ j, Finset (Y j) => F i) atTop atTop :=
  tendsto_atTop_atTop.2 fun b => ⟨Function.update (fun _ => ∅) i b, fun _ hF => by
    have := hF i; simpa using this⟩

theorem tendsto_piFinset {ι : Type} [Fintype ι] {Y : ι → Type} :
    Tendsto (fun F : ∀ j, Finset (Y j) => Fintype.piFinset F) atTop atTop :=
  tendsto_atTop_atTop.2 fun u => ⟨fun i => u.image (fun x => x i), fun _ hF _ hx =>
    Fintype.mem_piFinset.2 fun i => hF i (Finset.mem_image_of_mem _ hx)⟩

theorem fp {𝕜 : Type} [NormedField 𝕜] [CompleteSpace 𝕜] {ι : Type} [Fintype ι] {Y : ι → Type}
    (φ : ∀ i, Y i → 𝕜) (hs : ∀ i, Summable fun y => ‖φ i y‖) :
    HasSum (fun x : ∀ i, Y i => ∏ i, φ i (x i)) (∏ i, ∑' y, φ i y) := by
  have hsum : Summable (fun x : ∀ i, Y i => ∏ i, φ i (x i)) := by
    refine Summable.of_norm ?_
    refine summable_of_sum_le (c := ∏ i, ∑' y, ‖φ i y‖) (fun x => norm_nonneg _) ?_
    intro u
    calc ∑ x ∈ u, ‖∏ i, φ i (x i)‖
        ≤ ∑ x ∈ Fintype.piFinset (fun i => u.image (fun x => x i)), ∏ i, ‖φ i (x i)‖ := by
          simp_rw [norm_prod]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun x hx => Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem _ hx)
            (fun _ _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _)
      _ = ∏ i, ∑ y ∈ u.image (fun x => x i), ‖φ i y‖ := by rw [Finset.prod_univ_sum]
      _ ≤ ∏ i, ∑' y, ‖φ i y‖ := Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
          fun i _ => (hs i).sum_le_tsum _ (fun _ _ => norm_nonneg _)
  have h1 : Tendsto (fun F : ∀ i, Finset (Y i) => ∏ i, ∑ y ∈ F i, φ i y) atTop (𝓝 (∏ i, ∑' y, φ i y)) :=
    tendsto_finsetProd _ fun i _ => ((hs i).of_norm.hasSum).comp (tendsto_eval_fin i)
  have h2 : Tendsto (fun F : ∀ i, Finset (Y i) => ∏ i, ∑ y ∈ F i, φ i y) atTop
      (𝓝 (∑' x : ∀ i, Y i, ∏ i, φ i (x i))) := by
    have := (hsum.hasSum).comp (tendsto_piFinset (Y := Y))
    refine this.congr fun F => ?_
    simp only [Function.comp, Finset.prod_univ_sum]
  rw [tendsto_nhds_unique h1 h2]; exact hsum.hasSum

end ArtinGaloisProofs.z6eul
