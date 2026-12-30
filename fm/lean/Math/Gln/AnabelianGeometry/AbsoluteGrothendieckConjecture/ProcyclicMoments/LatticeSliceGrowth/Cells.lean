import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.LatticeSliceGrowth.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SubgroupCharts.Chart

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.LatticeSliceGrowth
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.SubgroupCharts
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem norm_form_le_of_forall_norm_le {ι : Type} [Fintype ι] (s : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (v : Lat p ι) (r : ℝ)
    (hr : 0 ≤ r) (hv : ∀ i, ‖v i‖ ≤ r) : ‖s v‖ ≤ r := by
  classical
  rw [LinearMap.pi_apply_eq_sum_univ s v]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr fun i _ => ?_
  rw [smul_eq_mul, norm_mul]
  calc ‖v i‖ * ‖s (fun j => if i = j then 1 else 0)‖ ≤ r * 1 :=
        mul_le_mul (hv i) (PadicInt.norm_le_one _) (norm_nonneg _) hr
    _ = r := mul_one r

theorem norm_form_sub_form_le_of_mem_cell {ι : Type} [Fintype ι] (s : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (z y : Lat p ι) (n : ℕ)
    (h : z ∈ cell p n y) : ‖s z - s y‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  rw [← map_sub]
  exact norm_form_le_of_forall_norm_le s _ _ (prime_zpow_pos _).le fun i => h i

theorem unions_of_cells_bound : Cells_Cut p := by
  intro ι _ μ S N B hB hS hb f hf
  classical
  have hlev : ∀ x y : Lat p ι, (∀ i, ‖x i - y i‖ ≤ InvPrimePow₂ p N) → f x = f y := by
    intro x y hxy
    by_cases hx : x ∈ S
    · have hy : y ∈ S := hS x hx (fun i => by rw [norm_sub_rev]; exact hxy i)
      rw [(hf x).1 hx, (hf y).1 hy]
    · by_cases hy : y ∈ S
      · exact absurd (hS y hy hxy) hx
      · rw [(hf x).2 hx, (hf y).2 hy]
  have hfe : f = ∑ a ∈ gc_reps (p := p) N, f (gc_emb a) • cellIndicator N (gc_emb a) := by
    ext x
    rw [gc_sum_apply]
    exact gc_decomp N f hlev x
  rw [hfe, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB fun a _ => ?_
  rw [map_smul, smul_eq_mul, norm_mul]
  by_cases ha : gc_emb a ∈ S
  · rw [(hf _).1 ha, norm_one, one_mul]
    exact hb _ ha _ (cellIndicator_ind N _)
  · rw [(hf _).2 ha, norm_zero, zero_mul]
    exact hB

theorem zpow_le {a b : ℤ} (h : a ≤ b) : (p : ℝ) ^ (-b) ≤ (p : ℝ) ^ (-a) :=
  zpow_le_zpow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (by omega)

theorem SL_cells {ι : Type} [Fintype ι] (s s'' : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (k C₀ m : ℕ)
    (y₀ : ℤ_[p]) (x : Lat p ι) (hC : C₀ ≤ k) (hk : 1 ≤ k) :
    ∀ y ∈ SL p s s'' k C₀ m y₀ ∩ cell p 1 x, cell p (m + k) y ⊆ SL p s s'' k C₀ m y₀ ∩ cell p 1 x := by
  rintro y ⟨⟨h1, h2⟩, h3⟩ z hz
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have e : s z - 1 = (s z - s y) + (s y - 1) := by ring
    rw [e]
    refine IsUltrametricDist.norm_add_le_max _ _ |>.trans (max_le ?_ h1)
    exact (norm_form_sub_form_le_of_mem_cell s z y _ hz).trans (zpow_le (by push_cast; omega))
  · have e : s'' z - y₀ = (s'' z - s'' y) + (s'' y - y₀) := by ring
    rw [e]
    refine IsUltrametricDist.norm_add_le_max _ _ |>.trans (max_le ?_ h2)
    exact (norm_form_sub_form_le_of_mem_cell s'' z y _ hz).trans (zpow_le (by push_cast; omega))
  · intro i
    have e : z i - x i = (z i - y i) + (y i - x i) := by ring
    rw [e]
    refine IsUltrametricDist.norm_add_le_max _ _ |>.trans (max_le ?_ (h3 i))
    exact (hz i).trans (zpow_le (by push_cast; omega))

theorem sliceBoundOrderOne_holds : SliceBoundOrderOne p := by
  intro ι _ μ Ψ s s'' k C₀ hD hO
  obtain ⟨C, n₁, hC⟩ := hO
  obtain ⟨-, -, -, hC0, hCk, -, -⟩ := hD
  refine ⟨max C 0, n₁, fun m hm y₀ x g hg => ?_⟩
  refine unions_of_cells_bound ι μ _ (m + k) _ (by positivity)
    (SL_cells s s'' k C₀ m y₀ x hCk.le (by omega)) (fun a ha g' hg' => ?_) g hg
  have haU : a ∈ FormCongruentOneSet p s k := by
    refine ha.1.1.trans ?_
    exact zpow_le (by push_cast; omega)
  have := hC (m + k) (by omega) a haU g' hg'
  rw [one_mul] at this
  exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.LatticeSliceGrowth
