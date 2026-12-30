import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.ClassRepresentatives

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Split

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split MvPowerSeries

noncomputable section

section prod

variable {C' : Type} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
  {G : Type*} [Group G] [TopologicalSpace G] {p : ℕ}
  {act : G → MvPowerSeries (Fin g) C' → MvPowerSeries (Fin g) C'}
  {d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')}
  (B : polydiscConnectionBundle p C' g act d) {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → C'}
  {E : ι → ℝ → Matrix (Fin B.n) (Fin B.n) (MvPowerSeries (Fin g) C')}
  (hD : isPieceDecompositionData B ι X E)

include hD

theorem idempotent_mul_sum_eq_ite {r : ℝ} (hr : r ∈ admissibleNormRadii C' p) (i : ι) (T : Finset ι) :
    E i r * ∑ j ∈ T, E j r = if i ∈ T then E i r else 0 := by
  classical
  rw [Finset.mul_sum]
  split_ifs with hi
  · rw [Finset.sum_eq_single i (fun j _ hji => (hD.1 r hr i).2.2.2.2.1 j hji)
      (fun h => absurd hi h), (hD.1 r hr i).2.1]
  · exact Finset.sum_eq_zero fun j hj => (hD.1 r hr i).2.2.2.2.1 j (fun h => hi (h ▸ hj))

theorem prod_sum_restr {r r' : ℝ} (hr : r ∈ admissibleNormRadii C' p) (hr' : r' ∈ admissibleNormRadii C' p)
    (hle : r' ≤ r) (i : ι) (T : Finset ι) :
    E i r * ∑ j ∈ T, E j r' = if i ∈ T then E i r' else 0 := by
  classical
  rw [Finset.mul_sum]
  have hc := fun k => hD.2.1 r hr r' hr' hle k
  split_ifs with hi
  · rw [Finset.sum_eq_single i ?_ (fun h => absurd hi h), (hc i).1]
    intro j _ hji
    rw [← (hc j).1, ← mul_assoc, (hD.1 r hr i).2.2.2.2.1 j hji, zero_mul]
  · refine Finset.sum_eq_zero fun j hj => ?_
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    rw [← (hc j).1, ← mul_assoc, (hD.1 r hr i).2.2.2.2.1 j hji, zero_mul]

theorem prod_sum_restr' {r r' : ℝ} (hr : r ∈ admissibleNormRadii C' p) (hr' : r' ∈ admissibleNormRadii C' p)
    (hle : r' ≤ r) (i : ι) (T : Finset ι) :
    E i r' * ∑ j ∈ T, E j r = if i ∈ T then E i r else 0 := by
  classical
  rw [Finset.mul_sum]
  have hc := fun k => hD.2.1 r hr r' hr' hle k
  split_ifs with hi
  · rw [Finset.sum_eq_single i ?_ (fun h => absurd hi h), (hc i).2]
    intro j _ hji
    rw [← (hc j).2, ← mul_assoc, (hD.1 r' hr' i).2.2.2.2.1 j hji, zero_mul]
  · refine Finset.sum_eq_zero fun j hj => ?_
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    rw [← (hc j).2, ← mul_assoc, (hD.1 r' hr' i).2.2.2.2.1 j hji, zero_mul]

end prod

theorem classSplittingOfPieces_of (hP : classProjectorsPolynomialLimit) : classSplittingOfPieces := by
  intro p C' _ _ g G _ _ actC act d hb hS B hPD
  obtain ⟨ι, hι, X, E, hD⟩ := hPD
  classical
  have hp : 0 < p := hb.1.pos
  have ht : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  let cls : ι → C' := fun i => X (normCloseClassRepresentative X (p : ℝ) i)
  let Xs : Finset C' := Finset.univ.image cls
  have hclsmem : ∀ i, cls i ∈ Xs := fun i => Finset.mem_image_of_mem cls (Finset.mem_univ i)
  have hnear : ∀ i, ‖X i - cls i‖ ≤ (p : ℝ) := fun i => norm_sub_classRepresentative_le (X := X) ht i
  have hmemS : ∀ x ∈ Xs, ∀ i, ‖X i - x‖ ≤ (p : ℝ) ↔ cls i = x := by
    intro x hx i
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    exact mem_cls_iff ht i j
  have hdist : ∀ x ∈ Xs, ∀ y ∈ Xs, x ≠ y → (p : ℝ) < ‖x - y‖ := by
    intro x hx y hy hxy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    by_contra h
    push Not at h
    exact hxy (classRepresentative_eq_of_norm_sub_le ht h)
  refine ⟨Xs, hdist, fun x r => ∑ i ∈ Finset.univ.filter (fun i => ‖X i - x‖ ≤ (p : ℝ)), E i r,
    fun r hr x hx => ?_, fun r hr r' hr' hle x hx => ?_, fun r hr => ?_, fun r hr y hy w hw => ?_⟩
  all_goals try dsimp only
  · have hd := derivationBoundAtRadius_of_star hS hr
    refine ⟨fun a b => ?_, ?_, ?_, ?_, fun y hy hyx => ?_, fun w => ⟨fun ⟨hw, hfix⟩ => ?_, fun hw => ?_⟩,
      hP p C' g G actC act d hb hS B ι X E hD x r hr⟩
    · rw [Matrix.sum_apply]
      exact Subring.sum_mem _ fun i _ => (hD.1 r hr i).1 a b
    · rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi => (idempotent_mul_sum_eq_ite B hD hr i _).trans (if_pos hi)
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (hD.1 r hr i).2.2.1
    · rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => (hD.1 r hr i).2.2.2.1
    · rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun i hi => (idempotent_mul_sum_eq_ite B hD hr i _).trans (if_neg fun hi' => hyx ?_)
      rw [← (hmemS y hy i).1 (Finset.mem_filter.1 hi').2, (hmemS x hx i).1 (Finset.mem_filter.1 hi).2]
    · show w ∈ sectionsOfGrowthLe B x p r
      rw [← hfix, matrix_sum_mulVec_mvPowerSeries]
      refine growth_sum B hp hr x ht _ _ fun i hi => ?_
      exact sectionsOfGrowthLe_shift B hp hr hd ht (Finset.mem_filter.1 hi).2 (mulVec_mem_sectionsOfGrowthLe B hD hr i hw)
    · have hw' : w ∈ sectionsOfGrowthLe B x p r := hw
      refine ⟨hw'.1, ?_⟩
      rw [matrix_sum_mulVec_mvPowerSeries, Finset.sum_subset (Finset.subset_univ _) (fun i _ hi =>
        E_kill B hD hr hp hd i x hw' (lt_of_not_ge fun h =>
          hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)))]
      exact sum_idempotent_mulVec_eq_self B hD hr hw'.1
  · refine ⟨?_, ?_⟩
    · rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi =>
        (prod_sum_restr B hD hr hr' hle i _).trans (if_pos hi)
    · rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi =>
        (prod_sum_restr' B hD hr hr' hle i _).trans (if_pos hi)
  · rw [← hD.2.2 r hr]
    rw [Finset.sum_congr rfl (fun x hx => Finset.sum_congr (Finset.filter_congr fun i _ => hmemS x hx i)
      fun _ _ => rfl)]
    exact Finset.sum_fiberwise_of_maps_to (fun i _ => hclsmem i) _
  · have hd := derivationBoundAtRadius_of_star hS hr
    have hw' : w ∈ sectionsOfGrowthLe B y p r := hw
    rw [← sum_idempotent_mulVec_eq_self B hD hr hw'.1]
    refine Finset.sum_eq_zero fun i _ => E_kill B hD hr hp hd i y hw' ?_
    by_contra h
    push Not at h
    have h1 := hy (cls i) (hclsmem i)
    have h2 : ‖y - cls i‖ ≤ (p : ℝ) :=
      (norm_sub_le_max_norm_sub₂ (C' := C') y (X i) (cls i)).trans
        (max_le (by rw [norm_sub_rev]; exact h) (hnear i))
    linarith

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.Split
