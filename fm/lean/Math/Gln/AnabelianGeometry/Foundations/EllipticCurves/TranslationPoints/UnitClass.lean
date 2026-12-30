import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TranslationPoints.Part02
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

section D
variable {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedField S] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D S K)

theorem const_mem_disc_subring (s : S) : C.c s ∈ C.B := by
  refine (C.ft (C.c s)).2.1.mpr ?_
  funext p; simp only [po, C.cs]; rw [if_neg (by omega)]; rfl

theorem class_eq_zero_of_mem_disc_subring {w : K} (hw : w ∈ C.B) (h1 : ‖w - 1‖ < 1) : C.toCe.cl w = 0 := by
  obtain ⟨v, hv, -⟩ := exists_inv_norm_le_one_of_near_one C.toCe h1
  have hu : IsUnit w := ⟨⟨w, v, hv, by rw [mul_comm]; exact hv⟩, rfl⟩
  unfold Ce.cl
  rw [dif_pos hu, QuotientAddGroup.eq_zero_iff]
  refine AddSubgroup.subset_closure ⟨?_, Or.inr ?_⟩
  · show ‖(hu.unit : K) - 1‖ < 1
    rw [IsUnit.unit_spec]; exact h1
  · show (hu.unit : K) ∈ C.B
    rw [IsUnit.unit_spec]; exact hw

theorem class_one_add_mem_filtration_of_polar_le {ρ : ℝ} (hρ : 0 ≤ ρ) {z : K} (hz1 : ‖z‖ < 1)
    (hp : ∀ j (n : ℤ), n < 0 → ‖C.co z j n‖ ≤ ρ) : C.toCe.cl (1 + z) ∈ C.toCe.G ρ := by
  have : IsUltrametricDist K := C.toCe.um.1
  have hzc : ∀ j i, ‖C.co z j i‖ ≤ ‖z‖ := fun j i => (C.nr z ‖z‖ (norm_nonneg _)).1 le_rfl j i
  have hz : ‖z‖ ≤ 1 := hz1.le
  have htz : ∀ j, Tendsto (C.co z j) atBot (nhds 0) := ((C.rg (C.co z)).1 ⟨z, rfl⟩).2
  set fB : LaurentCoefficientFamily r S := fun j n => if 0 ≤ n then C.co z j n else 0 with hfB
  set fP : LaurentCoefficientFamily r S := fun j n => if n < 0 then C.co z j n else 0 with hfP
  have hbB : ∃ M : ℝ, ∀ j i, ‖fB j i‖ ≤ M := ⟨1, fun j i => by
    simp only [hfB]; split_ifs
    · exact (hzc j i).trans hz
    · simp⟩
  have hbP : ∃ M : ℝ, ∀ j i, ‖fP j i‖ ≤ M := ⟨1, fun j i => by
    simp only [hfP]; split_ifs
    · exact (hzc j i).trans hz
    · simp⟩
  have htB : ∀ j, Tendsto (fB j) atBot (nhds 0) := fun j =>
    tendsto_atBot_zero_of_eq_zero_below (fB j) 0 (fun i hi => by simp only [hfB]; rw [if_neg (by omega)])
  have htP : ∀ j, Tendsto (fP j) atBot (nhds 0) := by
    intro j
    refine (htz j).congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℤ)] with n hn
    simp only [hfP]; rw [if_pos hn]
  have cB := laurent_coeff_of_eq C.toLr fB hbB htB
  have cP := laurent_coeff_of_eq C.toLr fP hbP htP
  have hsplit : z = C.of fB + C.of fP := by
    apply laurent_eq_of_coeff_eq C.toLr
    rw [map_add, cB, cP]
    funext j n; simp only [Pi.add_apply, hfB, hfP]
    split_ifs <;> first | omega | simp
  have hBm : C.of fB ∈ C.B := by
    refine (C.ft _).2.1.mpr ?_
    funext p; simp only [po]; rw [cB]; simp only [hfB]; rw [if_neg (by omega)]; rfl
  have hBn : ‖C.of fB‖ ≤ ‖z‖ := (C.nr _ _ (norm_nonneg _)).2 fun j i => by
    rw [cB]; simp only [hfB]; split_ifs
    · exact hzc j i
    · simp
  have hPn : ‖C.of fP‖ ≤ ρ := (C.nr _ ρ hρ).2 fun j i => by
    rw [cP]; simp only [hfP]; split_ifs with hi
    · exact hp j i hi
    · simpa using hρ
  have hU1 : ‖1 + C.of fB - 1‖ < 1 := by
    rw [add_sub_cancel_left]; exact lt_of_le_of_lt hBn hz1
  obtain ⟨v, hv, hvn⟩ := exists_inv_norm_le_one_of_near_one C.toCe hU1
  have hU2 : ‖1 + C.of fP * v - 1‖ ≤ ρ := by
    rw [add_sub_cancel_left]
    calc ‖C.of fP * v‖ ≤ ‖C.of fP‖ * ‖v‖ := norm_mul_le _ _
      _ ≤ ρ * 1 := mul_le_mul hPn hvn (norm_nonneg _) hρ
      _ = ρ := by ring
  have hdec : 1 + z = (1 + C.of fB) * (1 + C.of fP * v) := by
    rw [hsplit]; linear_combination (-(C.of fP)) * hv
  have hPn1 : ‖C.of fP‖ ≤ ‖z‖ := (C.nr _ _ (norm_nonneg _)).2 fun j i => by
    rw [cP]; simp only [hfP]; split_ifs
    · exact hzc j i
    · simp
  have hU3 : ‖1 + C.of fP * v - 1‖ < 1 := by
    rw [add_sub_cancel_left]
    calc ‖C.of fP * v‖ ≤ ‖C.of fP‖ * ‖v‖ := norm_mul_le _ _
      _ ≤ ‖z‖ * 1 := mul_le_mul hPn1 hvn (norm_nonneg _) (norm_nonneg _)
      _ < 1 := by linarith
  rw [hdec, coverClass_mul C (isUnit_of_norm_sub_one_lt_one C.toCe hU1) (isUnit_of_norm_sub_one_lt_one C.toCe hU3),
    class_eq_zero_of_mem_disc_subring C (C.B.add_mem C.B.one_mem hBm) hU1, zero_add]
  exact class_mem_filtration_of_norm_sub_one_le C hU3 hU2

end D
end PadicSections.G.LocalCurveModels
