import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.DegreeAndDifferent.AvoidingResidueClasses

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.DegreeAndDifferent

open AbsoluteGrothendieck.GaussFields.HyodoTheorem Polynomial

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

theorem exists_integral_forall_le_norm_map_sub (L0 C : Subfield CC) [IsAlgClosed C] (hC : C ≤ L0) (x0 : CC) (ε : ℝ)
    {ι : Type} [DecidableEq ι] (σ : ι → CC ≃+* CC)
    (hσ0 : ∀ i, ∀ a ∈ L0, σ i a = a) (a : ι → CC)
    (ha : ∀ i, a i ∈ Subfield.closure ((L0 : Set CC) ∪ {x0})) (ha1 : ∀ i, ‖a i‖ ≤ 1)
    (hmove : ∀ i, ε < ‖σ i (a i) - a i‖) (T : Finset ι) :
    ∃ x ∈ Subfield.closure ((L0 : Set CC) ∪ {x0}), ‖x‖ ≤ 1 ∧ ∀ i ∈ T, ε ≤ ‖σ i x - x‖ := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0, Subfield.zero_mem _, by simp, fun i hi => by simp at hi⟩
  | insert j T hj ih =>
    obtain ⟨x, hx, hx1, hxT⟩ := ih
    obtain ⟨c, hcC, hc1, hc⟩ := exists_integral_le_norm_add_mul C (ι := ↥(insert j T)) (fun i => σ i x - x)
      (fun i => σ i (a j) - a j) ε (fun ⟨i, hi⟩ => by
        rcases Finset.mem_insert.1 hi with rfl | hiT
        · exact Or.inr (hmove i)
        · exact Or.inl (hxT i hiT))
    refine ⟨x + c * a j, Subfield.add_mem _ hx (Subfield.mul_mem _
      (Subfield.subset_closure (Or.inl (hC hcC))) (ha j)), ?_, fun i hi => ?_⟩
    · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx1 (by
        rw [norm_mul]; exact mul_le_one₀ hc1 (norm_nonneg _) (ha1 j)))
    · have h := hc ⟨i, hi⟩
      have hσc : σ i c = c := hσ0 i c (hC hcC)
      have heq : σ i (x + c * a j) - (x + c * a j) = (σ i x - x) + c * (σ i (a j) - a j) := by
        rw [map_add, map_mul, hσc]; ring
      rw [heq]
      exact h

end AbsoluteGrothendieck.GaussFieldAbelConverse.DegreeAndDifferent

end
