import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.Statements

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Lr
open AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem lr_rat_le {CC : Type} [Field CC] [Algebra ℂ_[p] CC] {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ_[p])
    (U : Fin n → CC) : L0.Rat p (fun l => ∑ m, algebraMap ℂ_[p] CC (B l m) * U m) ≤ L0.Rat p U := by
  rw [L0.Rat, IntermediateField.adjoin_le_iff]
  rintro _ ⟨j, k, rfl⟩
  by_cases hU : U = 0
  · simp [hU]
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hU
  have ha' : U a ≠ 0 := ha
  have h1 : ∀ l, (∑ m, algebraMap ℂ_[p] CC (B l m) * U m) / U a ∈ L0.Rat p U := fun l => by
    rw [Finset.sum_div]
    refine sum_mem fun m _ => ?_
    rw [mul_div_assoc]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.subset_adjoin _ _ ⟨m, a, rfl⟩)
  have h2 := div_mem (h1 j) (h1 k)
  rwa [div_div_div_cancel_right₀ ha'] at h2

theorem lr_rat_mv {CC : Type} [Field CC] [Algebra ℂ_[p] CC] {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ_[p])
    (hAB : A * B = 1) (_hBA : B * A = 1) (U : Fin n → CC) :
    L0.Rat p (fun l => ∑ m, algebraMap ℂ_[p] CC (B l m) * U m) = L0.Rat p U := by
  refine le_antisymm (lr_rat_le B U) (le_of_eq_of_le ?_ (lr_rat_le A _))
  congr 1
  funext l
  simp only [Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← map_sum, ← Matrix.mul_apply, hAB]
  rw [Finset.sum_eq_single l (fun m _ hm => by simp [Matrix.one_apply_ne' hm]) (by simp)]
  simp

theorem lr_trdeg_ne {CC : Type} [Field CC] [Algebra ℂ_[p] CC] {n : ℕ} (θ : Fin n → CC)
    (hθ : AlgebraicIndependent ℂ_[p] θ) (Y : Fin n → CC) (hY : Y ≠ 0) (h0 : ∑ j, θ j * Y j = 0) :
    Algebra.trdeg ℂ_[p] (L0.Rat p Y) ≠ 0 := by
  intro h
  have hA : Algebra.IsAlgebraic ℂ_[p] (L0.Rat p Y) := trdeg_eq_zero_iff.1 h
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hY
  have ha' : Y a ≠ 0 := ha
  choose t ht using fun j => (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ_[p]) (K := L0.Rat p Y)).2
    ⟨Y j / Y a, IntermediateField.subset_adjoin _ _ ⟨j, a, rfl⟩⟩
  have ht' : ∀ j, algebraMap ℂ_[p] CC (t j) = Y j / Y a := fun j => congrArg Subtype.val (ht j)
  have h1 := Fintype.linearIndependent_iff.1 hθ.linearIndependent t (by
    simp only [Algebra.smul_def, ht', div_mul_eq_mul_div, mul_comm (Y _), ← Finset.sum_div, h0, zero_div]) a
  have h2 := ht' a
  rw [h1, map_zero, div_self ha'] at h2
  exact zero_ne_one h2

theorem lr_card_one {c : Cardinal} (h1 : c ≤ 1) (h0 : c ≠ 0) : c = 1 :=
  le_antisymm h1 (Cardinal.one_le_iff_ne_zero.2 h0)

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.Lr
