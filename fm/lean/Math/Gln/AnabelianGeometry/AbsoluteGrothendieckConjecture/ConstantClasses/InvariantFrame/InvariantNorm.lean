import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.StepStatements

namespace AbsoluteGrothendieck.ConstantClassPlane.InvariantFrame
open Matrix
noncomputable section

variable {K Γ : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [Group Γ] [MulSemiringAction Γ K] {m : ℕ}

def cocycleSemilinearMap (c : Γ → Matrix (Fin m) (Fin m) K) (σ : Γ) : (Fin m → K) →+ (Fin m → K) where
  toFun v := c σ *ᵥ fun i => σ • v i
  map_zero' := by ext i; simp [Matrix.mulVec, dotProduct]
  map_add' v w := by
    ext i; simp [Matrix.mulVec, dotProduct, smul_add, mul_add, Finset.sum_add_distrib]

theorem cocycleSemilinearMap_apply (c : Γ → Matrix (Fin m) (Fin m) K) (σ : Γ) (v : Fin m → K) :
    cocycleSemilinearMap c σ v = c σ *ᵥ fun i => σ • v i := rfl

theorem norm_mulVec_le_mul_of_entries_le (A : Matrix (Fin m) (Fin m) K) {C : ℝ} (hC : 0 ≤ C) (hA : ∀ i k, ‖A i k‖ ≤ C)
    (v : Fin m → K) : ‖A *ᵥ v‖ ≤ C * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hA i k) (norm_le_pi_norm v k) (norm_nonneg _) hC

theorem cocycleSemilinearMap_smul (c : Γ → Matrix (Fin m) (Fin m) K) (σ : Γ) (a : K) (v : Fin m → K) :
    cocycleSemilinearMap c σ (a • v) = (σ • a) • cocycleSemilinearMap c σ v := by
  ext i
  simp only [cocycleSemilinearMap_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, smul_mul', Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem exists_norm_invariant_cocycleSemilinearMap (c : Γ → Matrix (Fin m) (Fin m) K) {C : ℝ} (hC : 0 ≤ C)
    (hiso : ∀ (σ : Γ) (a : K), ‖σ • a‖ = ‖a‖) (hb : ∀ σ i k, ‖c σ i k‖ ≤ C) (h1 : c 1 = 1)
    (hm : ∀ σ τ, c (σ * τ) = c σ * (c τ).map (fun a => σ • a)) :
    ∃ N : (Fin m → K) → ℝ, (∀ (a : K) v, N (a • v) = ‖a‖ * N v) ∧ (∀ v w, N (v + w) ≤ max (N v) (N w)) ∧
      (∀ v, ‖v‖ ≤ N v) ∧ (∀ v, N v ≤ C * ‖v‖) ∧ ∀ σ v, N (cocycleSemilinearMap c σ v) = N v := by
  have hle : ∀ σ v, ‖cocycleSemilinearMap c σ v‖ ≤ C * ‖v‖ := by
    intro σ v
    refine (norm_mulVec_le_mul_of_entries_le _ hC (hb σ) _).trans (mul_le_mul_of_nonneg_left ?_ hC)
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    rw [hiso]; exact norm_le_pi_norm v i
  have hbdd : ∀ v, BddAbove (Set.range fun σ => ‖cocycleSemilinearMap c σ v‖) := fun v =>
    ⟨C * ‖v‖, by rintro _ ⟨σ, rfl⟩; exact hle σ v⟩
  have hcomp : ∀ σ τ v, cocycleSemilinearMap c σ (cocycleSemilinearMap c τ v) = cocycleSemilinearMap c (σ * τ) v := by
    intro σ τ v
    rw [cocycleSemilinearMap_apply c (σ * τ), hm, ← Matrix.mulVec_mulVec, cocycleSemilinearMap_apply]
    congr 1
    ext i
    simp [cocycleSemilinearMap_apply, Matrix.mulVec, dotProduct, Finset.smul_sum, smul_mul', mul_smul]
  refine ⟨fun v => ⨆ σ, ‖cocycleSemilinearMap c σ v‖, ?_, ?_, ?_, ?_, ?_⟩
  · intro a v
    simp only [cocycleSemilinearMap_smul, norm_smul, hiso]
    exact (Real.mul_iSup_of_nonneg (norm_nonneg a) _).symm
  · intro v w
    refine ciSup_le fun σ => ?_
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le_max (le_ciSup (hbdd v) σ) (le_ciSup (hbdd w) σ))
  · intro v
    refine le_trans (le_of_eq ?_) (le_ciSup (hbdd v) 1)
    simp [cocycleSemilinearMap_apply, h1]
  · intro v; exact ciSup_le fun σ => hle σ v
  · intro σ v
    simp only [hcomp]
    exact (Equiv.mulRight σ).iSup_comp (g := fun τ => ‖cocycleSemilinearMap c τ v‖)

end
end AbsoluteGrothendieck.ConstantClassPlane.InvariantFrame
