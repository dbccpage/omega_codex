import Mathlib

namespace AbsoluteGrothendieck.WeightTowerSplitting.Det2
open Matrix
variable {K : Type*} [Field K] {R : ℕ}

def rowAnnihilator₂ (W : Submodule K (Fin R → K)) : Submodule K (Fin R → K) where
  carrier := {y | ∀ z ∈ W, y ⬝ᵥ z = 0}
  add_mem' := fun ha hb z hz => by rw [add_dotProduct, ha z hz, hb z hz, add_zero]
  zero_mem' := fun z _ => zero_dotProduct z
  smul_mem' := fun c y hy z hz => by rw [smul_dotProduct, hy z hz, smul_zero]

theorem mem_rowAnnihilator {W : Submodule K (Fin R → K)} {y : Fin R → K} : y ∈ rowAnnihilator₂ W ↔ ∀ z ∈ W, y ⬝ᵥ z = 0 :=
  Iff.rfl

theorem dual_apply_eq_dotProduct (f : Module.Dual K (Fin R → K)) (z : Fin R → K) :
    f z = (fun i => f (fun j => if i = j then 1 else 0)) ⬝ᵥ z := by
  rw [LinearMap.pi_apply_eq_sum_univ f z, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]

theorem mem_of_ann (W : Submodule K (Fin R → K)) (v : Fin R → K)
    (hv : ∀ y : Fin R → K, (∀ z ∈ W, y ⬝ᵥ z = 0) → y ⬝ᵥ v = 0) : v ∈ W := by
  by_contra hn
  obtain ⟨f, hf, hW⟩ := W.exists_dual_map_eq_bot_of_notMem hn inferInstance
  apply hf
  rw [dual_apply_eq_dotProduct f v]
  refine hv _ fun z hz => ?_
  rw [← dual_apply_eq_dotProduct]
  have : f z ∈ W.map f := Submodule.mem_map_of_mem hz
  rw [hW] at this
  exact (Submodule.mem_bot K).1 this

def dotProductToDual : (Fin R → K) →ₗ[K] Module.Dual K (Fin R → K) :=
  LinearMap.mk₂ K (fun y z => y ⬝ᵥ z) (fun _ _ _ => add_dotProduct _ _ _) (fun _ _ _ => smul_dotProduct _ _ _)
    (fun _ _ _ => dotProduct_add _ _ _) (fun _ _ _ => dotProduct_smul _ _ _)

theorem dotProductToDual_apply (y z : Fin R → K) : dotProductToDual y z = y ⬝ᵥ z := rfl

theorem dotProductToDual_bijective : Function.Bijective (dotProductToDual (K := K) (R := R)) := by
  have hi : Function.Injective (dotProductToDual (K := K) (R := R)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    funext i
    have := LinearMap.congr_fun hy (Pi.single i 1)
    rw [dotProductToDual_apply, dotProduct_single, mul_one] at this
    exact this
  refine ⟨hi, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).1 hi

theorem finrank_add_finrank_rowAnnihilator (W : Submodule K (Fin R → K)) :
    Module.finrank K W + Module.finrank K (rowAnnihilator₂ W) = R := by
  let e := LinearEquiv.ofBijective (dotProductToDual (K := K) (R := R)) dotProductToDual_bijective
  have h1 : rowAnnihilator₂ W = W.dualAnnihilator.map e.symm.toLinearMap := by
    ext y
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_symm, Submodule.mem_dualAnnihilator, mem_rowAnnihilator]
    rfl
  rw [h1, LinearEquiv.finrank_map_eq, Subspace.finrank_add_finrank_dualAnnihilator_eq, Module.finrank_fin_fun]

theorem exists_eq_smul_of_dotProduct_eq_zero₂ (ρ v : Fin R → K) (hv : ∀ y : Fin R → K, y ⬝ᵥ ρ = 0 → y ⬝ᵥ v = 0) : ∃ t : K, v = t • ρ := by
  by_cases hρ : ρ = 0
  · refine ⟨0, funext fun i => ?_⟩
    have := hv (Pi.single i 1) (by rw [hρ, dotProduct_zero])
    rw [single_dotProduct, one_mul] at this
    simp [this]
  · obtain ⟨i0, hi0⟩ : ∃ i, ρ i ≠ 0 := by
      by_contra hc; push_neg at hc; exact hρ (funext hc)
    refine ⟨v i0 / ρ i0, funext fun i => ?_⟩
    have := hv (Pi.single i (ρ i0) - Pi.single i0 (ρ i)) (by
      rw [sub_dotProduct, single_dotProduct, single_dotProduct]; ring)
    rw [sub_dotProduct, single_dotProduct, single_dotProduct] at this
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination this

end AbsoluteGrothendieck.WeightTowerSplitting.Det2
