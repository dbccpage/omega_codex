import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.NumberTheory.Padics.RingHoms

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.CurveKummerCharacters
noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem exists_basis_padicInt_lattice {n : ℕ} (Λ : Submodule ℤ_[p] (Fin n → ℤ_[p]))
    (hΛ : ∀ m : Fin n → ℤ_[p], (∀ y ∈ Λ, ∑ j, m j * y j = 0) → m = 0) :
    ∃ (w : Fin n → Fin n → ℤ_[p]) (t : (Fin n → ℤ_[p]) → Fin n → ℤ_[p]),
      (∀ s : Fin n → ℤ_[p], ∑ i, s i • w i ∈ Λ ∧ t (∑ i, s i • w i) = s) ∧
      (∀ y ∈ Λ, ∑ i, t y i • w i = y) ∧
      (∀ i, ∃ (a : ℤ_[p]) (ℓ : Fin n → ℤ_[p]), a ≠ 0 ∧ ∀ y ∈ Λ, a * t y i = ∑ j, ℓ j * y j) ∧
      LinearIndependent ℤ_[p] w := by
  classical
  obtain ⟨k, snf⟩ := Submodule.smithNormalForm (Pi.basisFun ℤ_[p] (Fin n)) Λ
  have hsurj : Function.Surjective snf.f := by
    intro i0
    by_contra hi
    have hi' : i0 ∉ Set.range snf.f := fun ⟨a, ha⟩ => hi ⟨a, ha⟩
    have hle := snf.le_ker_coord_of_notMem_range hi'
    let ℓ := snf.bM.coord i0
    have hm := hΛ (fun j => ℓ fun j' => if j = j' then 1 else 0) fun y hy => by
      have := LinearMap.pi_apply_eq_sum_univ ℓ y
      simp only [smul_eq_mul] at this
      rw [show (∑ j, (ℓ fun j' => if j = j' then 1 else 0) * y j) = ℓ y by
        rw [this]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _]
      exact hle hy
    have h1 : ℓ (snf.bM i0) = 1 := by simp [ℓ]
    rw [LinearMap.pi_apply_eq_sum_univ ℓ (snf.bM i0)] at h1
    simp only [smul_eq_mul] at h1
    have h2 : ∀ j, ℓ (fun j' => if j = j' then 1 else 0) = 0 := fun j => congrFun hm j
    simp [h2] at h1
  let e : Fin k ≃ Fin n := Equiv.ofBijective snf.f ⟨snf.f.injective, hsurj⟩
  let b := snf.bN.reindex e
  refine ⟨fun i => (b i : Fin n → ℤ_[p]), fun y => if hy : y ∈ Λ then fun i => b.repr ⟨y, hy⟩ i else 0,
    fun s => ?_, fun y hy => ?_, fun i => ?_, ?_⟩
  · have hm : ∑ i, s i • (b i : Fin n → ℤ_[p]) ∈ Λ := Λ.sum_mem fun i _ => Λ.smul_mem _ (b i).2
    refine ⟨hm, ?_⟩
    dsimp only
    rw [dif_pos hm]
    have : (⟨_, hm⟩ : Λ) = ∑ i, s i • b i := Subtype.ext (by simp)
    rw [this]
    funext i
    exact congrFun (b.repr_sum_self s) i
  · dsimp only
    rw [dif_pos hy]
    have := congrArg Subtype.val (b.sum_repr ⟨y, hy⟩)
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using this
  · refine ⟨snf.a (e.symm i), fun j => snf.bM.repr (fun j' => if j = j' then 1 else 0) i, fun h0 => ?_,
      fun y hy => ?_⟩
    · have h := snf.snf (e.symm i)
      rw [h0, zero_smul] at h
      exact b.ne_zero i (Subtype.ext (by simpa [b] using h))
    · dsimp only
      rw [dif_pos hy]
      have h1 := snf.repr_apply_embedding_eq_repr_smul ⟨y, hy⟩ (i := e.symm i)
      have h2 : snf.f (e.symm i) = i := e.apply_symm_apply i
      rw [h2, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
      have h3 := LinearMap.pi_apply_eq_sum_univ ((Finsupp.lapply i).comp snf.bM.repr.toLinearMap) y
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply, smul_eq_mul] at h3
      rw [show b.repr ⟨y, hy⟩ i = snf.bN.repr ⟨y, hy⟩ (e.symm i) by simp [b], ← h1]
      rw [h3]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · exact b.linearIndependent.map' Λ.subtype (Submodule.ker_subtype Λ)

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.CurveKummerCharacters
