import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.MC.ParallelDensity.MarkingLevels
variable {p : ℕ} [Fact p.Prime]

theorem span_small {f : ℕ} (M : Submodule ℤ_[p] (Fin (f + 1) → ℤ_[p])) (c : Fin (f + 1) → ℤ_[p]) (hc : c ≠ 0)
    (hM : ∀ y ∈ M, ∑ i, c i * y i = 0) : ∃ (n : ℕ) (_ : n ≤ f) (z : Fin n → (Fin (f + 1) → ℤ_[p])),
      (∀ k, z k ∈ M) ∧ ∀ x ∈ M, ∃ a : Fin n → ℤ_[p], x = ∑ k, a k • z k := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hc
  let π : (Fin (f + 1) → ℤ_[p]) →ₗ[ℤ_[p]] (Fin f → ℤ_[p]) := LinearMap.funLeft ℤ_[p] ℤ_[p] j.succAbove
  have inj : ∀ y ∈ M, ∀ y' ∈ M, π y = π y' → y = y' := by
    intro y hy y' hy' e
    have hd : y - y' ∈ M := M.sub_mem hy hy'
    have h0 : ∀ i, i ≠ j → (y - y') i = 0 := fun i hi => by
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
      have := congrFun e k
      simp only [π, LinearMap.funLeft_apply] at this
      simp [this]
    have hs := hM _ hd
    rw [Finset.sum_eq_single j (fun i _ hi => by rw [h0 i hi, mul_zero]) (by simp)] at hs
    have hj0 : (y - y') j = 0 := (mul_eq_zero.1 hs).resolve_left (by simpa using hj)
    funext i
    by_cases hi : i = j
    · subst hi; exact sub_eq_zero.1 hj0
    · exact sub_eq_zero.1 (h0 i hi)
  let M' := M.map π
  obtain ⟨n, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ_[p] (Fin f)) M'
  have hn : n ≤ f := by
    have li := b.linearIndependent.map' M'.subtype (Submodule.ker_subtype _)
    simpa [Module.finrank_fin_fun] using li.fintype_card_le_finrank
  have hb : ∀ k, ∃ z ∈ M, π z = b k := fun k => (b k).2
  choose z hzM hz using hb
  refine ⟨n, hn, z, hzM, fun x hx => ?_⟩
  let r := b.repr ⟨π x, Submodule.mem_map_of_mem hx⟩
  refine ⟨fun k => r k, inj x hx _ (Submodule.sum_mem _ fun k _ => M.smul_mem _ (hzM k)) ?_⟩
  have := congrArg Subtype.val (b.sum_repr ⟨π x, Submodule.mem_map_of_mem hx⟩)
  rw [map_sum]
  simp only [map_smul, hz]
  simp only at this
  rw [← this, Submodule.coe_sum]
  simp [r]

end ArtinAllFields.EF.MC.ParallelDensity.MarkingLevels
