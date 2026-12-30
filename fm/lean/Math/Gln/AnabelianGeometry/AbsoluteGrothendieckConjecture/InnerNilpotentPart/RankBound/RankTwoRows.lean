import Mathlib.LinearAlgebra.Matrix.Rank

namespace AbsoluteGrothendieck.InnerNilpotentPart.RankLeTwo
open Matrix

theorem rk_two {K : Type} [Field K] {h : ℕ} (M : Matrix (Fin h) (Fin h) K) (hM : M.rank ≤ 2) :
    ∃ n1 n2 : Fin h → K, ∀ κ : Fin h → K, ∃ a b : K, κ ᵥ* M = a • n1 + b • n2 := by
  rw [← rank_transpose] at hM
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank K (LinearMap.range Mᵀ.mulVecLin) = n := ⟨_, rfl⟩
  have h2 : n ≤ 2 := hn ▸ hM
  let e := Module.finBasisOfFinrankEq K (LinearMap.range Mᵀ.mulVecLin) hn
  have key : ∀ κ : Fin h → K, ∃ t : Fin n → K, κ ᵥ* M = ∑ i, t i • (e i : Fin h → K) := by
    intro κ
    have h1 := congrArg Subtype.val (e.sum_repr ⟨κ ᵥ* M, κ, by simp⟩)
    refine ⟨fun i => e.repr ⟨κ ᵥ* M, κ, by simp⟩ i, ?_⟩
    rw [Submodule.coe_sum] at h1
    exact h1.symm
  interval_cases n
  · refine ⟨0, 0, fun κ => ⟨0, 0, ?_⟩⟩
    obtain ⟨t, ht⟩ := key κ
    simpa using ht
  · refine ⟨e 0, 0, fun κ => ?_⟩
    obtain ⟨t, ht⟩ := key κ
    exact ⟨t 0, 0, by simpa using ht⟩
  · refine ⟨e 0, e 1, fun κ => ?_⟩
    obtain ⟨t, ht⟩ := key κ
    exact ⟨t 0, t 1, by simpa using ht⟩

end AbsoluteGrothendieck.InnerNilpotentPart.RankLeTwo
