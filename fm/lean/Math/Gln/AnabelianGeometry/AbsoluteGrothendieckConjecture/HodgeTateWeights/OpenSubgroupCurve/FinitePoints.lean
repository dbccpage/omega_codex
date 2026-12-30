import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.Statement

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.Lc
open AbsoluteGrothendieck.L0
variable {p : ℕ} [Fact p.Prime]

theorem eq_some_getD_of_ne_of_injective {n : ℕ} {d : Fin n → Option (Qb p)} (hd : Function.Injective d) {c1 : Fin n}
    (h1 : d c1 = none) (c : Fin n) (hc : c ≠ c1) : d c = some ((d c).getD 0) := by
  cases h : d c with
  | none => exact absurd (hd (h.trans h1.symm)) hc
  | some v => rfl

theorem exists_injective_enumeration_finite_points {n : ℕ} (hn : 3 ≤ n) (d : Fin n → Option (Qb p)) (hd : Function.Injective d) (c0 c1 : Fin n)
    (h1 : d c1 = none) (h01 : c0 ≠ c1) :
    ∃ a : Fin (n - 2 + 1) → Qb p, Function.Injective a ∧ d c0 = some (a 0) ∧
      (∀ i, ∃ c, c ≠ c1 ∧ d c = some (a i)) ∧ (∀ c, c ≠ c1 → ∃ i, d c = some (a i)) := by
  classical
  have hcard : Fintype.card {c : Fin n // c ≠ c1} = n - 2 + 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
    omega
  let e0 : Fin (n - 2 + 1) ≃ {c : Fin n // c ≠ c1} := (Fintype.equivFinOfCardEq hcard).symm
  let s0 : {c : Fin n // c ≠ c1} := ⟨c0, h01⟩
  let e : Fin (n - 2 + 1) ≃ {c : Fin n // c ≠ c1} := e0.trans (Equiv.swap (e0 0) s0)
  have he0 : e 0 = s0 := by
    show Equiv.swap (e0 0) s0 (e0 0) = s0
    exact Equiv.swap_apply_left _ _
  let g : {c : Fin n // c ≠ c1} → Qb p := fun s => (d s.1).getD 0
  have hg : ∀ s : {c : Fin n // c ≠ c1}, d s.1 = some (g s) := fun s => eq_some_getD_of_ne_of_injective hd h1 s.1 s.2
  refine ⟨g ∘ e, ?_, ?_, ?_, ?_⟩
  · intro i i' h
    apply e.injective
    apply Subtype.ext
    apply hd
    rw [hg, hg]
    exact congrArg some h
  · show d c0 = some (g (e 0))
    rw [he0]
    exact hg s0
  · intro i
    exact ⟨(e i).1, (e i).2, hg (e i)⟩
  · intro c hc
    refine ⟨e.symm ⟨c, hc⟩, ?_⟩
    show d c = some (g (e (e.symm ⟨c, hc⟩)))
    rw [Equiv.apply_symm_apply]
    exact hg ⟨c, hc⟩

end AbsoluteGrothendieck.CurveHodgeTateWeights.Lc
