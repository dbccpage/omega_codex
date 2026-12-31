import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleStatements
namespace AbsoluteGrothendieck.WeightTowerSplitting.InvariantMeasures
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem pow_succ_dvd_sum_of_translation_invariant {G : Type} [AddCommGroup G] [DecidableEq G] (ε : G) (hε : ε ≠ 0) (hp : p • ε = 0)
    (g : G → ℤ_[p]) (k : ℕ) (L : Finset G) : (∀ x ∈ L, x + ε ∈ L) → (∀ x ∈ L, g (x + ε) = g x) →
    (∀ x ∈ L, (p : ℤ_[p]) ^ k ∣ g x) → (p : ℤ_[p]) ^ (k + 1) ∣ ∑ x ∈ L, g x := by
  have hord : addOrderOf ε = p := addOrderOf_eq_prime hp hε
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  induction L using Finset.strongInduction with
  | H L ih =>
    intro hL hg hk
    rcases L.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    have hmem : ∀ j : ℕ, x + j • ε ∈ L ∧ g (x + j • ε) = g x := fun j => by
      induction j with
      | zero => simpa using hx
      | succ j ihj =>
        rw [succ_nsmul, ← add_assoc]
        exact ⟨hL _ ihj.1, (hg _ ihj.1).trans ihj.2⟩
    let O : Finset G := (Finset.range p).image fun j => x + j • ε
    have hOL : O ⊆ L := fun y hy => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
      exact (hmem j).1
    have hxO : x ∈ O := Finset.mem_image.2 ⟨0, Finset.mem_range.2 hp0, by simp⟩
    have hsO : ∑ y ∈ O, g y = (p : ℤ_[p]) * g x := by
      rw [Finset.sum_image]
      · simp only [(hmem _).2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      · intro i hi j hj e
        refine nsmul_injOn_Iio_addOrderOf (x := ε) ?_ ?_ (add_left_cancel e)
        · rw [hord]; simpa using hi
        · rw [hord]; simpa using hj
    have hcl : ∀ y ∈ L \ O, y + ε ∈ L \ O := fun y hy => by
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hy
      refine Finset.mem_sdiff.2 ⟨hL y h1, fun h3 => h2 ?_⟩
      obtain ⟨j, hj, e⟩ := Finset.mem_image.1 h3
      have hj' := Finset.mem_range.1 hj
      rcases j with _ | j
      · refine Finset.mem_image.2 ⟨p - 1, Finset.mem_range.2 (by omega), ?_⟩
        have e2 : (p - 1) • ε + ε = 0 := by rw [← succ_nsmul, Nat.sub_add_cancel hp0, hp]
        rw [zero_nsmul, add_zero] at e
        rw [e, add_assoc, add_comm ε, e2, add_zero]
      · refine Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by omega), ?_⟩
        rw [succ_nsmul, ← add_assoc] at e
        exact add_right_cancel e
    have hlt : L \ O ⊂ L := Finset.sdiff_ssubset hOL ⟨x, hxO⟩
    rw [← Finset.sum_sdiff hOL, hsO]
    refine dvd_add (ih _ hlt hcl (fun y hy => hg y (Finset.mem_sdiff.1 hy).1)
      fun y hy => hk y (Finset.mem_sdiff.1 hy).1) ?_
    rw [pow_succ']
    exact mul_dvd_mul_left _ (hk x hx)

end
end AbsoluteGrothendieck.WeightTowerSplitting.InvariantMeasures
