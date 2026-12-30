import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Statement

namespace AbsoluteGrothendieck.CurveSurfaceGroup
noncomputable section

section
variable {R : Type} [CommRing R] {ι : Type}

def mk_Off (T : Set ι) : Submodule R (ι → R) where
  carrier := {v | ∀ l, l ∉ T → v l = 0}
  add_mem' := by
    intro v w hv hw l hl
    simp [hv l hl, hw l hl]
  zero_mem' := by
    intro l _
    rfl
  smul_mem' := by
    intro c v hv l hl
    simp [hv l hl]

theorem mk_mem_Off {T : Set ι} {v : ι → R} : v ∈ mk_Off (R := R) T ↔ ∀ l, l ∉ T → v l = 0 := Iff.rfl

theorem mk_unit_sum [IsLocalRing R] {s : Finset ι} {f : ι → R} (h : IsUnit (∑ k ∈ s, f k)) :
    ∃ k ∈ s, IsUnit (f k) := by
  by_contra hc
  push Not at hc
  have : ∑ k ∈ s, f k ∈ IsLocalRing.maximalIdeal R :=
    Ideal.sum_mem _ (fun k hk => (IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 (hc k hk)))
  exact (mem_nonunits_iff.1 ((IsLocalRing.mem_maximalIdeal _).1 this)) h

variable [DecidableEq ι]

theorem exists_symplectic_family_empty (W : ι → ι → R) (hr : ∀ i j, i ∉ (∅ : Finset ι) → W i j = 0) :
    ∃ (g : ℕ) (a b : Fin g → ι → R), (∅ : Finset ι).card = 2 * g ∧
      (∀ i j, W i j = ∑ l : Fin g, (a l i * b l j - a l j * b l i)) ∧
      Submodule.span R (Set.range a ∪ Set.range b) = mk_Off ((∅ : Finset ι) : Set ι) := by
  refine ⟨0, Fin.elim0, Fin.elim0, by simp, fun i j => by simp [hr i j (by simp)], ?_⟩
  apply le_antisymm
  · apply Submodule.span_le.2
    rintro _ (⟨l, _⟩ | ⟨l, _⟩) <;> exact l.elim0
  · intro v hv
    have : v = 0 := funext fun l => mk_mem_Off.1 hv l (by simp)
    rw [this]
    exact Submodule.zero_mem _

end
end
end AbsoluteGrothendieck.CurveSurfaceGroup
