import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.MatrixRepresentation

namespace ArtinSoluble

variable {G τ ι R : Type} [Group G] {K L : Subgroup G} [Fintype ι] [DecidableEq ι] [CommRing R]

structure IsCosetReps (K L : Subgroup G) (t : τ → G) : Prop where
  le : L ≤ K
  mem : ∀ i, t i ∈ K
  surj : ∀ g ∈ K, ∃ i, (t i)⁻¹ * g ∈ L
  inj : ∀ i j, (t i)⁻¹ * t j ∈ L → i = j

theorem IsCosetReps.out (h : L ≤ K) : IsCosetReps K L fun q : K ⧸ L.subgroupOf K => (q.out : K) where
  le := h
  mem _ := Subtype.prop _
  surj g hg := ⟨(⟨g, hg⟩ : K), (QuotientGroup.eq (s := L.subgroupOf K)).1 (Quotient.out_eq _)⟩
  inj i j e := by simpa using (QuotientGroup.eq (s := L.subgroupOf K) (a := i.out) (b := j.out)).2 e

theorem IsCosetReps.unique {t : τ → G} (ht : IsCosetReps K L t) {g : G} {i j : τ} (hi : (t i)⁻¹ * g ∈ L)
    (hj : (t j)⁻¹ * g ∈ L) : i = j := ht.inj _ _ (by simpa [mul_assoc] using L.mul_mem hi (L.inv_mem hj))

namespace MatRep

variable (σ : MatRep L ι R)

open Classical in
noncomputable def extZero (g : G) : Matrix ι ι R := if h : g ∈ L then σ ⟨g, h⟩ else 0

theorem extZero_of_mem {g : G} (h : g ∈ L) : σ.extZero g = σ ⟨g, h⟩ := dif_pos h
theorem extZero_of_notMem {g : G} (h : g ∉ L) : σ.extZero g = 0 := dif_neg h
@[simp] theorem extZero_one : σ.extZero 1 = 1 := (σ.extZero_of_mem L.one_mem).trans σ.map_one

theorem extZero_mul {g x : G} (h : g ∈ L ∨ x ∈ L) : σ.extZero (g * x) = σ.extZero g * σ.extZero x := by
  by_cases hg : g ∈ L <;> by_cases hx : x ∈ L
  · rw [σ.extZero_of_mem hg, σ.extZero_of_mem hx, σ.extZero_of_mem (L.mul_mem hg hx), ← map_mul]; rfl
  · simp [extZero, hx, L.mul_mem_cancel_left hg]
  · simp [extZero, hg, L.mul_mem_cancel_right hx]
  · tauto

variable [Fintype τ] [DecidableEq τ] {t : τ → G} (ht : IsCosetReps K L t)

noncomputable def induce : MatRep K (τ × ι) R :=
  (Matrix.compRingEquiv τ ι R).toMonoidHom.comp
    { toFun g := Matrix.of fun i j => σ.extZero ((t i)⁻¹ * (g * t j))
      map_one' := Matrix.ext fun i j => by
        by_cases h : i = j
        · subst h; simp
        · simpa [h] using σ.extZero_of_notMem (mt (ht.inj i j) h)
      map_mul' g x := Matrix.ext fun i j => by
        obtain ⟨k, hk⟩ := ht.surj _ (K.mul_mem x.2 (ht.mem j))
        simp only [Matrix.mul_apply, Matrix.of_apply]
        rw [Fintype.sum_eq_single k fun k' h => by rw [σ.extZero_of_notMem fun h' => h (ht.unique h' hk), mul_zero],
          ← σ.extZero_mul (.inr hk)]
        simp [mul_assoc] }

@[simp] theorem induce_apply (g : K) (i j : τ × ι) :
    σ.induce ht g i j = σ.extZero ((t i.1)⁻¹ * (g * t j.1)) i.2 j.2 := rfl

end MatRep
end ArtinSoluble
