import Gln.ForMathlib.Compatibility02.Lemmas

namespace Subgroup

variable {G X : Type*} [Group G] {H K : Subgroup G}

@[to_additive]
theorem relIndex_mem_Icc_of_fibers [Finite X] (f : K → X)
    (mem : ∀ a b : K, f a = f b → (b : G)⁻¹ * a ∈ H) : H.relIndex K ∈ Set.Icc 1 (Nat.card X) := by
  have injective : Function.Injective fun q : K ⧸ H.subgroupOf K ↦ f q.out := fun p q eq ↦ by
    rw [← p.out_eq', ← q.out_eq']
    exact QuotientGroup.eq.2 (mem _ _ eq.symm)
  have := Finite.of_injective _ injective
  exact ⟨Nat.card_pos, Nat.card_le_card_of_injective _ injective⟩

theorem relIndex_mem_Icc_card_of_cover {T : Finset G} (cover : ∀ g ∈ K, ∃ t ∈ T, t⁻¹ * g ∈ H) :
    H.relIndex K ∈ Set.Icc 1 T.card := by
  choose t mem coset using fun g : K ↦ cover g g.2
  rw [← Nat.card_eq_finsetCard]
  refine relIndex_mem_Icc_of_fibers (fun g ↦ ⟨t g, mem g⟩) fun a b eq ↦ ?_
  simpa [Subtype.mk.inj eq, mul_assoc] using mul_mem (inv_mem (coset b)) (coset a)

@[to_additive]
theorem relIndex_mem_Icc_trans {L : Subgroup G} {a b : ℕ}
    (inner : H.relIndex K ∈ Set.Icc 1 a) (outer : K.relIndex L ∈ Set.Icc 1 b) :
    H.relIndex L ∈ Set.Icc 1 (a * b) := by
  have ne : H.relIndex K ≠ 0 := Nat.one_le_iff_ne_zero.1 inner.1
  have ne' : K.relIndex L ≠ 0 := Nat.one_le_iff_ne_zero.1 outer.1
  have finite := relIndex_ne_zero_trans ne ne'
  refine ⟨Nat.pos_of_ne_zero finite, ?_⟩
  grw [relIndex_le_of_le_left (inf_le_left (b := K)) (relIndex_inf_ne_zero finite ne'),
    ← relIndex_inf_mul_relIndex, relIndex_le_of_le_right inf_le_left ne, inner.2, outer.2]

theorem index_mem_Icc_mul {a b : ℕ} (hH : H.relIndex K ∈ Set.Icc 1 a) (hK : K.index ∈ Set.Icc 1 b) :
    H.index ∈ Set.Icc 1 (a * b) := by
  rw [← relIndex_top_right] at hK ⊢
  exact relIndex_mem_Icc_trans hH hK

theorem index_mem_Icc_of_le {a : ℕ} (le : H ≤ K) (hH : H.index ∈ Set.Icc 1 a) :
    K.index ∈ Set.Icc 1 a :=
  ⟨Nat.pos_of_dvd_of_pos (index_dvd_of_le le) hH.1,
    (Nat.le_of_dvd hH.1 (index_dvd_of_le le)).trans hH.2⟩

theorem index_map_mem_Icc {G' : Type*} [Group G'] {f : G →* G'} {a b : ℕ}
    (hH : H.index ∈ Set.Icc 1 a)
    (hf : f.range.index ∈ Set.Icc 1 b) : (H.map f).index ∈ Set.Icc 1 (a * b) :=
  have ⟨pos, le⟩ := index_mem_Icc_of_le (le_sup_left (b := f.ker)) hH
  H.index_map f ▸ ⟨Nat.mul_pos pos hf.1, Nat.mul_le_mul le hf.2⟩

theorem index_comap_mem_Icc {G' : Type*} [Group G'] (f : G' →* G) {a : ℕ}
    (hH : H.index ∈ Set.Icc 1 a) :
    (H.comap f).index ∈ Set.Icc 1 a := by
  simpa [index_comap] using relIndex_mem_Icc_trans (K := ⊤) (L := f.range) (b := 1)
    (by simpa) (by simp)

theorem index_inf_mem_Icc {a b : ℕ} (hH : H.index ∈ Set.Icc 1 a) (hK : K.index ∈ Set.Icc 1 b) :
    (H ⊓ K).index ∈ Set.Icc 1 (a * b) :=
  index_mem_Icc_mul (by simpa [inf_relIndex_right] using! index_comap_mem_Icc K.subtype hH) hK

end Subgroup
