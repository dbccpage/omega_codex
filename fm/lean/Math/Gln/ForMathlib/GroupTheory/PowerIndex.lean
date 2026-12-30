import Mathlib

noncomputable section
namespace GroupIndex
open scoped Classical

variable {G H : Type*} [CommGroup G] [CommGroup H]

def powIndex (G : Type*) [CommGroup G] (n : ℕ) : ℕ := (powMonoidHom n : G →* G).range.index

lemma powIndex_eq_ker_mul (f : G →* H) (hf : Function.Surjective f) (n : ℕ) (tf : ∀ h : H, h ^ n = 1 → h = 1) :
    powIndex G n = powIndex f.ker n * powIndex H n := by
  set P := (powMonoidHom n : G →* G).range
  have h1 : P.subgroupOf f.ker = (powMonoidHom n : f.ker →* f.ker).range := by
    ext x
    constructor
    · rintro ⟨y, hy⟩
      have hy' : y ^ n = x := hy
      refine ⟨⟨y, MonoidHom.mem_ker.2 (tf _ ?_)⟩, Subtype.ext hy'⟩
      rw [← map_pow, hy']; exact MonoidHom.mem_ker.1 x.2
    · rintro ⟨y, rfl⟩; exact ⟨y, rfl⟩
  have h2 : P.map f = (powMonoidHom n : H →* H).range := by
    ext h
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩; exact ⟨f y, (map_pow f y n).symm⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨g, rfl⟩ := hf y
      exact ⟨g ^ n, ⟨g, rfl⟩, map_pow f g n⟩
  calc powIndex G n = P.relIndex (P ⊔ f.ker) * (P ⊔ f.ker).index :=
        (Subgroup.relIndex_mul_index le_sup_left).symm
    _ = powIndex f.ker n * powIndex H n := by
      rw [sup_comm P, Subgroup.relIndex_sup_right, sup_comm _ P, ← Subgroup.comap_map_eq,
        Subgroup.index_comap_of_surjective _ hf, h2, Subgroup.relIndex, h1]
      rfl

lemma powIndex_congr (e : G ≃* H) (n : ℕ) : powIndex G n = powIndex H n := by
  rw [powIndex, powIndex, ← Subgroup.index_map_equiv (H := (powMonoidHom n : G →* G).range) e]
  congr 1
  ext h
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩; exact ⟨e y, (map_pow e y n).symm⟩
  · rintro ⟨y, rfl⟩; exact ⟨e.symm y ^ n, ⟨_, rfl⟩, by simp⟩

lemma powIndex_subgroup (n : ℕ) (tf : ∀ h : H, h ^ n = 1 → h = 1) (C : Subgroup H) (hC : C.index ≠ 0) :
    powIndex C n = powIndex H n := by
  set p := (powMonoidHom n : H →* H)
  have hp : p.ker = ⊥ := (Subgroup.eq_bot_iff_forall _).2 fun h hh => tf h hh
  have h1 : (C.map p).subgroupOf C = (powMonoidHom n : C →* C).range := by
    ext x
    constructor
    · rintro ⟨y, hy, h⟩; exact ⟨⟨y, hy⟩, Subtype.ext h⟩
    · rintro ⟨y, rfl⟩; exact ⟨y, y.2, rfl⟩
  have h2 : C.map p ≤ C := by rintro _ ⟨y, hy, rfl⟩; exact pow_mem hy n
  have h3 := Subgroup.relIndex_mul_index h2
  rw [Subgroup.index_map, hp, sup_bot_eq, Subgroup.relIndex, h1, mul_comm C.index] at h3
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hC) h3

lemma powIndex_pi_int (ι : Type*) [Fintype ι] (n : ℕ) :
    powIndex (Multiplicative (ι → ℤ)) n = n ^ Fintype.card ι := by
  exact (AddSubgroup.index_range_nsmul (ι → ℤ) n).trans (by rw [Module.finrank_fintype_fun_eq_card])

lemma powIndex_eq_ker_mul_pow {ι : Type*} [Fintype ι] (f : G →* Multiplicative (ι → ℤ)) (hf : f.range.index ≠ 0)
    {n : ℕ} (hn : 0 < n) : powIndex G n = powIndex f.ker n * n ^ Fintype.card ι := by
  have tf : ∀ h : Multiplicative (ι → ℤ), h ^ n = 1 → h = 1 := fun h hh =>
    Multiplicative.toAdd.injective (funext fun i => by
      simpa [hn.ne'] using congr_fun (congr_arg Multiplicative.toAdd hh) i)
  rw [powIndex_eq_ker_mul f.rangeRestrict f.rangeRestrict_surjective n
      (fun h hh => Subtype.ext (tf _ (congr_arg Subtype.val hh))), f.ker_rangeRestrict,
    powIndex_subgroup n tf _ hf, powIndex_pi_int]

end GroupIndex
