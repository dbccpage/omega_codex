import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.Chamber.Basis
set_option autoImplicit false
open Classical
noncomputable section
namespace UnramifiedPlaces.ChamberAlternants
variable {n : ℕ}
def glL (j : Option (Fin n)) : WeightLattice n →+ ℤ := j.elim (-∑ i, Pi.evalAddMonoidHom _ i) fun j => ∑ i ∈ Finset.Iic j, Pi.evalAddMonoidHom _ i

private theorem gl_none (η : WeightLattice n) : glL none η = -∑ i, η i := by simp [glL]
private theorem gl_some (j : Fin n) (η : WeightLattice n) : glL (some j) η = ∑ i ∈ Finset.Iic j, η i := by simp [glL]

private theorem sub_le {η : WeightLattice n} (h : Antitone η) (j : Fin n) (S : Finset (Fin n))
    (hc : S.card = (Finset.Iic j).card) : ∑ i ∈ S, η i ≤ ∑ i ∈ Finset.Iic j, η i := by
  set T := Finset.Iic j
  have k1 : S \ (S ∩ T) = S \ T := by ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  have k2 : T \ (S ∩ T) = T \ S := by ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  have e1 := Finset.sum_sdiff (f := η) (Finset.inter_subset_left : S ∩ T ⊆ S)
  have e2 := Finset.sum_sdiff (f := η) (Finset.inter_subset_right : S ∩ T ⊆ T)
  have c1 := Finset.sum_sdiff (f := fun _ => (1 : ℕ)) (Finset.inter_subset_left : S ∩ T ⊆ S)
  have c2 := Finset.sum_sdiff (f := fun _ => (1 : ℕ)) (Finset.inter_subset_right : S ∩ T ⊆ T)
  rw [k1] at e1 c1
  rw [k2] at e2 c2
  simp only [← Finset.card_eq_sum_ones] at c1 c2
  have cc : (S \ T).card = (T \ S).card := by omega
  have u1 : ∑ i ∈ S \ T, η i ≤ (S \ T).card • η j := Finset.sum_le_card_nsmul _ _ _ fun i m => by
    have m' := (Finset.mem_sdiff.1 m).2
    simp only [T, Finset.mem_Iic, not_le] at m'
    exact h m'.le
  have u2 : (T \ S).card • η j ≤ ∑ i ∈ T \ S, η i := Finset.card_nsmul_le_sum _ _ _ fun i m => by
    have m' := (Finset.mem_sdiff.1 m).1
    simp only [T, Finset.mem_Iic] at m'
    exact h m'
  rw [cc] at u1
  linarith

private theorem dom_anti {η : WeightLattice n} (h : Antitone η) (j : Option (Fin n)) (w : Equiv.Perm (Fin n)) :
    glL j (η ∘ w.symm) ≤ glL j η := by
  cases j with
  | none => rw [gl_none, gl_none]; exact le_of_eq (by simp only [Function.comp_apply]; rw [Equiv.sum_comp w.symm η])
  | some j =>
    rw [gl_some, gl_some]
    have e : ∑ i ∈ Finset.Iic j, (η ∘ w.symm) i = ∑ i ∈ (Finset.Iic j).map w.symm.toEmbedding, η i := by
      rw [Finset.sum_map]; rfl
    rw [e]
    exact sub_le h j _ (by simp)

private theorem anti_of_dom {η : WeightLattice n} (h : ∀ j (w : Equiv.Perm (Fin n)), glL j (η ∘ w.symm) ≤ glL j η) : Antitone η := by
  intro a b hab
  by_contra hlt0
  have hlt := not_le.1 hlt0
  have hne : a ≠ b := fun e => by subst e; exact lt_irrefl _ hlt
  have hab' : a < b := lt_of_le_of_ne hab hne
  have q := h (some a) (Equiv.swap a b)
  rw [gl_some, gl_some, ← Finset.add_sum_erase _ _ (Finset.mem_Iic.2 le_rfl),
    ← Finset.add_sum_erase (Finset.Iic a) η (Finset.mem_Iic.2 le_rfl)] at q
  have e : ∑ x ∈ (Finset.Iic a).erase a, (η ∘ (Equiv.swap a b).symm) x = ∑ x ∈ (Finset.Iic a).erase a, η x := by
    refine Finset.sum_congr rfl fun x m => ?_
    have m1 := Finset.ne_of_mem_erase m
    have m2 := Finset.mem_Iic.1 (Finset.mem_of_mem_erase m)
    have m3 : x ≠ b := fun e => by subst e; exact absurd (lt_of_le_of_lt m2 hab') (lt_irrefl _)
    simp [Equiv.swap_apply_of_ne_of_ne m1 m3]
  rw [e] at q
  simp only [Function.comp_apply, Equiv.symm_swap, Equiv.swap_apply_left] at q
  linarith

theorem gl0 : (∀ w : Equiv.Perm (Fin n), (∀ η : WeightLattice n, η ∘ w.symm = η) → w = 1) ∧ (∀ η : WeightLattice n, ∃ w : Equiv.Perm (Fin n), ∀ j (w' : Equiv.Perm (Fin n)), glL j ((η ∘ w.symm) ∘ w'.symm) ≤ glL j (η ∘ w.symm)) ∧
    (∃ ρ : WeightLattice n, ∀ ν : WeightLattice n, (∀ i, |ν i| ≤ 1) → ∀ j (w : Equiv.Perm (Fin n)), glL j ((ρ + ν) ∘ w.symm) ≤ glL j (ρ + ν)) ∧
    (∃ c : ℕ, ∀ (η : WeightLattice n) (a : ℕ), (∀ j, |glL j η| ≤ a) ∨ (∀ j (w : Equiv.Perm (Fin n)), glL j (η ∘ w.symm) ≤ a) → ∀ i, |η i| ≤ c * a) ∧
    ∀ η : WeightLattice n, (∀ j (w : Equiv.Perm (Fin n)), glL j (η ∘ w.symm) ≤ glL j η) ↔ Antitone η := by
  refine ⟨?_, ?_, ?_, ?_, fun η => ⟨anti_of_dom, fun h => dom_anti h⟩⟩
  · intro w h
    refine Equiv.ext fun i => ?_
    have h1 := congrFun (h fun k => ((k : ℕ) : ℤ)) i
    simp only [Function.comp_apply, Nat.cast_inj, Fin.val_inj] at h1
    rw [Equiv.symm_apply_eq] at h1
    rw [Equiv.Perm.one_apply]; exact h1.symm
  · intro η
    refine ⟨(Tuple.sort fun i => -η i).symm, fun j w' => dom_anti ?_ j w'⟩
    intro a b hab
    have := Tuple.monotone_sort (fun i => -η i) hab
    simp only [Function.comp_apply, Equiv.symm_symm] at this ⊢
    linarith
  · refine ⟨fun i => -2 * ((i : ℕ) : ℤ), fun ν hν => dom_anti ?_⟩
    intro a b hab
    rcases eq_or_lt_of_le hab with e | hlt
    · rw [e]
    · have h1 : (a : ℕ) < b := hlt
      have ha := abs_le.1 (hν a)
      have hb := abs_le.1 (hν b)
      simp only [Pi.add_apply]
      omega
  · refine ⟨n + 2, fun η a h i => ?_⟩
    have a0 : (0 : ℤ) ≤ a := by positivity
    rcases h with h | h
    · have s1 : ∑ x ∈ Finset.Iic i, η x = η i + ∑ x ∈ Finset.Iio i, η x := by
        rw [← Finset.Iio_insert, Finset.sum_insert (by simp)]
      have b1 := abs_le.1 (h (some i)); rw [gl_some] at b1
      have b2 : -(a : ℤ) ≤ ∑ x ∈ Finset.Iio i, η x ∧ ∑ x ∈ Finset.Iio i, η x ≤ a := by
        by_cases z : (i : ℕ) = 0
        · have : Finset.Iio i = ∅ := by
            ext x; simp only [Finset.mem_Iio, Finset.notMem_empty, iff_false, not_lt, Fin.le_iff_val_le_val]; omega
          rw [this, Finset.sum_empty]; constructor <;> linarith
        · have k : Finset.Iio i = Finset.Iic ⟨(i : ℕ) - 1, by omega⟩ := by
            ext x; simp only [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_iff_val_le_val]; omega
          have := abs_le.1 (h (some ⟨(i : ℕ) - 1, by omega⟩)); rw [gl_some, ← k] at this; exact this
      rw [abs_le]; push_cast
      have : ((n : ℤ) + 2) * a = n * a + 2 * a := by ring
      have : (0 : ℤ) ≤ n * a := by positivity
      constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
    · have hup : ∀ k, η k ≤ a := fun k => by
        let z : Fin n := ⟨0, i.pos⟩
        have q := h (some z) (Equiv.swap z k)
        have : Finset.Iic z = {z} := by
          ext x; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_iff_val_le_val, Fin.ext_iff, z]; omega
        rw [gl_some, this, Finset.sum_singleton] at q
        simpa using q
      have q := h none 1
      rw [gl_none] at q
      simp only [Equiv.Perm.one_symm, Equiv.Perm.coe_one, Function.comp_id] at q
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at q
      have s : ∑ x ∈ Finset.univ.erase i, η x ≤ ((Finset.univ.erase i).card : ℤ) * a := by
        simpa using Finset.sum_le_card_nsmul (Finset.univ.erase i) η (a : ℤ) fun x _ => hup x
      have cn : ((Finset.univ.erase i).card : ℤ) ≤ n := by
        have := Finset.card_le_univ (Finset.univ.erase i); simp only [Fintype.card_fin] at this; exact_mod_cast this
      have s' : ((Finset.univ.erase i).card : ℤ) * a ≤ n * a := mul_le_mul_of_nonneg_right cn a0
      rw [abs_le]; push_cast
      have : ((n : ℤ) + 2) * a = n * a + 2 * a := by ring
      have : (0 : ℤ) ≤ n * a := by positivity
      constructor <;> linarith [hup i]
end UnramifiedPlaces.ChamberAlternants
