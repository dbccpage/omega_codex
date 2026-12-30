import Gln.AutomorphicForms.GeneralLinear.GammaPoleCount.Statement

open Complex
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaPoleCount_box
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.GammaPoleCount

def pl (s : ℂ) (e : ℤ × ℂ) : ℕ := if ∃ j : ℕ, s + (((|e.1| : ℤ) : ℂ) / 2 + e.2) = -j then 1 else 0
def dl (c e : ℤ × ℂ) : ℕ := if c = e then 1 else 0

theorem poleCount_eq_sum (a : ArchimedeanParameterMultiset) (s : ℂ) : pc a s = (a.map (pl s)).sum := by
  induction a using Multiset.induction_on with
  | empty => simp [pc, lR]
  | cons x a ih =>
    simp only [pc, lR, Multiset.map_cons, Multiset.filter_cons, Multiset.card_add, Multiset.sum_cons] at ih ⊢
    rw [ih]; unfold pl; split_ifs <;> simp

theorem poleCount_dualParameter_eq_sum (a : ArchimedeanParameterMultiset) (s : ℂ) : pc (dualParameter a) s = (a.map fun e => pl s (-e)).sum := by
  rw [poleCount_eq_sum, dualParameter, Multiset.map_map]; rfl

theorem count_eq (a : ArchimedeanParameterMultiset) (c : ℤ × ℂ) : a.count c = (a.map (dl c)).sum := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons x a ih => simp only [Multiset.count_cons, Multiset.map_cons, Multiset.sum_cons, ih, dl]; rw [add_comm]

theorem sum_tR {M : Type} [AddCommMonoid M] (f : ℤ × ℂ → M) (a b : ArchimedeanParameterMultiset) :
    ((tR a b).map f).sum = (a.map fun x => (b.map fun y => f (x + y)).sum).sum := by
  simp [tR, Multiset.map_bind, Multiset.sum_bind, Multiset.map_map]

theorem tR_comm (a b : ArchimedeanParameterMultiset) : tR a b = tR b a := by
  unfold tR; rw [Multiset.bind_map_comm]; simp [add_comm]

theorem tR_assoc (a b c : ArchimedeanParameterMultiset) : tR (tR a b) c = tR a (tR b c) := by
  simp [tR, Multiset.bind_assoc, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, add_assoc, Function.comp_def]

theorem tR_add (a b c : ArchimedeanParameterMultiset) : tR (a + b) c = tR a c + tR b c := by simp [tR, Multiset.add_bind]

theorem tR_mono {a b : ArchimedeanParameterMultiset} (h : a ≤ b) (c : ArchimedeanParameterMultiset) : tR a c ≤ tR b c := by
  obtain ⟨d, rfl⟩ := Multiset.le_iff_exists_add.1 h
  rw [tR_add]; exact Multiset.le_add_right _ _

theorem mem_tR {a b : ArchimedeanParameterMultiset} {w : ℤ × ℂ} : w ∈ tR a b ↔ ∃ x ∈ a, ∃ y ∈ b, x + y = w := by
  simp [tR]

theorem tR_zero (a : ArchimedeanParameterMultiset) : tR {0} a = a := by simp [tR]

theorem withUnitShift_eq_tensor (Y : ArchimedeanParameterMultiset) : withUnitShift Y = tR Y {0, (0, 1)} := by
  rw [tR_comm]
  simp only [withUnitShift, shR, tR, Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind, zero_add, Multiset.map_id']
  congr 1
  refine Multiset.map_congr rfl fun z _ => ?_
  ext <;> simp [add_comm]

theorem Sy_tR_of_Sy {a b : ArchimedeanParameterMultiset} (ha : IsSignSymmetricList a) (hb : IsSignSymmetricList b) : IsSignSymmetricList (tR a b) := by
  unfold IsSignSymmetricList at *
  conv_rhs => rw [← ha, ← hb]
  simp only [tR, Multiset.map_bind, Multiset.bind_map, Multiset.map_map]
  refine Multiset.bind_congr fun x _ => Multiset.map_congr rfl fun y _ => ?_
  ext <;> simp [add_comm]

theorem pR_tR_eq_bind_map_add (a b : ArchimedeanParameterMultiset) : pR (tR a b) = (pR a).bind fun x => (pR b).map (x + ·) := by
  simp only [pR, tR, Multiset.map_bind, Multiset.bind_map, Multiset.map_map]
  refine Multiset.bind_congr fun x _ => Multiset.map_congr rfl fun y _ => ?_
  simp; ring

theorem poleIndicator_entry_aux {s : ℂ} {e : ℤ × ℂ} {m : ℤ} (h : s + e.2 + e.1 / 2 = m) : pl s e = if m ≤ 0 ∧ m - e.1 ≤ 0 then 1 else 0 := by
  have key : ∀ j : ℕ, s + (((|e.1| : ℤ) : ℂ) / 2 + e.2) = -j ↔ |e.1| - e.1 + 2 * m = -2 * (j : ℤ) := by
    intro j
    rw [← Int.cast_inj (α := ℂ)]
    generalize |e.1| = n
    push_cast
    constructor
    · intro h'; linear_combination 2 * h' - 2 * h
    · intro h'; linear_combination h' / 2 + h
  unfold pl
  simp only [key]
  congr 1
  apply propext
  constructor
  · rintro ⟨j, hj⟩
    rcases abs_cases e.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · rintro ⟨h3, h4⟩
    rcases abs_cases e.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨(-m).toNat, by omega⟩
    · exact ⟨(e.1 - m).toNat, by omega⟩

theorem pl_eq_zero_of_ne_int {s : ℂ} {e : ℤ × ℂ} (h : ∀ m : ℤ, s + e.2 + e.1 / 2 ≠ m) : pl s e = 0 := by
  unfold pl
  rw [if_neg]
  rintro ⟨j, hj⟩
  rcases abs_cases e.1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] at hj
  · exact h (-j) (by push_cast; linear_combination hj)
  · exact h (e.1 - j) (by push_cast at hj ⊢; linear_combination hj)

theorem poleIndicator_dual_of_int {s : ℂ} {e : ℤ × ℂ} {m : ℤ} (h : s + e.2 + e.1 / 2 = m) : pl (1 - s) (-e) = if 1 ≤ m ∧ 1 ≤ m - e.1 then 1 else 0 := by
  rw [poleIndicator_entry_aux (m := 1 - m) (by simp; linear_combination -h)]
  congr 1; apply propext; simp only [Prod.fst_neg]; omega

theorem poleIndicator_dual_of_not_int {s : ℂ} {e : ℤ × ℂ} (h : ∀ m : ℤ, s + e.2 + e.1 / 2 ≠ m) : pl (1 - s) (-e) = 0 :=
  pl_eq_zero_of_ne_int fun m hm => h (1 - m) (by simp at hm ⊢; linear_combination -hm)

theorem delta_of_int {s : ℂ} {e : ℤ × ℂ} {m : ℤ} (h : s + e.2 + e.1 / 2 = m) : dl (0, -s) e = if m = 0 ∧ e.1 = 0 then 1 else 0 := by
  unfold dl
  congr 1; apply propext
  constructor
  · rintro rfl
    simp at h
    exact ⟨by exact_mod_cast h.symm, rfl⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2] at h
    ext
    · exact h2.symm
    · simp at h ⊢; linear_combination -h

theorem dl_eq_zero_of_ne_int {s : ℂ} {e : ℤ × ℂ} (h : ∀ m : ℤ, s + e.2 + e.1 / 2 ≠ m) : dl (0, -s) e = 0 := by
  unfold dl
  rw [if_neg]
  rintro rfl
  exact h 0 (by simp)

end GeneralLinearForms.Proofs₂.GammaPoleCount_box
