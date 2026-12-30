import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.Registers

noncomputable section
namespace FiniteCoverTheory.Rigid
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Function

variable {ℓ r r' l l' m n d : ℕ} {a b c e : ℤ} {α β γ : Type}

def digit (r l : ℕ) (e : ℤ) : SlidingFunctions.Digit := .inl (r, l, Encodable.encode e)

@[simp] theorem digit_inj : digit r l a = digit r' l' b ↔ r = r' ∧ l = l' ∧ a = b := by simp [digit]
@[simp] theorem digit_ne_inr : digit r l a ≠ .inr n := by simp [digit]
@[simp] theorem inr_ne_digit : .inr n ≠ digit r l a := by simp [digit]

def num (r l : ℕ) (a b : ℤ) (x : State ℓ) : ℝ := ∑ e ∈ .Ico a b, (x (digit r l e) : ℕ) * (ℓ : ℝ) ^ e

theorem num_add (h : a ≤ b) (k : b ≤ c) (x : State ℓ) : num r l a b x + num r l b c x = num r l a c x := by
  rw [num, num, ← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive ..), Finset.Ico_union_Ico_eq_Ico h k, num]

theorem num_nonneg (r l a b) (x : State ℓ) : 0 ≤ num r l a b x := by unfold num; positivity

def digits (d : ℕ) (a b : ℤ) : Finset SlidingFunctions.Digit := (Finset.range d ×ˢ Finset.Ico a b).image fun p => digit 0 p.1 p.2

theorem mem_digits {i} : i ∈ digits d a b ↔ ∃ l < d, ∃ e, a ≤ e ∧ e < b ∧ digit 0 l e = i := by simp [digits, and_assoc]
@[simp] theorem digit_mem : digit r l e ∈ digits d a b ↔ r = 0 ∧ l < d ∧ a ≤ e ∧ e < b := by simp only [mem_digits, digit_inj]; grind
@[simp] theorem inr_notMem : .inr n ∉ digits d a b := by simp [mem_digits]

@[simp] theorem card_digits (d a b) : (digits d a b).card = d * (b - a).toNat := by
  rw [digits, Finset.card_image_of_injective _ fun _ _ => by simp [Prod.ext_iff]]; simp

def part (d : ℕ) (a b : ℤ) (x : State ℓ) (l : Fin d) : ℝ := num 0 l a b x

abbrev vec (d n : ℕ) : State ℓ → Fin d → ℝ := part d (-n) n

theorem part_add (h : a ≤ b) (k : b ≤ c) (x : State ℓ) : part d a b x + part d b c x = part d a c x := funext fun _ => num_add h k x

theorem dependsOn_part (d a b) : DependsOn (part (ℓ := ℓ) d a b) (digits d a b) := fun x y h => funext fun l => by
  unfold part num; exact Finset.sum_congr rfl fun e m => by rw [h _ (by simpa using m)]

def Plain (g : State ℓ → α) : Prop := ∃ S : Finset SlidingFunctions.Digit, (∀ l e, digit 1 l e ∉ S) ∧ DependsOn g S

namespace Plain
variable {g : State ℓ → α} {g' : State ℓ → β}

theorem const (a : α) : Plain fun _ : State ℓ => a := ⟨∅, by simp, fun _ _ _ => rfl⟩
theorem map (h : Plain g) (F : α → β) : Plain fun x => F (g x) := h.imp fun _ h => ⟨h.1, fun _ _ e => congrArg F (h.2 e)⟩

theorem map₂ (h : Plain g) (k : Plain g') (F : α → β → γ) : Plain fun x => F (g x) (g' x) :=
  let ⟨S, s, h⟩ := h; let ⟨T, t, k⟩ := k
  ⟨S ∪ T, by simp [s, t], fun _ _ e => congrArg₂ F (h fun _ m => e _ (by simp_all)) (k fun _ m => e _ (by simp_all))⟩

theorem add [Add α] {g' : State ℓ → α} (h : Plain g) (k : Plain g') : Plain fun x => g x + g' x := h.map₂ k _
theorem finitary (h : Plain g) : Finitary g := h.imp fun _ h => h.2

end Plain

theorem plain_part (d a b) : Plain (part (ℓ := ℓ) d a b) := ⟨_, by simp, dependsOn_part d a b⟩

theorem plain_controls {u : Controls ℓ → α} (h : Finitary u) : Plain fun x : State ℓ => u (x ∘ .inr) :=
  let ⟨S, s⟩ := h; ⟨S.image .inr, by simp, by simpa using dependsOn_controls s⟩

variable [p : Fact ℓ.Prime]

theorem base_pos : (0 : ℝ) < ℓ := mod_cast p.out.pos
theorem two_le_base : (2 : ℝ) ≤ ℓ := mod_cast p.out.two_le

variable (ℓ) in
def reg (r l : ℕ) (a : ℤ) (m : ℕ) : Register SlidingFunctions.Digit (Fin ℓ) (ZMod (ℓ ^ m)) where
  digits := Finset.univ.image fun j : Fin m => digit r l (a + j)
  read x := (finFunctionFinEquiv fun j : Fin m => x (digit r l (a + j)) : ℕ)
  read_eq x y := by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (Fin.is_lt _), Nat.mod_eq_of_lt (Fin.is_lt _), Fin.val_inj]
    simp [funext_iff, Set.EqOn]
  surjective v := by
    have i : Injective fun j : Fin m => digit r l (a + j) := fun _ _ => by simp [Fin.ext_iff]
    refine ⟨extend (fun j : Fin m => digit r l (a + j)) (finFunctionFinEquiv.symm ⟨v.val, v.val_lt⟩) fun _ => ⟨0, p.out.pos⟩, ?_⟩
    simp only [i.extend_apply]
    exact (congrArg (fun k : Fin (ℓ ^ m) => ((k : ℕ) : ZMod (ℓ ^ m))) (finFunctionFinEquiv.apply_symm_apply _)).trans (by simp)

theorem mem_reg {i} : i ∈ (reg ℓ r l a m).digits ↔ ∃ e, a ≤ e ∧ e < a + m ∧ digit r l e = i := by
  simp only [reg, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, h⟩ => ⟨_, by omega, by omega, h⟩, fun ⟨e, _, _, h⟩ => ⟨⟨(e - a).toNat, by omega⟩, by simp [← h]; omega⟩⟩

@[simp] theorem digit_mem_reg : digit r' l' e ∈ (reg ℓ r l a m).digits ↔ r' = r ∧ l' = l ∧ a ≤ e ∧ e < a + m := by
  simp only [mem_reg, digit_inj]; grind

@[simp] theorem inr_notMem_reg : .inr n ∉ (reg ℓ r l a m).digits := by simp [mem_reg]

theorem num_eq_read (h : a + m = b) (x : State ℓ) : num r l a b x = ((reg ℓ r l a m).read x).val * (ℓ : ℝ) ^ a := by
  subst h
  rw [reg, ZMod.val_cast_of_lt (Fin.is_lt _), finFunctionFinEquiv_apply, num, Int.Ico_eq_finset_map, Finset.sum_map]
  simp [Finset.sum_range, Finset.sum_mul, zpow_add₀ base_pos.ne', mul_assoc, mul_comm ((ℓ : ℝ) ^ a)]

theorem num_lt (r l a b) (x : State ℓ) : num r l a b x < (ℓ : ℝ) ^ b := by
  have := base_pos (ℓ := ℓ)
  rcases le_total a b with h | h
  · obtain ⟨m, rfl⟩ := Int.le.dest h
    rw [num_eq_read rfl, zpow_add₀ this.ne', mul_comm]; gcongr; exact mod_cast ZMod.val_lt _
  · rw [num, Finset.Ico_eq_empty_of_le h, Finset.sum_empty]; positivity

theorem norm_part_le (d a b) (x : State ℓ) : ‖part d a b x‖ ≤ (ℓ : ℝ) ^ b :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun _ => (Real.norm_of_nonneg (num_nonneg ..)).trans_le (num_lt ..).le

variable (ℓ) in
abbrev dial (m l : ℕ) := reg ℓ 1 l (-m) m

def phase (m l : ℕ) (x : State ℓ) : UnitAddCircle := ((dial ℓ m l).read x).toAddCircle

theorem phase_eq (m l) (x : State ℓ) : phase m l x = num 1 l (-m) 0 x := by
  rw [phase, ZMod.toAddCircle_apply, num_eq_read (neg_add_cancel (m : ℤ))]; simp [div_eq_mul_inv]

theorem norm_coe_le (t : ℝ) : ‖(t : UnitAddCircle)‖ ≤ |t| := QuotientAddGroup.norm_mk_le_norm

theorem dist_coe_le (s t : ℝ) : dist (s : UnitAddCircle) t ≤ |s - t| := by rw [dist_eq_norm]; exact norm_coe_le (s - t)

theorem dist_phase (h : m ≤ n) (l) (x : State ℓ) : dist (phase n l x) (phase m l x) ≤ ((ℓ : ℝ) ^ m)⁻¹ := by
  rw [phase_eq, phase_eq]; refine (dist_coe_le ..).trans ?_
  rw [← num_add (b := -m) (by omega) (by omega), add_sub_cancel_right, abs_of_nonneg (num_nonneg ..)]
  simpa using (num_lt 1 l (-n) (-m) x).le

theorem dependsOn_phase (m l) : DependsOn (phase (ℓ := ℓ) m l) (dial ℓ m l).digits := fun _ _ e => congrArg ZMod.toAddCircle ((dial ℓ m l).dependsOn e)

theorem Plain.off {g : State ℓ → α} (h : Plain g) (m l) : (dial ℓ m l).Off g :=
  h.imp fun _ h => ⟨fun _ i k => let ⟨_, _, _, e⟩ := mem_reg.1 k; h.1 _ _ (e ▸ i), h.2⟩

theorem phase_move {g : State ℓ → ZMod (ℓ ^ m)} (h : Plain g) (l l' x) :
    phase m l' (pull ((dial ℓ m l).move g) x) = phase m l' x + if l' = l then (g x).toAddCircle else 0 := by
  split_ifs with e
  · rw [e, phase, Boxes.Register.read_move (h.off m l), map_add, phase]
  · rw [add_zero]; refine dependsOn_phase m l' fun i k => Boxes.Register.move_apply _ _ ?_
    obtain ⟨_, _, _, rfl⟩ := mem_reg.1 k; simp [e]

variable (ℓ) in
@[simps digits] def box (d n : ℕ) : Register SlidingFunctions.Digit (Fin ℓ) (Fin d → ZMod (ℓ ^ (2 * n))) where
  digits := digits d (-n) n
  read x l := (reg ℓ 0 l (-n) (2 * n)).read x
  read_eq x y := by
    simp only [funext_iff, Boxes.Register.read_eq]
    refine ⟨fun h i m => ?_, fun h l i m => h ?_⟩
    · obtain ⟨l, k, e, _, _, rfl⟩ := mem_digits.1 m; exact h ⟨l, k⟩ (by simp; omega)
    · obtain ⟨e, _, _, rfl⟩ := mem_reg.1 m; simp; omega
  surjective v := by
    choose x e using fun l : Fin d => (reg ℓ 0 l (-n) (2 * n)).surjective (v l)
    refine ⟨fun | .inl (r, l, a) => if h : l < d then x ⟨l, h⟩ (.inl (r, l, a)) else ⟨0, p.out.pos⟩ | _ => ⟨0, p.out.pos⟩, funext fun l => ?_⟩
    refine ((reg ..).dependsOn fun i m => ?_).trans (e l)
    obtain ⟨e, _, _, rfl⟩ := mem_reg.1 m; simp [digit]

abbrev push (d n : ℕ) (v : State ℓ → Fin d → ℤ) : Gate SlidingFunctions.Digit (Fin ℓ) := (box ℓ d n).move fun x l => v x l

theorem push_apply (v : State ℓ → Fin d → ℤ) (x) {i} (h : i ∉ digits d (-n) n) : pull (push d n v) x i = x i := Boxes.Register.move_apply _ _ h

@[simp] theorem push_controls (v : State ℓ → Fin d → ℤ) (x) : pull (push d n v) x ∘ .inr = x ∘ .inr := funext fun _ => push_apply v x (by simp)

@[simp] theorem phase_push (v : State ℓ → Fin d → ℤ) (x) : phase m l (pull (push d n v) x) = phase m l x :=
  dependsOn_phase m l fun i k => push_apply v x (by obtain ⟨_, _, _, rfl⟩ := mem_reg.1 k; simp)

theorem off_box {u : Controls ℓ → α} (h : Finitary u) : (box ℓ d n).Off fun x => u (x ∘ .inr) :=
  Boxes.Register.off_of_dependsOn h.controls (dependsOn_inr u) (by simp [Set.disjoint_left])

theorem exists_border (ℓ) [Fact ℓ.Prime] (d n B : ℕ) : ∃ E : Set (State ℓ), unif.real E ≤ d * (2 * B / (ℓ : ℝ) ^ (2 * n)) ∧
    ∀ v : State ℓ → Fin d → ℤ, (box ℓ d n).Off v → ∀ x ∉ E, (∀ l, |v x l| ≤ B) →
      vec d n (pull (push d n v) x) = vec d n x + fun l => v x l / (ℓ : ℝ) ^ n := by
  let F : Finset (ZMod (ℓ ^ (2 * n))) := (Finset.Ico (-B : ℤ) B).image (↑)
  refine ⟨⋃ l : Fin d, {x | (reg ℓ 0 l (-n) (2 * n)).read x ∈ (F : Set _)}, (measureReal_iUnion_fintype_le _).trans ?_, fun v o x m h => funext fun l => ?_⟩
  · simp only [Boxes.Register.unif_mem, Set.ncard_coe_finset, Nat.card_zmod, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_pow]
    gcongr; exact mod_cast Finset.card_image_le.trans (by simp; omega)
  · have e := congrFun (Boxes.Register.read_move (o.comp fun v l => (v l : ZMod (ℓ ^ (2 * n)))) x) l
    change (reg ..).read (pull (push d n v) x) = (reg ..).read x + _ at e
    have k : (reg ℓ 0 l (-n) (2 * n)).read x ∉ F := fun k => m (Set.mem_iUnion.2 ⟨l, k⟩)
    simp only [Pi.add_apply, part, num_eq_read (show -(n : ℤ) + (2 * n : ℕ) = n by omega), e]
    generalize (reg ℓ 0 l (-n) (2 * n)).read x = t at k
    have a : (B : ℤ) ≤ t.val := not_lt.1 fun c => k (Finset.mem_image.2 ⟨t.val, Finset.mem_Ico.2 ⟨by omega, c⟩, by simp⟩)
    have b : (t.val : ℤ) - (ℓ ^ (2 * n) : ℕ) < -B := not_le.1 fun c =>
      k (Finset.mem_image.2 ⟨_, Finset.mem_Ico.2 ⟨c, by have := t.val_lt; omega⟩, by rw [Int.cast_sub, Int.cast_natCast (ℓ ^ _), ZMod.natCast_self]; simp⟩)
    have c : ((t + v x l).val : ℤ) = t.val + v x l := by
      have := abs_le.1 (h l)
      rw [show t + v x l = (t.val + v x l : ℤ) by simp, ZMod.val_intCast, Int.emod_eq_of_lt] <;> omega
    rw [show ((t + v x l).val : ℝ) = t.val + v x l from mod_cast c, zpow_neg, zpow_natCast]; ring

end FiniteCoverTheory.Rigid
