import Gln.GaussianModel.Ramanujan.Field.ScalarExtension
import Gln.GaussianModel.Ramanujan.Pigeonhole.GateMaps

namespace FormsAsCovers.Hall

open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Finset

class IsRank (A : Type*) [Ring A] [Norm A] : Prop where
  one : ‖(1 : A)‖ = 1
  add_le (x y : A) : ‖x + y‖ ≤ ‖x‖ + ‖y‖
  left (x y : A) : ‖x * y‖ ≤ ‖x‖
  right (x y : A) : ‖x * y‖ ≤ ‖y‖
  split {e x y : A} : e * x = x → x * e = x → e * y = 0 → y * e = 0 → ‖x + y‖ = ‖x‖ + ‖y‖

theorem norm_mul_eq_excess_range_ker {N : Lin} [Ranked N] (x y : Op N) : ‖x * y‖ = exc y.range x.ker := by
  have h := RamanujanBound.Pigeon.lawful_ops (fun _ : Unit => x) (id : Unit → Unit)
  have a : h.img y.range = (x * y).range := by ext v; simp [exists_unit_fun, unit_fun_eq]
  have b : h.pre ⊥ = x.ker := by ext v; simp [unit_fun_eq]
  rw [← b, ← h.excess_img_eq_excess_pre, a]; simp

instance {N : Lin} [Ranked N] : IsRank (Op N) where
  one := by simp [← Op.rk_range]
  add_le _ _ := (rk_mono Op.range_add_le).trans (rk_sup_le ..)
  left _ _ := rk_mono Op.range_mul_le
  right x y := (norm_mul_eq_excess_range_ker x y).trans_le (excess_le_rk₂ ..)
  split {e x y} a b c d := by
    have i : x.range ⊓ y.range = ⊥ := bot_unique fun v m => unit_fun_eq.2 <| by
      obtain ⟨p, h⟩ := Op.mem_range.1 m.1
      obtain ⟨q, k⟩ := Op.mem_range.1 m.2
      rw [← h, ← a, Op.mul_apply, h, ← k, ← Op.mul_apply, c]; rfl
    have s : (x + y).range = x.range ⊔ y.range := Op.range_add_le.antisymm (sup_le
      (by simpa [add_mul, b, d] using Op.range_mul_le (x := x + y) (y := e))
      (by simpa [mul_sub, add_mul, b, d] using Op.range_mul_le (x := x + y) (y := 1 - e)))
    simpa [i, ← s] using rk_sup_add_inf x.range y.range

instance (priority := 50) {R : Type} [OpField R] : IsRank R := ⟨norm_one, norm_add_le, rank_mul_le_left, rank_mul_le_right, fun {e x y} a b c d => by
  have := IsRank.split (e := toOp R e) (x := toOp R x) (y := toOp R y) (by rw [← map_mul, a]) (by rw [← map_mul, b]) (by rw [← map_mul, c, map_zero])
    (by rw [← map_mul, d, map_zero])
  rw [← map_add] at this
  exact ((toOp R).rank_map _).symm.trans (this.trans (congrArg₂ _ ((toOp R).rank_map _) ((toOp R).rank_map _)))⟩

variable {A : Type*} [Ring A] {ι : Type*}

namespace IsRank

variable [Norm A] [IsRank A]

attribute [simp] one

@[simp] theorem zero : ‖(0 : A)‖ = 0 := by simpa using split (e := (0 : A)) (x := 0) (y := 0)
@[simp] theorem nonneg (x : A) : 0 ≤ ‖x‖ := by simpa using left x 0
@[simp] theorem neg (x : A) : ‖-x‖ = ‖x‖ := le_antisymm (by simpa using left x (-1)) (by simpa using left (-x) (-1))
theorem sub_le (x y : A) : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := by simpa [sub_eq_add_neg] using add_le x (-y)
theorem sub_rev (x y : A) : ‖x - y‖ = ‖y - x‖ := by rw [← neg, neg_sub]
theorem le_add (x y : A) : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa using add_le (x - y) y
theorem triangle (x y z : A) : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by simpa using add_le (x - y) (y - z)
theorem mid (a x b : A) : ‖a * x * b‖ ≤ ‖x‖ := (left ..).trans (right ..)
theorem sum_le (s : Finset ι) (f : ι → A) : ‖∑ i ∈ s, f i‖ ≤ ∑ i ∈ s, ‖f i‖ := le_sum_of_subadditive _ zero.le add_le s f

theorem sum_le_card [Fintype ι] {f : ι → A} {c : ℝ} (h : ∀ i, ‖f i‖ ≤ c) : ‖∑ i, f i‖ ≤ Fintype.card ι * c :=
  (sum_le ..).trans (by simpa using sum_le_sum (s := univ) fun i _ => h i)

theorem mul_sub_le (x y x' y' : A) : ‖x * y - x' * y'‖ ≤ ‖x - x'‖ + ‖y - y'‖ := by
  rw [show x * y - x' * y' = (x - x') * y + x' * (y - y') by noncomm_ring]; grw [add_le, left, right]

theorem block {e U V : A} (i : e * e = e) (a : e * U = U) (b : U * e = 0) (c : V * e = V) (d : e * V = 0) :
    ‖1 - e - V + U‖ = ‖U * V‖ + ‖1 - e‖ := by
  have u : U * U = 0 := by nth_rw 2 [← a]; rw [← mul_assoc, b, zero_mul]
  have v : V * V = 0 := by nth_rw 1 [← c]; rw [mul_assoc, d, mul_zero]
  rw [← split (e := e) (by rw [← mul_assoc, a]) (by rw [mul_assoc, c]) (by simp [mul_sub, i]) (by simp [sub_mul, i])]
  refine le_antisymm (le_of_eq_of_le (congrArg _ ?_) (mid (1 + U) _ (1 - V))) (le_of_eq_of_le (congrArg _ ?_) (mid (1 - U) _ (1 + V)))
  · have : (1 + U) * (U * V + (1 - e)) = U * V + 1 - e + U := by simp [mul_add, add_mul, mul_sub, ← mul_assoc, u, b]; abel
    rw [this]; simp [add_mul, mul_sub, sub_mul, mul_assoc, v, d]; abel
  · have : (1 - U) * (1 - e - V + U) = 1 - e - V + U * V := by simp [mul_add, sub_mul, mul_sub, u, b]; abel
    rw [this]; simp [mul_add, add_mul, sub_mul, mul_assoc, v, d]; abel

theorem sub_idem {p f : A} (i : p * p = p) (a : p * f = p) (b : f * p = p) : ‖f - p‖ = ‖f‖ - ‖p‖ := by
  have := split (e := p) (y := f - p) i i (by simp [mul_sub, *]) (by simp [sub_mul, *])
  rw [add_sub_cancel] at this; linarith

end IsRank

variable [Fintype ι] [DecidableEq ι]

structure IsUnits (E : ι → ι → A) : Prop where
  mul (i j k l) : E i j * E k l = if j = k then E i l else 0
  sum : ∑ i, E i i = 1

def entry (E : ι → ι → A) (i j : ι) : A →+ A := .mk' (fun x => ∑ k, E k i * x * E j k) (by simp [mul_add, add_mul, sum_add_distrib])

omit [DecidableEq ι] in
theorem entry_apply (E : ι → ι → A) (i j x) : entry E i j x = ∑ k, E k i * x * E j k := rfl

namespace IsUnits

variable {E : ι → ι → A} (h : IsUnits E) {x : A}
include h

theorem map {B : Type*} [Ring B] (ρ : A →+* B) : IsUnits fun i j => ρ (E i j) :=
  ⟨by simp [← map_mul, h.mul, apply_ite ρ], by rw [← map_sum, h.sum, ρ.map_one]⟩

theorem mul' (i j k l) (x : A) : E i j * (E k l * x) = if j = k then E i l * x else 0 := by simp [← mul_assoc, h.mul]

theorem commute (a b i j) (x : A) : Commute (E a b) (entry E i j x) := by
  simp [Commute, SemiconjBy, entry_apply, mul_sum, sum_mul, mul_assoc, h.mul, h.mul']

theorem mul_entry (a b i j) (x : A) : E a b * entry E i j x = E a i * x * E j b := by simp [entry_apply, mul_sum, mul_assoc, h.mul']

theorem entry_mul (c : ∀ i j, Commute (E i j) x) (y : A) (a b i j) : entry E i j (y * (E a b * x)) = if b = j then entry E i a y * x else 0 := by
  by_cases e : b = j <;> simp [entry_apply, sum_mul, mul_assoc, ← (c _ _).eq, h.mul', e]

theorem entry_mul' (c : ∀ i j, Commute (E i j) x) (y : A) (a b i j) : entry E i j (E a b * x * y) = if i = a then x * entry E b j y else 0 := by
  by_cases e : i = a <;> simp [entry_apply, mul_sum, mul_assoc, ← (c _ _).left_comm, h.mul', e]

theorem entry_one (i j) : entry E i j 1 = if i = j then 1 else 0 := by by_cases e : i = j <;> simp [entry_apply, h.mul, h.sum, e]

theorem norm_corner [Norm A] [IsRank A] (c : ∀ i j, Commute (E i j) x) (o : ι) : Fintype.card ι * ‖E o o * x‖ = ‖x‖ := by
  have le (i j) : ‖E i i * x‖ ≤ ‖E j j * x‖ := by simpa [mul_assoc, ← (c _ _).eq, h.mul'] using IsRank.mid (E i j) (E j j * x) (E j i)
  have (s : Finset ι) : #s * ‖E o o * x‖ = ‖∑ i ∈ s, E i i * x‖ := by
    induction s using Finset.induction with
    | empty => simp
    | insert i s n k =>
      rw [sum_insert n, IsRank.split (e := E i i), ← k, (le i o).antisymm (le o i), card_insert_of_notMem n]
      · push_cast; ring
      all_goals simp [mul_sum, sum_mul, mul_assoc, ← (c _ _).eq, h.mul', n]
  simpa [← sum_mul, h.sum] using this univ

end IsUnits

variable {R : Type} [OpField R] {S T : Set Site}

theorem exists_smul_off {α : Type*} [MulAction Laurent.Sym α] [Nominal α] (x : α) (c : S.Countable) : ∃ g : Laurent.Sym, Lies Sᶜ (g • x) := by
  obtain ⟨T, t, l⟩ := exists_lies x
  exact (Site.exists_disjoint t c).imp fun g d => (l.image g).mono d.subset_compl_left

variable (R ι) in
theorem exists_units [Nonempty ι] (c : S.Countable) : ∃ (E : ι → ι → R) (T : Set Site), IsUnits E ∧ T.Countable ∧ Disjoint S T ∧ ∀ i j, Lies T (E i j) := by
  obtain ⟨E, m, s, -⟩ := Laurent.exists_matrix_units (R := R) ι
  obtain ⟨g, l⟩ := exists_smul_off E c
  obtain ⟨T, d, t, l⟩ := l.exists_countable
  exact ⟨g • E, T, IsUnits.map ⟨m, s⟩ (MulSemiringAction.toRingHom _ R g), t, Set.subset_compl_iff_disjoint_left.1 d, fun i => (l.apply i).apply⟩

def wild (ρ : R →+* A) (S : Set Site) : Subring A := .centralizer (ρ '' {x | Lies Sᶜ x})

variable {ρ : R →+* A} {w : A} {x : R}

theorem mem_wild : w ∈ wild ρ S ↔ ∀ x, Lies Sᶜ x → Commute (ρ x) w := Set.forall_mem_image

theorem wild_commute (h : w ∈ wild ρ S) (l : Lies T x) (d : Disjoint S T) : Commute (ρ x) w := mem_wild.1 h x (l.mono d.subset_compl_left)

theorem wild_mono (h : w ∈ wild ρ S) (l : S ⊆ T) : w ∈ wild ρ T := mem_wild.2 fun x o => mem_wild.1 h x (o.mono (Set.compl_subset_compl.2 l))

theorem wild_of_lies (l : Lies S x) : ρ x ∈ wild ρ S := mem_wild.2 fun _ o => (o.apart l disjoint_compl_left).commute.map ρ

theorem norm_mul_wild [Norm A] [IsRank A] (c : S.Countable) (h : w ∈ wild ρ S) (l : Lies Sᶜ x) : ‖ρ x * w‖ = ‖w‖ * ‖x‖ := by
  classical
  obtain ⟨T, d, t, l⟩ := l.exists_countable
  have ne (a b) : TestsBoundedBy.even a ≠ TestsBoundedBy.odd b := by simp
  obtain ⟨g, e⟩ := Site.exists_extend (c.union t) (f := fun s => if s ∈ S then TestsBoundedBy.even s else TestsBoundedBy.odd s) fun a _ b _ => by
    dsimp only; split_ifs <;> simp [ne, (ne _ _).symm]
  let m : R →+* A := ρ.comp ((MulSemiringAction.toRingHom _ R g⁻¹).comp (RamanujanBound.copyAlong TestsBoundedBy.odd))
  have k (y) : Commute (m y) w := mem_wild.1 h _ <| ((RamanujanBound.lies_copyAlong _ y).image g⁻¹).mono <| by
    rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩ n
    have := e _ (.inl n); rw [ite_eq_left n] at this
    exact ne _ s (this.symm.trans (g.apply_symm_apply _))
  have := RamanujanBound.rank_unique (r := fun y => ‖m y * w‖) (fun a b => by rw [map_mul, mul_assoc, (k b).eq, ← mul_assoc]; apply IsRank.left)
    (fun a b => by rw [map_mul, mul_assoc]; apply IsRank.right) (fun {p q} a _ b c => by
      rw [map_add, add_mul]; apply IsRank.split (e := m p) <;> (try rw [mul_assoc, ← (k _).eq]) <;> simp [← mul_assoc, ← map_mul, a, b, c]) x
  rwa [m.map_one, one_mul, show m x = ρ x from congrArg ρ (inv_smul_eq_iff.2
    (RamanujanBound.copyAlong_eq l fun s n => (e s (.inr n)).trans (ite_eq_right (d n))))] at this

@[simp] theorem norm_act [Norm A] [IsRank A] (ρ : R →+* A) (x : R) : ‖ρ x‖ = ‖x‖ := by
  simpa using norm_mul_wild (ρ := ρ) Set.countable_empty (one_mem _) (x := x) (by simpa using Nominal.lies x)

end FormsAsCovers.Hall
