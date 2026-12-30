import Mathlib

noncomputable section
namespace ProPGrothendieck.MarkedLine
def NoncommPowerSeries (p : ℕ) [Fact p.Prime] (n : ℕ) : Type := List (Fin n) → ℤ_[p]
namespace NoncommPowerSeries
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
instance : CoeFun (NoncommPowerSeries p n) (fun _ => List (Fin n) → ℤ_[p]) := ⟨fun f => f⟩
instance instAddCommGroup : AddCommGroup (NoncommPowerSeries p n) := inferInstanceAs (AddCommGroup (List (Fin n) → ℤ_[p]))
instance : Module ℤ_[p] (NoncommPowerSeries p n) := inferInstanceAs (Module ℤ_[p] (List (Fin n) → ℤ_[p]))
instance instTopologicalSpace : TopologicalSpace (NoncommPowerSeries p n) := inferInstanceAs (TopologicalSpace (List (Fin n) → ℤ_[p]))
instance : CompactSpace (NoncommPowerSeries p n) := inferInstanceAs (CompactSpace (List (Fin n) → ℤ_[p]))
instance instT2Space : T2Space (NoncommPowerSeries p n) := inferInstanceAs (T2Space (List (Fin n) → ℤ_[p]))
instance : TotallyDisconnectedSpace (NoncommPowerSeries p n) := inferInstanceAs (TotallyDisconnectedSpace (List (Fin n) → ℤ_[p]))
instance : IsTopologicalAddGroup (NoncommPowerSeries p n) := inferInstanceAs (IsTopologicalAddGroup (List (Fin n) → ℤ_[p]))
instance : ContinuousSMul ℤ_[p] (NoncommPowerSeries p n) := inferInstanceAs (ContinuousSMul ℤ_[p] (List (Fin n) → ℤ_[p]))
@[ext] theorem noncommSeries_ext {f g : NoncommPowerSeries p n} (h : ∀ w, f w = g w) : f = g := funext h
@[simp] theorem noncommSeries_add_apply (f g : NoncommPowerSeries p n) (w) : (f + g) w = f w + g w := rfl
@[simp] theorem noncommSeries_sub_apply (f g : NoncommPowerSeries p n) (w) : (f - g) w = f w - g w := rfl
@[simp] theorem noncommSeries_neg_apply (f : NoncommPowerSeries p n) (w) : (-f) w = -f w := rfl
@[simp] theorem noncommSeries_zero_apply (w) : (0 : NoncommPowerSeries p n) w = 0 := rfl
@[simp] theorem noncommSeries_smul_apply (c : ℤ_[p]) (f : NoncommPowerSeries p n) (w) : (c • f) w = c * f w := rfl
theorem continuous_noncommSeries_apply (w) : Continuous fun f : NoncommPowerSeries p n => f w := continuous_apply w
theorem continuous_noncommSeries_iff {T : Type*} [TopologicalSpace T] {f : T → NoncommPowerSeries p n} : Continuous f ↔ ∀ w, Continuous fun t => f t w := continuous_pi_iff
def dl (a : Fin n) (f : NoncommPowerSeries p n) : NoncommPowerSeries p n := fun w => f (a :: w)
@[simp] theorem leftDeriv_apply (a : Fin n) (f : NoncommPowerSeries p n) (w) : dl a f w = f (a :: w) := rfl
def mu : List (Fin n) → NoncommPowerSeries p n → NoncommPowerSeries p n → ℤ_[p]
  | [], f, g => f [] * g []
  | a :: w, f, g => f [] * g (a :: w) + mu w (dl a f) g
instance instMul : Mul (NoncommPowerSeries p n) := ⟨fun f g w => mu w f g⟩
instance instOne : One (NoncommPowerSeries p n) := ⟨fun w => if w = [] then 1 else 0⟩
@[simp] theorem mul_nil (f g : NoncommPowerSeries p n) : (f * g) [] = f [] * g [] := rfl
theorem mul_cons (f g : NoncommPowerSeries p n) (a w) : (f * g) (a :: w) = f [] * g (a :: w) + (dl a f * g) w := rfl
theorem one_apply (w) : (1 : NoncommPowerSeries p n) w = if w = [] then 1 else 0 := rfl
@[simp] theorem one_nil : (1 : NoncommPowerSeries p n) [] = 1 := rfl
@[simp] theorem one_cons (a w) : (1 : NoncommPowerSeries p n) (a :: w) = 0 := rfl
theorem leftDeriv_mul (a : Fin n) (f g : NoncommPowerSeries p n) : dl a (f * g) = f [] • dl a g + dl a f * g := rfl
private theorem zm (g : NoncommPowerSeries p n) (w) : ((0 : NoncommPowerSeries p n) * g) w = 0 := by
  induction w with
  | nil => simp
  | cons a w ih => rw [mul_cons, show dl a (0 : NoncommPowerSeries p n) = 0 from rfl, ih]; simp
private theorem am (w) : ∀ f f' g : NoncommPowerSeries p n, ((f + f') * g) w = (f * g) w + (f' * g) w := by
  induction w with
  | nil => intros; simp [add_mul]
  | cons a w ih => intro f f' g; simp only [mul_cons]; rw [show dl a (f + f') = dl a f + dl a f' from rfl, ih]; simp; ring
private theorem sm (c : ℤ_[p]) (w) : ∀ f g : NoncommPowerSeries p n, ((c • f) * g) w = c * (f * g) w := by
  induction w with
  | nil => intros; simp [mul_assoc]
  | cons a w ih => intro f g; simp only [mul_cons]; rw [show dl a (c • f) = c • dl a f from rfl, ih]; simp; ring
private theorem ma (w) : ∀ (c : ℤ_[p]) (f g g' : NoncommPowerSeries p n), (f * (g + c • g')) w = (f * g) w + c * (f * g') w := by
  induction w with
  | nil => intros; simp; ring
  | cons a w ih => intro c f g g'; simp only [mul_cons, ih]; simp; ring
private theorem mz (w) : ∀ f : NoncommPowerSeries p n, (f * (0 : NoncommPowerSeries p n)) w = 0 := by
  induction w with
  | nil => simp
  | cons a w ih => intro f; rw [mul_cons, ih]; simp
private theorem mo (w) : ∀ f : NoncommPowerSeries p n, (f * (1 : NoncommPowerSeries p n)) w = f w := by
  induction w with
  | nil => simp
  | cons a w ih => intro f; rw [mul_cons, ih]; simp
private theorem as (w) : ∀ f g h : NoncommPowerSeries p n, (f * g * h) w = (f * (g * h)) w := by
  induction w with
  | nil => intros; simp [mul_assoc]
  | cons a w ih => intro f g h; rw [mul_cons, leftDeriv_mul, am, sm, ih, mul_cons, mul_cons]; simp; ring
instance instRing : Ring (NoncommPowerSeries p n) :=
  { (inferInstance : AddCommGroup (NoncommPowerSeries p n)), (inferInstance : Mul (NoncommPowerSeries p n)), (inferInstance : One (NoncommPowerSeries p n)) with
    left_distrib := fun f g h => noncommSeries_ext fun w => by simpa using ma w 1 f g h
    right_distrib := fun f g h => noncommSeries_ext fun w => am w f g h
    zero_mul := fun f => noncommSeries_ext fun w => zm f w
    mul_zero := fun f => noncommSeries_ext fun w => mz w f
    mul_assoc := fun f g h => noncommSeries_ext fun w => as w f g h
    one_mul := fun f => noncommSeries_ext fun w => by
      cases w with
      | nil => simp
      | cons a w => rw [mul_cons, show dl a (1 : NoncommPowerSeries p n) = 0 from rfl, zm]; simp
    mul_one := fun f => noncommSeries_ext fun w => mo w f }
instance : Algebra ℤ_[p] (NoncommPowerSeries p n) := Algebra.ofModule (fun c f g => noncommSeries_ext fun w => sm c w f g)
  fun c f g => noncommSeries_ext fun w => by simpa [mz] using ma w c f 0 g
theorem noncommSeries_sum_apply {ι : Type*} (s : Finset ι) (f : ι → NoncommPowerSeries p n) (w) : (∑ i ∈ s, f i) w = ∑ i ∈ s, f i w := Finset.sum_apply w s f
theorem mul_apply (w) : ∀ f g : NoncommPowerSeries p n, (f * g) w = ∑ k ∈ Finset.range (w.length + 1), f (w.take k) * g (w.drop k) := by
  induction w with
  | nil => simp
  | cons a w ih => intro f g; rw [mul_cons, ih, List.length_cons, Finset.sum_range_succ' _ (w.length + 1), add_comm]; simp
instance instIsTopologicalRing : IsTopologicalRing (NoncommPowerSeries p n) where
  continuous_mul := continuous_noncommSeries_iff.2 fun w => by
    simp only [mul_apply]
    exact continuous_finsetSum _ fun k _ => ((continuous_noncommSeries_apply _).comp continuous_fst).mul ((continuous_noncommSeries_apply _).comp continuous_snd)
def W (v : List (Fin n)) : NoncommPowerSeries p n := fun w => if w = v then 1 else 0
def X (i : Fin n) : NoncommPowerSeries p n := W [i]
theorem W_apply (v w : List (Fin n)) : (W v : NoncommPowerSeries p n) w = if w = v then 1 else 0 := rfl
theorem X_apply (i : Fin n) (w) : (X i : NoncommPowerSeries p n) w = if w = [i] then 1 else 0 := rfl
@[simp] theorem X_nil (i : Fin n) : (X i : NoncommPowerSeries p n) [] = 0 := rfl
theorem leftDeriv_X (a i : Fin n) : dl a (X i : NoncommPowerSeries p n) = if a = i then 1 else 0 := noncommSeries_ext fun w => by
  by_cases h : a = i <;> simp [X_apply, one_apply, h]
theorem X_mul_cons (i a : Fin n) (f : NoncommPowerSeries p n) (w) : (X i * f : NoncommPowerSeries p n) (a :: w) = if a = i then f w else 0 := by
  rw [mul_cons, leftDeriv_X]; by_cases h : a = i <;> simp [h]
theorem mul_X_concat (i a : Fin n) (w : List (Fin n)) : ∀ f : NoncommPowerSeries p n, (f * X i : NoncommPowerSeries p n) (w ++ [a]) = if a = i then f w else 0 := by
  induction w with
  | nil => intro f; rw [List.nil_append, mul_cons]; simp [X_apply]
  | cons b w ih => intro f; rw [List.cons_append, mul_cons, ih]; simp [X_apply]
variable (p n) in
def J (j : ℕ) : Submodule ℤ_[p] (NoncommPowerSeries p n) where
  carrier := {f | ∀ w : List (Fin n), w.length < j → f w = 0}
  add_mem' := fun ha hb w h => by simp [ha w h, hb w h]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c f hf w h => by simp [hf w h]
theorem mem_J {j : ℕ} {f : NoncommPowerSeries p n} : f ∈ J p n j ↔ ∀ w : List (Fin n), w.length < j → f w = 0 := Iff.rfl
theorem J_zero (f : NoncommPowerSeries p n) : f ∈ J p n 0 := fun _ h => absurd h (Nat.not_lt_zero _)
theorem J_one {f : NoncommPowerSeries p n} : f ∈ J p n 1 ↔ f [] = 0 := ⟨fun h => h [] Nat.one_pos, fun h w hw => by rwa [List.length_eq_zero_iff.1 (Nat.lt_one_iff.1 hw)]⟩
theorem J_mono {i j : ℕ} (h : i ≤ j) : J p n j ≤ J p n i := fun _ hf w hw => hf w (hw.trans_le h)
theorem J_mul {i j : ℕ} {f g : NoncommPowerSeries p n} (hf : f ∈ J p n i) (hg : g ∈ J p n j) : f * g ∈ J p n (i + j) := fun w hw => by
  rw [mul_apply]
  refine Finset.sum_eq_zero fun k hk => ?_
  by_cases h : k < i
  · rw [hf _ (by rw [List.length_take]; omega), zero_mul]
  · rw [hg _ (by rw [List.length_drop]; have := Finset.mem_range.1 hk; omega), mul_zero]
theorem J_mul_left {j : ℕ} (f : NoncommPowerSeries p n) {g : NoncommPowerSeries p n} (hg : g ∈ J p n j) : f * g ∈ J p n j := by simpa using J_mul (J_zero f) hg
theorem J_mul_right {j : ℕ} {f : NoncommPowerSeries p n} (hf : f ∈ J p n j) (g : NoncommPowerSeries p n) : f * g ∈ J p n j := J_mul hf (J_zero g)
theorem X_mem (i : Fin n) : (X i : NoncommPowerSeries p n) ∈ J p n 1 := J_one.2 rfl
theorem J_closed (j : ℕ) : IsClosed (J p n j : Set (NoncommPowerSeries p n)) := by
  have : (J p n j : Set (NoncommPowerSeries p n)) = ⋂ w : List (Fin n), ⋂ _ : w.length < j, {f | f w = 0} := by ext f; simp [mem_J]
  rw [this]; exact isClosed_iInter fun w => isClosed_iInter fun _ => isClosed_eq (continuous_noncommSeries_apply w) continuous_const
theorem J_inf {f : NoncommPowerSeries p n} (h : ∀ j, f ∈ J p n j) : f = 0 := noncommSeries_ext fun w => h _ w (Nat.lt_succ_self _)
theorem J_smul {j : ℕ} {c : ℤ_[p]} (hc : c ≠ 0) {f : NoncommPowerSeries p n} (h : c • f ∈ J p n j) : f ∈ J p n j := fun w hw => (mul_eq_zero.1 (h w hw)).resolve_left hc
end NoncommPowerSeries
end ProPGrothendieck.MarkedLine
