import «003_LocalGlobal»

/-! D5, CM_joint_nc, T13R, T14, F138, F141 and F332 from the GLM recovery. -/
namespace Recovered.Descent
open LocalGlobal

theorem triangle :
    (∃ x y : Bool, x ≠ y) ∧ ¬ ∃ x y z : Bool, x ≠ y ∧ y ≠ z ∧ z ≠ x := by decide

/-- Each definition of z extends every x. Together they extend none. -/
theorem conservative_not_joint :
    (∀ x : Bool, ∃ z, z = x) ∧ (∀ x : Bool, ∃ z, z = !x) ∧
      ∀ x : Bool, ¬ ∃ z, z = x ∧ z = !x := by decide

/-- One index may be unsaturated. This strengthens `saturated_image_inter`. -/
theorem saturated_but_one {I : Type u} {Y : Type v} {Z : Type w} (q : Y → Z)
    (A : I → Y → Prop) (S : I → Prop) {k : I} (hk : S k)
    (sat : ∀ i, i ≠ k → ∀ y y', q y = q y' → A i y → A i y') (z : Z) :
    InterOfImage q A S z ↔ ImageOfInter q A S z := by
  refine ⟨fun h => ?_, imageOfInter_sub q A S z⟩
  obtain ⟨y, hy, rfl⟩ := h k hk
  refine ⟨y, fun i hi => ?_, rfl⟩
  by_cases e : i = k
  · exact e ▸ hy
  · obtain ⟨y', h', e'⟩ := h i hi
    exact sat i e y' y e' h'

/-- Two unsaturated sets already fail. -/
theorem two_unsaturated :
    let A := fun i y : Bool => y = i
    (∀ i, InterOfImage (fun _ => ()) A (fun _ => True) i) ∧
      ¬ ∃ z, ImageOfInter (fun _ => ()) A (fun _ => True) z := by
  refine ⟨fun _ i _ => ⟨i, rfl, rfl⟩, fun ⟨_, y, h, _⟩ => ?_⟩
  exact Bool.noConfusion ((h true trivial).symm.trans (h false trivial))

section Images
variable {X : Type u} {Q : Type v} {Y : Type w} (q : X → Q) (A B : X → Y → Prop)

def All (z : Q) (y : Y) := ∀ x, q x = z → A x y
def Some (z : Q) (y : Y) := ∃ x, q x = z ∧ A x y

theorem all_and (z : Q) (y : Y) :
    All q (fun x y => A x y ∧ B x y) z y ↔ All q A z y ∧ All q B z y :=
  ⟨fun h => ⟨fun x e => (h x e).1, fun x e => (h x e).2⟩, fun h x e => ⟨h.1 x e, h.2 x e⟩⟩

theorem some_or (z : Q) (y : Y) :
    Some q (fun x y => A x y ∨ B x y) z y ↔ Some q A z y ∨ Some q B z y := by
  simp only [Some, and_or_left, exists_or]

/-- Quotienting by fibre keeps the total intersection and the total union. -/
theorem all_total (y : Y) : (∀ x, All q A (q x) y) ↔ ∀ x, A x y :=
  ⟨fun h x => h x x rfl, fun h _ x _ => h x⟩

theorem some_total (y : Y) : (∃ x, Some q A (q x) y) ↔ ∃ x, A x y :=
  ⟨fun ⟨_, x, _, h⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨x, x, rfl, h⟩⟩

/-- Both images agree on every occupied fibre exactly when A is constant on fibres. -/
theorem all_eq_some_iff :
    (∀ x y, All q A (q x) y ↔ Some q A (q x) y) ↔
      ∀ x x', q x = q x' → ∀ y, A x y → A x' y :=
  ⟨fun h x x' e y a => (h x' y).mpr ⟨x, e, a⟩ x' rfl,
   fun h x y => ⟨fun a => ⟨x, rfl, a x rfl⟩,
     fun ⟨x', e, a⟩ x'' e' => h x' x'' (e.trans e'.symm) y a⟩⟩
end Images

/-- The image of V is the part of W that f can reach. -/
def Faithful {X : Type u} {Y : Type v} (f : X → Y) (V : X → Prop) (W : Y → Prop) :=
  ∀ y, (∃ x, V x ∧ f x = y) ↔ W y ∧ ∃ x, f x = y

/-- F141. The composite is faithful exactly when g keeps the intersection of W
with the range of f. -/
theorem faithful_comp {X : Type u} {Y : Type v} {Z : Type w} {f : X → Y} {g : Y → Z}
    {V W T} (hf : Faithful f V W) (hg : Faithful g W T) :
    Faithful (g ∘ f) V T ↔
      ∀ z, (∃ y, W y ∧ g y = z) → (∃ x, g (f x) = z) → ∃ x, W (f x) ∧ g (f x) = z := by
  constructor
  · intro h z hW hx
    obtain ⟨x, v, e⟩ := (h z).mpr ⟨((hg z).mp hW).1, hx⟩
    exact ⟨x, ((hf (f x)).mp ⟨x, v, rfl⟩).1, e⟩
  · intro h z
    constructor
    · rintro ⟨x, v, rfl⟩
      exact ⟨((hg _).mp ⟨f x, ((hf _).mp ⟨x, v, rfl⟩).1, rfl⟩).1, x, rfl⟩
    · rintro ⟨t, x, e⟩
      obtain ⟨x', w, e'⟩ := h z ((hg z).mpr ⟨t, f x, e⟩) ⟨x, e⟩
      obtain ⟨x'', v, e''⟩ := (hf (f x')).mpr ⟨w, x', rfl⟩
      exact ⟨x'', v, (congrArg g e'').trans e'⟩

theorem faithful_not_comp :
    let f := fun _ : Unit => false
    let g := fun _ : Bool => ()
    let W := fun y => y = true
    Faithful f (fun _ => False) W ∧ Faithful g W (fun _ => True) ∧
      ¬ Faithful (g ∘ f) (fun _ => False) (fun _ => True) := by
  refine ⟨fun y => ⟨fun ⟨_, h, _⟩ => h.elim, fun ⟨h, _, e⟩ => ?_⟩,
    fun _ => ⟨fun _ => ⟨trivial, true, rfl⟩, fun _ => ⟨true, rfl, rfl⟩⟩, fun h => ?_⟩
  · exact Bool.noConfusion (h.symm.trans e.symm)
  · obtain ⟨_, h, _⟩ := (h ()).mpr ⟨trivial, (), rfl⟩
    exact h

/-- F332 for n repairs. Setting coordinates commutes. Starting from all false a
list of repairs avoids all true exactly when it omits one. -/
theorem repairs_exit_only_together {n : Nat} :
    let set := fun (i : Fin n) (s : Fin n → Bool) j => decide (j = i) || s j
    (∀ i j s, set i (set j s) = set j (set i s)) ∧
      ∀ l : List (Fin n), (∃ j, l.foldr set (fun _ => false) j = false) ↔ ∃ j, j ∉ l := by
  intro set
  refine ⟨fun i j s => funext fun k => Bool.or_left_comm .., fun l => ?_⟩
  have : ∀ j, l.foldr set (fun _ => false) j = decide (j ∈ l) := by
    intro j
    induction l with
    | nil => simp
    | cons a l ih => simp [set, ih]
  simp [this]

section Tower
variable {X : Type u} (π : Nat → X → X → Prop) (D : X → X → Prop)

/-- F138 and F139. Finitely many demanded pairs that each separate are all
separated from one stage on. -/
theorem finite_conflicts (down : ∀ n x y, π (n+1) x y → π n x y) (l : List (X × X))
    (sep : ∀ p ∈ l, ∃ n, ¬ π n p.1 p.2) : ∃ N, ∀ n, N ≤ n → ∀ p ∈ l, ¬ π n p.1 p.2 := by
  have mono : ∀ x y n k, π (n+k) x y → π n x y := by
    intro x y n k
    induction k with
    | zero => exact id
    | succ k ih => exact fun h => ih (down _ _ _ h)
  induction l with
  | nil => exact ⟨0, fun _ _ _ h => nomatch h⟩
  | cons a l ih =>
    obtain ⟨N, hN⟩ := ih fun p h => sep p (.tail _ h)
    obtain ⟨M, hM⟩ := sep a (.head _)
    refine ⟨N + M, fun n hn p hp => ?_⟩
    cases hp with
    | head => exact fun h => hM (mono _ _ M (n - M) (by rwa [Nat.add_sub_cancel' (by omega)]))
    | tail _ h => exact hN n (by omega) p h
end Tower

/-- Without finiteness no stage suffices, though every pair separates. -/
theorem moving_conflict :
    (∀ n, ∃ x y : Nat, x % 2^n = y % 2^n ∧ (x = 0) ≠ (y = 0)) ∧
      ∀ x y : Nat, x ≠ y → ∃ n, x % 2^n ≠ y % 2^n := by
  refine ⟨fun n => ⟨0, 2^n, by simp, by simp⟩, fun x y h => ⟨x + y, ?_⟩⟩
  · have := @Nat.lt_two_pow_self (x + y)
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact h

end Recovered.Descent
