/-! C15-084–086 and C15-105. The observable sequence and its kernel have
different stopping criteria. Only the induced kernel recurrence is needed below. -/
namespace Recovered.Stabilization

variable {S A U : Type} (T : A → S → S) (R : S → S → Prop)

def step (E : S → S → Prop) (x y : S) := E x y ∧ ∀ a, E (T a x) (T a y)
def stage : Nat → S → S → Prop
  | 0 => R
  | k+1 => step T (stage k)

def run : List A → S → S
  | [], x => x
  | a :: w, x => run w (T a x)

def Stable (E : S → S → Prop) := ∀ x y, E x y → ∀ a, E (T a x) (T a y)
def Limit (x y : S) := ∀ w, R (run T w x) (run T w y)

/-- H.1 pullback and join laws, restricted to the joins actually taken. -/
theorem kernel_iteration (ker : U → S → S → Prop) (pull : A → U → U)
    (next : U → U) (u : Nat → U) (rec : ∀ k, u (k+1) = next (u k))
    (adj : ∀ a v x y, ker (pull a v) x y ↔ ker v (T a x) (T a y))
    (join : ∀ v x y, ker (next v) x y ↔ ker v x y ∧ ∀ a, ker (pull a v) x y)
    (k : Nat) : ker (u k) = stage T (ker (u 0)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rec, stage, ← ih]
    funext x y
    exact propext ((join _ x y).trans (and_congr_right fun _ => forall_congr' fun a => adj a _ _ _))

theorem depth (k : Nat) (x y : S) :
    stage T R k x y ↔ ∀ w, w.length ≤ k → R (run T w x) (run T w y) := by
  induction k generalizing x y with
  | zero =>
    exact ⟨fun h w hw => by have : w = [] := by simpa using hw
                            subst w; exact h, fun h => h [] (by simp)⟩
  | succ k ih =>
    rw [stage]
    constructor
    · rintro ⟨h,p⟩ (_ | ⟨a,w⟩) le
      · exact (ih x y).mp h [] (by simp)
      · exact (ih _ _).mp (p a) w (by simpa using le)
    · intro h
      exact ⟨(ih x y).mpr (fun w le => h w (by omega)),
        fun a => (ih _ _).mpr (fun w le => h (a :: w) (by simpa using le))⟩

theorem greatest :
    Stable T (Limit T R) ∧ (∀ x y, Limit T R x y → R x y) ∧
    ∀ E, Stable T E → (∀ x y, E x y → R x y) → ∀ x y, E x y → Limit T R x y := by
  refine ⟨fun _ _ h a w => h (a::w), fun _ _ h => h [], ?_⟩
  intro E stable sub x y h w
  induction w generalizing x y with
  | nil => exact sub x y h
  | cons a w ih => exact ih _ _ (stable x y h a)

/-- Exact semantic finite-depth criterion, even with infinitely many states,
actions or demands. It is a uniform bound across *all* distinguishable pairs. -/
theorem finite_depth_iff (k : Nat) :
    stage T R (k+1) = stage T R k ↔
    ∀ x y, ¬ Limit T R x y → ∃ w, w.length ≤ k ∧ ¬ R (run T w x) (run T w y) := by
  constructor
  · intro eq x y bad
    have stable : Stable T (stage T R k) := by
      intro a b h
      have h' : stage T R (k+1) a b := by rw [eq]; exact h
      exact h'.2
    apply Classical.byContradiction
    intro no
    apply bad
    apply (greatest T R).2.2 _ stable (fun a b h => (depth T R k a b).mp h [] (by simp))
    exact (depth T R k x y).mpr fun w le => Classical.byContradiction fun n => no ⟨w,le,n⟩
  · intro witness
    funext x y
    apply propext
    refine ⟨fun h => h.1, fun h => ?_⟩
    have lim : Limit T R x y := Classical.byContradiction fun n => by
      obtain ⟨w,le,bad⟩ := witness x y n
      exact bad ((depth T R k x y).mp h w le)
    exact (depth T R _ x y).mpr (fun w _ => lim w)

theorem induced_iff (r : S → U) :
    (∃ f : A → U → U, ∀ a x, f a (r x) = r (T a x)) ↔
    Stable T (fun x y => r x = r y) := by
  classical
  constructor
  · rintro ⟨f,h⟩ x y e a
    rw [← h, ← h, e]
  · intro st
    let f := fun a u => if h : ∃ x, r x = u then r (T a (Classical.choose h)) else u
    refine ⟨f, fun a x => ?_⟩
    unfold f
    split
    · rename_i h
      exact st _ _ (Classical.choose_spec h) a
    · rename_i h
      exact absurd ⟨x,rfl⟩ h

/-- Charge strict steps on the sequence actually being stopped. -/
theorem height (u : Nat → U) (fuel : U → Nat)
    (drop : ∀ k, u (k+1) ≠ u k → fuel (u (k+1)) < fuel (u k)) :
    ∃ k ≤ fuel (u 0), u (k+1) = u k := by
  apply Classical.byContradiction
  intro no
  have bound (k) (le : k ≤ fuel (u 0) + 1) : fuel (u k) + k ≤ fuel (u 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := drop k (fun eq => no ⟨k,by omega,eq⟩)
      have := ih (by omega)
      omega
  have := bound _ (Nat.le_refl _)
  omega

theorem reflect_stop (u : Nat → U) (ker : U → S → S → Prop)
    (reflects : ∀ k, ker (u (k+1)) = ker (u k) → u (k+1) = u k) (k : Nat) :
    ker (u (k+1)) = ker (u k) ↔ u (k+1) = u k :=
  ⟨reflects k,congrArg ker⟩

/-- A powerset version of C15-086. Each observable is constant on the one
state. Precomposition shifts its index. Pullback preserves arbitrary unions. -/
def shift (u : Nat → Prop) (i : Nat) := ∃ j, u j ∧ i = j+1
def family (k i : Nat) := i ≤ k
def blind (_ : Nat → Prop) (_ _ : Unit) := True

theorem shift_union {I : Type} (u : I → Nat → Prop) (i : Nat) :
    shift (fun j => ∃ a, u a j) i ↔ ∃ a, shift (u a) i := by
  exact ⟨fun ⟨j,⟨a,h⟩,e⟩ => ⟨a,j,h,e⟩, fun ⟨a,j,h,e⟩ => ⟨j,⟨a,h⟩,e⟩⟩

theorem invisible_growth (k : Nat) :
    family (k+1) = (fun i => family k i ∨ shift (family k) i) ∧
    family (k+1) ≠ family k ∧ blind (family (k+1)) = blind (family k) ∧
    Stable (fun (_ : Unit) => id) (blind (family k)) ∧
    ¬ (∀ i, shift (family k) i → family k i) := by
  refine ⟨?_, ?_, rfl, fun _ _ _ _ => trivial, ?_⟩
  · funext i
    apply propext
    unfold family shift
    constructor
    · intro h
      by_cases le : i ≤ k
      · exact .inl le
      · exact .inr ⟨k,by omega,by omega⟩
    · rintro (h | ⟨j,h,rfl⟩) <;> omega
  · intro eq
    have := congrFun eq (k+1)
    simp [family] at this
    omega
  · intro closed
    have h := closed (k+1) ⟨k,Nat.le_refl _,rfl⟩
    exact Nat.not_succ_le_self k h

/-- For an increasing observable chain, a finite generating family for the
limit suffices when every stage is closed under the specified generation
rules. This works for infinitely many states. -/
def Generates (closed : (U → Prop) → Prop) (G : List U) (L : U → Prop) :=
  (∀ x ∈ G, L x) ∧ ∀ V, closed V → (∀ x ∈ G, V x) → ∀ x, L x → V x

theorem finite_generators (u : Nat → U → Prop) (closed : (U → Prop) → Prop)
    (mono : ∀ i j, i ≤ j → ∀ x, u i x → u j x)
    (ok : ∀ k, closed (u k))
    (fg : ∀ k, ∃ G, Generates closed G (u k)) :
    (∃ G, Generates closed G (fun x => ∃ k, u k x)) ↔
      ∃ k, ∀ j, k ≤ j → u j = u k := by
  constructor
  · rintro ⟨G,mem,gen⟩
    have bounded (l : List U) (h : ∀ x ∈ l, ∃ k, u k x) : ∃ k, ∀ x ∈ l, u k x := by
      induction l with
      | nil => exact ⟨0,by simp⟩
      | cons x l ih =>
        obtain ⟨i,hi⟩ := h x (by simp)
        obtain ⟨j,hj⟩ := ih (fun y hy => h y (by simp [hy]))
        exact ⟨i+j,List.forall_mem_cons.mpr ⟨mono i _ (by omega) x hi,
          fun y hy => mono j _ (by omega) y (hj y hy)⟩⟩
    obtain ⟨k,hk⟩ := bounded G mem
    exact ⟨k,fun j le => funext fun x => propext
      ⟨fun hx => gen _ (ok k) hk x ⟨j,hx⟩,mono _ _ le x⟩⟩
  · rintro ⟨k,stop⟩
    have eq : (fun x => ∃ j, u j x) = u k := by
      funext x
      apply propext
      refine ⟨?_,fun hx => ⟨k,hx⟩⟩
      rintro ⟨j,hj⟩
      have h := mono j (j+k) (by omega) x hj
      rw [stop (j+k) (by omega)] at h
      exact h
    rw [eq]
    exact fg k

end Recovered.Stabilization
