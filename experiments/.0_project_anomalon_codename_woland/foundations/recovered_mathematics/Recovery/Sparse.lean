import Recovery.Energy
import Recovery.LinearContext
import Recovery.Minimal

/-! FL318. Bound the number of unwanted points by one plus the rank of
evaluation on energies vanishing on the demand. Use a minimal infeasible
subfamily, then eliminate a point at a time while retaining a strict witness. -/
namespace Recovered.Energy
open Classical Lean.Grind.OrderedRing
variable {X K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K]

def combine (g : Col X K) (t : K) (f : Col X K) := fun x => g x - t * f x

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] in
theorem span_closed {F : List (Col X K)} {g f} (hg : Span F g) (hf : Span F f) (t : K) :
    Span F (combine g t f) := by
  induction hg generalizing f with
  | zero =>
    cases hf
    have e : combine (nil : Col X K) t nil = nil := by funext; unfold combine nil; grind
    rw [e]
    exact .zero
  | @step F g a s _ ih =>
    cases hf with
    | @step _ f _ u h =>
      have e : combine (add g s a) t (add f u a) = add (combine g t f) (s-t*u) a := by
        funext; unfold combine add; grind
      rw [e]
      exact .step _ _ (ih h)

def evalAt (x : X) : LinearContext.Row (combine (X := X) (K := K)) :=
  ⟨fun f => f x, fun _ _ _ => rfl⟩

def Allowed (D : X → Prop) (F : List (Col X K)) (g : Col X K) :=
  Span (one :: F) g ∧ ∀ x, D x → g x = 0

variable {D : X → Prop} {F : List (Col X K)} {S : X → Prop}

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] in
theorem closed (g : Col X K) (t : K) (f : Col X K)
    (hg : Allowed D F g) (hf : Allowed D F f) : Allowed D F (combine g t f) := by
  refine ⟨span_closed hg.1 hf.1 t, fun x hx => ?_⟩
  unfold combine
  rw [hg.2 x hx,hf.2 x hx]
  grind

def Fails (D : X → Prop) (F : List (Col X K)) (S : X → Prop) :=
  ¬ ∃ g, Allowed D F g ∧ ∀ x, S x → 0 < g x

omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] in
theorem leave_one (m : Minimal (Fails D F) S) (x : X) (hx : S x) :
    ∃ g, Allowed D F g ∧ ∀ y, S y → y ≠ x → 0 < g y := by
  have e : ¬ Fails D F (fun y => S y ∧ y ≠ x) :=
    fun h => (m.2 _ (fun _ a => a.1) h x hx).2 rfl
  obtain ⟨g,a,p⟩ := Classical.byContradiction e
  exact ⟨g,a,fun y hy ne => p y ⟨hy,ne⟩⟩

/-- A weak separator positive at even one point of a minimal obstruction
could be scaled to finish the witness omitting that point. -/
theorem no_weak (m : Minimal (Fails D F) S) {g} (a : Allowed D F g)
    (nonneg : ∀ y, S y → 0 ≤ g y) {x} (hx : S x) (p : 0 < g x) : False := by
  obtain ⟨f,b,ok⟩ := leave_one m x hx
  let t := (f x - 1) / g x
  by_cases pos : 0 < f x
  · exact m.1 ⟨f,b,fun y h => by by_cases e : y = x; exact e.symm ▸ pos; exact ok y h e⟩
  have nz : g x ≠ 0 := by grind
  have hit : t * g x = f x - 1 := by unfold t; grind
  have onePos : (0 : K) < 1 := zero_lt_one
  have neg : t < 0 := by
    apply Classical.byContradiction
    intro h
    have := mul_nonneg (show 0 ≤ t by grind) (nonneg x hx)
    grind
  refine m.1 ⟨_,closed f t g b a,fun y hy => ?_⟩
  unfold combine
  by_cases eq : y = x
  · subst y; grind
  have := ok y hy eq
  have := mul_nonneg (show 0 ≤ -t by grind) (nonneg y hy)
  grind

/-- After previous pivots, the witnesses are zero at removed points. -/
theorem pivots (m : Minimal (Fails D F) S) (xs : List X) (all : ∀ x, x ∈ xs)
    (l : List X) (nd : l.Nodup) (incl : ∀ x ∈ l, S x)
    (W : Col X K → Prop) (sub : ∀ g, W g → Allowed D F g)
    (cl : ∀ g t f, W g → W f → W (combine g t f))
    (w : ∀ x ∈ l, ∃ g, W g ∧ (∀ y ∈ l, y ≠ x → 0 < g y) ∧
      ∀ y, S y → y ∉ l → g y = 0) :
    ∃ n, LinearContext.Rank (xs.map evalAt) W n ∧ l.length ≤ n+1 := by
  induction l generalizing W with
  | nil =>
    obtain ⟨n,h⟩ := LinearContext.rank_exists W (xs.map evalAt)
    exact ⟨n,h,by simp⟩
  | cons x l ih =>
    by_cases emp : l = []
    · obtain ⟨n,h⟩ := LinearContext.rank_exists W (xs.map evalAt)
      exact ⟨n,h,by simp [emp]⟩
    obtain ⟨nx,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨g,hg,pg,zg⟩ := w x (by simp)
    have neg : g x < 0 := by
      apply Classical.byContradiction
      intro h
      obtain ⟨y,hy⟩ : ∃ y, y ∈ l := by cases l <;> simp_all
      have hy' := List.mem_cons_of_mem x hy
      refine no_weak m (sub _ hg) ?_ (incl _ hy') (pg y hy' (by grind))
      intro a ha
      by_cases eq : a = x
      · subst a; grind
      by_cases mem : a ∈ x::l
      · have := pg a mem eq
        grind
      rw [zg a ha mem]
      grind
    let V := fun f => W f ∧ f x = 0
    have cl' (a t b) (ha : V a) (hb : V b) : V (combine a t b) := by
      refine ⟨cl a t b ha.1 hb.1, ?_⟩
      unfold combine
      rw [ha.2,hb.2]
      grind
    have w' (y) (hy : y ∈ l) : ∃ f, V f ∧ (∀ z ∈ l, z ≠ y → 0 < f z) ∧
        ∀ z, S z → z ∉ l → f z = 0 := by
      obtain ⟨f,hf,pf,zf⟩ := w y (by simp [hy])
      have fx := pf x (by simp) (by grind)
      let t := f x / g x
      have nz : g x ≠ 0 := by grind
      have e : t * g x = f x := by unfold t; grind
      have tn : t < 0 := by
        apply Classical.byContradiction
        intro h
        have := mul_nonneg (show 0 ≤ t by grind) (show 0 ≤ -g x by grind)
        grind
      refine ⟨_,⟨cl f t g hf hg, show combine f t g x = 0 by unfold combine; grind⟩,?_,?_⟩
      · intro z hz ne
        have := pf z (by simp [hz]) ne
        have := mul_pos (show 0 < -t by grind) (pg z (by simp [hz]) (by grind))
        unfold combine
        grind
      · intro z hz ne
        unfold combine
        by_cases eq : z = x
        · subst z; grind
        have miss : z ∉ x::l := by simp [ne,eq]
        rw [zf z hz miss,zg z hz miss]
        grind
    obtain ⟨n,h,le⟩ := ih tail (fun y hy => incl y (by simp [hy])) V
      (fun f hf => sub f hf.1) cl' w'
    refine ⟨n+1,.pivot (evalAt x) (List.mem_map.mpr ⟨x,all x,rfl⟩) g hg ?_ h,by simpa⟩
    change g x ≠ 0
    grind

theorem limited (xs : List X) (all : ∀ x, x ∈ xs) (out : ∀ x, S x → ¬ D x)
    (fail : Fails D F S) :
    ∃ r : Row D K, Balance F r ∧ ∀ g, (∀ x, S x → g x = 0) → r.out g = 0 := by
  let L := xs.filter fun x => decide (S x ∨ D x)
  rcases alternative (one :: F) (L.flatMap (constraints D)) with ⟨g,s,h⟩ | ⟨r,p,z⟩
  · have valid (x) (hx : S x ∨ D x) : ∀ r ∈ constraints D x, r.Sat g :=
      fun r hr => h r (List.mem_flatMap.mpr ⟨x,by simp [L, all, hx],hr⟩)
    apply False.elim
    apply fail
    refine ⟨g, ⟨s,?_⟩, ?_⟩
    · intro x hx
      have := valid x (.inr hx)
      simp only [constraints, dite_eq_left hx, List.forall_mem_cons, Row.Sat,
        Row.val, Row.mass] at this
      grind
    · intro x hx
      have := valid x (.inl hx)
      simp only [constraints, dite_eq_right (out x hx), List.forall_mem_cons, Row.Sat,
        Row.val, Row.mass, one] at this
      have : (0 : K) < 1 := zero_lt_one
      grind
  obtain ⟨u,b,keep⟩ := normalize F r p (fun f hf => z f (.inl hf))
  refine ⟨u,b,fun g hg => ?_⟩
  let f := fun x => if D x then (0 : K) else g x
  have zero : u.val f = 0 := by
    apply keep
    apply z
    right
    intro a ha
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp ha
    have e : S x ∨ D x := of_decide_eq_true (List.mem_filter.mp hx).2
    have fx : f x = 0 := by unfold f; split; rfl; exact hg x (e.resolve_right (by assumption))
    unfold constraints at h
    split at h <;> simp at h
    · rcases h with rfl | rfl <;> unfold Row.val <;> dsimp only <;> rw [fx] <;> grind
    · subst a; unfold Row.val; dsimp only; rw [fx]; grind
  have d0 := vanishes u.hi (g := f) (fun x hx => by simp [f,hx])
  have e := vanishes u.ho (g := add g (-1) f) (fun x hx => by
    simp only [add, f, ite_eq_right hx]
    grind)
  rw [linear u.ho] at e
  unfold Row.val at zero
  grind

/-- q is the rank of the restrictions to all sample points of affine energies
vanishing on D. Equivalently these are the evaluations modulo the span of the
augmented demanded rows. The bound counts distinct *outside* assignments. -/
theorem sparse (xs : List X) (all : ∀ x, x ∈ xs) (nd : xs.Nodup)
    (q : Nat) (rank : LinearContext.Rank (xs.map evalAt) (Allowed D F) q)
    (fail : ¬ ∃ g, Span (one :: F) g ∧ Exact D g) :
    ∃ (l : List X) (r : Row D K), l.Nodup ∧ l.length ≤ q+1 ∧
      (∀ x ∈ l, ¬ D x) ∧ Balance F r ∧ ∀ g, (∀ x ∈ l, g x = 0) → r.out g = 0 := by
  have bad : Fails D F (fun x => ¬ D x) :=
    fun ⟨g,⟨s,h⟩,p⟩ => fail ⟨g,s,h,p⟩
  obtain ⟨S,sub,m⟩ := shrink xs _ _ (fun x _ => all x) bad
  let l := xs.filter fun x => decide (S x)
  have mem (x) : x ∈ l ↔ S x := by simp [l,all]
  have unique : l.Nodup := nd.filter _
  obtain ⟨n,rk,le⟩ := pivots m xs all l unique (fun x hx => (mem x).mp hx)
    (Allowed D F) (fun _ => id) closed (by
      intro x hx
      obtain ⟨g,a,p⟩ := leave_one m x ((mem x).mp hx)
      exact ⟨g,a,fun y hy => p y ((mem y).mp hy),
        fun y sy ne => absurd ((mem y).mpr sy) ne⟩)
  obtain ⟨c,len,_,enough⟩ := LinearContext.attain rank
  have := LinearContext.lower rk closed c enough
  obtain ⟨r,b,h⟩ := limited xs all sub m.1
  exact ⟨l,r,unique,by omega,fun x hx => sub x ((mem x).mp hx),b,
    fun g hg => h g (fun x sx => hg x ((mem x).mpr sx))⟩

end Recovered.Energy
