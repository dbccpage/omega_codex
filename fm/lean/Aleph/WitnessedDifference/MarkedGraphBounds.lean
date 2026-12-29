import WitnessedDifference.LeibnizianGraph
import Aleph.«1.1.0.0.204.BehavioralQuotient»
import Aleph.«1.1.0.0.153.RungIso»

namespace WitnessedDifference.MarkedGraphBounds
open LeibnizianGraph
variable {n : Nat} (G : Graph n)

def ball (m : Nat) (i : Fin n) := (List.finRange n).filter (fun x => decide (Within G m i x))

@[simp] theorem mem_ball {m : Nat} {i x : Fin n} : x ∈ ball G m i ↔ Within G m i x := by
  simp [ball]

private theorem self_within (m : Nat) (i : Fin n) : Within G m i i :=
  by simpa using within_add G 0 i i rfl m

def Reach (i x : Fin n) := ∃ m, Within G m i x

private theorem stable {m : Nat} {i : Fin n}
    (h : ∀ x, Within G (m+1) i x → Within G m i x) :
    ∀ k x, Within G k i x → Within G m i x := by
  intro k
  induction k with
  | zero => intro x hx; exact (show x = i from hx) ▸ self_within G m i
  | succ k ih =>
    intro x hx
    rcases hx with hx | ⟨u, hu, e⟩
    · exact ih x hx
    · exact h x (.inr ⟨u, ih u hu, e⟩)

private theorem ball_growth {i v : Fin n} (hr : Reach G i v) :
    ∀ m, ¬ Within G m i v → m + 1 ≤ (ball G m i).length := by
  intro m
  induction m with
  | zero =>
    intro _
    exact List.length_pos_of_mem ((mem_ball G).mpr (self_within G 0 i))
  | succ m ih =>
    intro hv
    have prev : ¬ Within G m i v := fun h => hv (.inl h)
    have fresh : ∃ x, Within G (m+1) i x ∧ ¬ Within G m i x := by
      apply Decidable.byContradiction
      intro none
      exact hr.elim fun k hk => prev (stable G (fun x hx => Decidable.byContradiction
        fun h => none ⟨x, hx, h⟩) k v hk)
    obtain ⟨x, hx, hnot⟩ := fresh
    have nd : (x :: ball G m i).Nodup := List.nodup_cons.mpr
      ⟨fun h => hnot ((mem_ball G).mp h), (List.nodup_finRange n).filter _⟩
    have le := RungIso.length_le_of_nodup_sub _ (ball G (m+1) i) nd (by
      intro y hy
      apply (mem_ball G).mpr
      rcases List.mem_cons.mp hy with rfl | hin
      · exact hx
      · exact Or.inl ((mem_ball G).mp hin))
    simp only [List.length_cons] at le
    exact Nat.le_trans (Nat.succ_le_succ (ih prev)) le

theorem within_bound (i v : Fin n) : Reach G i v ↔ Within G (n-1) i v := by
  refine ⟨fun hr => ?_, fun h => ⟨_, h⟩⟩
  by_cases h : Within G (n-1) i v
  · exact h
  · have lower := ball_growth G hr (n-1) h
    have nd : (v :: ball G (n-1) i).Nodup := List.nodup_cons.mpr
      ⟨fun he => h ((mem_ball G).mp he), (List.nodup_finRange n).filter _⟩
    have upper := RungIso.length_le_of_nodup_sub _ (List.finRange n) nd
      (fun x _ => List.mem_finRange x)
    simp at upper
    omega

theorem isK_le_cover {i j : Fin n} {k d : Nat} (hk : IsK G i j k)
    (hi : Covers G d i) (hj : Covers G d j) : k ≤ d := by
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨f, g, ha, e⟩ := nbhdIso_gives_aut hi hj (hk.2 d h)
  exact hk.1 (e ▸ aut_gives_nbhdIso ha i k)

theorem isK_le_pred (hc : Connected G) {i j : Fin n} {k : Nat} (hk : IsK G i j k) :
    k ≤ n-1 := isK_le_cover G hk (fun x => (within_bound G i x).mp (hc i x))
      (fun x => (within_bound G j x).mp (hc j x))

/-- Assign images only on non-mark vertices of the source ball. -/
private def assignments (j : Fin n) (ys : List (Fin n)) :
    List (Fin n) → List (Fin n → Fin n)
  | [] => [fun _ => j]
  | x :: xs => (assignments j ys xs).flatMap fun f =>
      ys.map fun y v => if v = x then y else f v

private theorem assignment_complete (i j : Fin n) (ys xs : List (Fin n)) (f : Fin n → Fin n)
    (hi : i ∉ xs) (maps : ∀ x ∈ xs, f x ∈ ys) :
    ∃ g ∈ assignments j ys xs, g i = j ∧ ∀ x ∈ xs, g x = f x := by
  induction xs with
  | nil => exact ⟨_, List.mem_singleton.mpr rfl, rfl, by simp⟩
  | cons x xs ih =>
    obtain ⟨g, hg, gm, he⟩ := ih (fun h => hi (List.mem_cons_of_mem _ h))
      (fun y h => maps y (List.mem_cons_of_mem _ h))
    refine ⟨_, List.mem_flatMap.mpr ⟨_, hg, List.mem_map.mpr
      ⟨_, maps x List.mem_cons_self, rfl⟩⟩, ?_, ?_⟩
    · simp [show i ≠ x from fun h => hi (List.mem_cons.mpr (.inl h)), gm]
    · intro y hy
      by_cases e : y = x
      · simp [e]
      · simp [e, he y ((List.mem_cons.mp hy).resolve_left e)]

private def inverseOn (xs : List (Fin n)) (f : Fin n → Fin n) (i y : Fin n) : Fin n :=
  match xs with
  | [] => i
  | u :: us => if f u = y then u else inverseOn us f i y

private theorem inverse_unique (xs : List (Fin n)) (f : Fin n → Fin n) (i x : Fin n)
    (hx : x ∈ xs) (inj : ∀ u ∈ xs, f u = f x → u = x) : inverseOn xs f i (f x) = x := by
  induction xs with
  | nil => cases hx
  | cons u us ih =>
    by_cases e : f u = f x
    · exact (if_pos e).trans (inj u List.mem_cons_self e)
    · have hux : x ≠ u := fun h => e (congrArg f h.symm)
      exact (if_neg e).trans (ih ((List.mem_cons.mp hx).resolve_left hux)
        (fun v hv => inj v (List.mem_cons_of_mem _ hv)))

def markedDecision (m : Nat) (i j : Fin n) : Bool :=
  let xs := ball G m i
  let ys := ball G m j
  (assignments j ys (xs.filter (· != i))).any fun f =>
    decide (IsNbhdIso G m i j f (inverseOn xs f i))

theorem markedDecision_correct (m : Nat) (i j : Fin n) :
    markedDecision G m i j = true ↔ NbhdIso G m i j := by
  simp only [markedDecision, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨f, _, h⟩
    exact ⟨_, _, h⟩
  · rintro ⟨f, g, iso⟩
    obtain ⟨t, ht, tm, agrees⟩ := assignment_complete i j (ball G m j)
      ((ball G m i).filter (· != i)) f (by simp) (by
        intro x hx
        exact (mem_ball G).mpr (iso.maps x ((mem_ball G).mp (List.mem_filter.mp hx).1)))
    have eqf (x) (hx : Within G m i x) : t x = f x := by
      by_cases e : x = i
      · simpa [e, iso.mark] using tm
      · exact agrees x (by simp [hx, e])
    have inv (x) (hx : Within G m i x) : inverseOn (ball G m i) t i (t x) = x := by
      apply inverse_unique _ _ _ _ ((mem_ball G).mpr hx)
      intro u hu same
      have hw := (mem_ball G).mp hu
      rw [eqf u hw, eqf x hx] at same
      exact (iso.left u hw).symm.trans ((congrArg g same).trans (iso.left x hx))
    have back (y) (hy : Within G m j y) : inverseOn (ball G m i) t i y = g y := by
      have h := inv (g y) (iso.back y hy)
      rwa [eqf _ (iso.back y hy), iso.right y hy] at h
    refine ⟨t, ht, tm, fun x hx => eqf x hx ▸ iso.maps x hx,
      fun y hy => (back y hy).symm ▸ iso.back y hy, inv, ?_, ?_⟩
    · intro y hy
      rw [back y hy, eqf _ (iso.back y hy), iso.right y hy]
    · intro x y hx hy
      rw [eqf x hx, eqf y hy, iso.adj x y hx hy]


private theorem reach_step {i a b : Fin n} (ha : Reach G i a) (e : G.adj a b = true) :
    Reach G i b := ha.elim fun k h => ⟨k+1, Or.inr ⟨a, h, e⟩⟩

private theorem reach_trans {i j x : Fin n} (h : Reach G i j) (k : Reach G j x) : Reach G i x := by
  obtain ⟨m, hm⟩ := k
  induction m generalizing x with
  | zero => exact (show x = j from hm) ▸ h
  | succ m ih =>
    rcases hm with hm | ⟨u, hu, e⟩
    · exact ih hm
    · exact reach_step G (ih hu) e

private theorem reach_symm {i x : Fin n} (k : Reach G i x) : Reach G x i := by
  obtain ⟨m, hm⟩ := k
  induction m generalizing x with
  | zero => exact ⟨0, (show x = i from hm).symm⟩
  | succ m ih =>
    rcases hm with hm | ⟨u, hu, e⟩
    · exact ih hm
    · exact reach_trans G (reach_step G ⟨0, rfl⟩ (by rwa [G.symm])) (ih hu)

private theorem side {i a b : Fin n} (e : G.adj a b = true) :
    Within G (n-1) i a ↔ Within G (n-1) i b := by
  rw [← within_bound, ← within_bound]
  exact ⟨fun h => reach_step G h e, fun h => reach_step G h (by rwa [G.symm])⟩

private def patch (i j : Fin n) (f g : Fin n → Fin n) (x : Fin n) :=
  if Within G (n-1) i x then f x else if Within G (n-1) j x then g x else x

private theorem component_patch {i j : Fin n} {f g : Fin n → Fin n}
    (h : IsNbhdIso G (n-1) i j f g) :
    (∀ x, patch G j i g f (patch G i j f g x) = x) ∧
    (∀ a b, G.adj a b = true → G.adj (patch G i j f g a) (patch G i j f g b) = true) := by
  have invAdj (a b) (ha : Within G (n-1) j a) (hb : Within G (n-1) j b) :
      G.adj (g a) (g b) = G.adj a b := by
    have e := h.adj (g a) (g b) (h.back a ha) (h.back b hb)
    rwa [h.right a ha, h.right b hb, eq_comm] at e
  constructor
  · intro x
    by_cases ha : Within G (n-1) i x
    · simp [patch, ha, h.maps x ha, h.left x ha]
    · by_cases hb : Within G (n-1) j x
      · have hn : ¬ Within G (n-1) j (g x) := by
          intro hg
          have rij := reach_trans G ((within_bound ..).mpr (h.back x hb))
            (reach_symm G ((within_bound ..).mpr hg))
          exact ha ((within_bound ..).mp (reach_trans G rij ((within_bound ..).mpr hb)))
        simp [patch, ha, hb, hn, h.back x hb, h.right x hb]
      · simp [patch, ha, hb]
  · intro a b e
    have ai := side G (i := i) e
    have bj := side G (i := j) e
    by_cases ha : Within G (n-1) i a
    · simp [patch, ha, ai.mp ha, h.adj a b ha (ai.mp ha), e]
    · have hb : ¬ Within G (n-1) i b := fun hh => ha (ai.mpr hh)
      by_cases hj : Within G (n-1) j a
      · simp [patch, ha, hb, hj, bj.mp hj, invAdj a b hj (bj.mp hj), e]
      · have hk : ¬ Within G (n-1) j b := fun hh => hj (bj.mpr hh)
        simp [patch, ha, hb, hj, hk, e]

theorem component_iso_extends {i j : Fin n} (h : NbhdIso G (n-1) i j) :
    ∃ f g, IsAut G f g ∧ f i = j := by
  obtain ⟨f,g,h⟩ := h
  have rev : IsNbhdIso G (n-1) j i g f := by
    refine ⟨h.mark ▸ h.left i (self_within G _ _), h.back, h.maps, h.right, h.left, ?_⟩
    intro a b ha hb
    have e := h.adj (g a) (g b) (h.back a ha) (h.back b hb)
    rwa [h.right a ha, h.right b hb, eq_comm] at e
  obtain ⟨left, fwd⟩ := component_patch G h
  obtain ⟨right, bwd⟩ := component_patch G rev
  refine ⟨_, _, ⟨left, right, fun a b => ?_⟩, ?_⟩
  · apply Bool.eq_iff_iff.mpr
    exact ⟨fun e => by simpa only [left] using bwd _ _ e, fwd a b⟩
  · simp [patch, self_within, h.mark]

theorem asymmetric_iff_told_apart : Asymmetric G ↔ Leibnizian G := by
  refine ⟨?_, leibnizian_asymmetric⟩
  intro asym i j ne
  refine ⟨n-1, fun iso => ?_⟩
  obtain ⟨f,g,aut,mark⟩ := component_iso_extends G iso
  exact ne ((asym f g aut i).symm.trans mark)

/-- One tick increases the radius. The readout counts vertices within that radius. -/
def tick (_ : Unit) (s : Fin n × Nat) := (s.1, s.2+1)
def reachCount (s : Fin n × Nat) := (ball G s.2 s.1).length

private theorem aut_count {f g : Fin n → Fin n} (h : IsAut G f g) (m : Nat) (i : Fin n) :
    (ball G m i).length = (ball G m (f i)).length := by
  have le {u v : Fin n → Fin n} (a : IsAut G u v) (x : Fin n) :
      (ball G m x).length ≤ (ball G m (u x)).length := by
    apply RungIso.count_le_of_inv u v
    · exact (List.nodup_finRange n).filter _
    · exact fun y _ => a.left y
    · exact fun y hy => (mem_ball G).mpr (a.within _ _ _ ((mem_ball G).mp hy))
  exact Nat.le_antisymm (le h i) (by simpa only [h.left] using le h.inv (f i))

theorem discrete_reach_readout_implies_told_apart
    (discrete : ∀ i j : Fin n, BehavioralQuotient.BehavioralEq tick (reachCount G)
      (i,0) (j,0) → i = j) : Leibnizian G := by
  apply (asymmetric_iff_told_apart G).mp
  intro f g aut i
  apply Eq.symm
  apply discrete
  intro word
  have run (j : Fin n) (k : Nat) : BehavioralQuotient.run tick word (j,k) =
      (j,k+word.length) := by
    induction word generalizing k with
    | nil => rfl
    | cons c w ih =>
      change BehavioralQuotient.run tick w (j,k+1) = _
      rw [ih]
      simp [Nat.add_assoc, Nat.add_comm 1]
  simpa only [run, reachCount] using aut_count G aut (0+word.length) i


theorem isK_le_component {i j : Fin n} {k : Nat} (hk : IsK G i j k) : k ≤ n-1 := by
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨f, g, aut, mark⟩ := component_iso_extends G (hk.2 _ h)
  exact hk.1 (mark ▸ aut_gives_nbhdIso aut i k)

private theorem harm_lower (d : Nat) (rs : List Nat) (h : ∀ r ∈ rs, r ≤ d) :
    rs.length * (harm rs).2 ≤ d * (harm rs).1 := by
  induction rs with
  | nil => simp [harm]
  | cons r rs ih =>
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hr := h r List.mem_cons_self
    simp only [List.length_cons, harm, Nat.succ_mul, Nat.mul_add]
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_right r ht)
      (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right (harm rs).2 hr)

/-- For every order on the domain of equation (5), n/(n-1) ≤ V' ≤ n. -/
theorem variety_envelope (r : Fin n → Nat) (h : ∀ i, IsR G i (r i)) :
    let v := harm (List.ofFn r)
    0 < v.2 ∧ n * v.2 ≤ (n-1) * v.1 ∧ v.1 ≤ n * v.2 := by
  obtain ⟨upper,pos⟩ := variety_le r h
  refine ⟨pos, ?_, upper⟩
  have low := harm_lower (n-1) (List.ofFn r) (by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨j,_,hk⟩ := (h i).2.1
    exact isK_le_component G hk)
  simpa using low

/-- Section 4 of hep-th/9203041 includes every edge between reached vertices.
    The sensitivity control retains only edges traversable within the radius. -/
def edgeTable (traversed : Bool) (m : Nat) (i a b : Fin n) : Bool :=
  G.adj a b && (!traversed || (m != 0 &&
    (decide (Within G (m-1) i a) || decide (Within G (m-1) i b))))

def edgePolicyDecision (traversed : Bool) (m : Nat) (i j : Fin n) : Bool :=
  let xs := ball G m i
  let ys := ball G m j
  (assignments j ys (xs.filter (· != i))).any fun f =>
    let inv := inverseOn xs f i
    xs.all (fun x => ys.contains (f x) && inv (f x) == x) &&
    ys.all (fun y => xs.contains (inv y) && f (inv y) == y) &&
    xs.all (fun a => xs.all (fun b =>
      edgeTable G traversed m i a b == edgeTable G traversed m j (f a) (f b)))

private def triangleTail : Graph 5 where
  adj x y := [(0,1),(0,2),(1,2),(2,3),(3,4)].contains (min x.val y.val,max x.val y.val)
  symm := by decide
  irrefl := by decide

/-- Triangle vertex 0 and tail vertex 3 have equal degree. At radius one the
    induced charts differ by the edge between the triangle neighbours. -/
theorem two_edge_readings :
    ([0,1,2].map (fun m => markedDecision triangleTail m 0 3)) = [true,false,false] ∧
    ([0,1,2].map (fun m => edgePolicyDecision triangleTail false m 0 3)) = [true,false,false] ∧
    ([0,1,2].map (fun m => edgePolicyDecision triangleTail true m 0 3)) = [true,true,false] := by
  decide

/-- The adjacency-power views in equations (2) and (3), by matrix multiplication. -/
def view (G : Graph n) : Nat → Fin n → Fin n → Nat
  | 0, i, j => if i = j then 1 else 0
  | k+1, i, j => (List.ofFn fun t : Fin n => view G k i t * (G.adj t j).toNat).sum

def squaredDistance (G : Graph n) (k : Nat) (i j : Fin n) :=
  (List.ofFn fun t : Fin n => (Int.ofNat (view G k i t) - Int.ofNat (view G k j t)) ^ 2).sum

/-- An exact sum of square roots is represented by its radicands, one per ordered pair. -/
def firstVarietyTerms (G : Graph n) (k : Nat) : List Int :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter (· != i)).map (squaredDistance G k i)

theorem path_first_variety :
    firstVarietyTerms path3 1 = [3,0,3,3,0,3] ∧
    view path3 2 1 1 = 2 := by decide

/-- Static finite action given by equation (5), represented exactly. -/
def action (r : Fin n → Nat) := harm (List.ofFn r)

def scoreLE (a b : Nat × Nat) := a.1 * b.2 ≤ b.1 * a.2

def Realized (allowed : Graph n → Prop) (v : Nat × Nat) : Prop :=
  ∃ (G : Graph n) (r : Fin n → Nat), allowed G ∧ (∀ i, IsR G i (r i)) ∧ action r = v

private def vectors {α : Type} (values : List α) : (k : Nat) → List (Fin k → α)
  | 0 => [Fin.elim0]
  | k+1 => values.flatMap (fun a => (vectors values k).map (Fin.cases a))

private theorem vectors_complete {α : Type} (values : List α) (all : ∀ a, a ∈ values) :
    ∀ {k} (f : Fin k → α), f ∈ vectors values k
  | 0, _ => List.mem_singleton.mpr (funext fun x => x.elim0)
  | _+1, f => List.mem_flatMap.mpr ⟨f 0,all _,List.mem_map.mpr
      ⟨fun i => f i.succ, vectors_complete values all _, funext fun i => Fin.cases rfl (fun _ => rfl) i⟩⟩

private def graphOf (t : Fin n → Fin n → Bool) : Graph n where
  adj a b := if a < b then t a b else if b < a then t b a else false
  symm a b := by
    by_cases h : a < b
    · simp [h, show ¬ b < a by omega]
    · by_cases k : b < a <;> simp [h,k]
  irrefl _ := by simp

private def graphs (n : Nat) := ((vectors (vectors [false,true] n) n).map graphOf)

private theorem all_graphs (G : Graph n) : G ∈ graphs n := by
  apply List.mem_map.mpr
  refine ⟨G.adj,vectors_complete _ (vectors_complete _ (by decide)) _,?_⟩
  cases G with
  | mk adj hs hd =>
    unfold graphOf
    congr 1
    funext a b
    change (if a < b then _ else if b < a then _ else _) = _
    split
    · rfl
    · split
      · exact hs b a
      · have e : a = b := Fin.ext (by omega)
        simp [e,hd]

private instance (G : Graph n) (i j : Fin n) (k : Nat) : Decidable (IsK G i j k) :=
  decidable_of_iff (¬ NbhdIso G k i j ∧ ∀ m : Fin k, NbhdIso G m.val i j) <|
    ⟨fun ⟨h,t⟩ => ⟨h,fun m hm => t ⟨m,hm⟩⟩, fun ⟨h,t⟩ => ⟨h,fun m => t m m.isLt⟩⟩

private instance (G : Graph n) (i : Fin n) (r : Nat) : Decidable (IsR G i r) :=
  decidable_of_iff
    ((∀ j, j ≠ i → ∃ l : Fin n, IsK G i j l.val ∧ l.val ≤ r) ∧
      ∃ j, j ≠ i ∧ IsK G i j r) <| by
    constructor
    · rintro ⟨total,attain⟩
      refine ⟨fun j h => (total j h).elim fun l hl => ⟨l,hl.1⟩,attain,?_⟩
      intro j k ne hk
      obtain ⟨l,hl,le⟩ := total j ne
      exact (isK_unique hk hl) ▸ le
    · rintro ⟨total,attain,upper⟩
      refine ⟨fun j ne => ?_,attain⟩
      obtain ⟨l,hl⟩ := total j ne
      have le := isK_le_component G hl
      have hi := i.isLt
      exact ⟨⟨l,by omega⟩,hl,upper j l ne hl⟩

private instance (G : Graph n) : Decidable (Connected G) :=
  decidable_of_iff (∀ i v, Within G (n-1) i v)
    ⟨fun h i v => ⟨_,h i v⟩,fun h i v => (within_bound G i v).mp (h i v)⟩

private instance (allowed : Graph n → Prop) [DecidablePred allowed] (v : Nat × Nat) :
    Decidable (Realized allowed v) :=
  decidable_of_iff (∃ G ∈ graphs n, allowed G ∧ ∃ f ∈ funs n n,
    (∀ i, IsR G i (f i).val) ∧ action (fun i => (f i).val) = v) <| by
    constructor
    · rintro ⟨G,_,ha,f,_,hr,he⟩
      exact ⟨G,_,ha,hr,he⟩
    · rintro ⟨G,r,ha,hr,he⟩
      have bd (i) : r i < n := by
        obtain ⟨j,_,hk⟩ := (hr i).2.1
        have le := isK_le_component G hk
        have hi := i.isLt
        omega
      let f (i : Fin n) : Fin n := ⟨r i,bd i⟩
      exact ⟨G,all_graphs G,ha,f,mem_funs n f,hr,he⟩

private theorem best_score (v : Nat × Nat) (xs : List (Nat × Nat))
    (positive : ∀ w ∈ v :: xs, 0 < w.2) :
    ∃ z ∈ v :: xs, ∀ w ∈ v :: xs, scoreLE w z := by
  induction xs generalizing v with
  | nil => exact ⟨v, by simp, fun w hw => (List.mem_singleton.mp hw) ▸ Nat.le_refl _⟩
  | cons a xs ih =>
    obtain ⟨z,hz,top⟩ := ih a (fun w hw => positive w (List.mem_cons_of_mem _ hw))
    rcases (Nat.le_total (v.1*z.2) (z.1*v.2)) with h | h
    · exact ⟨z, List.mem_cons_of_mem _ hz, fun w hw =>
        (List.mem_cons.mp hw).elim (fun e => e ▸ h) (top w)⟩
    · refine ⟨v, List.mem_cons_self, fun w hw => ?_⟩
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Nat.le_refl _
      · have e₁ := Nat.mul_le_mul_right v.2 (top w hw)
        have e₂ := Nat.mul_le_mul_right w.2 h
        unfold scoreLE at *
        apply Nat.le_of_mul_le_mul_right (c := z.2) _ (positive z (List.mem_cons_of_mem _ hz))
        simp only [Nat.mul_left_comm, Nat.mul_comm] at *
        exact Nat.le_trans e₁ e₂

/-- A maximizer exists at each order with a defined score. No radius or limit is input. -/
theorem maximum_of_inhabited_order (allowed : Graph n → Prop) [DecidablePred allowed] (hn : 2 ≤ n)
    (inh : ∃ G : Graph n, allowed G ∧ Leibnizian G) :
    ∃ v, Realized allowed v ∧ ∀ w, Realized allowed w → scoreLE w v := by
  let scores := ((funs n n).map fun f => action (fun i => (f i).val)).filter
    (fun v => decide (Realized allowed v))
  have mem (w : Nat × Nat) : w ∈ scores ↔ Realized allowed w := by
    constructor
    · intro h
      exact of_decide_eq_true (List.mem_filter.mp h).2
    · intro real
      obtain ⟨G,r,hAllowed,hr,rfl⟩ := real
      have bd (i) : r i < n := by
        obtain ⟨j,_,hk⟩ := (hr i).2.1
        have le := isK_le_component G hk
        omega
      let f (i : Fin n) : Fin n := ⟨r i, bd i⟩
      exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨f, mem_funs n f, rfl⟩,
        decide_eq_true ⟨G,r,hAllowed,hr,rfl⟩⟩
  obtain ⟨G,hAllowed,hG⟩ := inh
  obtain ⟨r,hr,_⟩ := leibnizian_variety_le hG hn
  have witness := (mem _).mpr ⟨G,r,hAllowed,hr,rfl⟩
  cases e : scores with
  | nil => simp [e] at witness
  | cons a xs =>
    obtain ⟨v,hv,top⟩ := best_score a xs (by
      intro w hw
      obtain ⟨H,t,_,ht,rfl⟩ := (mem w).mp (e ▸ hw)
      exact (variety_le t ht).2)
    exact ⟨v, (mem v).mp (e ▸ hv), fun w hw => top w (e ▸ (mem w).mpr hw)⟩


/-- Complement the old graph and add a universal vertex. A neighbour in the old
graph witnesses why an old vertex cannot be universal in the extension. -/
private def extAdj (G : Graph n) (x y : Fin (n+1)) : Bool :=
  Fin.cases (y != 0) (fun a => Fin.cases true
    (fun b => (a != b) && !G.adj a b) y) x

def enlarge (G : Graph n) : Graph (n+1) where
  adj := extAdj G
  symm := by
    intro x y
    refine Fin.cases ?_ (fun a => ?_) x <;> refine Fin.cases ?_ (fun b => ?_) y
    · rfl
    · simp [extAdj, Fin.succ_ne_zero]
    · simp [extAdj, Fin.succ_ne_zero]
    · by_cases h : a = b
      · simp [h]
      · simp [extAdj, beq_false_of_ne h, beq_false_of_ne (Ne.symm h), G.symm a b, bne]
  irrefl := by
    intro x
    exact Fin.cases (by rfl) (fun a => by simp [extAdj]) x

def HasNeighbours (G : Graph n) := ∀ a, ∃ b, G.adj a b = true

private theorem enlarge_connected (G : Graph n) : Connected (enlarge G) := by
  have toZero (x : Fin (n+1)) : Reach (enlarge G) x 0 := by
    refine Fin.cases ⟨0,rfl⟩ (fun a => ?_) x
    exact ⟨1, Or.inr ⟨a.succ,rfl,rfl⟩⟩
  exact fun x y => reach_trans _ (toZero x) (reach_symm _ (toZero y))

private theorem enlarge_neighbours (hn : 0 < n) : HasNeighbours (enlarge G) := by
  intro x
  refine Fin.cases ?_ (fun a => ⟨0, rfl⟩) x
  exact ⟨(⟨0,hn⟩ : Fin n).succ, rfl⟩

private theorem fixes_new (hn : HasNeighbours G) {f g} (aut : IsAut (enlarge G) f g) :
    f 0 = 0 := by
  by_cases h : f 0 = 0
  · exact h
  · let a := (f 0).pred h
    have ea : a.succ = f 0 := Fin.succ_pred _ _
    obtain ⟨b,hb⟩ := hn a
    have ab : a ≠ b := fun e => by subst b; rw [G.irrefl] at hb; contradiction
    have ne : g b.succ ≠ 0 := fun e => ab (Fin.succ_inj.mp
      (ea.trans ((congrArg f e.symm).trans (aut.right _))))
    have edge := aut.adj 0 (g b.succ)
    rw [aut.right, ← ea] at edge
    change ((a != b) && !G.adj a b) = (g b.succ != 0) at edge
    simp [hb, ne] at edge

private theorem enlarge_asymmetric (ha : Asymmetric G) (hn : HasNeighbours G) :
    Asymmetric (enlarge G) := by
  intro f g aut
  have f0 := fixes_new G hn aut
  have g0 := fixes_new G hn aut.inv
  have nonzero {u v : Fin (n+1) → Fin (n+1)} (a : IsAut (enlarge G) u v)
      (v0 : v 0 = 0) (x : Fin n) : u x.succ ≠ 0 := fun e =>
    Fin.succ_ne_zero x ((a.left _).symm.trans ((congrArg v e).trans v0))
  let f' (a : Fin n) := (f a.succ).pred (nonzero aut g0 a)
  let g' (a : Fin n) := (g a.succ).pred (nonzero aut.inv f0 a)
  have ef (a) : (f' a).succ = f a.succ := Fin.succ_pred ..
  have eg (a) : (g' a).succ = g a.succ := Fin.succ_pred ..
  have left (a) : g' (f' a) = a := Fin.succ_inj.mp (by rw [eg, ef, aut.left])
  have right (a) : f' (g' a) = a := Fin.succ_inj.mp (by rw [ef, eg, aut.right])
  have old : IsAut G f' g' := by
    refine ⟨left,right,fun a b => ?_⟩
    by_cases e : a = b
    · simp [e, G.irrefl]
    · have ne : f' a ≠ f' b := fun h => e ((left a).symm.trans ((congrArg g' h).trans (left b)))
      have ed := aut.adj a.succ b.succ
      rw [← ef, ← ef] at ed
      change ((f' a != f' b) && !G.adj (f' a) (f' b)) = ((a != b) && !G.adj a b) at ed
      simpa [bne, beq_false_of_ne e, beq_false_of_ne ne] using ed
  exact Fin.cases f0 (fun a => (ef a).symm.trans (congrArg Fin.succ (ha _ _ old a)))

private def sixEdges : List (Nat × Nat) :=
  [(0,1),(0,3),(0,4),(0,5),(1,2),(1,3),(1,5),(2,3),(2,4)]

def six : Graph 6 where
  adj x y := sixEdges.contains (min x.val y.val,max x.val y.val)
  symm := by decide
  irrefl := by decide

private def localCount (m : Nat) (i : Fin n) (p : Fin n → Bool) :=
  ((ball G m i).filter p).length

private theorem count_iso {m : Nat} {i j : Fin n} {f g : Fin n → Fin n}
    (h : IsNbhdIso G m i j f g) (p q : Fin n → Bool)
    (keeps : ∀ x, Within G m i x → p x = q (f x)) :
    localCount G m i p = localCount G m j q := by
  apply Nat.le_antisymm
  · apply RungIso.count_le_of_inv f g
    · exact ((List.nodup_finRange n).filter _).filter _
    · intro x hx; exact h.left x ((mem_ball G).mp (List.mem_filter.mp hx).1)
    · intro x hx
      obtain ⟨hb,hp⟩ := List.mem_filter.mp hx
      have hw := (mem_ball G).mp hb
      exact List.mem_filter.mpr ⟨(mem_ball G).mpr (h.maps x hw), (keeps x hw) ▸ hp⟩
  · apply RungIso.count_le_of_inv g f
    · exact ((List.nodup_finRange n).filter _).filter _
    · intro y hy; exact h.right y ((mem_ball G).mp (List.mem_filter.mp hy).1)
    · intro y hy
      obtain ⟨hb,hq⟩ := List.mem_filter.mp hy
      have hw := (mem_ball G).mp hb
      have back := h.back y hw
      exact List.mem_filter.mpr ⟨(mem_ball G).mpr back, by rwa [keeps _ back, h.right y hw]⟩

private def signature (i : Fin n) := List.ofFn (n := n+1) fun k =>
  localCount G 1 i (fun x => localCount G 1 i (G.adj x) == k.val)

private theorem signature_iso {i j : Fin n} (e : NbhdIso G 1 i j) :
    signature G i = signature G j := by
  obtain ⟨f,g,h⟩ := e
  apply congrArg (List.ofFn (n := n+1))
  funext k
  apply count_iso G h
  intro x hx
  have d := count_iso G h (G.adj x) (G.adj (f x))
    (fun y hy => (h.adj x y hx hy).symm)
  simp only [d]

/-- The six radius-one induced degree histograms are pairwise distinct. -/
theorem six_distinguished : ∀ i j, i ≠ j → ¬ NbhdIso six 1 i j := by
  have cert : ∀ i j : Fin 6, signature six i = signature six j → i = j := by decide
  exact fun i j ne iso => ne (cert i j (signature_iso six iso))

theorem graph_every_large_order (hn : 6 ≤ n) :
    ∃ G : Graph n, Connected G ∧ Asymmetric G ∧ HasNeighbours G := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero =>
    refine ⟨six,fun i j => ⟨3, ?_⟩,
      leibnizian_asymmetric (fun i j ne => ⟨1,six_distinguished i j ne⟩), ?_⟩
    · exact (by decide : ∀ i j, Within six 3 i j) i j
    · exact (by decide : ∀ a, ∃ b, six.adj a b = true)
  | succ k ih =>
    obtain ⟨G,_,ha,hh⟩ := ih (by omega)
    exact ⟨enlarge G, enlarge_connected G, enlarge_asymmetric G ha hh, enlarge_neighbours G (by omega)⟩

theorem maximum_every_large_order (hn : 6 ≤ n) :
    ∃ v, Realized (@Connected n) v ∧ ∀ w, Realized (@Connected n) w → scoreLE w v := by
  obtain ⟨G, hc, ha, _⟩ := graph_every_large_order hn
  exact maximum_of_inhabited_order _ (by omega) ⟨G,hc,(asymmetric_iff_told_apart G).mp ha⟩

/-- Equation (5) attains its upper bound at order six. -/
theorem six_maximum : Realized (@Connected 6) (6,1) ∧ ∀ w, Realized (@Connected 6) w → scoreLE w (6,1) := by
  have hr : ∀ i : Fin 6, IsR six i 1 := by
    have k1 (i j : Fin 6) (h : j ≠ i) : IsK six i j 1 :=
      ⟨six_distinguished i j (Ne.symm h), fun m hm => by
        have e : m = 0 := by omega
        exact e ▸ nbhdIso_zero six i j⟩
    intro i
    obtain ⟨j,hj⟩ := (by decide : ∀ i : Fin 6, ∃ j, j ≠ i) i
    exact ⟨fun j h => ⟨1,k1 i j h⟩, ⟨j,hj,k1 i j hj⟩,
      fun j k h hk => Nat.le_of_eq (isK_unique hk (k1 i j h))⟩
  refine ⟨⟨six,fun _ => 1, fun i j => ⟨3,(by decide : ∀ i j, Within six 3 i j) i j⟩,
    hr, rfl⟩, ?_⟩
  rintro w ⟨H,r,_,hs,rfl⟩
  simpa [scoreLE,action] using (variety_le r hs).1

end WitnessedDifference.MarkedGraphBounds
