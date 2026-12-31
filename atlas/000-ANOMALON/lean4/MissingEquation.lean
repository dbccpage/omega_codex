import Mathlib

namespace MissingEquation

variable {S : Type} {ar : S → ℕ}

inductive Term {S : Type} (ar : S → ℕ) : Type
  | app (f : S) (xs : Fin (ar f) → Term ar)

abbrev Eqn (ar : S → ℕ) := Term ar × Term ar
abbrev Alg (ar : S → ℕ) (A : Type) := (f : S) → (Fin (ar f) → A) → A

def eval {A : Type} (op : Alg ar A) : Term ar → A
  | .app f xs => op f (fun i => eval op (xs i))

inductive Der (E : List (Eqn ar)) : Term ar → Term ar → Prop
  | given {e} : e ∈ E → Der E e.1 e.2
  | refl (a) : Der E a a
  | sym {a b} : Der E a b → Der E b a
  | seq {a b c} : Der E a b → Der E b c → Der E a c
  | app (f) {xs ys} : (∀ i, Der E (xs i) (ys i)) →
      Der E (.app f xs) (.app f ys)

theorem sound {E : List (Eqn ar)} {A : Type} (op : Alg ar A)
    (ok : ∀ e ∈ E, eval op e.1 = eval op e.2) {x y} (h : Der E x y) :
    eval op x = eval op y := by
  induction h with
  | given he => exact ok _ he
  | refl => rfl
  | sym _ ih => exact ih.symm
  | seq _ _ ih ik => exact ih.trans ik
  | app f _ ih => exact congrArg (op f) (funext ih)

theorem cut {E F : List (Eqn ar)} (use : ∀ e ∈ E, Der F e.1 e.2)
    {a b} (h : Der E a b) : Der F a b := by
  induction h with
  | given he => exact use _ he
  | refl => exact .refl _
  | sym _ ih => exact .sym ih
  | seq _ _ ih ik => exact .seq ih ik
  | app f _ ih => exact .app f ih

def Implies (E : List (Eqn ar)) (a b : Eqn ar) := Der (a :: E) b.1 b.2

def Equivalent (E : List (Eqn ar)) (a b : Eqn ar) :=
  Implies E a b ∧ Implies E b a

theorem implies_self (E : List (Eqn ar)) (a : Eqn ar) : Implies E a a :=
  Der.given (List.mem_cons_self ..)

theorem implies_trans {E : List (Eqn ar)} {a b c} (h : Implies E a b)
    (k : Implies E b c) : Implies E a c := by
  apply cut _ k
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact h
  · exact .given (List.mem_cons_of_mem _ he)

theorem weaken {E : List (Eqn ar)} (e : Eqn ar) {x y} (h : Der E x y) :
    Der (e :: E) x y := cut (fun _ he => .given (List.mem_cons_of_mem _ he)) h

def Weakest (E : List (Eqn ar)) (goal r : Eqn ar) :=
  Implies E r goal ∧ ∀ a, Implies E a goal → Implies E a r

theorem weakest_iff (E : List (Eqn ar)) (goal r : Eqn ar) :
    Weakest E goal r ↔ Equivalent E r goal :=
  ⟨fun h => ⟨h.1,h.2 goal (implies_self ..)⟩,
   fun h => ⟨h.1,fun _ k => implies_trans k h.2⟩⟩

def subterms : Term ar → List (Term ar)
  | .app f xs => .app f xs :: (List.ofFn (fun i => subterms (xs i))).flatten

theorem self_mem (t : Term ar) : t ∈ subterms t := by
  cases t
  exact List.mem_cons_self ..

def Closed (C : Set (Term ar)) :=
  ∀ f xs, Term.app f xs ∈ C → ∀ i, xs i ∈ C

theorem subterms_closed (t : Term ar) :
    Closed {u | u ∈ subterms t} := by
  induction t with
  | app f xs ih =>
    intro g ys hg j
    change Term.app g ys ∈ _ :: _ at hg
    change ys j ∈ _ :: _
    rcases List.mem_cons.mp hg with eq | h
    · cases eq
      apply List.mem_cons_of_mem
      exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,self_mem _⟩
    · obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp h
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
      exact List.mem_cons_of_mem _ (List.mem_flatten.mpr
        ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,ih i g ys hm j⟩)

def roots (E : List (Eqn ar)) (g : Eqn ar) :=
  g.1 :: g.2 :: E.flatMap (fun e => [e.1,e.2])

def nodes (E : List (Eqn ar)) (g : Eqn ar) := (roots E g).flatMap subterms

theorem nodes_closed (E : List (Eqn ar)) (g : Eqn ar) :
    Closed {x | x ∈ nodes E g} := by
  intro f xs hx i
  obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp hx
  exact List.mem_flatMap.mpr ⟨t,ht,subterms_closed t f xs h i⟩

theorem root_mem {E : List (Eqn ar)} {g : Eqn ar} {t} (h : t ∈ roots E g) :
    t ∈ nodes E g := List.mem_flatMap.mpr ⟨_,h,self_mem _⟩

theorem goal_nodes (E : List (Eqn ar)) (g : Eqn ar) :
    g.1 ∈ nodes E g ∧ g.2 ∈ nodes E g :=
  ⟨root_mem (by simp [roots]),root_mem (by simp [roots])⟩

theorem given_nodes {E : List (Eqn ar)} (g : Eqn ar) {e} (he : e ∈ E) :
    e.1 ∈ nodes E g ∧ e.2 ∈ nodes E g := by
  have h (x : Term ar) (hx : x ∈ [e.1,e.2]) : x ∈ nodes E g :=
    root_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨e,he,hx⟩)))
  exact ⟨h _ (by simp),h _ (by simp)⟩

def theory (E : List (Eqn ar)) : Setoid (Term ar) where
  r := Der E
  iseqv := ⟨Der.refl,Der.sym,Der.seq⟩

abbrev Q (E : List (Eqn ar)) := Quotient (theory E)
def cls (E : List (Eqn ar)) (t : Term ar) : Q E := Quotient.mk _ t

theorem cls_eq {E : List (Eqn ar)} {a b} : cls E a = cls E b ↔ Der E a b :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩

noncomputable def qop (E : List (Eqn ar)) : Alg ar (Q E) :=
  fun f v => cls E (.app f (fun i => (v i).out))

theorem qop_cls (E : List (Eqn ar)) (f : S) (xs : Fin (ar f) → Term ar) :
    qop E f (fun i => cls E (xs i)) = cls E (.app f xs) :=
  cls_eq.mpr (.app f (fun i => cls_eq.mp (Quotient.out_eq _)))

/- Rank zero marks the protected part of the term model. Outside that
   part ranks strictly increase from each child to its parent. -/
section Rank

variable (E : List (Eqn ar)) (C : Set (Term ar))

noncomputable def ranked : Alg ar (ℕ × Q E) := by
  classical
  exact fun f v =>
    let q := qop E f (fun i => (v i).2)
    (if (∀ i, (v i).1 = 0) ∧ (∃ t ∈ C, cls E t = q) then 0
     else 1 + ∑ i, (v i).1, q)

noncomputable abbrev label := eval (ranked E C)

theorem label_class (t : Term ar) : (label E C t).2 = cls E t := by
  induction t with
  | app f xs ih =>
    change qop E f (fun i => (label E C (xs i)).2) = _
    simpa only [ih] using qop_cls E f xs

theorem zero_origin (t : Term ar) (h : (label E C t).1 = 0) :
    ∃ u ∈ C, Der E u t := by
  classical
  cases t with
  | app f xs =>
    have eq := label_class E C (.app f xs)
    change qop E f (fun i => (label E C (xs i)).2) = _ at eq
    change (if _ then 0 else 1 + ∑ i, (label E C (xs i)).1) = 0 at h
    split at h
    next yes =>
      obtain ⟨u,hu,he⟩ := yes.2
      exact ⟨u,hu,cls_eq.mp (he.trans eq)⟩
    next => simp at h

theorem protected_zero (closed : Closed C) (t : Term ar) (ht : t ∈ C) :
    (label E C t).1 = 0 := by
  classical
  induction t with
  | app f xs ih =>
    have eq := label_class E C (.app f xs)
    change qop E f (fun i => (label E C (xs i)).2) = _ at eq
    change (if _ then 0 else _) = 0
    exact if_pos ⟨fun i => ih i (closed f xs ht i),_,ht,eq.symm⟩

noncomputable def redirect (bad good : ℕ × Q E) (v : ℕ × Q E) := by
  classical
  exact if v = bad then good else v

noncomputable def patched (bad good : ℕ × Q E) : Alg ar (ℕ × Q E) :=
  fun f xs => redirect E bad good (ranked E C f xs)

theorem bounded_patch (bad good : ℕ × Q E) (pos : 0 < bad.1) (t : Term ar)
    (bound : (label E C t).1 ≤ bad.1) :
    eval (patched E C bad good) t = redirect E bad good (label E C t) := by
  classical
  induction t with
  | app f xs ih =>
    have ltchild (i) : (label E C (xs i)).1 < bad.1 := by
      change (if _ then 0 else 1 + ∑ j, (label E C (xs j)).1) ≤ bad.1 at bound
      split at bound
      next yes => rw [yes.1 i]; exact pos
      next =>
        have h := Finset.single_le_sum (f := fun j => (label E C (xs j)).1)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        exact lt_of_le_of_lt h (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left Nat.one_pos) bound)
    have same (i) : eval (patched E C bad good) (xs i) = label E C (xs i) := by
      rw [ih i (ltchild i).le]
      apply if_neg
      intro h
      have := congrArg Prod.fst h
      exact (ltchild i).ne this
    change redirect E bad good (ranked E C f _) = _
    simp only [same]
    rfl

theorem patch_protected (closed : Closed C) (bad good : ℕ × Q E) (pos : 0 < bad.1)
    (t : Term ar) (ht : t ∈ C) :
    eval (patched E C bad good) t = (0,cls E t) := by
  classical
  have z := protected_zero E C closed t ht
  rw [bounded_patch E C bad good pos t (by omega)]
  have ne : label E C t ≠ bad := by
    intro eq
    have := congrArg Prod.fst eq
    omega
  simp only [redirect,if_neg ne]
  exact Prod.ext z (label_class E C t)

end Rank

theorem external_cannot_repair {E : List (Eqn ar)} {g : Eqn ar}
    (missing : ¬ Der E g.1 g.2) {u v : Term ar}
    (pos : 0 < (label E {x | x ∈ nodes E g} v).1)
    (le : (label E {x | x ∈ nodes E g} u).1 ≤ (label E {x | x ∈ nodes E g} v).1) :
    ¬ Implies E (u,v) g := by
  classical
  let C : Set (Term ar) := {x | x ∈ nodes E g}
  let a := label E C u
  let b := label E C v
  let op := patched E C b a
  have fixed (x) (hx : x ∈ nodes E g) : eval op x = (0,cls E x) :=
    patch_protected E C (nodes_closed E g) b a pos x hx
  have hu : eval op u = a := by
    rw [show eval op u = redirect E b a a from bounded_patch E C b a pos u le]
    by_cases h : a = b <;> simp [redirect,h]
  have hv : eval op v = a := by
    rw [show eval op v = redirect E b a b from bounded_patch E C b a pos v le_rfl]
    simp [redirect]
  intro proof
  have eq := sound op (E := (u,v) :: E) (by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hu.trans hv.symm
    · obtain ⟨hl,hr⟩ := given_nodes g he
      rw [fixed _ hl,fixed _ hr,cls_eq.mpr (Der.given he)]) proof
  obtain ⟨hl,hr⟩ := goal_nodes E g
  rw [fixed _ hl,fixed _ hr] at eq
  exact missing (cls_eq.mp (congrArg Prod.snd eq))

theorem reverse_implication {E : List (Eqn ar)} {u v : Term ar} {g}
    (h : Implies E (u,v) g) : Implies E (v,u) g := by
  apply implies_trans _ h
  exact Der.sym (implies_self E (v,u))

/-- In fact both sides can separately be replaced modulo the old theory. -/
theorem internal_representatives {E : List (Eqn ar)} {g r : Eqn ar}
    (missing : ¬ Der E g.1 g.2) (h : Implies E r g) :
    ∃ u ∈ nodes E g, ∃ v ∈ nodes E g, Der E u r.1 ∧ Der E v r.2 := by
  let C : Set (Term ar) := {x | x ∈ nodes E g}
  let i := (label E C r.1).1
  let j := (label E C r.2).1
  have both : i = 0 ∧ j = 0 := by
    by_cases le : i ≤ j
    · by_cases z : j = 0
      · omega
      · exact (external_cannot_repair missing (by omega : 0 < j) le h).elim
    · exact (external_cannot_repair missing (by omega : 0 < i)
        (by omega : j ≤ i) (reverse_implication h)).elim
  obtain ⟨u,hu,eu⟩ := zero_origin E C r.1 both.1
  obtain ⟨v,hv,ev⟩ := zero_origin E C r.2 both.2
  exact ⟨u,hu,v,hv,eu,ev⟩

theorem replace_sides {E : List (Eqn ar)} {a b : Eqn ar}
    (l : Der E a.1 b.1) (r : Der E a.2 b.2) : Equivalent E a b := by
  constructor
  · exact .seq (.sym (weaken a l)) (.seq (implies_self E a) (weaken a r))
  · exact .seq (weaken b l) (.seq (implies_self E b) (.sym (weaken b r)))

/- Finite congruence closure by intersection of kernels. The finite
   carrier has a slot for each input occurrence and one default slot. -/
abbrev Slot (L : List (Term ar)) := Option (Fin L.length)

noncomputable def pack (E : List (Eqn ar)) (L : List (Term ar)) (q : Q E) : Slot L := by
  classical
  exact if h : ∃ i, cls E (L.get i) = q then some h.choose else none

noncomputable def unpack (E : List (Eqn ar)) (L : List (Term ar)) (d : Term ar) :
    Slot L → Q E
  | none => cls E d
  | some i => cls E (L.get i)

theorem unpack_pack (E : List (Eqn ar)) (L : List (Term ar)) (d t : Term ar)
    (ht : t ∈ L) : unpack E L d (pack E L (cls E t)) = cls E t := by
  classical
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp ht
  have ex : ∃ j, cls E (L.get j) = cls E t := ⟨i,congrArg _ hi⟩
  simp only [pack,dif_pos ex,unpack]
  exact ex.choose_spec

noncomputable def finiteOp (E : List (Eqn ar)) (L : List (Term ar)) (d : Term ar) :
    Alg ar (Slot L) :=
  fun f xs => pack E L (qop E f (fun i => unpack E L d (xs i)))

theorem finite_eval (E : List (Eqn ar)) (L : List (Term ar)) (d : Term ar)
    (closed : Closed {x | x ∈ L}) (t : Term ar) (ht : t ∈ L) :
    eval (finiteOp E L d) t = pack E L (cls E t) := by
  induction t with
  | app f xs ih =>
    have child (i) := closed f xs ht i
    have eq (i) : unpack E L d (eval (finiteOp E L d) (xs i)) = cls E (xs i) := by
      rw [ih i (child i),unpack_pack E L d _ (child i)]
    change pack E L (qop E f _) = _
    simp only [eq,qop_cls]

def respects {A : Type} [DecidableEq A] (op : Alg ar A) (E : List (Eqn ar)) :=
  E.all (fun e => decide (eval op e.1 = eval op e.2))

theorem respects_spec {A : Type} [DecidableEq A] (op : Alg ar A) (E : List (Eqn ar)) :
    respects op E = true ↔ ∀ e ∈ E, eval op e.1 = eval op e.2 := by
  simp [respects]

def closureTest [Fintype S] [DecidableEq S] (E : List (Eqn ar)) (g : Eqn ar) : Bool :=
  decide (∀ op : Alg ar (Slot (nodes E g)), respects op E = true →
    eval op g.1 = eval op g.2)

theorem closureTest_spec [Fintype S] [DecidableEq S] (E : List (Eqn ar)) (g : Eqn ar) :
    closureTest E g = true ↔ Der E g.1 g.2 := by
  classical
  constructor
  · intro h
    let L := nodes E g
    let op := finiteOp E L g.1
    have ev (t) (ht : t ∈ L) : eval op t = pack E L (cls E t) :=
      finite_eval E L g.1 (nodes_closed E g) t ht
    have ok : respects op E = true := by
      apply (respects_spec ..).2
      intro e he
      obtain ⟨hl,hr⟩ := given_nodes g he
      rw [ev _ hl,ev _ hr,cls_eq.mpr (Der.given he)]
    have allOps : ∀ o : Alg ar (Slot L), respects o E = true → eval o g.1 = eval o g.2 :=
      of_decide_eq_true h
    obtain ⟨hl,hr⟩ := goal_nodes E g
    have eq := allOps op ok
    rw [ev _ hl,ev _ hr] at eq
    have back := congrArg (unpack E L g.1) eq
    rw [unpack_pack E L g.1 _ hl,unpack_pack E L g.1 _ hr] at back
    exact cls_eq.mp back
  · intro h
    apply decide_eq_true
    intro op ok
    exact sound op ((respects_spec ..).mp ok) h

def candidates [Fintype S] [DecidableEq S] (E : List (Eqn ar)) (g : Eqn ar) :=
  let L := nodes E g
  (L.flatMap (fun u => L.map (fun v => (u,v)))).filter
    (fun e => closureTest (e :: E) g)

theorem candidates_spec [Fintype S] [DecidableEq S] (E : List (Eqn ar)) (g e : Eqn ar) :
    e ∈ candidates E g ↔ e.1 ∈ nodes E g ∧ e.2 ∈ nodes E g ∧ Implies E e g := by
  obtain ⟨u,v⟩ := e
  simp [candidates,List.mem_flatMap,List.mem_map,closureTest_spec,Implies,and_assoc]

theorem candidates_complete [Fintype S] [DecidableEq S] {E : List (Eqn ar)} {g r}
    (missing : ¬ Der E g.1 g.2) :
    Implies E r g ↔ ∃ e ∈ candidates E g, Equivalent E r e := by
  constructor
  · intro h
    obtain ⟨u,hu,v,hv,hl,hr⟩ := internal_representatives missing h
    have eq := replace_sides (a := (u,v)) (b := r) hl hr
    exact ⟨(u,v),(candidates_spec ..).2 ⟨hu,hv,implies_trans eq.1 h⟩,eq.2,eq.1⟩
  · rintro ⟨e,he,eq⟩
    exact implies_trans eq.1 ((candidates_spec ..).1 he).2.2

theorem antichain_bound [Fintype S] [DecidableEq S] {E : List (Eqn ar)} {g}
    (missing : ¬ Der E g.1 g.2) {n : ℕ} (r : Fin n → Eqn ar)
    (rep : ∀ i, Implies E (r i) g)
    (apart : ∀ i j, Equivalent E (r i) (r j) → i = j) :
    n ≤ (nodes E g).length * (nodes E g).length := by
  classical
  let L := nodes E g
  have ex (i : Fin n) : ∃ p : Fin L.length × Fin L.length,
      Equivalent E (r i) (L.get p.1,L.get p.2) := by
    obtain ⟨e,he,h⟩ := candidates_complete missing |>.mp (rep i)
    obtain ⟨hl,hr,_⟩ := (candidates_spec ..).1 he
    obtain ⟨a,ha⟩ := List.mem_iff_get.mp hl
    obtain ⟨b,hb⟩ := List.mem_iff_get.mp hr
    exact ⟨(a,b),by rw [ha,hb]; exact h⟩
  choose p hp using ex
  have inj : Function.Injective p := by
    intro i j eq
    have hi := hp i
    rw [eq] at hi
    exact apart i j ⟨implies_trans hi.1 (hp j).2,implies_trans (hp j).1 hi.2⟩
  simpa [L] using Fintype.card_le_of_injective p inj

theorem already_provable {E : List (Eqn ar)} {g : Eqn ar} (h : Der E g.1 g.2)
    (e : Eqn ar) : Implies E e g := weaken e h

theorem two_equation_test [Fintype S] [DecidableEq S] (E : List (Eqn ar))
    (a b g : Eqn ar) :
    closureTest (a :: b :: E) g = true ↔ Der (a :: b :: E) g.1 g.2 :=
  closureTest_spec .. 

/- A quadratic grid: all left constants have a common image, and all
   right constants have another common image under the same unary symbol. -/
namespace Grid

inductive Sym (n : ℕ)
  | left (i : Fin n)
  | right (i : Fin n)
  | src | dst | map

def arity {n} : Sym n → ℕ
  | .map => 1
  | _ => 0

abbrev T (n : ℕ) := Term (@arity n)

def con {n} (f : Sym n) (h : arity f = 0) : T n :=
  .app f (fun i => False.elim (by have := i.isLt; omega))

def lft {n} (i : Fin n) := con (.left i) rfl
def rgt {n} (i : Fin n) := con (.right i) rfl
def src (n) := con (.src : Sym n) rfl
def dst (n) := con (.dst : Sym n) rfl
def act {n} (x : T n) : T n := .app .map (fun _ => x)

def goal (n) : Eqn (@arity n) := (src n,dst n)
def law {n} (i j : Fin n) : Eqn (@arity n) := (lft i,rgt j)

def base (n : ℕ) : List (Eqn (@arity n)) :=
  List.ofFn (fun i : Fin n => (act (lft i),src n)) ++
  List.ofFn (fun j : Fin n => (act (rgt j),dst n))

theorem repairs {n} (i j : Fin n) : Implies (base n) (law i j) (goal n) := by
  have l : (act (lft i),src n) ∈ base n :=
    List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have r : (act (rgt j),dst n) ∈ base n :=
    List.mem_append_right _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
  have m : Der (law i j :: base n) (act (lft i)) (act (rgt j)) := .app Sym.map (fun _ => implies_self (base n) (law i j))
  exact .seq (.sym (weaken _ (.given l))) (.seq m (weaken _ (.given r)))

def model {n} (L R : Fin n → ℕ) : Alg (@arity n) ℕ
  | .left i, _ => L i
  | .right i, _ => R i
  | .src, _ => 0
  | .dst, _ => 0
  | .map, _ => 0

theorem model_base {n} (L R : Fin n → ℕ) (e) (he : e ∈ base n) :
    eval (model L R) e.1 = eval (model L R) e.2 := by
  rcases List.mem_append.mp he with h | h <;>
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h <;> rfl

theorem strict {n} (i j : Fin n) : ¬ Implies (base n) (goal n) (law i j) := by
  intro h
  let L : Fin n → ℕ := fun _ => 0
  let R : Fin n → ℕ := fun _ => 1
  have eq := sound (model L R) (E := goal n :: base n) (by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · rfl
    · exact model_base _ _ _ he) h
  exact Nat.zero_ne_one eq

theorem incomparable {n} (i j k m : Fin n)
    (h : Implies (base n) (law i j) (law k m)) : i = k ∧ j = m := by
  let L : Fin n → ℕ := fun x => if x = i then 0 else 1
  let R : Fin n → ℕ := fun x => if x = j then 0 else 2
  have eq : L k = R m := sound (model L R) (E := law i j :: base n) (by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · change L i = R j
      simp [L,R]
    · exact model_base _ _ _ he) h
  by_cases a : k = i <;> by_cases b : m = j <;> simp_all [L,R]

def separating (n : ℕ) : Alg (@arity n) Bool
  | .left _, _ => false
  | .right _, _ => true
  | .src, _ => false
  | .dst, _ => true
  | .map, xs => xs ⟨0,by simp [arity]⟩

theorem missing (n : ℕ) : ¬ Der (base n) (src n) (dst n) := by
  intro h
  have eq := sound (separating n) (E := base n) (by
    intro e he
    rcases List.mem_append.mp he with h | h <;>
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h <;> rfl) h
  exact Bool.false_ne_true eq

theorem linear_input (n : ℕ) : (base n).length = n+n := by simp [base]

end Grid

/- Even with variable equations the literal weak-cover formulation cannot
   fail: the goal is an instance of itself (identity substitution). -/
theorem weak_cover_of_reflexivity {A : Type*} (entails : A → A → Prop)
    (refl : ∀ a, entails a a) (g r : A) (repair : entails r g) :
    ∃ e ∈ [g], entails e g ∧ entails r e :=
  ⟨g,by simp,refl g,repair⟩

#print axioms weakest_iff
#print axioms internal_representatives
#print axioms closureTest_spec
#print axioms candidates_complete
#print axioms antichain_bound
#print axioms Grid.incomparable
#print axioms Grid.strict
#print axioms Grid.missing

end MissingEquation