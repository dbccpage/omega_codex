namespace OnlineMemory

universe u v w s t

/-! ## Section 1: Elementary Foundations, Finite Cardinality Bounds, and Extended Naturals -/

def Injective {α : Sort u} {β : Sort v} (f : α → β) : Prop :=
  ∀ ⦃x y : α⦄, f x = f y → x = y

def Surjective {α : Sort u} {β : Sort v} (f : α → β) : Prop :=
  ∀ y : β, ∃ x : α, f x = y

def Bijective {α : Sort u} {β : Sort v} (f : α → β) : Prop :=
  Injective f ∧ Surjective f

structure Bijection (α : Type u) (β : Type v) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

def Bijection.refl (α : Type u) : Bijection α α where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl

def Bijection.symm {α : Type u} {β : Type v} (e : Bijection α β) : Bijection β α where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

def Bijection.trans {α : Type u} {β : Type v} {γ : Type w}
    (e₁ : Bijection α β) (e₂ : Bijection β γ) : Bijection α γ where
  toFun x := e₂.toFun (e₁.toFun x)
  invFun z := e₁.invFun (e₂.invFun z)
  left_inv x := by
    change e₁.invFun (e₂.invFun (e₂.toFun (e₁.toFun x))) = x
    rw [e₂.left_inv, e₁.left_inv]
  right_inv z := by
    change e₂.toFun (e₁.toFun (e₁.invFun (e₂.invFun z))) = z
    rw [e₁.right_inv, e₂.right_inv]

theorem Bijection.injective {α : Type u} {β : Type v} (e : Bijection α β) :
    Injective e.toFun := by
  intro x y h
  have h' := congrArg e.invFun h
  rw [e.left_inv, e.left_inv] at h'
  exact h'

theorem Bijection.surjective {α : Type u} {β : Type v} (e : Bijection α β) :
    Surjective e.toFun :=
  fun y => ⟨e.invFun y, e.right_inv y⟩

theorem injective_comp {α : Sort u} {β : Sort v} {γ : Sort w}
    {f : α → β} {g : β → γ} (hg : Injective g) (hf : Injective f) :
    Injective (fun x => g (f x)) :=
  fun _ _ h => hf (hg h)

theorem list_append_nil {α : Type u} (w : List α) : w ++ [] = w := by
  induction w with
  | nil => rfl
  | cons a rest ih => exact congrArg (List.cons a) ih

theorem list_append_assoc {α : Type u} (u v w : List α) :
    (u ++ v) ++ w = u ++ (v ++ w) := by
  induction u with
  | nil => rfl
  | cons a rest ih => exact congrArg (List.cons a) ih

theorem list_foldl_append {α : Type u} {β : Type v} (f : β → α → β) (b : β)
    (u v : List α) :
    List.foldl f b (u ++ v) = List.foldl f (List.foldl f b u) v := by
  induction u generalizing b with
  | nil => rfl
  | cons a rest ih => exact ih (f b a)

theorem list_foldl_snoc {α : Type u} {β : Type v} (f : β → α → β) (b : β)
    (u : List α) (a : α) :
    List.foldl f b (u ++ [a]) = f (List.foldl f b u) a := by
  rw [list_foldl_append]
  rfl

theorem list_foldl_append_singleton {α : Type u} (u w : List α) :
    List.foldl (fun acc a => acc ++ [a]) u w = u ++ w := by
  induction w generalizing u with
  | nil => exact (list_append_nil u).symm
  | cons a rest ih =>
    change List.foldl (fun acc x => acc ++ [x]) (u ++ [a]) rest = u ++ (a :: rest)
    rw [ih (u ++ [a])]
    exact list_append_assoc u [a] rest

def rep {α : Type u} (a : α) : Nat → List α
  | 0 => []
  | n + 1 => a :: rep a n

theorem quot_exact {α : Sort u} {r : α → α → Prop} (hr : Equivalence r) {a b : α}
    (h : Quot.mk r a = Quot.mk r b) : r a b := by
  have hcomp : ∀ x y, r x y → (r a x = r a y) := fun x y hxy =>
    propext ⟨fun hax => hr.trans hax hxy, fun hay => hr.trans hay (hr.symm hxy)⟩
  have heq : Quot.lift (fun x => r a x) hcomp (Quot.mk r a) =
      Quot.lift (fun x => r a x) hcomp (Quot.mk r b) :=
    congrArg (Quot.lift (fun x => r a x) hcomp) h
  exact heq.mp (hr.refl a)

/-! ### Explicit Classical Helpers -/

noncomputable def classicalIf {P : Prop} {α : Sort u} (t : P → α) (f : ¬ P → α) : α :=
  match Classical.propDecidable P with
  | Decidable.isTrue h => t h
  | Decidable.isFalse h => f h

private theorem match_decidable_pos {P : Prop} {α : Sort u} (t : P → α) (f : ¬ P → α)
    (d : Decidable P) (hp : P) :
    (match d with | Decidable.isTrue h => t h | Decidable.isFalse h => f h) = t hp := by
  cases d with
  | isTrue _ => rfl
  | isFalse hnp => exact False.elim (hnp hp)

private theorem match_decidable_neg {P : Prop} {α : Sort u} (t : P → α) (f : ¬ P → α)
    (d : Decidable P) (hnp : ¬ P) :
    (match d with | Decidable.isTrue h => t h | Decidable.isFalse h => f h) = f hnp := by
  cases d with
  | isTrue hp => exact False.elim (hnp hp)
  | isFalse _ => rfl

theorem classicalIf_pos {P : Prop} {α : Sort u} (t : P → α) (f : ¬ P → α) (hp : P) :
    classicalIf t f = t hp :=
  match_decidable_pos t f (Classical.propDecidable P) hp

theorem classicalIf_neg {P : Prop} {α : Sort u} (t : P → α) (f : ¬ P → α) (hnp : ¬ P) :
    classicalIf t f = f hnp :=
  match_decidable_neg t f (Classical.propDecidable P) hnp

theorem surj_to_inj {α : Type u} {β : Type v} {g : α → β} (hg : Surjective g) :
    ∃ f : β → α, Injective f ∧ ∀ b, g (f b) = b := by
  refine ⟨fun b => Classical.choose (hg b), ?_, fun b => Classical.choose_spec (hg b)⟩
  intro b₁ b₂ h
  have h₁ : g (Classical.choose (hg b₁)) = b₁ := Classical.choose_spec (hg b₁)
  have h₂ : g (Classical.choose (hg b₂)) = b₂ := Classical.choose_spec (hg b₂)
  exact h₁.symm.trans ((congrArg g h).trans h₂)

private theorem nat_exists_min_aux {P : Nat → Prop} :
    ∀ k m, m ≤ k → P m → ∃ n, P n ∧ ∀ j, j < n → ¬ P j := by
  intro k
  induction k with
  | zero =>
    intro m hm hPm
    have hm0 : m = 0 := by omega
    subst hm0
    exact ⟨0, hPm, fun j hj => by omega⟩
  | succ k ih =>
    intro m hm hPm
    cases Classical.em (∃ j, j ≤ k ∧ P j) with
    | inl hle =>
      match hle with
      | ⟨j, hjk, hPj⟩ => exact ih j hjk hPj
    | inr hnle =>
      have hmk : m = k + 1 := by
        cases (inferInstance : Decidable (m ≤ k)) with
        | isTrue h => exact False.elim (hnle ⟨m, h, hPm⟩)
        | isFalse h => omega
      subst hmk
      exact ⟨k + 1, hPm, fun j hj hPj => hnle ⟨j, by omega, hPj⟩⟩

theorem nat_exists_min {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, m < n → ¬ P m := by
  match h with
  | ⟨n, hn⟩ => exact nat_exists_min_aux n n (Nat.le_refl n) hn

/-! ### Constructive Pigeonhole Principle and Finite Cardinality Bounds -/

def FitsIn (α : Type u) (n : Nat) : Prop :=
  ∃ f : α → Fin n, Injective f

private def punchOut {n : Nat} (p y : Fin (n + 1)) (hne : y.val ≠ p.val) : Fin n :=
  if h : y.val < p.val then
    ⟨y.val, by have := p.isLt; omega⟩
  else
    ⟨y.val - 1, by have := y.isLt; omega⟩

private theorem punchOut_inj {n : Nat} (p y₁ y₂ : Fin (n + 1))
    (h₁ : y₁.val ≠ p.val) (h₂ : y₂.val ≠ p.val)
    (heq : punchOut p y₁ h₁ = punchOut p y₂ h₂) : y₁ = y₂ := by
  have hval : (punchOut p y₁ h₁).val = (punchOut p y₂ h₂).val := congrArg Fin.val heq
  unfold punchOut at hval
  cases (inferInstance : Decidable (y₁.val < p.val)) with
  | isTrue c₁ =>
    cases (inferInstance : Decidable (y₂.val < p.val)) with
    | isTrue c₂ =>
      rw [dif_pos c₁, dif_pos c₂] at hval
      dsimp only at hval
      exact Fin.ext hval
    | isFalse nc₂ =>
      rw [dif_pos c₁, dif_neg nc₂] at hval
      dsimp only at hval
      omega
  | isFalse nc₁ =>
    cases (inferInstance : Decidable (y₂.val < p.val)) with
    | isTrue c₂ =>
      rw [dif_neg nc₁, dif_pos c₂] at hval
      dsimp only at hval
      omega
    | isFalse nc₂ =>
      rw [dif_neg nc₁, dif_neg nc₂] at hval
      dsimp only at hval
      exact Fin.ext (by omega)

theorem fin_injective_le : ∀ {k n : Nat} (f : Fin k → Fin n), Injective f → k ≤ n := by
  intro k n
  induction n generalizing k with
  | zero =>
    intro f _
    cases k with
    | zero => exact Nat.le_refl 0
    | succ k' => exact Fin.elim0 (f ⟨0, Nat.zero_lt_succ k'⟩)
  | succ n ih =>
    intro f hf
    cases k with
    | zero => exact Nat.zero_le (n + 1)
    | succ k' =>
      let last : Fin (k' + 1) := ⟨k', Nat.lt_succ_self k'⟩
      let emb : Fin k' → Fin (k' + 1) :=
        fun i => ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k')⟩
      have hne : ∀ i : Fin k', (f (emb i)).val ≠ (f last).val := by
        intro i heq
        have hi : emb i = last := hf (Fin.ext heq)
        have hval : i.val = k' := congrArg Fin.val hi
        have := i.isLt
        omega
      let g : Fin k' → Fin n := fun i => punchOut (f last) (f (emb i)) (hne i)
      have hg : Injective g := by
        intro i j hij
        have hfeq : f (emb i) = f (emb j) :=
          punchOut_inj (f last) (f (emb i)) (f (emb j)) (hne i) (hne j) hij
        have hemb : emb i = emb j := hf hfeq
        exact Fin.ext (by have h' := congrArg Fin.val hemb; exact h')
      exact Nat.succ_le_succ (ih g hg)

theorem fitsIn_fin_iff (k n : Nat) : FitsIn (Fin k) n ↔ k ≤ n := by
  constructor
  · intro ⟨f, hf⟩
    exact fin_injective_le f hf
  · intro h
    refine ⟨fun i => ⟨i.val, by have := i.isLt; omega⟩, ?_⟩
    intro i j hij
    exact Fin.ext (by have h' := congrArg Fin.val hij; exact h')

theorem fitsIn_zero_iff {α : Type u} : FitsIn α 0 ↔ (α → False) := by
  constructor
  · intro ⟨f, _⟩ a
    exact Fin.elim0 (f a)
  · intro h
    exact ⟨fun a => False.elim (h a), fun a _ _ => False.elim (h a)⟩

theorem fitsIn_mono {α : Type u} {m n : Nat} (h : FitsIn α m) (hmn : m ≤ n) : FitsIn α n := by
  match h with
  | ⟨f, hf⟩ =>
    refine ⟨fun a => ⟨(f a).val, by have := (f a).isLt; omega⟩, ?_⟩
    intro x y hxy
    exact hf (Fin.ext (by have h' := congrArg Fin.val hxy; exact h'))

theorem fitsIn_of_inj {α : Type u} {β : Type v} {n : Nat}
    (g : α → β) (hg : Injective g) (hβ : FitsIn β n) : FitsIn α n := by
  match hβ with
  | ⟨f, hf⟩ => exact ⟨fun a => f (g a), injective_comp hf hg⟩

theorem fitsIn_of_surj {α : Type u} {β : Type v} {n : Nat}
    (g : α → β) (hg : Surjective g) (hα : FitsIn α n) : FitsIn β n := by
  match surj_to_inj hg with
  | ⟨f, hf, _⟩ => exact fitsIn_of_inj f hf hα

theorem fitsIn_of_bijection {α : Type u} {β : Type v} {n : Nat}
    (e : Bijection α β) : FitsIn α n ↔ FitsIn β n :=
  ⟨fitsIn_of_inj e.invFun e.symm.injective, fitsIn_of_inj e.toFun e.injective⟩

theorem not_fitsIn_of_fin_inj {α : Type u} {k n : Nat}
    (g : Fin k → α) (hg : Injective g) (hkn : n < k) : ¬ FitsIn α n := by
  intro ⟨f, hf⟩
  have hle : k ≤ n := fin_injective_le (fun i => f (g i)) (injective_comp hf hg)
  omega

/-! ### Extended Natural Numbers and Infima of Natural Predicates -/

inductive ExtNat where
  | ofNat : Nat → ExtNat
  | infty : ExtNat
deriving DecidableEq, Repr

def ExtNat.le : ExtNat → ExtNat → Prop
  | ExtNat.ofNat m, ExtNat.ofNat n => m ≤ n
  | ExtNat.ofNat _, ExtNat.infty => True
  | ExtNat.infty, ExtNat.ofNat _ => False
  | ExtNat.infty, ExtNat.infty => True

def ExtNat.lt : ExtNat → ExtNat → Prop
  | ExtNat.ofNat m, ExtNat.ofNat n => m < n
  | ExtNat.ofNat _, ExtNat.infty => True
  | ExtNat.infty, ExtNat.ofNat _ => False
  | ExtNat.infty, ExtNat.infty => False

theorem ExtNat.le_refl (x : ExtNat) : ExtNat.le x x := by
  cases x with
  | ofNat n => exact Nat.le_refl n
  | infty => trivial

theorem ExtNat.le_trans {x y z : ExtNat} (hxy : ExtNat.le x y) (hyz : ExtNat.le y z) :
    ExtNat.le x z := by
  cases x <;> cases y <;> cases z
  · exact Nat.le_trans hxy hyz
  · trivial
  · exact False.elim hyz
  · trivial
  · exact False.elim hxy
  · exact False.elim hxy
  · exact False.elim hyz
  · trivial

theorem ExtNat.le_antisymm {x y : ExtNat} (hxy : ExtNat.le x y) (hyx : ExtNat.le y x) :
    x = y := by
  cases x <;> cases y
  · exact congrArg ExtNat.ofNat (Nat.le_antisymm hxy hyx)
  · exact False.elim hyx
  · exact False.elim hxy
  · rfl

noncomputable def minNatPred (P : Nat → Prop) : ExtNat :=
  classicalIf (P := ∃ n, P n)
    (fun h => ExtNat.ofNat (Classical.choose (nat_exists_min h)))
    (fun _ => ExtNat.infty)

theorem minNatPred_eq_ofNat {P : Nat → Prop} {n : Nat} :
    minNatPred P = ExtNat.ofNat n ↔ (P n ∧ ∀ m, m < n → ¬ P m) := by
  constructor
  · intro heq
    cases Classical.em (∃ k, P k) with
    | inl hex =>
      unfold minNatPred at heq
      rw [classicalIf_pos _ _ hex] at heq
      injection heq with hEq
      rw [← hEq]
      exact Classical.choose_spec (nat_exists_min hex)
    | inr hnex =>
      unfold minNatPred at heq
      rw [classicalIf_neg _ _ hnex] at heq
      cases heq
  · intro ⟨hn, hmin⟩
    have hex : ∃ k, P k := ⟨n, hn⟩
    unfold minNatPred
    rw [classicalIf_pos _ _ hex]
    have hspec := Classical.choose_spec (nat_exists_min hex)
    have h1 : ¬ (Classical.choose (nat_exists_min hex) < n) :=
      fun hlt => hmin _ hlt hspec.1
    have h2 : ¬ (n < Classical.choose (nat_exists_min hex)) :=
      fun hlt => hspec.2 n hlt hn
    have hkn : Classical.choose (nat_exists_min hex) = n := by omega
    exact congrArg ExtNat.ofNat hkn

theorem minNatPred_eq_infty {P : Nat → Prop} :
    minNatPred P = ExtNat.infty ↔ ∀ n, ¬ P n := by
  constructor
  · intro heq n hn
    have hex : ∃ k, P k := ⟨n, hn⟩
    unfold minNatPred at heq
    rw [classicalIf_pos _ _ hex] at heq
    cases heq
  · intro hnone
    have hnex : ¬ ∃ k, P k := fun ⟨k, hk⟩ => hnone k hk
    unfold minNatPred
    exact classicalIf_neg _ _ hnex

theorem minNatPred_le_of_imp {P Q : Nat → Prop} (h : ∀ n, P n → Q n) :
    ExtNat.le (minNatPred Q) (minNatPred P) := by
  cases Classical.em (∃ n, P n) with
  | inl hexP =>
    have hspecP := Classical.choose_spec (nat_exists_min hexP)
    let nP := Classical.choose (nat_exists_min hexP)
    have hexQ : ∃ n, Q n := ⟨nP, h nP hspecP.1⟩
    have hspecQ := Classical.choose_spec (nat_exists_min hexQ)
    have hPeq : minNatPred P = ExtNat.ofNat nP := by
      unfold minNatPred
      exact classicalIf_pos _ _ hexP
    have hQeq : minNatPred Q = ExtNat.ofNat (Classical.choose (nat_exists_min hexQ)) := by
      unfold minNatPred
      exact classicalIf_pos _ _ hexQ
    rw [hPeq, hQeq]
    change Classical.choose (nat_exists_min hexQ) ≤ nP
    have hnot : ¬ (nP < Classical.choose (nat_exists_min hexQ)) :=
      fun hlt => hspecQ.2 nP hlt (h nP hspecP.1)
    omega
  | inr hnexP =>
    have hPeq : minNatPred P = ExtNat.infty := by
      unfold minNatPred
      exact classicalIf_neg _ _ hnexP
    rw [hPeq]
    cases minNatPred Q <;> trivial

theorem minNatPred_congr {P Q : Nat → Prop} (h : ∀ n, P n ↔ Q n) :
    minNatPred P = minNatPred Q :=
  ExtNat.le_antisymm
    (minNatPred_le_of_imp fun n hn => (h n).mpr hn)
    (minNatPred_le_of_imp fun n hn => (h n).mp hn)

/-! ## Section 2: Set-Valued Specifications, Online Machines, and Specification Automata -/

abbrev Spec (X : Type u) (Y : Type v) := List X → Y → Prop

def Feasible {X : Type u} {Y : Type v} (spec : Spec X Y) : Prop :=
  ∀ w : List X, ∃ y : Y, spec w y

structure OnlineMachine (X : Type u) (Y : Type v) (Q : Type w) where
  init : Q
  step : Q → X → Q
  out : Q → Y

def OnlineMachine.runFrom {X : Type u} {Y : Type v} {Q : Type w}
    (M : OnlineMachine X Y Q) (q : Q) (w : List X) : Q :=
  List.foldl M.step q w

def OnlineMachine.run {X : Type u} {Y : Type v} {Q : Type w}
    (M : OnlineMachine X Y Q) (w : List X) : Q :=
  M.runFrom M.init w

def OnlineMachine.eval {X : Type u} {Y : Type v} {Q : Type w}
    (M : OnlineMachine X Y Q) (w : List X) : Y :=
  M.out (M.run w)

def OnlineMachine.Reachable {X : Type u} {Y : Type v} {Q : Type w}
    (M : OnlineMachine X Y Q) (q : Q) : Prop :=
  ∃ w : List X, M.run w = q

def OnlineMachine.Realizes {X : Type u} {Y : Type v} {Q : Type w}
    (M : OnlineMachine X Y Q) (spec : Spec X Y) : Prop :=
  ∀ w : List X, spec w (M.eval w)

theorem OnlineMachine.runFrom_append {X : Type u} {Y : Type v} {Q : Type w}
    (M : OnlineMachine X Y Q) (q : Q) (u v : List X) :
    M.runFrom q (u ++ v) = M.runFrom (M.runFrom q u) v :=
  list_foldl_append M.step q u v

theorem OnlineMachine.run_append {X : Type u} {Y : Type v} {Q : Type w}
    (M : OnlineMachine X Y Q) (u v : List X) :
    M.run (u ++ v) = M.runFrom (M.run u) v :=
  M.runFrom_append M.init u v

theorem OnlineMachine.run_snoc {X : Type u} {Y : Type v} {Q : Type w}
    (M : OnlineMachine X Y Q) (w : List X) (a : X) :
    M.run (w ++ [a]) = M.step (M.run w) a :=
  list_foldl_snoc M.step M.init w a

/-! ### Operational Reachability (Trimming) -/

def OnlineMachine.trim {X : Type u} {Y : Type v} {Q : Type w}
    (M : OnlineMachine X Y Q) : OnlineMachine X Y { q : Q // M.Reachable q } where
  init := ⟨M.init, ⟨[], rfl⟩⟩
  step q a := ⟨M.step q.val a, by
    match q.property with
    | ⟨w, hw⟩ => exact ⟨w ++ [a], by rw [M.run_snoc, hw]⟩⟩
  out q := M.out q.val

theorem OnlineMachine.trim_runFrom {X : Type u} {Y : Type v} {Q : Type w}
    (M : OnlineMachine X Y Q) (q : { q : Q // M.Reachable q }) (w : List X) :
    (M.trim.runFrom q w).val = M.runFrom q.val w := by
  induction w generalizing q with
  | nil => rfl
  | cons a rest ih => exact ih (M.trim.step q a)

theorem OnlineMachine.trim_run {X : Type u} {Y : Type v} {Q : Type w}
    (M : OnlineMachine X Y Q) (w : List X) :
    (M.trim.run w).val = M.run w :=
  M.trim_runFrom M.trim.init w

theorem OnlineMachine.trim_eval {X : Type u} {Y : Type v} {Q : Type w}
    (M : OnlineMachine X Y Q) (w : List X) :
    M.trim.eval w = M.eval w := by
  unfold OnlineMachine.eval
  change M.out (M.trim.run w).val = M.out (M.run w)
  rw [M.trim_run]

theorem OnlineMachine.trim_realizes {X : Type u} {Y : Type v} {Q : Type w}
    (M : OnlineMachine X Y Q) (spec : Spec X Y) :
    M.trim.Realizes spec ↔ M.Realizes spec := by
  constructor
  · intro h w
    rw [← M.trim_eval w]
    exact h w
  · intro h w
    rw [M.trim_eval w]
    exact h w

theorem OnlineMachine.trim_allReachable {X : Type u} {Y : Type v} {Q : Type w}
    (M : OnlineMachine X Y Q) (q : { q : Q // M.Reachable q }) :
    M.trim.Reachable q := by
  match q.property with
  | ⟨w, hw⟩ => exact ⟨w, Subtype.ext (by rw [M.trim_run]; exact hw)⟩

theorem OnlineMachine.trim_fitsIn {X : Type u} {Y : Type v} {Q : Type w} {n : Nat}
    (M : OnlineMachine X Y Q) (h : FitsIn Q n) :
    FitsIn { q : Q // M.Reachable q } n :=
  fitsIn_of_inj Subtype.val (fun _ _ heq => Subtype.ext heq) h

/-! ### Machine Transport and Reindexing to `Fin n` -/

def OnlineMachine.mapBijection {X : Type u} {Y : Type v} {Q₁ : Type w} {Q₂ : Type s}
    (M : OnlineMachine X Y Q₁) (e : Bijection Q₁ Q₂) : OnlineMachine X Y Q₂ where
  init := e.toFun M.init
  step q a := e.toFun (M.step (e.invFun q) a)
  out q := M.out (e.invFun q)

theorem OnlineMachine.mapBijection_runFrom {X : Type u} {Y : Type v} {Q₁ : Type w} {Q₂ : Type s}
    (M : OnlineMachine X Y Q₁) (e : Bijection Q₁ Q₂) (q : Q₁) (w : List X) :
    (M.mapBijection e).runFrom (e.toFun q) w = e.toFun (M.runFrom q w) := by
  induction w generalizing q with
  | nil => rfl
  | cons a rest ih =>
    change (M.mapBijection e).runFrom (e.toFun (M.step (e.invFun (e.toFun q)) a)) rest =
      e.toFun (M.runFrom (M.step q a) rest)
    rw [e.left_inv]
    exact ih (M.step q a)

theorem OnlineMachine.mapBijection_eval {X : Type u} {Y : Type v} {Q₁ : Type w} {Q₂ : Type s}
    (M : OnlineMachine X Y Q₁) (e : Bijection Q₁ Q₂) (w : List X) :
    (M.mapBijection e).eval w = M.eval w := by
  unfold OnlineMachine.eval OnlineMachine.run
  change M.out (e.invFun ((M.mapBijection e).runFrom (e.toFun M.init) w)) = M.out (M.runFrom M.init w)
  rw [M.mapBijection_runFrom e M.init w, e.left_inv]

noncomputable def OnlineMachine.reindexFin {X : Type u} {Y : Type v} {Q : Type w} {n : Nat}
    (M : OnlineMachine X Y Q) (f : Q → Fin n) : OnlineMachine X Y (Fin n) where
  init := f M.init
  step i a := classicalIf (P := ∃ q : Q, f q = i)
    (fun h => f (M.step (Classical.choose h) a))
    (fun _ => f M.init)
  out i := classicalIf (P := ∃ q : Q, f q = i)
    (fun h => M.out (Classical.choose h))
    (fun _ => M.out M.init)

theorem OnlineMachine.reindexFin_step {X : Type u} {Y : Type v} {Q : Type w} {n : Nat}
    (M : OnlineMachine X Y Q) (f : Q → Fin n) (hf : Injective f) (q : Q) (a : X) :
    (M.reindexFin f).step (f q) a = f (M.step q a) := by
  unfold OnlineMachine.reindexFin
  dsimp only
  have hq : ∃ q' : Q, f q' = f q := ⟨q, rfl⟩
  rw [classicalIf_pos _ _ hq]
  have hch : Classical.choose hq = q := hf (Classical.choose_spec hq)
  rw [hch]

theorem OnlineMachine.reindexFin_out {X : Type u} {Y : Type v} {Q : Type w} {n : Nat}
    (M : OnlineMachine X Y Q) (f : Q → Fin n) (hf : Injective f) (q : Q) :
    (M.reindexFin f).out (f q) = M.out q := by
  unfold OnlineMachine.reindexFin
  dsimp only
  have hq : ∃ q' : Q, f q' = f q := ⟨q, rfl⟩
  rw [classicalIf_pos _ _ hq]
  have hch : Classical.choose hq = q := hf (Classical.choose_spec hq)
  rw [hch]

theorem OnlineMachine.reindexFin_runFrom {X : Type u} {Y : Type v} {Q : Type w} {n : Nat}
    (M : OnlineMachine X Y Q) (f : Q → Fin n) (hf : Injective f) (q : Q) (w : List X) :
    (M.reindexFin f).runFrom (f q) w = f (M.runFrom q w) := by
  induction w generalizing q with
  | nil => rfl
  | cons a rest ih =>
    change (M.reindexFin f).runFrom ((M.reindexFin f).step (f q) a) rest =
      f (M.runFrom (M.step q a) rest)
    rw [M.reindexFin_step f hf q a]
    exact ih (M.step q a)

theorem OnlineMachine.reindexFin_eval {X : Type u} {Y : Type v} {Q : Type w} {n : Nat}
    (M : OnlineMachine X Y Q) (f : Q → Fin n) (hf : Injective f) (w : List X) :
    (M.reindexFin f).eval w = M.eval w := by
  unfold OnlineMachine.eval OnlineMachine.run
  change (M.reindexFin f).out ((M.reindexFin f).runFrom (f M.init) w) = M.out (M.runFrom M.init w)
  rw [M.reindexFin_runFrom f hf M.init w, M.reindexFin_out f hf]

/-! ### Realizability Within Finite Memory and Feasibility Separation -/

def RealizableWithin {X : Type u} {Y : Type v} (spec : Spec X Y) (n : Nat) : Prop :=
  ∃ M : OnlineMachine X Y (Fin n), M.Realizes spec

def IsMinOnlineMemory {X : Type u} {Y : Type v} (spec : Spec X Y) (n : Nat) : Prop :=
  RealizableWithin spec n ∧ ∀ m, m < n → ¬ RealizableWithin spec m

noncomputable def minOnlineMemory {X : Type u} {Y : Type v} (spec : Spec X Y) : ExtNat :=
  minNatPred (RealizableWithin spec)

theorem minOnlineMemory_eq_ofNat {X : Type u} {Y : Type v} {spec : Spec X Y} {n : Nat} :
    minOnlineMemory spec = ExtNat.ofNat n ↔ IsMinOnlineMemory spec n :=
  minNatPred_eq_ofNat

theorem minOnlineMemory_eq_infty {X : Type u} {Y : Type v} {spec : Spec X Y} :
    minOnlineMemory spec = ExtNat.infty ↔ ∀ n, ¬ RealizableWithin spec n :=
  minNatPred_eq_infty

theorem realizableWithin_zero {X : Type u} {Y : Type v} (spec : Spec X Y) :
    ¬ RealizableWithin spec 0 :=
  fun ⟨M, _⟩ => Fin.elim0 M.init

theorem realizableWithin_mono {X : Type u} {Y : Type v} {spec : Spec X Y} {m n : Nat}
    (h : RealizableWithin spec m) (hmn : m ≤ n) : RealizableWithin spec n := by
  match h with
  | ⟨M, hM⟩ =>
    let f : Fin m → Fin n := fun i => ⟨i.val, by have := i.isLt; omega⟩
    have hf : Injective f := fun i j hij => Fin.ext (by have h' := congrArg Fin.val hij; exact h')
    refine ⟨M.reindexFin f, fun w => ?_⟩
    rw [M.reindexFin_eval f hf w]
    exact hM w

theorem realizableWithin_iff_exists_fitsIn {X : Type u} {Y : Type v}
    (spec : Spec X Y) (n : Nat) :
    RealizableWithin spec n ↔
      ∃ (Q : Type w) (M : OnlineMachine X Y Q), FitsIn Q n ∧ M.Realizes spec := by
  constructor
  · intro ⟨M, hM⟩
    let e : Bijection (Fin n) (ULift.{w} (Fin n)) :=
      { toFun := ULift.up
        invFun := ULift.down
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine ⟨ULift.{w} (Fin n), M.mapBijection e, ?_, fun w => ?_⟩
    · exact ⟨ULift.down, fun x y h => by cases x; cases y; exact congrArg ULift.up h⟩
    · rw [M.mapBijection_eval e w]
      exact hM w
  · intro ⟨Q, M, ⟨f, hf⟩, hM⟩
    refine ⟨M.reindexFin f, fun w => ?_⟩
    rw [M.reindexFin_eval f hf w]
    exact hM w

theorem feasible_of_realizes {X : Type u} {Y : Type v} {Q : Type w}
    {spec : Spec X Y} (M : OnlineMachine X Y Q) (hM : M.Realizes spec) :
    Feasible spec :=
  fun w => ⟨M.eval w, hM w⟩

theorem exists_machine_iff_feasible {X : Type u} {Y : Type v} (spec : Spec X Y) :
    (∃ M : OnlineMachine X Y (List X), M.Realizes spec) ↔ Feasible spec := by
  constructor
  · intro ⟨M, hM⟩
    exact feasible_of_realizes M hM
  · intro hfeas
    let M : OnlineMachine X Y (List X) :=
      { init := []
        step := fun w a => w ++ [a]
        out := fun w => Classical.choose (hfeas w) }
    refine ⟨M, fun w => ?_⟩
    have hrun : M.run w = w := by
      unfold OnlineMachine.run OnlineMachine.runFrom
      exact list_foldl_append_singleton [] w
    unfold OnlineMachine.eval
    rw [hrun]
    exact Classical.choose_spec (hfeas w)

/-! ### Specification Automata, Canonical Forms, and Isomorphisms -/

structure SpecAutomaton (X : Type u) (Y : Type v) (S : Type s) where
  init : S
  step : S → X → S
  acc : S → Y → Prop

def SpecAutomaton.runFrom {X : Type u} {Y : Type v} {S : Type s}
    (A : SpecAutomaton X Y S) (q : S) (w : List X) : S :=
  List.foldl A.step q w

def SpecAutomaton.run {X : Type u} {Y : Type v} {S : Type s}
    (A : SpecAutomaton X Y S) (w : List X) : S :=
  A.runFrom A.init w

def SpecAutomaton.spec {X : Type u} {Y : Type v} {S : Type s}
    (A : SpecAutomaton X Y S) : Spec X Y :=
  fun w y => A.acc (A.run w) y

def SpecAutomaton.Reachable {X : Type u} {Y : Type v} {S : Type s}
    (A : SpecAutomaton X Y S) (q : S) : Prop :=
  ∃ w : List X, A.run w = q

def SpecAutomaton.AllReachable {X : Type u} {Y : Type v} {S : Type s}
    (A : SpecAutomaton X Y S) : Prop :=
  ∀ q : S, A.Reachable q

def SpecAutomaton.Observable {X : Type u} {Y : Type v} {S : Type s}
    (A : SpecAutomaton X Y S) : Prop :=
  ∀ s₁ s₂ : S, (∀ w y, A.acc (A.runFrom s₁ w) y ↔ A.acc (A.runFrom s₂ w) y) → s₁ = s₂

theorem SpecAutomaton.runFrom_append {X : Type u} {Y : Type v} {S : Type s}
    (A : SpecAutomaton X Y S) (q : S) (u v : List X) :
    A.runFrom q (u ++ v) = A.runFrom (A.runFrom q u) v :=
  list_foldl_append A.step q u v

theorem SpecAutomaton.run_append {X : Type u} {Y : Type v} {S : Type s}
    (A : SpecAutomaton X Y S) (u v : List X) :
    A.run (u ++ v) = A.runFrom (A.run u) v :=
  A.runFrom_append A.init u v

theorem SpecAutomaton.run_snoc {X : Type u} {Y : Type v} {S : Type s}
    (A : SpecAutomaton X Y S) (w : List X) (a : X) :
    A.run (w ++ [a]) = A.step (A.run w) a :=
  list_foldl_snoc A.step A.init w a

structure SpecAutomatonIso {X : Type u} {Y : Type v} {S₁ : Type s} {S₂ : Type t}
    (A : SpecAutomaton X Y S₁) (B : SpecAutomaton X Y S₂) where
  bij : Bijection S₁ S₂
  map_init : bij.toFun A.init = B.init
  map_step : ∀ q a, bij.toFun (A.step q a) = B.step (bij.toFun q) a
  map_acc : ∀ q y, A.acc q y ↔ B.acc (bij.toFun q) y

theorem SpecAutomatonIso.inv_init {X : Type u} {Y : Type v} {S₁ : Type s} {S₂ : Type t}
    {A : SpecAutomaton X Y S₁} {B : SpecAutomaton X Y S₂}
    (iso : SpecAutomatonIso A B) : iso.bij.invFun B.init = A.init := by
  rw [← iso.map_init, iso.bij.left_inv]

theorem SpecAutomatonIso.inv_step {X : Type u} {Y : Type v} {S₁ : Type s} {S₂ : Type t}
    {A : SpecAutomaton X Y S₁} {B : SpecAutomaton X Y S₂}
    (iso : SpecAutomatonIso A B) (q : S₂) (a : X) :
    iso.bij.invFun (B.step q a) = A.step (iso.bij.invFun q) a := by
  have h : iso.bij.toFun (A.step (iso.bij.invFun q) a) = B.step q a := by
    rw [iso.map_step, iso.bij.right_inv]
  rw [← h, iso.bij.left_inv]

def SpecAutomatonIso.symm {X : Type u} {Y : Type v} {S₁ : Type s} {S₂ : Type t}
    {A : SpecAutomaton X Y S₁} {B : SpecAutomaton X Y S₂}
    (iso : SpecAutomatonIso A B) : SpecAutomatonIso B A where
  bij := iso.bij.symm
  map_init := iso.inv_init
  map_step := iso.inv_step
  map_acc q y := by
    have h := iso.map_acc (iso.bij.invFun q) y
    rw [iso.bij.right_inv] at h
    exact h.symm

/-! ### Canonical History Automaton and Myhill-Nerode Automaton -/

def historyAutomaton {X : Type u} {Y : Type v} (spec : Spec X Y) :
    SpecAutomaton X Y (List X) where
  init := []
  step w a := w ++ [a]
  acc := spec

theorem historyAutomaton_run {X : Type u} {Y : Type v} (spec : Spec X Y) (w : List X) :
    (historyAutomaton spec).run w = w :=
  list_foldl_append_singleton [] w

theorem historyAutomaton_spec {X : Type u} {Y : Type v} (spec : Spec X Y) (w : List X) (y : Y) :
    (historyAutomaton spec).spec w y ↔ spec w y := by
  unfold SpecAutomaton.spec
  rw [historyAutomaton_run]
  exact Iff.rfl

theorem historyAutomaton_allReachable {X : Type u} {Y : Type v} (spec : Spec X Y) :
    (historyAutomaton spec).AllReachable :=
  fun w => ⟨w, historyAutomaton_run spec w⟩

def mnEquiv {X : Type u} {Y : Type v} (spec : Spec X Y) (u v : List X) : Prop :=
  ∀ z y, spec (u ++ z) y ↔ spec (v ++ z) y

theorem mnEquiv_equivalence {X : Type u} {Y : Type v} (spec : Spec X Y) :
    Equivalence (mnEquiv spec) where
  refl _ _ _ := Iff.rfl
  symm h z y := (h z y).symm
  trans h₁ h₂ z y := (h₁ z y).trans (h₂ z y)

theorem mnEquiv_step {X : Type u} {Y : Type v} {spec : Spec X Y} {u v : List X}
    (h : mnEquiv spec u v) (a : X) : mnEquiv spec (u ++ [a]) (v ++ [a]) := by
  intro z y
  rw [list_append_assoc, list_append_assoc]
  exact h ([a] ++ z) y

abbrev MNState {X : Type u} {Y : Type v} (spec : Spec X Y) := Quot (mnEquiv spec)

def myhillNerodeAutomaton {X : Type u} {Y : Type v} (spec : Spec X Y) :
    SpecAutomaton X Y (MNState spec) where
  init := Quot.mk (mnEquiv spec) []
  step q a := Quot.lift
    (fun u => Quot.mk (mnEquiv spec) (u ++ [a]))
    (fun _ _ huv => Quot.sound (mnEquiv_step huv a))
    q
  acc q := Quot.lift
    (fun u y => spec u y)
    (fun u v huv => funext fun y => propext (by
      have h := huv [] y
      rw [list_append_nil, list_append_nil] at h
      exact h))
    q

theorem mn_runFrom {X : Type u} {Y : Type v} (spec : Spec X Y) (u w : List X) :
    (myhillNerodeAutomaton spec).runFrom (Quot.mk (mnEquiv spec) u) w =
      Quot.mk (mnEquiv spec) (u ++ w) := by
  induction w generalizing u with
  | nil =>
    rw [list_append_nil]
    rfl
  | cons a rest ih =>
    change (myhillNerodeAutomaton spec).runFrom (Quot.mk (mnEquiv spec) (u ++ [a])) rest =
      Quot.mk (mnEquiv spec) (u ++ (a :: rest))
    rw [ih (u ++ [a]), list_append_assoc]
    rfl

theorem mn_run {X : Type u} {Y : Type v} (spec : Spec X Y) (w : List X) :
    (myhillNerodeAutomaton spec).run w = Quot.mk (mnEquiv spec) w :=
  mn_runFrom spec [] w

theorem mn_spec {X : Type u} {Y : Type v} (spec : Spec X Y) (w : List X) (y : Y) :
    (myhillNerodeAutomaton spec).spec w y ↔ spec w y := by
  unfold SpecAutomaton.spec
  rw [mn_run]
  exact Iff.rfl

theorem mn_allReachable {X : Type u} {Y : Type v} (spec : Spec X Y) :
    (myhillNerodeAutomaton spec).AllReachable := by
  intro q
  exact Quot.ind (fun w => ⟨w, mn_run spec w⟩) q

theorem mn_observable {X : Type u} {Y : Type v} (spec : Spec X Y) :
    (myhillNerodeAutomaton spec).Observable := by
  intro s₁ s₂ h
  revert s₂ h
  revert s₁
  refine Quot.ind (fun u => ?_)
  intro s₂
  revert s₂
  refine Quot.ind (fun v hv => ?_)
  apply Quot.sound
  intro z y
  have hz := hv z y
  rw [mn_runFrom, mn_runFrom] at hz
  exact hz

def isoMyhillNerodeConstructive {X : Type u} {Y : Type v} {S : Type s}
    {spec : Spec X Y} (A : SpecAutomaton X Y S)
    (hspec : ∀ w y, A.spec w y ↔ spec w y)
    (hobs : A.Observable)
    (reachWord : S → List X) (hreach : ∀ q, A.run (reachWord q) = q) :
    SpecAutomatonIso (myhillNerodeAutomaton spec) A where
  bij :=
    { toFun := Quot.lift (fun w => A.run w) (fun u v huv => by
        apply hobs
        intro z y
        rw [← A.run_append, ← A.run_append]
        exact (hspec (u ++ z) y).trans ((huv z y).trans (hspec (v ++ z) y).symm))
      invFun := fun q => Quot.mk (mnEquiv spec) (reachWord q)
      left_inv := fun q => by
        revert q
        refine Quot.ind (fun w => ?_)
        change Quot.mk (mnEquiv spec) (reachWord (A.run w)) = Quot.mk (mnEquiv spec) w
        apply Quot.sound
        intro z y
        have h1 : spec (reachWord (A.run w) ++ z) y ↔
            A.acc (A.runFrom (A.run (reachWord (A.run w))) z) y := by
          rw [← A.run_append]
          exact (hspec _ y).symm
        have h2 : A.acc (A.runFrom (A.run w) z) y ↔ spec (w ++ z) y := by
          rw [← A.run_append]
          exact hspec _ y
        rw [hreach (A.run w)] at h1
        exact h1.trans h2
      right_inv := fun q => hreach q }
  map_init := rfl
  map_step q a := by
    induction q using Quot.ind with
    | mk w => exact A.run_snoc w a
  map_acc q y := by
    induction q using Quot.ind with
    | mk w => exact (hspec w y).symm

noncomputable def isoMyhillNerode {X : Type u} {Y : Type v} {S : Type s}
    {spec : Spec X Y} (A : SpecAutomaton X Y S)
    (hspec : ∀ w y, A.spec w y ↔ spec w y)
    (hreach : A.AllReachable) (hobs : A.Observable) :
    SpecAutomatonIso (myhillNerodeAutomaton spec) A :=
  isoMyhillNerodeConstructive A hspec hobs
    (fun q => Classical.choose (hreach q))
    (fun q => Classical.choose_spec (hreach q))

/-! ## Section 3: Compatibility Notions and Transition-Closed Compatible Covers -/

def OutputCompatible {X : Type u} {Y : Type v} {S : Type s}
    (A : SpecAutomaton X Y S) (C : S → Prop) : Prop :=
  ∃ y : Y, ∀ q, C q → A.acc q y

def FutureCompatible {X : Type u} {Y : Type v} {S : Type s}
    (A : SpecAutomaton X Y S) (C : S → Prop) : Prop :=
  ∀ w : List X, ∃ y : Y, ∀ q, C q → A.acc (A.runFrom q w) y

def PairwiseOutputCompatible {X : Type u} {Y : Type v} {S : Type s}
    (A : SpecAutomaton X Y S) (C : S → Prop) : Prop :=
  ∀ q₁ q₂, C q₁ → C q₂ → ∃ y : Y, A.acc q₁ y ∧ A.acc q₂ y

def PairwiseFutureCompatible {X : Type u} {Y : Type v} {S : Type s}
    (A : SpecAutomaton X Y S) (C : S → Prop) : Prop :=
  ∀ q₁ q₂, C q₁ → C q₂ → ∀ w : List X, ∃ y : Y, A.acc (A.runFrom q₁ w) y ∧ A.acc (A.runFrom q₂ w) y

theorem outputCompatible_of_futureCompatible {X : Type u} {Y : Type v} {S : Type s}
    {A : SpecAutomaton X Y S} {C : S → Prop} (h : FutureCompatible A C) :
    OutputCompatible A C :=
  h []

/-! ### Effective (Constructive) vs Existential vs Set-of-Subsets Covers -/

structure EffectiveClosedCover {X : Type u} {Y : Type v} {S : Type s}
    (A : SpecAutomaton X Y S) (I : Type w) where
  block : I → S → Prop
  initIdx : I
  init_mem : block initIdx A.init
  nextIdx : I → X → I
  step_closed : ∀ i a q, block i q → block (nextIdx i a) (A.step q a)
  outWitness : I → Y
  compat : ∀ i q, block i q → A.acc q (outWitness i)

structure ClosedCompatibleCover {X : Type u} {Y : Type v} {S : Type s}
    (A : SpecAutomaton X Y S) (I : Type w) where
  block : I → S → Prop
  rooted : ∃ i, block i A.init
  step_closed : ∀ i a, ∃ j, ∀ q, block i q → block j (A.step q a)
  compat : ∀ i, OutputCompatible A (block i)

structure IsClosedCompatibleSetCover {X : Type u} {Y : Type v} {S : Type s}
    (A : SpecAutomaton X Y S) (F : (S → Prop) → Prop) : Prop where
  rooted : ∃ C, F C ∧ C A.init
  step_closed : ∀ C, F C → ∀ a, ∃ C', F C' ∧ ∀ q, C q → C' (A.step q a)
  compat : ∀ C, F C → OutputCompatible A C

structure IsFutureClosedSetCover {X : Type u} {Y : Type v} {S : Type s}
    (A : SpecAutomaton X Y S) (F : (S → Prop) → Prop) : Prop where
  rooted : ∃ C, F C ∧ C A.init
  step_closed : ∀ C, F C → ∀ a, ∃ C', F C' ∧ ∀ q, C q → C' (A.step q a)
  future_compat : ∀ C, F C → FutureCompatible A C

def IsFullCover {S : Type s} (F : (S → Prop) → Prop) : Prop :=
  ∀ q : S, ∃ C, F C ∧ C q

def IsDisjointFamily {S : Type s} (F : (S → Prop) → Prop) : Prop :=
  ∀ C₁ C₂, F C₁ → F C₂ → C₁ ≠ C₂ → ∀ q, C₁ q → ¬ C₂ q

def AllNonempty {S : Type s} (F : (S → Prop) → Prop) : Prop :=
  ∀ C, F C → ∃ q, C q

theorem closed_cover_step_word {X : Type u} {Y : Type v} {S : Type s}
    {A : SpecAutomaton X Y S} {F : (S → Prop) → Prop}
    (hstep : ∀ C, F C → ∀ a, ∃ C', F C' ∧ ∀ q, C q → C' (A.step q a))
    (w : List X) :
    ∀ C, F C → ∃ C', F C' ∧ ∀ q, C q → C' (A.runFrom q w) := by
  induction w with
  | nil =>
    intro C hC
    exact ⟨C, hC, fun _ hq => hq⟩
  | cons a rest ih =>
    intro C hC
    match hstep C hC a with
    | ⟨C₁, hC₁, h₁⟩ =>
      match ih C₁ hC₁ with
      | ⟨C₂, hC₂, h₂⟩ =>
        exact ⟨C₂, hC₂, fun q hq => h₂ (A.step q a) (h₁ q hq)⟩

theorem futureCompatible_of_closed_cover {X : Type u} {Y : Type v} {S : Type s}
    {A : SpecAutomaton X Y S} {F : (S → Prop) → Prop}
    (hcov : IsClosedCompatibleSetCover A F) :
    IsFutureClosedSetCover A F where
  rooted := hcov.rooted
  step_closed := hcov.step_closed
  future_compat C hC w := by
    match closed_cover_step_word hcov.step_closed w C hC with
    | ⟨C', hC', hmap⟩ =>
      match hcov.compat C' hC' with
      | ⟨y, hy⟩ => exact ⟨y, fun q hq => hy (A.runFrom q w) (hmap q hq)⟩

theorem closed_cover_of_future_closed {X : Type u} {Y : Type v} {S : Type s}
    {A : SpecAutomaton X Y S} {F : (S → Prop) → Prop}
    (hcov : IsFutureClosedSetCover A F) :
    IsClosedCompatibleSetCover A F where
  rooted := hcov.rooted
  step_closed := hcov.step_closed
  compat C hC := outputCompatible_of_futureCompatible (hcov.future_compat C hC)

/-! ### Operational Reachability vs Full Covering -/

theorem rooted_closed_covers_reachable {X : Type u} {Y : Type v} {S : Type s}
    {A : SpecAutomaton X Y S} {F : (S → Prop) → Prop}
    (hcov : IsClosedCompatibleSetCover A F) :
    ∀ q, A.Reachable q → ∃ C, F C ∧ C q := by
  intro q ⟨w, hw⟩
  match hcov.rooted with
  | ⟨C₀, hC₀, hinit⟩ =>
    match closed_cover_step_word hcov.step_closed w C₀ hC₀ with
    | ⟨C', hC', hmap⟩ =>
      refine ⟨C', hC', ?_⟩
      rw [← hw]
      exact hmap A.init hinit

theorem fullCover_of_closed_allReachable {X : Type u} {Y : Type v} {S : Type s}
    {A : SpecAutomaton X Y S} {F : (S → Prop) → Prop}
    (hreach : A.AllReachable) (hcov : IsClosedCompatibleSetCover A F) :
    IsFullCover F :=
  fun q => rooted_closed_covers_reachable hcov q (hreach q)

theorem rooted_of_fullCover {X : Type u} {Y : Type v} {S : Type s}
    (A : SpecAutomaton X Y S) {F : (S → Prop) → Prop} (hfull : IsFullCover F) :
    ∃ C, F C ∧ C A.init :=
  hfull A.init

/-! ### Pairwise vs Block Compatibility (Don't-Care Reduction and General Counterexample) -/

def IsDontCareSpec {X : Type u} {Y : Type v} {S : Type s}
    (A : SpecAutomaton X Y S) : Prop :=
  ∀ q : S, (∃ y : Y, ∀ y', A.acc q y' ↔ y' = y) ∨ (∀ y', A.acc q y')

theorem outputCompatible_iff_pairwise_of_dontCare {X : Type u} {Y : Type v} {S : Type s}
    {A : SpecAutomaton X Y S} (hdc : IsDontCareSpec A)
    {C : S → Prop} (hne : ∃ q₀, C q₀) :
    OutputCompatible A C ↔ PairwiseOutputCompatible A C := by
  constructor
  · intro ⟨y, hy⟩ q₁ q₂ hq₁ hq₂
    exact ⟨y, hy q₁ hq₁, hy q₂ hq₂⟩
  · intro hpair
    cases Classical.em (∃ q₁, C q₁ ∧ ∃ y₀, ∀ y', A.acc q₁ y' ↔ y' = y₀) with
    | inl hex =>
      match hex with
      | ⟨q₁, hq₁, y₀, hy₀⟩ =>
        refine ⟨y₀, fun q hq => ?_⟩
        match hpair q₁ q hq₁ hq with
        | ⟨y, hy₁, hy₂⟩ =>
          have heq : y = y₀ := (hy₀ y).mp hy₁
          rw [← heq]
          exact hy₂
    | inr hnex =>
      match hne with
      | ⟨q₀, hq₀⟩ =>
        match hpair q₀ q₀ hq₀ hq₀ with
        | ⟨y, _, _⟩ =>
          refine ⟨y, fun q hq => ?_⟩
          cases hdc q with
          | inl hsing => exact False.elim (hnex ⟨q, hq, hsing⟩)
          | inr huniv => exact huniv y

/-! ## Section 4: Main Characterization Theorems -/

/-! ### 4.1 Constructive Equivalence: Online Machines ↔ Effective Covers (Any Index Type) -/

def OnlineMachine.ofEffectiveCover {X : Type u} {Y : Type v} {S : Type s} {I : Type w}
    {A : SpecAutomaton X Y S} (cov : EffectiveClosedCover A I) : OnlineMachine X Y I where
  init := cov.initIdx
  step := cov.nextIdx
  out := cov.outWitness

theorem ofEffectiveCover_invariant {X : Type u} {Y : Type v} {S : Type s} {I : Type w}
    {A : SpecAutomaton X Y S} (cov : EffectiveClosedCover A I)
    (w : List X) :
    ∀ i q, cov.block i q →
      cov.block ((OnlineMachine.ofEffectiveCover cov).runFrom i w) (A.runFrom q w) := by
  induction w with
  | nil =>
    intro i q h
    exact h
  | cons a rest ih =>
    intro i q h
    exact ih (cov.nextIdx i a) (A.step q a) (cov.step_closed i a q h)

theorem ofEffectiveCover_sound {X : Type u} {Y : Type v} {S : Type s} {I : Type w}
    {spec : Spec X Y} {A : SpecAutomaton X Y S}
    (hA : ∀ w y, A.spec w y ↔ spec w y)
    (cov : EffectiveClosedCover A I) :
    (OnlineMachine.ofEffectiveCover cov).Realizes spec := by
  intro w
  have hmem : cov.block ((OnlineMachine.ofEffectiveCover cov).run w) (A.run w) :=
    ofEffectiveCover_invariant cov w cov.initIdx A.init cov.init_mem
  have hacc : A.acc (A.run w) (cov.outWitness ((OnlineMachine.ofEffectiveCover cov).run w)) :=
    cov.compat _ _ hmem
  exact (hA w _).mp hacc

def OnlineMachine.toEffectiveCover {X : Type u} {Y : Type v} {S : Type s} {I : Type w}
    {spec : Spec X Y} {A : SpecAutomaton X Y S}
    (hA : ∀ w y, A.spec w y ↔ spec w y)
    (M : OnlineMachine X Y I) (hM : M.Realizes spec) :
    EffectiveClosedCover A I where
  block i q := ∃ w : List X, A.run w = q ∧ M.run w = i
  initIdx := M.init
  init_mem := ⟨[], rfl, rfl⟩
  nextIdx := M.step
  step_closed i a q hq := by
    match hq with
    | ⟨w, hwA, hwM⟩ =>
      exact ⟨w ++ [a], by rw [A.run_snoc, hwA], by rw [M.run_snoc, hwM]⟩
  outWitness := M.out
  compat i q hq := by
    match hq with
    | ⟨w, hwA, hwM⟩ =>
      have hspec : A.acc (A.run w) (M.out (M.run w)) := (hA w (M.eval w)).mpr (hM w)
      rw [hwA, hwM] at hspec
      exact hspec

/-! ### 4.2 Mathematical Existence vs Effective Construction (Indexed Covers) -/

def EffectiveClosedCover.toClosedCover {X : Type u} {Y : Type v} {S : Type s} {I : Type w}
    {A : SpecAutomaton X Y S} (cov : EffectiveClosedCover A I) :
    ClosedCompatibleCover A I where
  block := cov.block
  rooted := ⟨cov.initIdx, cov.init_mem⟩
  step_closed i a := ⟨cov.nextIdx i a, cov.step_closed i a⟩
  compat i := ⟨cov.outWitness i, cov.compat i⟩

noncomputable def ClosedCompatibleCover.toEffective {X : Type u} {Y : Type v} {S : Type s} {I : Type w}
    {A : SpecAutomaton X Y S} (cov : ClosedCompatibleCover A I) :
    EffectiveClosedCover A I where
  block := cov.block
  initIdx := Classical.choose cov.rooted
  init_mem := Classical.choose_spec cov.rooted
  nextIdx i a := Classical.choose (cov.step_closed i a)
  step_closed i a := Classical.choose_spec (cov.step_closed i a)
  outWitness i := Classical.choose (cov.compat i)
  compat i := Classical.choose_spec (cov.compat i)

theorem exists_machine_iff_nonempty_closedCover {X : Type u} {Y : Type v} {S : Type s} {I : Type w}
    {spec : Spec X Y} {A : SpecAutomaton X Y S}
    (hA : ∀ w y, A.spec w y ↔ spec w y) :
    (∃ M : OnlineMachine X Y I, M.Realizes spec) ↔ Nonempty (ClosedCompatibleCover A I) := by
  constructor
  · intro ⟨M, hM⟩
    exact ⟨(M.toEffectiveCover hA hM).toClosedCover⟩
  · intro ⟨cov⟩
    let eff := cov.toEffective
    exact ⟨OnlineMachine.ofEffectiveCover eff, ofEffectiveCover_sound hA eff⟩

/-! ### 4.3 Unindexed Set-of-Subsets Covers (Arbitrary Cardinality & Finite Memory Bounds) -/

def machineBlock {X : Type u} {Y : Type v} {S : Type s} {Q : Type w}
    (A : SpecAutomaton X Y S) (M : OnlineMachine X Y Q) (q : Q) : S → Prop :=
  fun st => ∃ w : List X, A.run w = st ∧ M.run w = q

def machineBlockFamily {X : Type u} {Y : Type v} {S : Type s} {Q : Type w}
    (A : SpecAutomaton X Y S) (M : OnlineMachine X Y Q) : (S → Prop) → Prop :=
  fun C => ∃ q : Q, M.Reachable q ∧ C = machineBlock A M q

theorem machineBlockFamily_isClosedCover {X : Type u} {Y : Type v} {S : Type s} {Q : Type w}
    {spec : Spec X Y} {A : SpecAutomaton X Y S}
    (hA : ∀ w y, A.spec w y ↔ spec w y)
    (M : OnlineMachine X Y Q) (hM : M.Realizes spec) :
    IsClosedCompatibleSetCover A (machineBlockFamily A M) where
  rooted := ⟨machineBlock A M M.init, ⟨M.init, ⟨[], rfl⟩, rfl⟩, ⟨[], rfl, rfl⟩⟩
  step_closed C hC a := by
    match hC with
    | ⟨q, ⟨wq, hwq⟩, hCeq⟩ =>
      refine ⟨machineBlock A M (M.step q a),
        ⟨M.step q a, ⟨wq ++ [a], by rw [M.run_snoc, hwq]⟩, rfl⟩, ?_⟩
      intro st hst
      rw [hCeq] at hst
      match hst with
      | ⟨w, hwA, hwM⟩ =>
        exact ⟨w ++ [a], by rw [A.run_snoc, hwA], by rw [M.run_snoc, hwM]⟩
  compat C hC := by
    match hC with
    | ⟨q, _, hCeq⟩ =>
      refine ⟨M.out q, fun st hst => ?_⟩
      rw [hCeq] at hst
      match hst with
      | ⟨w, hwA, hwM⟩ =>
        have hspec : A.acc (A.run w) (M.out (M.run w)) := (hA w (M.eval w)).mpr (hM w)
        rw [hwA, hwM] at hspec
        exact hspec

theorem machineBlockFamily_allNonempty {X : Type u} {Y : Type v} {S : Type s} {Q : Type w}
    (A : SpecAutomaton X Y S) (M : OnlineMachine X Y Q) :
    AllNonempty (machineBlockFamily A M) := by
  intro C ⟨q, ⟨w, hw⟩, hCeq⟩
  refine ⟨A.run w, ?_⟩
  rw [hCeq]
  exact ⟨w, rfl, hw⟩

theorem machineBlockFamily_surjection {X : Type u} {Y : Type v} {S : Type s} {Q : Type w}
    (A : SpecAutomaton X Y S) (M : OnlineMachine X Y Q) :
    ∃ g : { q : Q // M.Reachable q } → { C // machineBlockFamily A M C }, Surjective g := by
  refine ⟨fun q => ⟨machineBlock A M q.val, ⟨q.val, q.property, rfl⟩⟩, ?_⟩
  intro ⟨C, q, hq, hCeq⟩
  exact ⟨⟨q, hq⟩, Subtype.ext hCeq.symm⟩

theorem machineBlockFamily_injection {X : Type u} {Y : Type v} {S : Type s} {Q : Type w}
    (A : SpecAutomaton X Y S) (M : OnlineMachine X Y Q) :
    ∃ f : { C // machineBlockFamily A M C } → Q, Injective f := by
  match machineBlockFamily_surjection A M with
  | ⟨g, hg⟩ =>
    match surj_to_inj hg with
    | ⟨f, hf, _⟩ =>
      exact ⟨fun x => (f x).val, injective_comp (fun _ _ h => Subtype.ext h) hf⟩

noncomputable def setCover_to_indexed {X : Type u} {Y : Type v} {S : Type s}
    {A : SpecAutomaton X Y S} {F : (S → Prop) → Prop}
    (hcov : IsClosedCompatibleSetCover A F) :
    ClosedCompatibleCover A { C // F C } where
  block c := c.val
  rooted := match hcov.rooted with | ⟨C, hC, hinit⟩ => ⟨⟨C, hC⟩, hinit⟩
  step_closed c a := match hcov.step_closed c.val c.property a with
    | ⟨C', hC', hmap⟩ => ⟨⟨C', hC'⟩, hmap⟩
  compat c := hcov.compat c.val c.property

noncomputable def setCover_to_machine {X : Type u} {Y : Type v} {S : Type s}
    {A : SpecAutomaton X Y S} {F : (S → Prop) → Prop}
    (hcov : IsClosedCompatibleSetCover A F) :
    OnlineMachine X Y { C // F C } :=
  OnlineMachine.ofEffectiveCover (setCover_to_indexed hcov).toEffective

theorem setCover_sound {X : Type u} {Y : Type v} {S : Type s}
    {spec : Spec X Y} {A : SpecAutomaton X Y S}
    (hA : ∀ w y, A.spec w y ↔ spec w y)
    {F : (S → Prop) → Prop} (hcov : IsClosedCompatibleSetCover A F) :
    (setCover_to_machine hcov).Realizes spec :=
  ofEffectiveCover_sound hA (setCover_to_indexed hcov).toEffective

/-! ### 4.4 Exact Finite-Memory and Minimum-Memory Characterization -/

def HasSetCoverWithin {X : Type u} {Y : Type v} {S : Type s}
    (A : SpecAutomaton X Y S) (n : Nat) : Prop :=
  ∃ F : (S → Prop) → Prop, IsClosedCompatibleSetCover A F ∧ FitsIn { C // F C } n

def HasFutureSetCoverWithin {X : Type u} {Y : Type v} {S : Type s}
    (A : SpecAutomaton X Y S) (n : Nat) : Prop :=
  ∃ F : (S → Prop) → Prop, IsFutureClosedSetCover A F ∧ FitsIn { C // F C } n

def IsMinCoverSize {X : Type u} {Y : Type v} {S : Type s}
    (A : SpecAutomaton X Y S) (n : Nat) : Prop :=
  HasSetCoverWithin A n ∧ ∀ m, m < n → ¬ HasSetCoverWithin A m

noncomputable def minCoverSize {X : Type u} {Y : Type v} {S : Type s}
    (A : SpecAutomaton X Y S) : ExtNat :=
  minNatPred (HasSetCoverWithin A)

theorem hasSetCoverWithin_zero {X : Type u} {Y : Type v} {S : Type s}
    (A : SpecAutomaton X Y S) : ¬ HasSetCoverWithin A 0 := by
  intro ⟨F, hcov, hfit⟩
  match hcov.rooted with
  | ⟨C, hC, _⟩ => exact (fitsIn_zero_iff.mp hfit) ⟨C, hC⟩

theorem hasSetCoverWithin_iff_future {X : Type u} {Y : Type v} {S : Type s}
    (A : SpecAutomaton X Y S) (n : Nat) :
    HasSetCoverWithin A n ↔ HasFutureSetCoverWithin A n := by
  constructor
  · intro ⟨F, hcov, hfit⟩
    exact ⟨F, futureCompatible_of_closed_cover hcov, hfit⟩
  · intro ⟨F, hcov, hfit⟩
    exact ⟨F, closed_cover_of_future_closed hcov, hfit⟩

theorem hasSetCoverWithin_sound {X : Type u} {Y : Type v} {S : Type s}
    {spec : Spec X Y} {A : SpecAutomaton X Y S}
    (hA : ∀ w y, A.spec w y ↔ spec w y) {n : Nat}
    (h : HasSetCoverWithin A n) : RealizableWithin spec n := by
  match h with
  | ⟨F, hcov, ⟨f, hf⟩⟩ =>
    let M := setCover_to_machine hcov
    refine ⟨M.reindexFin f, fun w => ?_⟩
    rw [M.reindexFin_eval f hf w]
    exact setCover_sound hA hcov w

theorem hasSetCoverWithin_complete {X : Type u} {Y : Type v} {S : Type s}
    {spec : Spec X Y} {A : SpecAutomaton X Y S}
    (hA : ∀ w y, A.spec w y ↔ spec w y) {n : Nat}
    (h : RealizableWithin spec n) : HasSetCoverWithin A n := by
  match h with
  | ⟨M, hM⟩ =>
    refine ⟨machineBlockFamily A M, machineBlockFamily_isClosedCover hA M hM, ?_⟩
    exact machineBlockFamily_injection A M

theorem realizableWithin_iff_hasSetCoverWithin {X : Type u} {Y : Type v} {S : Type s}
    {spec : Spec X Y} (A : SpecAutomaton X Y S)
    (hA : ∀ w y, A.spec w y ↔ spec w y) (n : Nat) :
    RealizableWithin spec n ↔ HasSetCoverWithin A n :=
  ⟨hasSetCoverWithin_complete hA, hasSetCoverWithin_sound hA⟩

theorem isMinOnlineMemory_iff_isMinCoverSize {X : Type u} {Y : Type v} {S : Type s}
    {spec : Spec X Y} (A : SpecAutomaton X Y S)
    (hA : ∀ w y, A.spec w y ↔ spec w y) (n : Nat) :
    IsMinOnlineMemory spec n ↔ IsMinCoverSize A n := by
  have hiff := realizableWithin_iff_hasSetCoverWithin A hA
  constructor
  · intro ⟨hn, hmin⟩
    exact ⟨(hiff n).mp hn, fun m hm hc => hmin m hm ((hiff m).mpr hc)⟩
  · intro ⟨hn, hmin⟩
    exact ⟨(hiff n).mpr hn, fun m hm hr => hmin m hm ((hiff m).mp hr)⟩

theorem minOnlineMemory_eq_minCoverSize {X : Type u} {Y : Type v} {S : Type s}
    {spec : Spec X Y} (A : SpecAutomaton X Y S)
    (hA : ∀ w y, A.spec w y ↔ spec w y) :
    minOnlineMemory spec = minCoverSize A :=
  minNatPred_congr (realizableWithin_iff_hasSetCoverWithin A hA)

theorem minOnlineMemory_eq_minCoverSize_history {X : Type u} {Y : Type v} (spec : Spec X Y) :
    minOnlineMemory spec = minCoverSize (historyAutomaton spec) :=
  minOnlineMemory_eq_minCoverSize (historyAutomaton spec) (historyAutomaton_spec spec)

theorem minOnlineMemory_eq_minCoverSize_myhillNerode {X : Type u} {Y : Type v} (spec : Spec X Y) :
    minOnlineMemory spec = minCoverSize (myhillNerodeAutomaton spec) :=
  minOnlineMemory_eq_minCoverSize (myhillNerodeAutomaton spec) (mn_spec spec)

/-! ## Section 5: Compatible Congruence Partitions, Isomorphism Invariance, and Selectors -/

structure CompatCongruence {X : Type u} {Y : Type v} {S : Type s}
    (A : SpecAutomaton X Y S) where
  rel : S → S → Prop
  iseqv : Equivalence rel
  step_congr : ∀ s₁ s₂ a, rel s₁ s₂ → rel (A.step s₁ a) (A.step s₂ a)
  class_compat : ∀ q, ∃ y : Y, ∀ q', rel q q' → A.acc q' y

theorem CompatCongruence.runFrom_congr {X : Type u} {Y : Type v} {S : Type s}
    {A : SpecAutomaton X Y S} (P : CompatCongruence A)
    {s₁ s₂ : S} (h : P.rel s₁ s₂) (w : List X) :
    P.rel (A.runFrom s₁ w) (A.runFrom s₂ w) := by
  induction w generalizing s₁ s₂ with
  | nil => exact h
  | cons a rest ih => exact ih (P.step_congr s₁ s₂ a h)

def congrBlock {X : Type u} {Y : Type v} {S : Type s}
    {A : SpecAutomaton X Y S} (P : CompatCongruence A) (q : S) : S → Prop :=
  fun q' => P.rel q q'

def congrPartition {X : Type u} {Y : Type v} {S : Type s}
    {A : SpecAutomaton X Y S} (P : CompatCongruence A) : (S → Prop) → Prop :=
  fun C => ∃ q : S, C = congrBlock P q

theorem congrPartition_isClosedCover {X : Type u} {Y : Type v} {S : Type s}
    {A : SpecAutomaton X Y S} (P : CompatCongruence A) :
    IsClosedCompatibleSetCover A (congrPartition P) where
  rooted := ⟨congrBlock P A.init, ⟨A.init, rfl⟩, P.iseqv.refl A.init⟩
  step_closed C hC a := by
    match hC with
    | ⟨q, hCeq⟩ =>
      refine ⟨congrBlock P (A.step q a), ⟨A.step q a, rfl⟩, fun q' hq' => ?_⟩
      rw [hCeq] at hq'
      exact P.step_congr q q' a hq'
  compat C hC := by
    match hC with
    | ⟨q, hCeq⟩ =>
      match P.class_compat q with
      | ⟨y, hy⟩ =>
        refine ⟨y, fun q' hq' => ?_⟩
        rw [hCeq] at hq'
        exact hy q' hq'

theorem congrPartition_full {X : Type u} {Y : Type v} {S : Type s}
    {A : SpecAutomaton X Y S} (P : CompatCongruence A) :
    IsFullCover (congrPartition P) :=
  fun q => ⟨congrBlock P q, ⟨q, rfl⟩, P.iseqv.refl q⟩

theorem congrPartition_disjoint {X : Type u} {Y : Type v} {S : Type s}
    {A : SpecAutomaton X Y S} (P : CompatCongruence A) :
    IsDisjointFamily (congrPartition P) := by
  intro C₁ C₂ ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ hne q hq₁ hq₂
  rw [h₁] at hq₁
  rw [h₂] at hq₂
  have h12 : P.rel q₁ q₂ := P.iseqv.trans hq₁ (P.iseqv.symm hq₂)
  apply hne
  rw [h₁, h₂]
  funext x
  exact propext ⟨fun h => P.iseqv.trans (P.iseqv.symm h12) h, fun h => P.iseqv.trans h12 h⟩

noncomputable def congrPartition_bijection {X : Type u} {Y : Type v} {S : Type s}
    {A : SpecAutomaton X Y S} (P : CompatCongruence A) :
    Bijection (Quot P.rel) { C // congrPartition P C } where
  toFun := Quot.lift (fun q => ⟨congrBlock P q, ⟨q, rfl⟩⟩) (fun q₁ q₂ h12 => by
    apply Subtype.ext
    funext x
    exact propext ⟨fun h => P.iseqv.trans (P.iseqv.symm h12) h, fun h => P.iseqv.trans h12 h⟩)
  invFun c := Quot.mk P.rel (Classical.choose c.property)
  left_inv x := by
    revert x
    refine Quot.ind (fun q => ?_)
    have hspec : congrBlock P q = congrBlock P (Classical.choose (⟨q, rfl⟩ : congrPartition P (congrBlock P q))) :=
      Classical.choose_spec (⟨q, rfl⟩ : congrPartition P (congrBlock P q))
    have hrel : P.rel (Classical.choose (⟨q, rfl⟩ : congrPartition P (congrBlock P q))) q := by
      have hq : congrBlock P q q := P.iseqv.refl q
      rw [hspec] at hq
      exact hq
    exact Quot.sound hrel
  right_inv c := by
    apply Subtype.ext
    exact (Classical.choose_spec c.property).symm

def disjointFullCover_to_congruence {X : Type u} {Y : Type v} {S : Type s}
    {A : SpecAutomaton X Y S} {F : (S → Prop) → Prop}
    (hcov : IsClosedCompatibleSetCover A F)
    (hfull : IsFullCover F) (hdisj : IsDisjointFamily F) :
    CompatCongruence A where
  rel s₁ s₂ := ∃ C, F C ∧ C s₁ ∧ C s₂
  iseqv :=
    { refl := fun q => match hfull q with | ⟨C, hC, hq⟩ => ⟨C, hC, hq, hq⟩
      symm := fun ⟨C, hC, h₁, h₂⟩ => ⟨C, hC, h₂, h₁⟩
      trans := fun ⟨C₁, hC₁, h₁, h₂⟩ ⟨C₂, hC₂, h₂', h₃⟩ => by
        cases Classical.em (C₁ = C₂) with
        | inl heq =>
          subst heq
          exact ⟨C₁, hC₁, h₁, h₃⟩
        | inr hne =>
          exact False.elim (hdisj C₁ C₂ hC₁ hC₂ hne _ h₂ h₂') }
  step_congr s₁ s₂ a hrel := by
    match hrel with
    | ⟨C, hC, h₁, h₂⟩ =>
      match hcov.step_closed C hC a with
      | ⟨C', hC', hmap⟩ => exact ⟨C', hC', hmap s₁ h₁, hmap s₂ h₂⟩
  class_compat q := by
    match hfull q with
    | ⟨C, hC, hq⟩ =>
      match hcov.compat C hC with
      | ⟨y, hy⟩ =>
        refine ⟨y, fun q' ⟨C', hC', hq₁, hq'⟩ => ?_⟩
        cases Classical.em (C = C') with
        | inl heq =>
          rw [← heq] at hq'
          exact hy q' hq'
        | inr hne =>
          exact False.elim (hdisj C C' hC hC' hne q hq hq₁)

theorem disjointFullCover_congruence_inj {X : Type u} {Y : Type v} {S : Type s}
    {A : SpecAutomaton X Y S} {F : (S → Prop) → Prop}
    (hcov : IsClosedCompatibleSetCover A F)
    (hfull : IsFullCover F) (hdisj : IsDisjointFamily F) :
    ∃ f : Quot (disjointFullCover_to_congruence hcov hfull hdisj).rel → { C // F C },
      Injective f := by
  let P := disjointFullCover_to_congruence hcov hfull hdisj
  let pick : S → { C // F C } := fun q => ⟨Classical.choose (hfull q), (Classical.choose_spec (hfull q)).1⟩
  have hpick_mem : ∀ q, (pick q).val q := fun q => (Classical.choose_spec (hfull q)).2
  have hwell : ∀ s₁ s₂, P.rel s₁ s₂ → pick s₁ = pick s₂ := by
    intro s₁ s₂ ⟨C, hC, h₁, h₂⟩
    have e₁ : (pick s₁).val = C := by
      cases Classical.em ((pick s₁).val = C) with
      | inl h => exact h
      | inr hne => exact False.elim (hdisj _ _ (pick s₁).property hC hne s₁ (hpick_mem s₁) h₁)
    have e₂ : (pick s₂).val = C := by
      cases Classical.em ((pick s₂).val = C) with
      | inl h => exact h
      | inr hne => exact False.elim (hdisj _ _ (pick s₂).property hC hne s₂ (hpick_mem s₂) h₂)
    exact Subtype.ext (e₁.trans e₂.symm)
  refine ⟨Quot.lift pick hwell, ?_⟩
  intro x y hxy
  revert y hxy
  revert x
  refine Quot.ind (fun s₁ => ?_)
  intro y
  revert y
  refine Quot.ind (fun s₂ hxy => ?_)
  apply Quot.sound
  refine ⟨(pick s₁).val, (pick s₁).property, hpick_mem s₁, ?_⟩
  have hval : (pick s₁).val = (pick s₂).val := congrArg Subtype.val hxy
  rw [hval]
  exact hpick_mem s₂

def HasCongruenceWithin {X : Type u} {Y : Type v} {S : Type s}
    (A : SpecAutomaton X Y S) (n : Nat) : Prop :=
  ∃ P : CompatCongruence A, FitsIn (Quot P.rel) n

def IsMinCongruenceSize {X : Type u} {Y : Type v} {S : Type s}
    (A : SpecAutomaton X Y S) (n : Nat) : Prop :=
  HasCongruenceWithin A n ∧ ∀ m, m < n → ¬ HasCongruenceWithin A m

noncomputable def minCongruenceSize {X : Type u} {Y : Type v} {S : Type s}
    (A : SpecAutomaton X Y S) : ExtNat :=
  minNatPred (HasCongruenceWithin A)

theorem minCongruenceSize_eq_ofNat {X : Type u} {Y : Type v} {S : Type s}
    {A : SpecAutomaton X Y S} {n : Nat} :
    minCongruenceSize A = ExtNat.ofNat n ↔ IsMinCongruenceSize A n :=
  minNatPred_eq_ofNat

theorem minCongruenceSize_eq_infty {X : Type u} {Y : Type v} {S : Type s}
    {A : SpecAutomaton X Y S} :
    minCongruenceSize A = ExtNat.infty ↔ ∀ n, ¬ HasCongruenceWithin A n :=
  minNatPred_eq_infty

theorem hasSetCoverWithin_of_hasCongruenceWithin {X : Type u} {Y : Type v} {S : Type s}
    {A : SpecAutomaton X Y S} {n : Nat} (h : HasCongruenceWithin A n) :
    HasSetCoverWithin A n := by
  match h with
  | ⟨P, hfit⟩ =>
    exact ⟨congrPartition P, congrPartition_isClosedCover P,
      (fitsIn_of_bijection (congrPartition_bijection P)).mp hfit⟩

theorem minCoverSize_le_minCongruenceSize {X : Type u} {Y : Type v} {S : Type s}
    (A : SpecAutomaton X Y S) :
    ExtNat.le (minCoverSize A) (minCongruenceSize A) :=
  minNatPred_le_of_imp (fun _ => hasSetCoverWithin_of_hasCongruenceWithin)

theorem minOnlineMemory_le_minCongruenceSize {X : Type u} {Y : Type v} {S : Type s}
    {spec : Spec X Y} (A : SpecAutomaton X Y S)
    (hA : ∀ w y, A.spec w y ↔ spec w y) :
    ExtNat.le (minOnlineMemory spec) (minCongruenceSize A) := by
  rw [minOnlineMemory_eq_minCoverSize A hA]
  exact minCoverSize_le_minCongruenceSize A

theorem disjointCover_implies_hasCongruenceWithin {X : Type u} {Y : Type v} {S : Type s}
    {A : SpecAutomaton X Y S} (hreach : A.AllReachable)
    {F : (S → Prop) → Prop} (hcov : IsClosedCompatibleSetCover A F)
    (hdisj : IsDisjointFamily F) {n : Nat} (hfit : FitsIn { C // F C } n) :
    HasCongruenceWithin A n := by
  have hfull : IsFullCover F := fullCover_of_closed_allReachable hreach hcov
  match disjointFullCover_congruence_inj hcov hfull hdisj with
  | ⟨f, hf⟩ =>
    exact ⟨disjointFullCover_to_congruence hcov hfull hdisj, fitsIn_of_inj f hf hfit⟩

/-! ### Preservation and Reflection under Specification Automaton Isomorphisms -/

theorem iso_preserves_hasSetCoverWithin {X : Type u} {Y : Type v} {S₁ : Type s} {S₂ : Type t}
    {A : SpecAutomaton X Y S₁} {B : SpecAutomaton X Y S₂}
    (iso : SpecAutomatonIso A B) {n : Nat} (h : HasSetCoverWithin A n) :
    HasSetCoverWithin B n := by
  match h with
  | ⟨F, hcov, hfit⟩ =>
    let G : (S₂ → Prop) → Prop := fun D => ∃ C, F C ∧ D = fun q => C (iso.bij.invFun q)
    have hG : IsClosedCompatibleSetCover B G :=
      { rooted := match hcov.rooted with
          | ⟨C, hC, hinit⟩ =>
            ⟨fun q => C (iso.bij.invFun q), ⟨C, hC, rfl⟩, by
              change C (iso.bij.invFun B.init)
              rw [iso.inv_init]; exact hinit⟩
        step_closed := fun D ⟨C, hC, hDeq⟩ a =>
          match hcov.step_closed C hC a with
          | ⟨C', hC', hmap⟩ =>
            ⟨fun q => C' (iso.bij.invFun q), ⟨C', hC', rfl⟩, fun q hq => by
              rw [hDeq] at hq
              rw [iso.inv_step]
              exact hmap (iso.bij.invFun q) hq⟩
        compat := fun D ⟨C, hC, hDeq⟩ =>
          match hcov.compat C hC with
          | ⟨y, hy⟩ =>
            ⟨y, fun q hq => by
              rw [hDeq] at hq
              have hacc := (iso.map_acc (iso.bij.invFun q) y).mp (hy (iso.bij.invFun q) hq)
              rw [iso.bij.right_inv] at hacc
              exact hacc⟩ }
    let e : Bijection { C // F C } { D // G D } :=
      { toFun := fun c => ⟨fun q => c.val (iso.bij.invFun q), ⟨c.val, c.property, rfl⟩⟩
        invFun := fun d => ⟨fun q => d.val (iso.bij.toFun q), by
          match d.property with
          | ⟨C, hC, hDeq⟩ =>
            have heq : (fun q => d.val (iso.bij.toFun q)) = C := by
              funext q
              rw [hDeq]; exact congrArg C (iso.bij.left_inv q)
            rw [heq]
            exact hC⟩
        left_inv := fun c => by
          apply Subtype.ext
          funext q
          exact congrArg c.val (iso.bij.left_inv q)
        right_inv := fun d => by
          apply Subtype.ext
          funext q
          exact congrArg d.val (iso.bij.right_inv q) }
    exact ⟨G, hG, (fitsIn_of_bijection e).mp hfit⟩

theorem iso_reflects_hasSetCoverWithin {X : Type u} {Y : Type v} {S₁ : Type s} {S₂ : Type t}
    {A : SpecAutomaton X Y S₁} {B : SpecAutomaton X Y S₂}
    (iso : SpecAutomatonIso A B) {n : Nat} (h : HasSetCoverWithin B n) :
    HasSetCoverWithin A n :=
  iso_preserves_hasSetCoverWithin iso.symm h

def iso_transport_congruence {X : Type u} {Y : Type v} {S₁ : Type s} {S₂ : Type t}
    {A : SpecAutomaton X Y S₁} {B : SpecAutomaton X Y S₂}
    (iso : SpecAutomatonIso A B) (P : CompatCongruence A) : CompatCongruence B where
  rel q₁ q₂ := P.rel (iso.bij.invFun q₁) (iso.bij.invFun q₂)
  iseqv :=
    { refl := fun q => P.iseqv.refl (iso.bij.invFun q)
      symm := fun h => P.iseqv.symm h
      trans := fun h₁ h₂ => P.iseqv.trans h₁ h₂ }
  step_congr q₁ q₂ a h := by
    rw [iso.inv_step, iso.inv_step]
    exact P.step_congr (iso.bij.invFun q₁) (iso.bij.invFun q₂) a h
  class_compat q :=
    match P.class_compat (iso.bij.invFun q) with
    | ⟨y, hy⟩ =>
      ⟨y, fun q' hq' => by
        have hacc := (iso.map_acc (iso.bij.invFun q') y).mp (hy (iso.bij.invFun q') hq')
        rw [iso.bij.right_inv] at hacc
        exact hacc⟩

theorem iso_preserves_hasCongruenceWithin {X : Type u} {Y : Type v} {S₁ : Type s} {S₂ : Type t}
    {A : SpecAutomaton X Y S₁} {B : SpecAutomaton X Y S₂}
    (iso : SpecAutomatonIso A B) {n : Nat} (h : HasCongruenceWithin A n) :
    HasCongruenceWithin B n := by
  match h with
  | ⟨P, hfit⟩ =>
    let Q := iso_transport_congruence iso P
    let e : Bijection (Quot P.rel) (Quot Q.rel) :=
      { toFun := Quot.lift (fun q => Quot.mk Q.rel (iso.bij.toFun q)) (fun q₁ q₂ h12 => by
          apply Quot.sound
          change P.rel (iso.bij.invFun (iso.bij.toFun q₁)) (iso.bij.invFun (iso.bij.toFun q₂))
          rw [iso.bij.left_inv, iso.bij.left_inv]
          exact h12)
        invFun := Quot.lift (fun q => Quot.mk P.rel (iso.bij.invFun q))
          (fun _ _ h12 => Quot.sound h12)
        left_inv := Quot.ind (fun q => congrArg (Quot.mk P.rel) (iso.bij.left_inv q))
        right_inv := Quot.ind (fun q => congrArg (Quot.mk Q.rel) (iso.bij.right_inv q)) }
    exact ⟨Q, (fitsIn_of_bijection e).mp hfit⟩

theorem iso_reflects_hasCongruenceWithin {X : Type u} {Y : Type v} {S₁ : Type s} {S₂ : Type t}
    {A : SpecAutomaton X Y S₁} {B : SpecAutomaton X Y S₂}
    (iso : SpecAutomatonIso A B) {n : Nat} (h : HasCongruenceWithin B n) :
    HasCongruenceWithin A n :=
  iso_preserves_hasCongruenceWithin iso.symm h

theorem iso_minCongruenceSize_eq {X : Type u} {Y : Type v} {S₁ : Type s} {S₂ : Type t}
    {A : SpecAutomaton X Y S₁} {B : SpecAutomaton X Y S₂}
    (iso : SpecAutomatonIso A B) :
    minCongruenceSize A = minCongruenceSize B :=
  minNatPred_congr fun _ =>
    ⟨iso_preserves_hasCongruenceWithin iso, iso_reflects_hasCongruenceWithin iso⟩

/-! ### History Congruences vs Canonical-Quotient Congruences (Coarsening `mnEquiv`) -/

def machineKernelCongruence {X : Type u} {Y : Type v} {Q : Type w}
    {spec : Spec X Y} (M : OnlineMachine X Y Q) (hM : M.Realizes spec) :
    CompatCongruence (historyAutomaton spec) where
  rel u v := M.run u = M.run v
  iseqv :=
    { refl := fun _ => rfl
      symm := fun h => h.symm
      trans := fun h₁ h₂ => h₁.trans h₂ }
  step_congr u v a h := by
    change M.run (u ++ [a]) = M.run (v ++ [a])
    rw [M.run_snoc, M.run_snoc, h]
  class_compat u :=
    ⟨M.eval u, fun v huv => by
      change spec v (M.out (M.run u))
      rw [huv]
      exact hM v⟩

theorem realizableWithin_iff_historyCongruence {X : Type u} {Y : Type v}
    (spec : Spec X Y) (n : Nat) :
    RealizableWithin spec n ↔ HasCongruenceWithin (historyAutomaton spec) n := by
  constructor
  · intro ⟨M, hM⟩
    let P := machineKernelCongruence M hM
    refine ⟨P, ?_⟩
    refine ⟨Quot.lift (fun w => M.run w) (fun _ _ h => h), ?_⟩
    intro x y hxy
    revert y hxy
    revert x
    refine Quot.ind (fun u => ?_)
    intro y
    revert y
    refine Quot.ind (fun v hxy => Quot.sound hxy)
  · intro h
    exact (realizableWithin_iff_hasSetCoverWithin (historyAutomaton spec)
      (historyAutomaton_spec spec) n).mpr (hasSetCoverWithin_of_hasCongruenceWithin h)

theorem minOnlineMemory_eq_minCongruenceSize_history {X : Type u} {Y : Type v}
    (spec : Spec X Y) :
    minOnlineMemory spec = minCongruenceSize (historyAutomaton spec) :=
  minNatPred_congr (realizableWithin_iff_historyCongruence spec)

def CoarsensMN {X : Type u} {Y : Type v} (spec : Spec X Y)
    (P : CompatCongruence (historyAutomaton spec)) : Prop :=
  ∀ u v, mnEquiv spec u v → P.rel u v

theorem mnCongruence_iff_coarseningHistoryCongruence {X : Type u} {Y : Type v}
    (spec : Spec X Y) (n : Nat) :
    HasCongruenceWithin (myhillNerodeAutomaton spec) n ↔
      ∃ P : CompatCongruence (historyAutomaton spec), CoarsensMN spec P ∧ FitsIn (Quot P.rel) n := by
  constructor
  · intro ⟨P, hfit⟩
    let H : CompatCongruence (historyAutomaton spec) :=
      { rel := fun u v => P.rel (Quot.mk (mnEquiv spec) u) (Quot.mk (mnEquiv spec) v)
        iseqv :=
          { refl := fun u => P.iseqv.refl _
            symm := fun h => P.iseqv.symm h
            trans := fun h₁ h₂ => P.iseqv.trans h₁ h₂ }
        step_congr := fun u v a h => P.step_congr _ _ a h
        class_compat := fun u =>
          match P.class_compat (Quot.mk (mnEquiv spec) u) with
          | ⟨y, hy⟩ => ⟨y, fun v huv => hy (Quot.mk (mnEquiv spec) v) huv⟩ }
    have hcoars : CoarsensMN spec H := fun u v huv => by
      change P.rel (Quot.mk (mnEquiv spec) u) (Quot.mk (mnEquiv spec) v)
      rw [Quot.sound huv]
      exact P.iseqv.refl _
    have hinj : Injective (Quot.lift (fun u => Quot.mk P.rel (Quot.mk (mnEquiv spec) u))
        (fun _ _ h => Quot.sound h) : Quot H.rel → Quot P.rel) := by
      intro x y hxy
      revert y hxy
      revert x
      refine Quot.ind (fun u => ?_)
      intro y
      revert y
      refine Quot.ind (fun v hxy => Quot.sound (quot_exact P.iseqv hxy))
    exact ⟨H, hcoars, fitsIn_of_inj _ hinj hfit⟩
  · intro ⟨H, hcoars, hfit⟩
    let liftRel : MNState spec → MNState spec → Prop :=
      Quot.lift (fun u => Quot.lift (fun v => H.rel u v)
        (fun v₁ v₂ hv => propext
          ⟨fun h => H.iseqv.trans h (hcoars v₁ v₂ hv),
           fun h => H.iseqv.trans h (H.iseqv.symm (hcoars v₁ v₂ hv))⟩))
        (fun u₁ u₂ hu => funext (Quot.ind (fun v => propext
          ⟨fun h => H.iseqv.trans (H.iseqv.symm (hcoars u₁ u₂ hu)) h,
           fun h => H.iseqv.trans (hcoars u₁ u₂ hu) h⟩)))
    let P : CompatCongruence (myhillNerodeAutomaton spec) :=
      { rel := liftRel
        iseqv :=
          { refl := Quot.ind (fun u => H.iseqv.refl u)
            symm := fun {x y} h => by
              induction x using Quot.ind with
              | mk u => induction y using Quot.ind with
                | mk v => exact H.iseqv.symm h
            trans := fun {x y z} h₁ h₂ => by
              induction x using Quot.ind with
              | mk u => induction y using Quot.ind with
                | mk v => induction z using Quot.ind with
                  | mk w => exact H.iseqv.trans h₁ h₂ }
        step_congr := fun x y a h => by
          revert y h
          revert x
          refine Quot.ind (fun u => ?_)
          intro y
          revert y
          refine Quot.ind (fun v h => H.step_congr u v a h)
        class_compat := Quot.ind (fun u =>
          match H.class_compat u with
          | ⟨y, hy⟩ => ⟨y, Quot.ind (fun v huv => hy v huv)⟩) }
    have hinj : Injective (Quot.lift (Quot.lift (fun u => Quot.mk H.rel u)
        (fun u v huv => Quot.sound (hcoars u v huv)))
        (fun x y hxy => by
          revert y hxy
          revert x
          refine Quot.ind (fun u => ?_)
          intro y
          revert y
          refine Quot.ind (fun v hxy => Quot.sound hxy)) : Quot P.rel → Quot H.rel) := by
      intro x y hxy
      revert y hxy
      revert x
      refine Quot.ind (fun q₁ => ?_)
      intro y
      revert y
      refine Quot.ind (fun q₂ => ?_)
      revert q₂
      revert q₁
      refine Quot.ind (fun u => ?_)
      intro q₂
      revert q₂
      refine Quot.ind (fun v hxy => Quot.sound (quot_exact H.iseqv hxy))
    exact ⟨P, fitsIn_of_inj _ hinj hfit⟩

/-! ### Selectors and Classical Single-Valued Myhill-Nerode Collapse -/

def IsSelector {X : Type u} {Y : Type v} (spec : Spec X Y) (f : List X → Y) : Prop :=
  ∀ w : List X, spec w (f w)

def singleSpec {X : Type u} {Y : Type v} (f : List X → Y) : Spec X Y :=
  fun w y => y = f w

theorem singleSpec_futureCompatible_subsingleton {X : Type u} {Y : Type v}
    (f : List X → Y) {C : MNState (singleSpec f) → Prop}
    (hfc : FutureCompatible (myhillNerodeAutomaton (singleSpec f)) C) :
    ∀ s₁ s₂, C s₁ → C s₂ → s₁ = s₂ := by
  intro s₁ s₂ h₁ h₂
  revert s₂ h₁ h₂
  revert s₁
  refine Quot.ind (fun u => ?_)
  intro s₂
  revert s₂
  refine Quot.ind (fun v h₁ h₂ => ?_)
  apply Quot.sound
  intro z y
  match hfc z with
  | ⟨y₀, hy₀⟩ =>
    have hu : y₀ = f (u ++ z) := by
      have h := hy₀ (Quot.mk (mnEquiv (singleSpec f)) u) h₁
      rw [mn_runFrom] at h
      exact h
    have hv : y₀ = f (v ++ z) := by
      have h := hy₀ (Quot.mk (mnEquiv (singleSpec f)) v) h₂
      rw [mn_runFrom] at h
      exact h
    have heq : f (u ++ z) = f (v ++ z) := hu.symm.trans hv
    change (y = f (u ++ z)) ↔ (y = f (v ++ z))
    rw [heq]

theorem singleSpec_realizableWithin_iff_mnFitsIn {X : Type u} {Y : Type v}
    (f : List X → Y) (n : Nat) :
    RealizableWithin (singleSpec f) n ↔ FitsIn (MNState (singleSpec f)) n := by
  constructor
  · intro hreal
    have hcov : HasSetCoverWithin (myhillNerodeAutomaton (singleSpec f)) n :=
      hasSetCoverWithin_complete (mn_spec (singleSpec f)) hreal
    match hcov with
    | ⟨F, hF, hfit⟩ =>
      have hfut := futureCompatible_of_closed_cover hF
      have hfull : IsFullCover F := fullCover_of_closed_allReachable (mn_allReachable (singleSpec f)) hF
      let g : MNState (singleSpec f) → { C // F C } :=
        fun q => ⟨Classical.choose (hfull q), (Classical.choose_spec (hfull q)).1⟩
      have hg : Injective g := by
        intro q₁ q₂ heq
        have hmem₁ : (g q₁).val q₁ := (Classical.choose_spec (hfull q₁)).2
        have hmem₂ : (g q₁).val q₂ := by
          rw [congrArg Subtype.val heq]
          exact (Classical.choose_spec (hfull q₂)).2
        exact singleSpec_futureCompatible_subsingleton f (hfut.future_compat _ (g q₁).property) q₁ q₂ hmem₁ hmem₂
      exact fitsIn_of_inj g hg hfit
  · intro ⟨emb, hemb⟩
    let M : OnlineMachine X Y (MNState (singleSpec f)) :=
      { init := (myhillNerodeAutomaton (singleSpec f)).init
        step := (myhillNerodeAutomaton (singleSpec f)).step
        out := Quot.lift f (fun u v huv => by
          have h := huv [] (f u)
          rw [list_append_nil, list_append_nil] at h
          exact h.mp rfl) }
    have hM : M.Realizes (singleSpec f) := by
      intro w
      change M.out ((myhillNerodeAutomaton (singleSpec f)).run w) = f w
      rw [mn_run]
    refine ⟨M.reindexFin emb, fun w => ?_⟩
    rw [M.reindexFin_eval emb hemb w]
    exact hM w

theorem singleSpec_minOnlineMemory_eq_minCongruenceSize {X : Type u} {Y : Type v}
    (f : List X → Y) :
    minOnlineMemory (singleSpec f) = minCongruenceSize (myhillNerodeAutomaton (singleSpec f)) := by
  apply ExtNat.le_antisymm
  · exact minOnlineMemory_le_minCongruenceSize (myhillNerodeAutomaton (singleSpec f)) (mn_spec (singleSpec f))
  · apply minNatPred_le_of_imp
    intro n hreal
    have hfit : FitsIn (MNState (singleSpec f)) n :=
      (singleSpec_realizableWithin_iff_mnFitsIn f n).mp hreal
    let P : CompatCongruence (myhillNerodeAutomaton (singleSpec f)) :=
      { rel := Eq
        iseqv := { refl := fun _ => rfl, symm := fun h => h.symm, trans := fun h₁ h₂ => h₁.trans h₂ }
        step_congr := fun _ _ a h => congrArg (fun q => (myhillNerodeAutomaton (singleSpec f)).step q a) h
        class_compat := Quot.ind (fun w => ⟨f w, fun q' hq' => by rw [← hq']; rfl⟩) }
    have hinj : Injective (Quot.lift (fun q => q) (fun _ _ h => h) : Quot P.rel → MNState (singleSpec f)) := by
      intro x y hxy
      revert y hxy
      revert x
      refine Quot.ind (fun q₁ => ?_)
      intro y
      revert y
      refine Quot.ind (fun q₂ hxy => Quot.sound hxy)
    exact ⟨P, fitsIn_of_inj _ hinj hfit⟩

def HasSelectorMNWithin {X : Type u} {Y : Type v} (spec : Spec X Y) (n : Nat) : Prop :=
  ∃ f : List X → Y, IsSelector spec f ∧ FitsIn (MNState (singleSpec f)) n

noncomputable def minSelectorMNIndex {X : Type u} {Y : Type v} (spec : Spec X Y) : ExtNat :=
  minNatPred (HasSelectorMNWithin spec)

theorem realizableWithin_iff_hasSelectorMNWithin {X : Type u} {Y : Type v}
    (spec : Spec X Y) (n : Nat) :
    RealizableWithin spec n ↔ HasSelectorMNWithin spec n := by
  constructor
  · intro ⟨M, hM⟩
    refine ⟨M.eval, hM, (singleSpec_realizableWithin_iff_mnFitsIn M.eval n).mp ?_⟩
    exact ⟨M, fun _ => rfl⟩
  · intro ⟨f, hsel, hfit⟩
    match (singleSpec_realizableWithin_iff_mnFitsIn f n).mpr hfit with
    | ⟨M, hM⟩ =>
      refine ⟨M, fun w => ?_⟩
      rw [hM w]
      exact hsel w

theorem minOnlineMemory_eq_minSelectorMNIndex {X : Type u} {Y : Type v} (spec : Spec X Y) :
    minOnlineMemory spec = minSelectorMNIndex spec :=
  minNatPred_congr (realizableWithin_iff_hasSelectorMNWithin spec)

/-! ## Section 6: Degenerate Cases and Mealy Online Machines -/

theorem empty_output_no_machine {X : Type u} {Y : Type v} {Q : Type w}
    (hY : Y → False) (M : OnlineMachine X Y Q) : False :=
  hY (M.out M.init)

theorem empty_output_minOnlineMemory_infty {X : Type u} {Y : Type v}
    (hY : Y → False) (spec : Spec X Y) :
    minOnlineMemory spec = ExtNat.infty :=
  minOnlineMemory_eq_infty.mpr fun _ ⟨M, _⟩ => empty_output_no_machine hY M

theorem infeasible_minOnlineMemory_infty {X : Type u} {Y : Type v}
    {spec : Spec X Y} (hinf : ¬ Feasible spec) :
    minOnlineMemory spec = ExtNat.infty :=
  minOnlineMemory_eq_infty.mpr fun _ ⟨M, hM⟩ => hinf (feasible_of_realizes M hM)

theorem realizableWithin_one_iff {X : Type u} {Y : Type v} (spec : Spec X Y) :
    RealizableWithin spec 1 ↔ ∃ y : Y, ∀ w : List X, spec w y := by
  constructor
  · intro ⟨M, hM⟩
    refine ⟨M.out ⟨0, by omega⟩, fun w => ?_⟩
    have hrun : M.run w = ⟨0, by omega⟩ := Fin.ext (by have := (M.run w).isLt; omega)
    have hw := hM w
    unfold OnlineMachine.eval at hw
    rw [hrun] at hw
    exact hw
  · intro ⟨y, hy⟩
    let M : OnlineMachine X Y (Fin 1) :=
      { init := ⟨0, by omega⟩, step := fun _ _ => ⟨0, by omega⟩, out := fun _ => y }
    exact ⟨M, fun w => hy w⟩

theorem minOnlineMemory_eq_one_iff {X : Type u} {Y : Type v} (spec : Spec X Y) :
    minOnlineMemory spec = ExtNat.ofNat 1 ↔ ∃ y : Y, ∀ w : List X, spec w y := by
  rw [minOnlineMemory_eq_ofNat]
  constructor
  · intro ⟨h1, _⟩
    exact (realizableWithin_one_iff spec).mp h1
  · intro h
    refine ⟨(realizableWithin_one_iff spec).mpr h, fun m hm => ?_⟩
    have hm0 : m = 0 := by omega
    subst hm0
    exact realizableWithin_zero spec

theorem empty_input_list_nil {X : Type u} (hX : X → False) (w : List X) : w = [] := by
  cases w with
  | nil => rfl
  | cons a _ => exact False.elim (hX a)

theorem empty_input_minOnlineMemory_one {X : Type u} {Y : Type v}
    (hX : X → False) {spec : Spec X Y} (h0 : ∃ y : Y, spec [] y) :
    minOnlineMemory spec = ExtNat.ofNat 1 := by
  apply (minOnlineMemory_eq_one_iff spec).mpr
  match h0 with
  | ⟨y, hy⟩ =>
    refine ⟨y, fun w => ?_⟩
    rw [empty_input_list_nil hX w]
    exact hy

/-! ### Mealy Online Machines as a Corollary -/

abbrev MealySpec (X : Type u) (Y : Type v) := List X → X → Y → Prop

structure MealyMachine (X : Type u) (Y : Type v) (Q : Type w) where
  init : Q
  step : Q → X → Q
  out : Q → X → Y

def MealyMachine.run {X : Type u} {Y : Type v} {Q : Type w}
    (M : MealyMachine X Y Q) (w : List X) : Q :=
  List.foldl M.step M.init w

def MealyMachine.Realizes {X : Type u} {Y : Type v} {Q : Type w}
    (M : MealyMachine X Y Q) (mspec : MealySpec X Y) : Prop :=
  ∀ w a, mspec w a (M.out (M.run w) a)

def mealyToMooreSpec {X : Type u} {Y : Type v} (mspec : MealySpec X Y) :
    Spec X (X → Y) :=
  fun w f => ∀ a : X, mspec w a (f a)

def MealyMachine.toMoore {X : Type u} {Y : Type v} {Q : Type w}
    (M : MealyMachine X Y Q) : OnlineMachine X (X → Y) Q where
  init := M.init
  step := M.step
  out := M.out

def OnlineMachine.toMealy {X : Type u} {Y : Type v} {Q : Type w}
    (M : OnlineMachine X (X → Y) Q) : MealyMachine X Y Q where
  init := M.init
  step := M.step
  out := M.out

theorem mealy_realizes_iff_moore {X : Type u} {Y : Type v} {Q : Type w}
    (M : MealyMachine X Y Q) (mspec : MealySpec X Y) :
    M.Realizes mspec ↔ M.toMoore.Realizes (mealyToMooreSpec mspec) :=
  Iff.rfl

def MealyRealizableWithin {X : Type u} {Y : Type v} (mspec : MealySpec X Y) (n : Nat) : Prop :=
  ∃ M : MealyMachine X Y (Fin n), M.Realizes mspec

theorem mealyRealizableWithin_iff_hasSetCoverWithin {X : Type u} {Y : Type v} {S : Type s}
    (mspec : MealySpec X Y) (A : SpecAutomaton X (X → Y) S)
    (hA : ∀ w f, A.spec w f ↔ mealyToMooreSpec mspec w f) (n : Nat) :
    MealyRealizableWithin mspec n ↔ HasSetCoverWithin A n := by
  have h1 : MealyRealizableWithin mspec n ↔ RealizableWithin (mealyToMooreSpec mspec) n :=
    ⟨fun ⟨M, hM⟩ => ⟨M.toMoore, hM⟩, fun ⟨M, hM⟩ => ⟨M.toMealy, hM⟩⟩
  exact h1.trans (realizableWithin_iff_hasSetCoverWithin A hA n)

theorem mealy_empty_input_empty_output_realizable_one :
    MealyRealizableWithin (X := Empty) (Y := Empty) (fun _ a _ => Empty.elim a) 1 := by
  refine ⟨{ init := ⟨0, by omega⟩, step := fun q _ => q, out := fun _ a => Empty.elim a }, ?_⟩
  intro _ a
  exact Empty.elim a

/-! ## Section 7: Explicit Counterexamples and Separation Theorems -/

/-! ### 7.1 Separation of Rooted Covers (Operational Reachability) from Full Covers -/

def unreachableBadAutomaton : SpecAutomaton PUnit Bool Bool where
  init := false
  step _ _ := false
  acc st _ := st = false

theorem unreachableBad_minOnlineMemory_one :
    minOnlineMemory unreachableBadAutomaton.spec = ExtNat.ofNat 1 := by
  apply (minOnlineMemory_eq_one_iff unreachableBadAutomaton.spec).mpr
  refine ⟨false, fun w => ?_⟩
  change unreachableBadAutomaton.run w = false
  cases w with
  | nil => rfl
  | cons a rest =>
    have hconst : ∀ (st : Bool) (u : List PUnit),
        unreachableBadAutomaton.runFrom false u = false := by
      intro _ u
      induction u with
      | nil => rfl
      | cons _ t ih => exact ih
    exact hconst false rest

theorem unreachableBad_no_full_compatible_cover :
    ¬ ∃ F : (Bool → Prop) → Prop,
        IsClosedCompatibleSetCover unreachableBadAutomaton F ∧ IsFullCover F := by
  intro ⟨F, hcov, hfull⟩
  match hfull true with
  | ⟨C, hC, htrue⟩ =>
    match hcov.compat C hC with
    | ⟨b, hb⟩ =>
      have hbad : true = false := hb true htrue
      cases hbad

theorem unreachableBad_no_compatCongruence :
    ¬ ∃ _ : CompatCongruence unreachableBadAutomaton, True := by
  intro ⟨P, _⟩
  match P.class_compat true with
  | ⟨b, hb⟩ =>
    have hbad : true = false := hb true (P.iseqv.refl true)
    cases hbad

/-! ### 7.2 Separation of Pairwise Future Compatibility from Block Output Compatibility -/

def pairwiseCounterAutomaton : SpecAutomaton (Fin 3) (Fin 3) (Fin 3) where
  init := ⟨0, by omega⟩
  step _ a := a
  acc st y := st ≠ y

theorem pairwiseCounter_univ_pairwiseFutureCompatible :
    PairwiseFutureCompatible pairwiseCounterAutomaton (fun _ => True) := by
  intro q₁ q₂ _ _ w
  let t₁ := pairwiseCounterAutomaton.runFrom q₁ w
  let t₂ := pairwiseCounterAutomaton.runFrom q₂ w
  cases (inferInstance : Decidable (t₁.val ≠ 0 ∧ t₂.val ≠ 0)) with
  | isTrue h0 =>
    exact ⟨⟨0, by omega⟩, fun h => h0.1 (congrArg Fin.val h), fun h => h0.2 (congrArg Fin.val h)⟩
  | isFalse hn0 =>
    cases (inferInstance : Decidable (t₁.val ≠ 1 ∧ t₂.val ≠ 1)) with
    | isTrue h1 =>
      exact ⟨⟨1, by omega⟩, fun h => h1.1 (congrArg Fin.val h), fun h => h1.2 (congrArg Fin.val h)⟩
    | isFalse hn1 =>
      have ht₁ := t₁.isLt
      have ht₂ := t₂.isLt
      refine ⟨⟨2, by omega⟩, ?_, ?_⟩
      · intro h
        have hv : t₁.val = 2 := congrArg Fin.val h
        have h2 : t₂.val = 0 := by
          cases (inferInstance : Decidable (t₂.val = 0)) with
          | isTrue e => exact e
          | isFalse ne => exact False.elim (hn0 ⟨by omega, ne⟩)
        exact hn1 ⟨by omega, by omega⟩
      · intro h
        have hv : t₂.val = 2 := congrArg Fin.val h
        have h2 : t₁.val = 0 := by
          cases (inferInstance : Decidable (t₁.val = 0)) with
          | isTrue e => exact e
          | isFalse ne => exact False.elim (hn0 ⟨ne, by omega⟩)
        exact hn1 ⟨by omega, by omega⟩

theorem pairwiseCounter_univ_not_outputCompatible :
    ¬ OutputCompatible pairwiseCounterAutomaton (fun _ => True) := by
  intro ⟨y, hy⟩
  exact hy y trivial rfl

theorem pairwiseCounter_not_realizable_one :
    ¬ RealizableWithin pairwiseCounterAutomaton.spec 1 := by
  intro h1
  match (realizableWithin_one_iff pairwiseCounterAutomaton.spec).mp h1 with
  | ⟨y, hy⟩ =>
    have h0 : (⟨0, by omega⟩ : Fin 3) ≠ y := hy []
    have h1' : (⟨1, by omega⟩ : Fin 3) ≠ y := hy [⟨1, by omega⟩]
    have h2 : (⟨2, by omega⟩ : Fin 3) ≠ y := hy [⟨2, by omega⟩]
    have hyLt := y.isLt
    have : y.val = 0 ∨ y.val = 1 ∨ y.val = 2 := by omega
    cases this with
    | inl e0 => exact h0 (Fin.ext e0.symm)
    | inr h12 =>
      cases h12 with
      | inl e1 => exact h1' (Fin.ext e1.symm)
      | inr e2 => exact h2 (Fin.ext e2.symm)

/-! ### 7.3 Bounded Hysteresis Counter Family: Overlapping Covers (2 States) vs Congruence Partitions (`n + 1` States) -/

def clamp (n k : Nat) : Fin (n + 1) :=
  ⟨if k ≤ n then k else n, by
    cases (inferInstance : Decidable (k ≤ n)) with
    | isTrue h => rw [if_pos h]; omega
    | isFalse h => rw [if_neg h]; omega⟩

theorem clamp_val (n k : Nat) : (clamp n k).val = if k ≤ n then k else n := rfl

theorem clamp_of_le (n k : Nat) (h : k ≤ n) : (clamp n k).val = k := by
  rw [clamp_val, if_pos h]

theorem clamp_of_ge (n k : Nat) (h : n ≤ k) : clamp n k = ⟨n, by omega⟩ := by
  apply Fin.ext
  rw [clamp_val]
  cases (inferInstance : Decidable (k ≤ n)) with
  | isTrue hk => rw [if_pos hk]; change k = n; omega
  | isFalse hnk => rw [if_neg hnk]

theorem clamp_add (n a b : Nat) : clamp n ((clamp n a).val + b) = clamp n (a + b) := by
  apply Fin.ext
  rw [clamp_val, clamp_val, clamp_val]
  cases (inferInstance : Decidable (a ≤ n)) with
  | isTrue ha => rw [if_pos ha]
  | isFalse hna =>
    rw [if_neg hna]
    cases (inferInstance : Decidable (n + b ≤ n)) with
    | isTrue hnb =>
      rw [if_pos hnb, if_neg (by omega)]
      omega
    | isFalse hnnb =>
      rw [if_neg hnnb, if_neg (by omega)]

def hysteresisAcc (n : Nat) (st : Fin (n + 1)) (b : Bool) : Prop :=
  (st.val = 0 → b = false) ∧ (st.val = n → b = true)

def hysteresisAutomaton (n : Nat) : SpecAutomaton Bool Bool (Fin (n + 1)) where
  init := ⟨0, by omega⟩
  step st a := match a with
    | false => ⟨st.val - 1, by have := st.isLt; omega⟩
    | true => clamp n (st.val + 1)
  acc := hysteresisAcc n

def hysteresisSpec (n : Nat) : Spec Bool Bool :=
  (hysteresisAutomaton n).spec

theorem hysteresis_runFrom_false (n : Nat) (st : Fin (n + 1)) (k : Nat) :
    (hysteresisAutomaton n).runFrom st (rep false k) =
      ⟨st.val - k, by have := st.isLt; omega⟩ := by
  induction k generalizing st with
  | zero => exact Fin.ext (show st.val = st.val - 0 by omega)
  | succ k ih =>
    change (hysteresisAutomaton n).runFrom ⟨st.val - 1, by have := st.isLt; omega⟩ (rep false k) = _
    rw [ih]
    exact Fin.ext (show st.val - 1 - k = st.val - (k + 1) by omega)

theorem hysteresis_runFrom_true (n : Nat) (st : Fin (n + 1)) (k : Nat) :
    (hysteresisAutomaton n).runFrom st (rep true k) = clamp n (st.val + k) := by
  induction k generalizing st with
  | zero =>
    apply Fin.ext
    rw [clamp_val, if_pos (by have := st.isLt; omega)]
    change st.val = st.val + 0
    omega
  | succ k ih =>
    change (hysteresisAutomaton n).runFrom (clamp n (st.val + 1)) (rep true k) = clamp n (st.val + (k + 1))
    rw [ih, clamp_add]
    exact congrArg (clamp n) (by omega)

theorem hysteresis_run_rep_true (n : Nat) (st : Fin (n + 1)) :
    (hysteresisAutomaton n).run (rep true st.val) = st := by
  unfold SpecAutomaton.run
  rw [hysteresis_runFrom_true]
  apply Fin.ext
  change (clamp n (0 + st.val)).val = st.val
  rw [clamp_of_le n (0 + st.val) (by have := st.isLt; omega)]
  omega

theorem hysteresis_allReachable (n : Nat) : (hysteresisAutomaton n).AllReachable :=
  fun st => ⟨rep true st.val, hysteresis_run_rep_true n st⟩

theorem hysteresis_observable {n : Nat} (hn : 1 ≤ n) :
    (hysteresisAutomaton n).Observable := by
  intro s₁ s₂ h
  have hnotlt : ∀ x y : Fin (n + 1), x.val < y.val →
      (∀ w b, hysteresisAcc n ((hysteresisAutomaton n).runFrom x w) b ↔
              hysteresisAcc n ((hysteresisAutomaton n).runFrom y w) b) → False := by
    intro x y hxy heq
    have hyLt := y.isLt
    let k := n - y.val
    have hfalse_x : hysteresisAcc n ((hysteresisAutomaton n).runFrom x (rep true k)) false := by
      rw [hysteresis_runFrom_true]
      refine ⟨fun _ => rfl, fun htop => ?_⟩
      rw [clamp_of_le n (x.val + k) (by omega)] at htop
      omega
    have hfalse_y : hysteresisAcc n ((hysteresisAutomaton n).runFrom y (rep true k)) false :=
      (heq (rep true k) false).mp hfalse_x
    rw [hysteresis_runFrom_true] at hfalse_y
    have htop_y : (clamp n (y.val + k)).val = n := by
      rw [clamp_of_le n (y.val + k) (by omega)]
      omega
    have hft : false = true := hfalse_y.2 htop_y
    cases hft
  cases (inferInstance : Decidable (s₁.val < s₂.val)) with
  | isTrue hlt => exact False.elim (hnotlt s₁ s₂ hlt h)
  | isFalse hnlt1 =>
    cases (inferInstance : Decidable (s₂.val < s₁.val)) with
    | isTrue hlt => exact False.elim (hnotlt s₂ s₁ hlt (fun w b => (h w b).symm))
    | isFalse hnlt2 => exact Fin.ext (by omega)

def hysteresis_iso_mn {n : Nat} (hn : 1 ≤ n) :
    SpecAutomatonIso (myhillNerodeAutomaton (hysteresisSpec n)) (hysteresisAutomaton n) :=
  isoMyhillNerodeConstructive (hysteresisAutomaton n)
    (fun _ _ => Iff.rfl) (hysteresis_observable hn)
    (fun st => rep true st.val) (hysteresis_run_rep_true n)

/-! ### Explicit 2-Block Overlapping Transition-Closed Compatible Cover -/

def hysteresisBlockLow (n : Nat) : Fin (n + 1) → Prop :=
  fun st => st.val < n

def hysteresisBlockHigh (n : Nat) : Fin (n + 1) → Prop :=
  fun st => 0 < st.val

def hysteresisOverlapFamily (n : Nat) : (Fin (n + 1) → Prop) → Prop :=
  fun C => C = hysteresisBlockLow n ∨ C = hysteresisBlockHigh n

theorem hysteresisOverlapFamily_isClosedCover {n : Nat} (hn : 1 ≤ n) :
    IsClosedCompatibleSetCover (hysteresisAutomaton n) (hysteresisOverlapFamily n) where
  rooted := ⟨hysteresisBlockLow n, Or.inl rfl, by change 0 < n; omega⟩
  step_closed C _ a := by
    cases a with
    | false =>
      refine ⟨hysteresisBlockLow n, Or.inl rfl, fun st _ => ?_⟩
      change st.val - 1 < n
      have := st.isLt
      omega
    | true =>
      refine ⟨hysteresisBlockHigh n, Or.inr rfl, fun st _ => ?_⟩
      change 0 < (clamp n (st.val + 1)).val
      rw [clamp_val]
      cases (inferInstance : Decidable (st.val + 1 ≤ n)) with
      | isTrue hle => rw [if_pos hle]; omega
      | isFalse hnle => rw [if_neg hnle]; omega
  compat C hC := by
    cases hC with
    | inl hlow =>
      refine ⟨false, fun st hst => ?_⟩
      rw [hlow] at hst
      exact ⟨fun _ => rfl, fun htop => by change st.val < n at hst; omega⟩
    | inr hhigh =>
      refine ⟨true, fun st hst => ?_⟩
      rw [hhigh] at hst
      exact ⟨fun hzero => by change 0 < st.val at hst; omega, fun _ => rfl⟩

theorem hysteresisOverlapFamily_overlaps {n : Nat} (hn : 2 ≤ n) :
    ¬ IsDisjointFamily (hysteresisOverlapFamily n) := by
  intro hdisj
  have hne : hysteresisBlockLow n ≠ hysteresisBlockHigh n := by
    intro heq
    have h0 : hysteresisBlockLow n ⟨0, by omega⟩ := by change 0 < n; omega
    rw [heq] at h0
    change 0 < 0 at h0
    omega
  exact hdisj (hysteresisBlockLow n) (hysteresisBlockHigh n) (Or.inl rfl) (Or.inr rfl) hne
    ⟨1, by omega⟩ (by change 1 < n; omega) (by change 0 < 1; omega)

def hysteresisTwoStateMachine (n : Nat) : OnlineMachine Bool Bool (Fin 2) where
  init := ⟨0, by omega⟩
  step _ a := match a with | false => ⟨0, by omega⟩ | true => ⟨1, by omega⟩
  out q := match q.val with | 0 => false | _ => true

def hysteresisEffectiveCover {n : Nat} (hn : 1 ≤ n) :
    EffectiveClosedCover (hysteresisAutomaton n) (Fin 2) where
  block i := match i.val with | 0 => hysteresisBlockLow n | _ => hysteresisBlockHigh n
  initIdx := ⟨0, by omega⟩
  init_mem := by change 0 < n; omega
  nextIdx _ a := match a with | false => ⟨0, by omega⟩ | true => ⟨1, by omega⟩
  step_closed _ a st _ := by
    cases a with
    | false =>
      change st.val - 1 < n
      have := st.isLt
      omega
    | true =>
      change 0 < (clamp n (st.val + 1)).val
      rw [clamp_val]
      cases (inferInstance : Decidable (st.val + 1 ≤ n)) with
      | isTrue hle => rw [if_pos hle]; omega
      | isFalse hnle => rw [if_neg hnle]; omega
  outWitness i := match i.val with | 0 => false | _ => true
  compat i st hst := by
    match i with
    | ⟨0, _⟩ => exact ⟨fun _ => rfl, fun htop => by change st.val < n at hst; omega⟩
    | ⟨1, _⟩ => exact ⟨fun hzero => by change 0 < st.val at hst; omega, fun _ => rfl⟩
    | ⟨k + 2, hlt⟩ => omega

theorem hysteresis_realizable_two {n : Nat} (hn : 1 ≤ n) :
    RealizableWithin (hysteresisSpec n) 2 :=
  ⟨OnlineMachine.ofEffectiveCover (hysteresisEffectiveCover hn),
    ofEffectiveCover_sound (fun _ _ => Iff.rfl) (hysteresisEffectiveCover hn)⟩

theorem hysteresis_not_realizable_one {n : Nat} (hn : 1 ≤ n) :
    ¬ RealizableWithin (hysteresisSpec n) 1 := by
  intro h1
  match (realizableWithin_one_iff (hysteresisSpec n)).mp h1 with
  | ⟨b, hb⟩ =>
    have h0 : b = false := (hb []).1 rfl
    have htop_run : (hysteresisAutomaton n).run (rep true n) = ⟨n, by omega⟩ :=
      hysteresis_run_rep_true n ⟨n, by omega⟩
    have hn_acc := hb (rep true n)
    unfold hysteresisSpec SpecAutomaton.spec at hn_acc
    rw [htop_run] at hn_acc
    have htop : b = true := hn_acc.2 rfl
    rw [h0] at htop
    cases htop

theorem hysteresis_isMinOnlineMemory_two {n : Nat} (hn : 1 ≤ n) :
    IsMinOnlineMemory (hysteresisSpec n) 2 := by
  refine ⟨hysteresis_realizable_two hn, fun m hm => ?_⟩
  have hcases : m = 0 ∨ m = 1 := by omega
  cases hcases with
  | inl e0 => subst e0; exact realizableWithin_zero (hysteresisSpec n)
  | inr e1 => subst e1; exact hysteresis_not_realizable_one hn

theorem hysteresis_minOnlineMemory_two {n : Nat} (hn : 1 ≤ n) :
    minOnlineMemory (hysteresisSpec n) = ExtNat.ofNat 2 :=
  minOnlineMemory_eq_ofNat.mpr (hysteresis_isMinOnlineMemory_two hn)

theorem hysteresis_minCoverSize_mn_two {n : Nat} (hn : 1 ≤ n) :
    minCoverSize (myhillNerodeAutomaton (hysteresisSpec n)) = ExtNat.ofNat 2 := by
  rw [← minOnlineMemory_eq_minCoverSize_myhillNerode]
  exact hysteresis_minOnlineMemory_two hn

/-! ### Every Compatible Congruence on `hysteresisAutomaton n` Is Equality (Size `n + 1`) -/

theorem hysteresis_congr_eq {n : Nat} (hn : 1 ≤ n)
    (P : CompatCongruence (hysteresisAutomaton n)) :
    ∀ x y : Fin (n + 1), P.rel x y → x = y := by
  have hnot0n : ¬ P.rel ⟨0, by omega⟩ ⟨n, by omega⟩ := by
    intro h0n
    match P.class_compat ⟨0, by omega⟩ with
    | ⟨b, hb⟩ =>
      have h0 : b = false := (hb ⟨0, by omega⟩ (P.iseqv.refl _)).1 rfl
      have htop : b = true := (hb ⟨n, by omega⟩ h0n).2 rfl
      rw [h0] at htop
      cases htop
  have hnotlt : ∀ x y : Fin (n + 1), x.val < y.val → P.rel x y → False := by
    intro x y hxy hrel
    have hxLt := x.isLt
    have hyLt := y.isLt
    let d := y.val - x.val
    have hd1 : 1 ≤ d := by omega
    have hdn : d ≤ n := by omega
    have h0d : P.rel ⟨0, by omega⟩ ⟨d, by omega⟩ := by
      have hshift := P.runFrom_congr hrel (rep false x.val)
      rw [hysteresis_runFrom_false, hysteresis_runFrom_false] at hshift
      have e1 : (⟨x.val - x.val, by omega⟩ : Fin (n + 1)) = ⟨0, by omega⟩ := Fin.ext (show x.val - x.val = 0 by omega)
      have e2 : (⟨y.val - x.val, by omega⟩ : Fin (n + 1)) = ⟨d, by omega⟩ := Fin.ext rfl
      rw [e1, e2] at hshift
      exact hshift
    have hclimb : ∀ m : Nat, ∃ r : Nat, m ≤ r ∧ P.rel ⟨0, by omega⟩ (clamp n r) := by
      intro m
      induction m with
      | zero =>
        refine ⟨0, Nat.le_refl 0, ?_⟩
        have e0 : clamp n 0 = ⟨0, by omega⟩ := Fin.ext (clamp_of_le n 0 (by omega))
        rw [e0]
        exact P.iseqv.refl _
      | succ m ih =>
        match ih with
        | ⟨r, hmr, h0r⟩ =>
          have hstep := P.runFrom_congr h0d (rep true r)
          rw [hysteresis_runFrom_true, hysteresis_runFrom_true] at hstep
          have e0 : clamp n (0 + r) = clamp n r := congrArg (clamp n) (by omega)
          rw [e0] at hstep
          exact ⟨d + r, by omega, P.iseqv.trans h0r hstep⟩
    match hclimb n with
    | ⟨r, hnr, h0r⟩ =>
      rw [clamp_of_ge n r hnr] at h0r
      exact hnot0n h0r
  intro x y hrel
  cases (inferInstance : Decidable (x.val < y.val)) with
  | isTrue hlt => exact False.elim (hnotlt x y hlt hrel)
  | isFalse hnlt1 =>
    cases (inferInstance : Decidable (y.val < x.val)) with
    | isTrue hlt => exact False.elim (hnotlt y x hlt (P.iseqv.symm hrel))
    | isFalse hnlt2 => exact Fin.ext (by omega)

theorem hysteresis_hasCongruenceWithin_iff {n : Nat} (hn : 1 ≤ n) (m : Nat) :
    HasCongruenceWithin (hysteresisAutomaton n) m ↔ n + 1 ≤ m := by
  constructor
  · intro ⟨P, hfit⟩
    have hinj : Injective (Quot.mk P.rel : Fin (n + 1) → Quot P.rel) :=
      fun x y hxy => hysteresis_congr_eq hn P x y (quot_exact P.iseqv hxy)
    exact (fitsIn_fin_iff (n + 1) m).mp (fitsIn_of_inj _ hinj hfit)
  · intro hle
    let P : CompatCongruence (hysteresisAutomaton n) :=
      { rel := Eq
        iseqv := { refl := fun _ => rfl, symm := fun h => h.symm, trans := fun h₁ h₂ => h₁.trans h₂ }
        step_congr := fun _ _ a h => congrArg (fun st => (hysteresisAutomaton n).step st a) h
        class_compat := fun st => by
          cases (inferInstance : Decidable (st.val = 0)) with
          | isTrue h0 =>
            refine ⟨false, fun st' hst' => ?_⟩
            rw [← hst']
            exact ⟨fun _ => rfl, fun htop => by omega⟩
          | isFalse hn0 =>
            refine ⟨true, fun st' hst' => ?_⟩
            rw [← hst']
            exact ⟨fun h0 => False.elim (hn0 h0), fun _ => rfl⟩ }
    have hinj : Injective (Quot.lift (fun st => st) (fun _ _ h => h) : Quot P.rel → Fin (n + 1)) := by
      intro x y hxy
      revert y hxy
      revert x
      refine Quot.ind (fun s₁ => ?_)
      intro y
      revert y
      refine Quot.ind (fun s₂ hxy => Quot.sound hxy)
    exact ⟨P, fitsIn_of_inj _ hinj ((fitsIn_fin_iff (n + 1) m).mpr hle)⟩

theorem hysteresis_minCongruenceSize_mn {n : Nat} (hn : 1 ≤ n) :
    minCongruenceSize (myhillNerodeAutomaton (hysteresisSpec n)) = ExtNat.ofNat (n + 1) := by
  rw [iso_minCongruenceSize_eq (hysteresis_iso_mn hn)]
  apply minCongruenceSize_eq_ofNat.mpr
  refine ⟨(hysteresis_hasCongruenceWithin_iff hn (n + 1)).mpr (Nat.le_refl _), fun m hm hc => ?_⟩
  have hle := (hysteresis_hasCongruenceWithin_iff hn m).mp hc
  omega

theorem hysteresis_overlapping_strictly_beats_congruence {n : Nat} (hn : 2 ≤ n) :
    minOnlineMemory (hysteresisSpec n) = ExtNat.ofNat 2 ∧
    minCoverSize (myhillNerodeAutomaton (hysteresisSpec n)) = ExtNat.ofNat 2 ∧
    minCongruenceSize (myhillNerodeAutomaton (hysteresisSpec n)) = ExtNat.ofNat (n + 1) ∧
    ExtNat.lt (minCoverSize (myhillNerodeAutomaton (hysteresisSpec n)))
              (minCongruenceSize (myhillNerodeAutomaton (hysteresisSpec n))) := by
  have hn1 : 1 ≤ n := by omega
  have h1 := hysteresis_minOnlineMemory_two hn1
  have h2 := hysteresis_minCoverSize_mn_two hn1
  have h3 := hysteresis_minCongruenceSize_mn hn1
  refine ⟨h1, h2, h3, ?_⟩
  rw [h2, h3]
  change 2 < n + 1
  omega

theorem hysteresis_minimal_example_2_vs_3 :
    minOnlineMemory (hysteresisSpec 2) = ExtNat.ofNat 2 ∧
    minCoverSize (myhillNerodeAutomaton (hysteresisSpec 2)) = ExtNat.ofNat 2 ∧
    minCongruenceSize (myhillNerodeAutomaton (hysteresisSpec 2)) = ExtNat.ofNat 3 := by
  have h := hysteresis_overlapping_strictly_beats_congruence (n := 2) (by omega)
  exact ⟨h.1, h.2.1, h.2.2.1⟩

theorem hysteresis_every_small_cover_overlaps {n : Nat} (hn : 2 ≤ n)
    {F : (MNState (hysteresisSpec n) → Prop) → Prop}
    (hcov : IsClosedCompatibleSetCover (myhillNerodeAutomaton (hysteresisSpec n)) F)
    (hfit : FitsIn { C // F C } n) :
    ¬ IsDisjointFamily F := by
  intro hdisj
  have hc : HasCongruenceWithin (myhillNerodeAutomaton (hysteresisSpec n)) n :=
    disjointCover_implies_hasCongruenceWithin (mn_allReachable (hysteresisSpec n)) hcov hdisj hfit
  have hc' : HasCongruenceWithin (hysteresisAutomaton n) n :=
    iso_preserves_hasCongruenceWithin (hysteresis_iso_mn (by omega)) hc
  have hle := (hysteresis_hasCongruenceWithin_iff (by omega) n).mp hc'
  omega

theorem hysteresis_every_minimal_machine_splits_mn {n : Nat} (hn : 2 ≤ n)
    (M : OnlineMachine Bool Bool (Fin 2)) (hM : M.Realizes (hysteresisSpec n)) :
    ∃ u v : List Bool, mnEquiv (hysteresisSpec n) u v ∧ M.run u ≠ M.run v := by
  cases Classical.em (∃ u v : List Bool, mnEquiv (hysteresisSpec n) u v ∧ M.run u ≠ M.run v) with
  | inl hex => exact hex
  | inr hnex =>
    exfalso
    let H := machineKernelCongruence M hM
    have hcoars : CoarsensMN (hysteresisSpec n) H := by
      intro u v huv
      cases Classical.em (M.run u = M.run v) with
      | inl heq => exact heq
      | inr hne => exact False.elim (hnex ⟨u, v, huv, hne⟩)
    have hfit : FitsIn (Quot H.rel) 2 := by
      refine ⟨Quot.lift (fun w => M.run w) (fun _ _ h => h), ?_⟩
      intro x y hxy
      revert y hxy
      revert x
      refine Quot.ind (fun u => ?_)
      intro y
      revert y
      refine Quot.ind (fun v hxy => Quot.sound hxy)
    have hmn : HasCongruenceWithin (myhillNerodeAutomaton (hysteresisSpec n)) 2 :=
      (mnCongruence_iff_coarseningHistoryCongruence (hysteresisSpec n) 2).mpr ⟨H, hcoars, hfit⟩
    have hc : HasCongruenceWithin (hysteresisAutomaton n) 2 :=
      iso_preserves_hasCongruenceWithin (hysteresis_iso_mn (by omega)) hmn
    have hle := (hysteresis_hasCongruenceWithin_iff (by omega) 2).mp hc
    omega

/-! ### 7.4 Finite-vs-Infinite Separation (2-State Overlapping Cover vs Infinite Congruence Quotient) -/

inductive UnbInput where
  | dec : UnbInput
  | inc : UnbInput
  | bump : UnbInput
deriving DecidableEq

inductive UnbState where
  | setup (n : Nat) : UnbState
  | run (m : Nat) (st : Fin (m + 3)) : UnbState

def unbStep (q : UnbState) (a : UnbInput) : UnbState :=
  match q, a with
  | UnbState.setup n, UnbInput.bump => UnbState.setup (n + 1)
  | UnbState.setup n, UnbInput.dec => UnbState.run n ⟨0, by omega⟩
  | UnbState.setup n, UnbInput.inc => UnbState.run n ⟨n + 2, by omega⟩
  | UnbState.run m st, UnbInput.bump => UnbState.run m st
  | UnbState.run m st, UnbInput.dec => UnbState.run m ⟨st.val - 1, by have := st.isLt; omega⟩
  | UnbState.run m st, UnbInput.inc => UnbState.run m (clamp (m + 2) (st.val + 1))

def unbAcc (q : UnbState) (b : Bool) : Prop :=
  match q with
  | UnbState.setup _ => True
  | UnbState.run m st => hysteresisAcc (m + 2) st b

def unboundedHysteresisAutomaton : SpecAutomaton UnbInput Bool UnbState where
  init := UnbState.setup 0
  step := unbStep
  acc := unbAcc

def unboundedHysteresisSpec : Spec UnbInput Bool :=
  unboundedHysteresisAutomaton.spec

theorem unb_runFrom_bump_setup (n k : Nat) :
    unboundedHysteresisAutomaton.runFrom (UnbState.setup n) (rep UnbInput.bump k) =
      UnbState.setup (n + k) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    change unboundedHysteresisAutomaton.runFrom (UnbState.setup (n + 1)) (rep UnbInput.bump k) =
      UnbState.setup (n + (k + 1))
    rw [ih (n + 1)]
    exact congrArg UnbState.setup (by omega)

theorem unb_runFrom_bump_run (m : Nat) (st : Fin (m + 3)) (k : Nat) :
    unboundedHysteresisAutomaton.runFrom (UnbState.run m st) (rep UnbInput.bump k) =
      UnbState.run m st := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem unb_runFrom_dec_run (m : Nat) (st : Fin (m + 3)) (k : Nat) :
    unboundedHysteresisAutomaton.runFrom (UnbState.run m st) (rep UnbInput.dec k) =
      UnbState.run m ⟨st.val - k, by have := st.isLt; omega⟩ := by
  induction k generalizing st with
  | zero => exact congrArg (UnbState.run m) (Fin.ext (show st.val = st.val - 0 by omega))
  | succ k ih =>
    change unboundedHysteresisAutomaton.runFrom
      (UnbState.run m ⟨st.val - 1, by have := st.isLt; omega⟩) (rep UnbInput.dec k) = _
    rw [ih]
    exact congrArg (UnbState.run m) (Fin.ext (show st.val - 1 - k = st.val - (k + 1) by omega))

theorem unb_runFrom_inc_run (m : Nat) (st : Fin (m + 3)) (k : Nat) :
    unboundedHysteresisAutomaton.runFrom (UnbState.run m st) (rep UnbInput.inc k) =
      UnbState.run m (clamp (m + 2) (st.val + k)) := by
  induction k generalizing st with
  | zero =>
    apply congrArg (UnbState.run m)
    apply Fin.ext
    rw [clamp_val, if_pos (by have := st.isLt; omega)]
    change st.val = st.val + 0
    omega
  | succ k ih =>
    change unboundedHysteresisAutomaton.runFrom
      (UnbState.run m (clamp (m + 2) (st.val + 1))) (rep UnbInput.inc k) = _
    rw [ih, clamp_add]
    exact congrArg (fun x => UnbState.run m (clamp (m + 2) x)) (by omega)

def unbReachWord : UnbState → List UnbInput
  | UnbState.setup n => rep UnbInput.bump n
  | UnbState.run m st => rep UnbInput.bump m ++ [UnbInput.dec] ++ rep UnbInput.inc st.val

theorem unb_run_reachWord (q : UnbState) :
    unboundedHysteresisAutomaton.run (unbReachWord q) = q := by
  cases q with
  | setup n =>
    change unboundedHysteresisAutomaton.runFrom (UnbState.setup 0) (rep UnbInput.bump n) = _
    rw [unb_runFrom_bump_setup]
    exact congrArg UnbState.setup (by omega)
  | run m st =>
    change unboundedHysteresisAutomaton.runFrom (UnbState.setup 0)
      (rep UnbInput.bump m ++ [UnbInput.dec] ++ rep UnbInput.inc st.val) = _
    rw [SpecAutomaton.runFrom_append, SpecAutomaton.runFrom_append, unb_runFrom_bump_setup]
    have e0 : 0 + m = m := by omega
    rw [e0]
    change unboundedHysteresisAutomaton.runFrom (UnbState.run m ⟨0, by omega⟩) (rep UnbInput.inc st.val) =
      UnbState.run m st
    rw [unb_runFrom_inc_run]
    apply congrArg (UnbState.run m)
    apply Fin.ext
    rw [clamp_of_le (m + 2) (0 + st.val) (by have := st.isLt; omega)]
    omega

theorem unb_observable : unboundedHysteresisAutomaton.Observable := by
  have hsetup_lt : ∀ n₁ n₂ : Nat, n₁ < n₂ →
      (∀ w b, unbAcc (unboundedHysteresisAutomaton.runFrom (UnbState.setup n₁) w) b ↔
              unbAcc (unboundedHysteresisAutomaton.runFrom (UnbState.setup n₂) w) b) → False := by
    intro n₁ n₂ hlt h
    let w := [UnbInput.dec] ++ rep UnbInput.inc (n₁ + 2)
    have h2 : unbAcc (unboundedHysteresisAutomaton.runFrom (UnbState.setup n₂) w) false := by
      change unbAcc (unboundedHysteresisAutomaton.runFrom (UnbState.run n₂ ⟨0, by omega⟩)
        (rep UnbInput.inc (n₁ + 2))) false
      rw [unb_runFrom_inc_run]
      refine ⟨fun _ => rfl, fun htop => ?_⟩
      rw [clamp_of_le (n₂ + 2) (0 + (n₁ + 2)) (by omega)] at htop
      omega
    have h1 : unbAcc (unboundedHysteresisAutomaton.runFrom (UnbState.setup n₁) w) false :=
      (h w false).mpr h2
    change unbAcc (unboundedHysteresisAutomaton.runFrom (UnbState.run n₁ ⟨0, by omega⟩)
      (rep UnbInput.inc (n₁ + 2))) false at h1
    rw [unb_runFrom_inc_run] at h1
    have htop1 : (clamp (n₁ + 2) (0 + (n₁ + 2))).val = n₁ + 2 := by
      rw [clamp_of_le (n₁ + 2) (0 + (n₁ + 2)) (by omega)]
      omega
    have hft : false = true := h1.2 htop1
    cases hft
  have hsetup_run : ∀ (n m : Nat) (st : Fin (m + 3)),
      (∀ w b, unbAcc (unboundedHysteresisAutomaton.runFrom (UnbState.setup n) w) b ↔
              unbAcc (unboundedHysteresisAutomaton.runFrom (UnbState.run m st) w) b) → False := by
    intro n m st h
    let w := rep UnbInput.bump (m + 1) ++ [UnbInput.dec] ++ rep UnbInput.inc (m + 2)
    have hsetup : unbAcc (unboundedHysteresisAutomaton.runFrom (UnbState.setup n) w) false := by
      dsimp only [w]
      rw [SpecAutomaton.runFrom_append, SpecAutomaton.runFrom_append, unb_runFrom_bump_setup]
      change unbAcc (unboundedHysteresisAutomaton.runFrom (UnbState.run (n + (m + 1)) ⟨0, by omega⟩)
        (rep UnbInput.inc (m + 2))) false
      rw [unb_runFrom_inc_run]
      refine ⟨fun _ => rfl, fun htop => ?_⟩
      rw [clamp_of_le (n + (m + 1) + 2) (0 + (m + 2)) (by omega)] at htop
      omega
    have hrun : unbAcc (unboundedHysteresisAutomaton.runFrom (UnbState.run m st) w) false :=
      (h w false).mp hsetup
    dsimp only [w] at hrun
    rw [SpecAutomaton.runFrom_append, SpecAutomaton.runFrom_append, unb_runFrom_bump_run] at hrun
    change unbAcc (unboundedHysteresisAutomaton.runFrom
      (UnbState.run m ⟨st.val - 1, by have := st.isLt; omega⟩) (rep UnbInput.inc (m + 2))) false at hrun
    rw [unb_runFrom_inc_run] at hrun
    rw [clamp_of_ge (m + 2) (st.val - 1 + (m + 2)) (by omega)] at hrun
    have hft : false = true := hrun.2 rfl
    cases hft
  intro q₁ q₂ h
  cases q₁ with
  | setup n₁ =>
    cases q₂ with
    | setup n₂ =>
      cases (inferInstance : Decidable (n₁ < n₂)) with
      | isTrue hlt => exact False.elim (hsetup_lt n₁ n₂ hlt h)
      | isFalse hn1 =>
        cases (inferInstance : Decidable (n₂ < n₁)) with
        | isTrue hlt => exact False.elim (hsetup_lt n₂ n₁ hlt (fun w b => (h w b).symm))
        | isFalse hn2 => exact congrArg UnbState.setup (by omega)
    | run m st => exact False.elim (hsetup_run n₁ m st h)
  | run m₁ s₁ =>
    cases q₂ with
    | setup n₂ => exact False.elim (hsetup_run n₂ m₁ s₁ (fun w b => (h w b).symm))
    | run m₂ s₂ =>
      have hs_le : ∀ (a b : Nat) (x : Fin (a + 3)) (y : Fin (b + 3)),
          (∀ w c, unbAcc (unboundedHysteresisAutomaton.runFrom (UnbState.run a x) w) c ↔
                  unbAcc (unboundedHysteresisAutomaton.runFrom (UnbState.run b y) w) c) →
          y.val ≤ x.val := by
        intro a b x y hxy
        cases (inferInstance : Decidable (y.val ≤ x.val)) with
        | isTrue hle => exact hle
        | isFalse hnle =>
          have hy_true : unbAcc (unboundedHysteresisAutomaton.runFrom (UnbState.run b y)
              (rep UnbInput.dec x.val)) true := by
            rw [unb_runFrom_dec_run]
            exact ⟨fun h0 => by change y.val - x.val = 0 at h0; omega, fun _ => rfl⟩
          have hx_true : unbAcc (unboundedHysteresisAutomaton.runFrom (UnbState.run a x)
              (rep UnbInput.dec x.val)) true := (hxy (rep UnbInput.dec x.val) true).mpr hy_true
          rw [unb_runFrom_dec_run] at hx_true
          have htf : true = false := hx_true.1 (show x.val - x.val = 0 by omega)
          cases htf
      have hsval : s₁.val = s₂.val := by
        have h1 := hs_le m₁ m₂ s₁ s₂ h
        have h2 := hs_le m₂ m₁ s₂ s₁ (fun w c => (h w c).symm)
        omega
      have hm_le : ∀ (a b : Nat) (x : Fin (a + 3)) (y : Fin (b + 3)), x.val = y.val →
          (∀ w c, unbAcc (unboundedHysteresisAutomaton.runFrom (UnbState.run a x) w) c ↔
                  unbAcc (unboundedHysteresisAutomaton.runFrom (UnbState.run b y) w) c) →
          b ≤ a := by
        intro a b x y hxv hxy
        have hxLt := x.isLt
        have hyLt := y.isLt
        cases (inferInstance : Decidable (b ≤ a)) with
        | isTrue hle => exact hle
        | isFalse hnle =>
          let k := a + 2 - x.val
          have hy_false : unbAcc (unboundedHysteresisAutomaton.runFrom (UnbState.run b y)
              (rep UnbInput.inc k)) false := by
            rw [unb_runFrom_inc_run]
            refine ⟨fun _ => rfl, fun htop => ?_⟩
            rw [clamp_of_le (b + 2) (y.val + k) (by omega)] at htop
            omega
          have hx_false : unbAcc (unboundedHysteresisAutomaton.runFrom (UnbState.run a x)
              (rep UnbInput.inc k)) false := (hxy (rep UnbInput.inc k) false).mpr hy_false
          rw [unb_runFrom_inc_run] at hx_false
          have htop_x : (clamp (a + 2) (x.val + k)).val = a + 2 := by
            rw [clamp_of_le (a + 2) (x.val + k) (by omega)]
            omega
          have hft : false = true := hx_false.2 htop_x
          cases hft
      have hmeq : m₁ = m₂ := by
        have h1 := hm_le m₁ m₂ s₁ s₂ hsval h
        have h2 := hm_le m₂ m₁ s₂ s₁ hsval.symm (fun w c => (h w c).symm)
        omega
      subst hmeq
      exact congrArg (UnbState.run m₁) (Fin.ext hsval)

def unb_iso_mn :
    SpecAutomatonIso (myhillNerodeAutomaton unboundedHysteresisSpec) unboundedHysteresisAutomaton :=
  isoMyhillNerodeConstructive unboundedHysteresisAutomaton
    (fun _ _ => Iff.rfl) unb_observable unbReachWord unb_run_reachWord

def unbEffectiveCover : EffectiveClosedCover unboundedHysteresisAutomaton (Fin 2) where
  block i q := match i.val, q with
    | 0, UnbState.setup _ => True
    | 0, UnbState.run m st => st.val < m + 2
    | _, UnbState.setup _ => True
    | _, UnbState.run _ st => 0 < st.val
  initIdx := ⟨0, by omega⟩
  init_mem := trivial
  nextIdx i a := match a with
    | UnbInput.bump => i
    | UnbInput.dec => ⟨0, by omega⟩
    | UnbInput.inc => ⟨1, by omega⟩
  step_closed i a q hq := by
    cases a with
    | bump =>
      match i with
      | ⟨0, _⟩ => cases q <;> exact hq
      | ⟨1, _⟩ => cases q <;> exact hq
      | ⟨k + 2, hlt⟩ => omega
    | dec =>
      cases q with
      | setup n => change 0 < n + 2; omega
      | run m st =>
        change st.val - 1 < m + 2
        have := st.isLt
        omega
    | inc =>
      cases q with
      | setup n => change 0 < n + 2; omega
      | run m st =>
        change 0 < (clamp (m + 2) (st.val + 1)).val
        rw [clamp_val]
        cases (inferInstance : Decidable (st.val + 1 ≤ m + 2)) with
        | isTrue hle => rw [if_pos hle]; omega
        | isFalse hnle => rw [if_neg hnle]; omega
  outWitness i := match i.val with | 0 => false | _ => true
  compat i q hq := by
    match i with
    | ⟨0, _⟩ =>
      cases q with
      | setup _ => trivial
      | run m st => exact ⟨fun _ => rfl, fun htop => by change st.val < m + 2 at hq; omega⟩
    | ⟨1, _⟩ =>
      cases q with
      | setup _ => trivial
      | run m st => exact ⟨fun h0 => by change 0 < st.val at hq; omega, fun _ => rfl⟩
    | ⟨k + 2, hlt⟩ => omega

theorem unb_minOnlineMemory_two :
    minOnlineMemory unboundedHysteresisSpec = ExtNat.ofNat 2 := by
  apply minOnlineMemory_eq_ofNat.mpr
  refine ⟨⟨OnlineMachine.ofEffectiveCover unbEffectiveCover,
    ofEffectiveCover_sound (fun _ _ => Iff.rfl) unbEffectiveCover⟩, fun m hm => ?_⟩
  have hcases : m = 0 ∨ m = 1 := by omega
  cases hcases with
  | inl e0 => subst e0; exact realizableWithin_zero unboundedHysteresisSpec
  | inr e1 =>
    subst e1
    intro h1
    match (realizableWithin_one_iff unboundedHysteresisSpec).mp h1 with
    | ⟨b, hb⟩ =>
      have hdec : b = false := (hb [UnbInput.dec]).1 rfl
      have hinc : b = true := (hb [UnbInput.inc]).2 rfl
      rw [hdec] at hinc
      cases hinc

def unbSliceCongruence (P : CompatCongruence unboundedHysteresisAutomaton) (k : Nat) :
    CompatCongruence (hysteresisAutomaton (k + 2)) where
  rel x y := P.rel (UnbState.run k x) (UnbState.run k y)
  iseqv :=
    { refl := fun x => P.iseqv.refl (UnbState.run k x)
      symm := fun h => P.iseqv.symm h
      trans := fun h₁ h₂ => P.iseqv.trans h₁ h₂ }
  step_congr x y a h := by
    cases a with
    | false => exact P.step_congr (UnbState.run k x) (UnbState.run k y) UnbInput.dec h
    | true => exact P.step_congr (UnbState.run k x) (UnbState.run k y) UnbInput.inc h
  class_compat x :=
    match P.class_compat (UnbState.run k x) with
    | ⟨b, hb⟩ => ⟨b, fun y hxy => hb (UnbState.run k y) hxy⟩

theorem unb_no_finite_congruence (k : Nat) :
    ¬ HasCongruenceWithin (myhillNerodeAutomaton unboundedHysteresisSpec) k := by
  intro hc
  match iso_preserves_hasCongruenceWithin unb_iso_mn hc with
  | ⟨P, hfit⟩ =>
    have hinj : Injective (fun x : Fin (k + 3) => Quot.mk P.rel (UnbState.run k x)) := by
      intro x y hxy
      exact hysteresis_congr_eq (n := k + 2) (by omega) (unbSliceCongruence P k) x y (quot_exact P.iseqv hxy)
    exact not_fitsIn_of_fin_inj _ hinj (by omega) hfit

theorem unboundedHysteresis_finite_cover_vs_infinite_congruence :
    minOnlineMemory unboundedHysteresisSpec = ExtNat.ofNat 2 ∧
    minCoverSize (myhillNerodeAutomaton unboundedHysteresisSpec) = ExtNat.ofNat 2 ∧
    minCongruenceSize (myhillNerodeAutomaton unboundedHysteresisSpec) = ExtNat.infty ∧
    ExtNat.lt (minCoverSize (myhillNerodeAutomaton unboundedHysteresisSpec))
              (minCongruenceSize (myhillNerodeAutomaton unboundedHysteresisSpec)) := by
  have h1 := unb_minOnlineMemory_two
  have h2 : minCoverSize (myhillNerodeAutomaton unboundedHysteresisSpec) = ExtNat.ofNat 2 := by
    rw [← minOnlineMemory_eq_minCoverSize_myhillNerode]
    exact h1
  have h3 : minCongruenceSize (myhillNerodeAutomaton unboundedHysteresisSpec) = ExtNat.infty :=
    minCongruenceSize_eq_infty.mpr unb_no_finite_congruence
  refine ⟨h1, h2, h3, ?_⟩
  rw [h2, h3]
  trivial

end OnlineMemory

#print axioms OnlineMemory.fin_injective_le
#print axioms OnlineMemory.ofEffectiveCover_sound
#print axioms OnlineMemory.exists_machine_iff_nonempty_closedCover
#print axioms OnlineMemory.realizableWithin_iff_hasSetCoverWithin
#print axioms OnlineMemory.minOnlineMemory_eq_minCoverSize
#print axioms OnlineMemory.minOnlineMemory_eq_minCoverSize_myhillNerode
#print axioms OnlineMemory.minOnlineMemory_eq_minCongruenceSize_history
#print axioms OnlineMemory.minOnlineMemory_eq_minSelectorMNIndex
#print axioms OnlineMemory.singleSpec_minOnlineMemory_eq_minCongruenceSize
#print axioms OnlineMemory.mealyRealizableWithin_iff_hasSetCoverWithin
#print axioms OnlineMemory.outputCompatible_iff_pairwise_of_dontCare
#print axioms OnlineMemory.pairwiseCounter_univ_pairwiseFutureCompatible
#print axioms OnlineMemory.pairwiseCounter_univ_not_outputCompatible
#print axioms OnlineMemory.unreachableBad_no_full_compatible_cover
#print axioms OnlineMemory.hysteresis_congr_eq
#print axioms OnlineMemory.hysteresis_minimal_example_2_vs_3
#print axioms OnlineMemory.hysteresis_overlapping_strictly_beats_congruence
#print axioms OnlineMemory.hysteresis_every_small_cover_overlaps
#print axioms OnlineMemory.hysteresis_every_minimal_machine_splits_mn
#print axioms OnlineMemory.unboundedHysteresis_finite_cover_vs_infinite_congruence