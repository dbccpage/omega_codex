import Mathlib

namespace TwoSidedRepair

variable {U : Type*} [DecidableEq U]

abbrev Family (U : Type*) := Finset (Finset U)

def Meets (s o : Finset U) := ∃ x ∈ o, x ∈ s

def Repair (O B : Family U) (s : Finset U) :=
  (∀ o ∈ O, Meets s o) ∧ (∀ b ∈ B, ¬ b ⊆ s)

instance (s o : Finset U) : Decidable (Meets s o) := by
  unfold Meets
  infer_instance

instance (O B : Family U) (s : Finset U) : Decidable (Repair O B s) := by
  unfold Repair
  infer_instance

theorem empty_conflict {O B : Family U} (h : ∅ ∈ O ∨ ∅ ∈ B) (s : Finset U) :
    ¬ Repair O B s := by
  intro r
  rcases h with h | h
  · simpa [Meets] using r.1 ∅ h
  · exact r.2 ∅ h (Finset.empty_subset _)

theorem harmless_separately_insufficient :
    let A : Family Unit := {{()}}
    Repair A ∅ {()} ∧ Repair ∅ A ∅ ∧ ∀ s, ¬ Repair A A s := by
  decide

/- A tree-like resolution checker. The context records falsified literals.
   A price leaf is disabled for an ordinary refutation. -/
inductive ProofTree (U : Type*)
  | missed (o : Finset U)
  | forbidden (b : Finset U)
  | price
  | cut (x : U) (yes no : ProofTree U)

def check (O B : Family U) (cost : Finset U → ℕ) (bound : ℕ)
    (p q : Finset U) : ProofTree U → Bool
  | .missed o => decide (o ∈ O ∧ o ⊆ q)
  | .forbidden b => decide (b ∈ B ∧ b ⊆ p)
  | .price => decide (0 < bound ∧ bound ≤ cost p)
  | .cut x a b =>
    check O B cost bound (insert x p) q a &&
    check O B cost bound p (insert x q) b

theorem check_sound {O B : Family U} {cost : Finset U → ℕ} (mono : Monotone cost)
    {k : ℕ} (d : ProofTree U) {p q s : Finset U}
    (ok : check O B cost k p q d = true) (hp : p ⊆ s)
    (hq : ∀ x ∈ q, x ∉ s) (r : Repair O B s) : 0 < k ∧ k ≤ cost s := by
  induction d generalizing p q with
  | missed o =>
    have h : o ∈ O ∧ o ⊆ q := of_decide_eq_true ok
    obtain ⟨x,hx,hs⟩ := r.1 o h.1
    exact (hq x (h.2 hx) hs).elim
  | forbidden b =>
    have h : b ∈ B ∧ b ⊆ p := of_decide_eq_true ok
    exact (r.2 b h.1 (h.2.trans hp)).elim
  | price =>
    have h : 0 < k ∧ k ≤ cost p := of_decide_eq_true ok
    exact ⟨h.1,h.2.trans (mono hp)⟩
  | cut x a b ia ib =>
    simp only [check, Bool.and_eq_true] at ok
    by_cases hx : x ∈ s
    · exact ia ok.1 (Finset.insert_subset hx hp) hq
    · apply ib ok.2 hp
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | e
      · exact hx
      · exact hq y e

private theorem build_tree {O B : Family U} {cost : Finset U → ℕ} {k : ℕ}
    (remaining : Finset U) (p q : Finset U)
    (cover : ∀ x, x ∈ remaining ∨ x ∈ p ∨ x ∈ q)
    (impossible : ∀ s, p ⊆ s → (∀ x ∈ q, x ∉ s) → Repair O B s →
      0 < k ∧ k ≤ cost s)
    (consistent : ∀ x ∈ q, x ∉ p) :
    ∃ d, check O B cost k p q d = true := by
  classical
  induction remaining using Finset.induction_on generalizing p q with
  | empty =>
    by_cases h : Repair O B p
    · exact ⟨.price,decide_eq_true (impossible p le_rfl consistent h)⟩
    · unfold Repair at h
      push_neg at h
      by_cases miss : ∃ o ∈ O, ¬ Meets p o
      · obtain ⟨o,ho,hm⟩ := miss
        refine ⟨.missed o,decide_eq_true ⟨ho,?_⟩⟩
        intro x hx
        have : x ∉ p := fun e => hm ⟨x,hx,e⟩
        simpa [this] using cover x
      · have hit : ∀ o ∈ O, Meets p o := by
          by_contra! bad
          exact miss bad
        obtain ⟨b,hb,hs⟩ := h hit
        exact ⟨.forbidden b,decide_eq_true ⟨hb,hs⟩⟩
  | @insert x t fresh ih =>
    by_cases known : x ∈ p ∨ x ∈ q
    · apply ih p q _ impossible consistent
      intro y
      specialize cover y
      simp only [Finset.mem_insert] at cover
      rcases cover with (rfl | h) | h
      · exact Or.inr known
      · exact Or.inl h
      · exact Or.inr h
    · have cp : ∀ y, y ∈ t ∨ y ∈ insert x p ∨ y ∈ q := by
        intro y
        specialize cover y
        simp only [Finset.mem_insert] at *
        tauto
      have cq : ∀ y, y ∈ t ∨ y ∈ p ∨ y ∈ insert x q := by
        intro y
        specialize cover y
        simp only [Finset.mem_insert] at *
        tauto
      obtain ⟨a,ha⟩ := ih (insert x p) q cp
        (fun s hs => impossible s ((Finset.subset_insert ..).trans hs))
        (by
          intro y hy he
          rcases Finset.mem_insert.mp he with rfl | he
          · exact known (.inr hy)
          · exact consistent y hy he)
      obtain ⟨b,hb⟩ := ih p (insert x q) cq
        (fun s hs hq => impossible s hs (fun y hy => hq y (Finset.mem_insert_of_mem hy)))
        (by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | he
          · exact fun hp => known (.inl hp)
          · exact consistent y he)
      exact ⟨.cut x a b,by simp [check,ha,hb]⟩

theorem derivation_iff [Fintype U] (O B : Family U) (cost : Finset U → ℕ)
    (mono : Monotone cost) (k : ℕ) :
    (∃ d, check O B cost k ∅ ∅ d = true) ↔
    ∀ s, Repair O B s → 0 < k ∧ k ≤ cost s := by
  constructor
  · rintro ⟨d,hd⟩ s
    exact check_sound mono d hd (Finset.empty_subset s) (by simp)
  · intro h
    exact build_tree Finset.univ ∅ ∅ (by simp) (fun s _ _ => h s) (by simp)

theorem refutation_iff [Fintype U] (O B : Family U) :
    (∃ d, check O B (fun _ => 0) 0 ∅ ∅ d = true) ↔ ¬ ∃ s, Repair O B s := by
  rw [derivation_iff O B _ (fun _ _ _ => le_rfl)]
  simp

theorem exact_price_certificate [Fintype U] (O B : Family U)
    (w : U → ℕ) {s : Finset U} (hs : Repair O B s)
    (least : ∀ t, Repair O B t → (∑ x ∈ s, w x) ≤ ∑ x ∈ t, w x)
    (positive : 0 < ∑ x ∈ s, w x) :
    ∃ d, check O B (fun t => ∑ x ∈ t, w x) (∑ x ∈ s, w x) ∅ ∅ d = true := by
  apply (derivation_iff _ _ _ _ _).2
  · exact fun t ht => ⟨positive,least t ht⟩
  · intro a b hab
    exact Finset.sum_le_sum_of_subset_of_nonneg hab (by intros; omega)

/- Single-obstruction repairs glue if every nonsingleton ban has
   a vertex outside the positive support. -/
def Separated (O B : Family U) :=
  ∀ b ∈ B, (∃ x, b = {x}) ∨ ∃ x ∈ b, ∀ o ∈ O, x ∉ o

theorem glue {O B : Family U} (sep : Separated O B)
    (localOK : ∀ o ∈ O, ∃ s, Meets s o ∧ ∀ b ∈ B, ¬ b ⊆ s) :
    ∃ s, Repair O B s := by
  classical
  let s := (O.biUnion id).filter (fun x => ({x} : Finset U) ∉ B)
  refine ⟨s,?_,?_⟩
  · intro o ho
    obtain ⟨t,⟨x,hx,ht⟩,safe⟩ := localOK o ho
    exact ⟨x,hx,Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨o,ho,hx⟩,
        fun bad => safe {x} bad (Finset.singleton_subset_iff.mpr ht)⟩⟩
  · intro b hb sub
    rcases sep b hb with ⟨x,rfl⟩ | ⟨x,hx,free⟩
    · exact (Finset.mem_filter.mp (sub (Finset.mem_singleton_self x))).2 hb
    · obtain ⟨o,ho,hit⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp (sub hx)).1
      exact free o ho hit

example :
    let A : Family Bool := {{true,false}}
    ¬ Separated A A ∧ Repair A A {true} := by
  dsimp only
  constructor
  · intro h
    have e := h {true,false} (by simp)
    rcases e with ⟨x,hx⟩ | ⟨x,hx,free⟩
    · have := congrArg Finset.card hx; simp at this
    · exact free _ (by simp) hx
  · decide

/- Binary clauses and their signed implication graph. -/
abbrev Lit (U : Type*) := U × Bool

def flip (a : Lit U) : Lit U := (a.1,!a.2)

@[simp] theorem flip_flip (a : Lit U) : flip (flip a) = a := by
  cases a with | mk x b => cases b <;> rfl

def Edge (O B : Family U) (a b : Lit U) :=
  b.2 = !a.2 ∧ {a.1,b.1} ∈ (if a.2 then B else O)

instance (O B : Family U) (a b : Lit U) : Decidable (Edge O B a b) := by
  unfold Edge
  infer_instance

theorem edge_dual {O B : Family U} {a b : Lit U} (h : Edge O B a b) :
    Edge O B (flip b) (flip a) := by
  obtain ⟨x,i⟩ := a
  obtain ⟨y,j⟩ := b
  cases i <;> cases j <;> simp_all [Edge,flip,Finset.pair_comm y x]

abbrev Reach (O B : Family U) := Relation.ReflTransGen (Edge O B)

theorem reach_dual {O B : Family U} {a b : Lit U} (h : Reach O B a b) :
    Reach O B (flip b) (flip a) := by
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact ih.head (edge_dual he)

def Holds (s : Finset U) (a : Lit U) : Prop := if a.2 then a.1 ∈ s else a.1 ∉ s

@[simp] theorem holds_flip (s : Finset U) (a : Lit U) :
    Holds s (flip a) ↔ ¬ Holds s a := by
  obtain ⟨x,i⟩ := a
  cases i <;> simp [flip,Holds]

theorem repair_step {O B : Family U} {s : Finset U} (r : Repair O B s)
    {a b : Lit U} (h : Edge O B a b) : Holds s a → Holds s b := by
  obtain ⟨x,i⟩ := a
  obtain ⟨y,j⟩ := b
  cases i <;> cases j <;> simp_all [Edge,Holds]
  · obtain ⟨z,hz,hs⟩ := r.1 _ h
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> tauto
  · have := r.2 _ h
    simpa [Finset.insert_subset_iff] using this

theorem repair_reach {O B : Family U} {s : Finset U} (r : Repair O B s)
    {a b : Lit U} (h : Reach O B a b) : Holds s a → Holds s b := by
  induction h with
  | refl => exact id
  | tail _ he ih => exact fun hs => repair_step r he (ih hs)

def Clash (O B : Family U) := ∃ a, Reach O B a (flip a) ∧ Reach O B (flip a) a

theorem clash_sound {O B : Family U} (bad : Clash O B) : ¬ ∃ s, Repair O B s := by
  rintro ⟨s,hs⟩
  obtain ⟨a,h,k⟩ := bad
  have h₁ := repair_reach hs h
  have h₂ := repair_reach hs k
  rw [holds_flip] at h₁ h₂
  tauto

private def Stable (O B : Family U) (C : Lit U → Prop) :=
  (∀ a b, Reach O B a b → C a → C b) ∧ (∀ a, C a → ¬ C (flip a))

private theorem grow {O B : Family U} {C : Lit U → Prop} (hc : Stable O B C)
    {a : Lit U} (absent : ¬ C (flip a)) (safe : ¬ Reach O B a (flip a)) :
    Stable O B (fun y => C y ∨ Reach O B a y) := by
  constructor
  · intro x y xy hx
    exact hx.elim (fun h => Or.inl (hc.1 x y xy h)) (fun h => Or.inr (h.trans xy))
  · intro x hx hn
    rcases hx with hx | hx <;> rcases hn with hn | hn
    · exact hc.2 x hx hn
    · have h := reach_dual hn
      rw [flip_flip] at h
      exact absent (hc.1 _ _ h hx)
    · exact absent (hc.1 _ _ (reach_dual hx) hn)
    · have h := reach_dual hn
      rw [flip_flip] at h
      exact safe (hx.trans h)

private theorem orient {O B : Family U} (good : ¬ Clash O B) (t : Finset U) :
    ∃ C, Stable O B C ∧ ∀ x ∈ t, C (x,true) ∨ C (x,false) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨fun _ => False,⟨by tauto,by tauto⟩,by simp⟩
  | @insert x t _ ih =>
    obtain ⟨C,hc,total⟩ := ih
    by_cases done_ : C (x,true) ∨ C (x,false)
    · exact ⟨C,hc,by simpa only [Finset.forall_mem_insert] using And.intro done_ total⟩
    · have extend (i : Bool) (safe : ¬ Reach O B (x,i) (flip (x,i))) :
          ∃ D, Stable O B D ∧ ∀ y ∈ insert x t, D (y,true) ∨ D (y,false) := by
        have ab : ¬ C (flip (x,i)) := by cases i <;> simp_all [flip]
        refine ⟨_,grow hc ab safe,?_⟩
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · cases i
          · exact Or.inr (Or.inr .refl)
          · exact Or.inl (Or.inr .refl)
        · exact (total y hy).elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inl h))
      by_cases h : Reach O B (x,true) (x,false)
      · exact extend false (fun k => good ⟨(x,true),h,k⟩)
      · exact extend true h

def Binary (A : Family U) := ∀ e ∈ A, e.card ≤ 2

private theorem as_pair {s : Finset U} (small : s.card ≤ 2) (ne : s ≠ ∅) :
    ∃ x y, s = {x,y} := by
  have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ne)
  rcases (by omega : s.card = 1 ∨ s.card = 2) with one | two
  · obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp one
    exact ⟨x,x,by simp⟩
  · obtain ⟨x,y,_,h⟩ := Finset.card_eq_two.mp two
    exact ⟨x,y,h⟩

theorem binary_criterion [Fintype U] (O B : Family U) (ho : Binary O) (hb : Binary B) :
    (¬ ∃ s, Repair O B s) ↔ ∅ ∈ O ∨ ∅ ∈ B ∨ Clash O B := by
  classical
  constructor
  · intro no
    by_contra! good
    obtain ⟨C,hc,allC⟩ := orient good.2.2 (Finset.univ : Finset U)
    let s := Finset.univ.filter (fun x => C (x,true))
    have mem (x : U) : x ∈ s ↔ C (x,true) := by simp [s]
    have other (x : U) (h : x ∉ s) : C (x,false) :=
      (allC x (Finset.mem_univ x)).resolve_left (fun e => h ((mem x).2 e))
    apply no
    refine ⟨s,?_,?_⟩
    · intro e he
      obtain ⟨x,y,rfl⟩ := as_pair (ho e he) (fun eq => good.1 (eq ▸ he))
      by_cases hx : x ∈ s
      · exact ⟨x,by simp,hx⟩
      · have step : Edge O B (x,false) (y,true) := ⟨rfl,he⟩
        exact ⟨y,by simp,(mem y).2 (hc.1 _ _ (.single step) (other x hx))⟩
    · intro e he sub
      obtain ⟨x,y,rfl⟩ := as_pair (hb e he) (fun eq => good.2.1 (eq ▸ he))
      have step : Edge O B (x,true) (y,false) := ⟨rfl,he⟩
      have hx := (mem x).1 (sub (by simp))
      have hy := (mem y).1 (sub (by simp))
      exact hc.2 (y,true) hy (hc.1 _ _ (.single step) hx)
  · rintro (h | h | h)
    · exact fun ⟨s,r⟩ => empty_conflict (.inl h) s r
    · exact fun ⟨s,r⟩ => empty_conflict (.inr h) s r
    · exact clash_sound h

/- Lists store successive vertices after the start vertex. -/
def walk (O B : Family U) (a z : Lit U) : List (Lit U) → Bool
  | [] => decide (a = z)
  | b :: rest => decide (Edge O B a b) && walk O B b z rest

theorem walk_sound {O B : Family U} {a z : Lit U} (l : List (Lit U))
    (h : walk O B a z l = true) : Reach O B a z := by
  induction l generalizing a with
  | nil =>
    have e : a = z := of_decide_eq_true h
    subst a
    exact .refl
  | cons b l ih =>
    simp only [walk,Bool.and_eq_true,decide_eq_true_eq] at h
    exact (ih h.2).head h.1

theorem walk_complete {O B : Family U} {a z : Lit U} (h : Reach O B a z) :
    ∃ l, walk O B a z l = true := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[],by simp [walk]⟩
  | @head a b he _ ih =>
    obtain ⟨l,hl⟩ := ih
    exact ⟨b :: l,by simp [walk,he,hl]⟩

abbrev Circuit (U : Type*) := Lit U × List (Lit U) × List (Lit U)
abbrev Answer (U : Type*) := Sum (List U) (Option (Circuit U))

def accept (O B : Family U) : Answer U → Bool
  | .inl l => decide (Repair O B l.toFinset)
  | .inr none => decide (∅ ∈ O ∨ ∅ ∈ B)
  | .inr (some (a,p,q)) => walk O B a (flip a) p && walk O B (flip a) a q

theorem negative_answer_sound {O B : Family U} (w : Option (Circuit U))
    (ok : accept O B (.inr w) = true) : ¬ ∃ s, Repair O B s := by
  cases w with
  | none => exact fun ⟨s,r⟩ => empty_conflict (of_decide_eq_true ok) s r
  | some v =>
    obtain ⟨a,p,q⟩ := v
    simp only [accept,Bool.and_eq_true] at ok
    exact clash_sound ⟨a,walk_sound p ok.1,walk_sound q ok.2⟩

theorem positive_answer_sound {O B : Family U} {l : List U}
    (ok : accept O B (.inl l) = true) : Repair O B l.toFinset := of_decide_eq_true ok

theorem answer_exists [Fintype U] (O B : Family U) (ho : Binary O) (hb : Binary B) :
    ∃ a, accept O B a = true := by
  classical
  by_cases h : ∃ s, Repair O B s
  · obtain ⟨s,hs⟩ := h
    exact ⟨.inl s.toList,by simpa [accept] using hs⟩
  · rcases (binary_criterion O B ho hb).1 h with e | e | ⟨a,h₁,h₂⟩
    · exact ⟨.inr none,decide_eq_true (Or.inl e)⟩
    · exact ⟨.inr none,decide_eq_true (Or.inr e)⟩
    · obtain ⟨p,hp⟩ := walk_complete h₁
      obtain ⟨q,hq⟩ := walk_complete h₂
      exact ⟨.inr (some (a,p,q)),by simp [accept,hp,hq]⟩

/-- Fair search in a supplied executable coding, e.g. variables of type `Fin n`.
    Only the returned list or pair of walks is used by the verifier. -/
def solveLists [Fintype U] [Encodable U] (os bs : List (List U))
    (ho : Binary (os.map List.toFinset).toFinset)
    (hb : Binary (bs.map List.toFinset).toFinset) :
    {a : Answer U // accept (os.map List.toFinset).toFinset
      (bs.map List.toFinset).toFinset a = true} := by
  let O := (os.map List.toFinset).toFinset
  let B := (bs.map List.toFinset).toFinset
  let candidate (n : ℕ) : Answer U := (Encodable.decode (α := Answer U) n).getD (.inl [])
  have ex : ∃ n, accept O B (candidate n) = true := by
    obtain ⟨a,ha⟩ := answer_exists O B ho hb
    exact ⟨Encodable.encode a,by simp only [candidate, Encodable.encodek, Option.getD_some]; exact ha⟩
  exact ⟨candidate (Nat.find ex),Nat.find_spec ex⟩

#print axioms derivation_iff
#print axioms refutation_iff
#print axioms exact_price_certificate
#print axioms glue
#print axioms binary_criterion
#print axioms negative_answer_sound
#print axioms solveLists

end TwoSidedRepair