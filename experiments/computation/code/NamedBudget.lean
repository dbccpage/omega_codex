/- Copyright (c) 2026 Anthropic, PBC. The definitions of Bt, decw, Bt.dec, Bt.decAll,
Bt.zero, KT.val and ok are reproduced under Apache-2.0 from NS1/Budget.lean and
NS1/Postpone.lean at 11b6c7e3c927df2658f513b6b68ea7f8929c62c5. See the linked package
LICENSE and NOTICE in the evidence record. The balance proofs below are local. -/
namespace ComputationReview.NamedBudget

local notation "ℕ" => Nat

inductive Bt where
  /-- no name -/
  | none
  /-- a name with a number -/
  | leaf (w : List Bool)
  /-- names that begin with 0, names that begin with 1 -/
  | node (l r : Bt)

def decw : List Bool → Option (List Bool)
  | [] => Option.none
  | true :: w => some (false :: w)
  | false :: w => (decw w).map (true :: ·)

namespace Bt

def dec : List Bool → Bt → Option Bt
  | _, none => Option.none
  | [], leaf w => (decw w).map leaf
  | _ :: _, leaf _ => Option.none
  | [], node _ _ => Option.none
  | true :: p, node l r => (dec p r).map (node l)
  | false :: p, node l r => (dec p l).map fun l' => node l' r

def decAll : List (List Bool) → Bt → Option Bt
  | [], t => some t
  | p :: b, t => (dec p t).bind (decAll b)

def zero : Bt → Bool
  | none => true
  | leaf w => w.all (! ·)
  | node l r => l.zero && r.zero

end Bt

namespace KT

def val : List Bool → ℕ
  | [] => 0
  | b :: w => (if b then 1 else 0) + 2 * val w

end KT

def ok (t : Bt) (b : List (List Bool)) : Bool := ((Bt.decAll b t).map Bt.zero).getD false

abbrev Name := List Bool

/-- Count at an exact name. Absent names have balance zero. -/
def balance : Bt → Name → Nat
  | .leaf w, [] => KT.val w
  | .node l _, false :: p => balance l p
  | .node _ r, true :: p => balance r p
  | _, _ => 0

def demand : List Name → Name → Nat
  | [], _ => 0
  | p :: b, q => demand b q + if q = p then 1 else 0

private theorem debitWord (w : List Bool) :
    (decw w = none ∧ KT.val w = 0) ∨
    ∃ u, decw w = some u ∧ KT.val w = KT.val u + 1 := by
  induction w with
  | nil => exact Or.inl ⟨rfl,rfl⟩
  | cons b w ih =>
    cases b with
    | true => exact Or.inr ⟨false :: w, rfl, by simp [KT.val]; omega⟩
    | false =>
      rcases ih with ⟨h,z⟩ | ⟨u,h,z⟩
      · exact Or.inl ⟨by simp [decw,h],by simp [KT.val,z]⟩
      · exact Or.inr ⟨true :: u, by simp [decw,h], by simp [KT.val,z]; omega⟩

theorem debit (t : Bt) (p : Name) :
    (Bt.dec p t = none ∧ balance t p = 0) ∨ ∃ u, Bt.dec p t = some u ∧
      ∀ q, balance t q = balance u q + if q = p then 1 else 0 := by
  induction t generalizing p with
  | none => exact Or.inl ⟨by cases p <;> rfl, by cases p <;> rfl⟩
  | leaf w =>
    cases p with
    | cons => exact Or.inl ⟨rfl,rfl⟩
    | nil =>
      rcases debitWord w with ⟨h,z⟩ | ⟨u,h,z⟩
      · exact Or.inl ⟨by simp [Bt.dec,h],z⟩
      · refine Or.inr ⟨.leaf u,by simp [Bt.dec,h],?_⟩
        intro q; cases q <;> simp_all [balance]
  | node l r il ir =>
    cases p with
    | nil => exact Or.inl ⟨rfl,rfl⟩
    | cons b p =>
      cases b with
      | false =>
        rcases il p with ⟨h,z⟩ | ⟨u,h,z⟩
        · exact Or.inl ⟨by simp [Bt.dec,h],z⟩
        · refine Or.inr ⟨.node u r,by simp [Bt.dec,h],?_⟩
          intro q; cases q with
          | nil => rfl
          | cons b q => cases b <;> simp [balance,z q]
      | true =>
        rcases ir p with ⟨h,z⟩ | ⟨u,h,z⟩
        · exact Or.inl ⟨by simp [Bt.dec,h],z⟩
        · refine Or.inr ⟨.node l u,by simp [Bt.dec,h],?_⟩
          intro q; cases q with
          | nil => rfl
          | cons b q => cases b <;> simp [balance,z q]

private theorem zero_word (w : List Bool) : w.all (! ·) = true ↔ KT.val w = 0 := by
  induction w with
  | nil => decide
  | cons b w ih =>
    cases b with
    | false =>
      change (true && w.all (! ·)) = true ↔ 0 + 2 * KT.val w = 0
      rw [Bool.true_and, ih, Nat.zero_add, Nat.mul_eq_zero]
      exact ⟨Or.inr, fun h => h.elim (fun no => Nat.noConfusion no) id⟩
    | true =>
      change (false && w.all (! ·)) = true ↔ 1 + 2 * KT.val w = 0
      constructor
      · intro no; exact Bool.noConfusion no
      · intro no
        have bad : (2 * KT.val w).succ = 0 := by rw [← no, Nat.add_comm]
        exact (Nat.succ_ne_zero _ bad).elim

theorem zero_iff (t : Bt) : t.zero = true ↔ ∀ q, balance t q = 0 := by
  induction t with
  | none => exact ⟨fun _ q => by cases q <;> rfl,fun _ => rfl⟩
  | leaf w =>
    rw [Bt.zero,zero_word]
    exact ⟨fun h q => by cases q <;> simp_all [balance],fun h => h []⟩
  | node l r il ir =>
    rw [Bt.zero,Bool.and_eq_true,il,ir]
    constructor
    · rintro ⟨hl,hr⟩ q
      cases q with
      | nil => rfl
      | cons b p => cases b <;> simp [balance,hl,hr]
    · intro h
      exact ⟨fun p => h (false::p),fun p => h (true::p)⟩

theorem exact_use_iff (t : Bt) (b : List Name) :
    ok t b = true ↔ ∀ q, demand b q = balance t q := by
  induction b generalizing t with
  | nil =>
    change t.zero = true ↔ ∀ q, 0 = balance t q
    rw [zero_iff]; exact ⟨fun h q => (h q).symm, fun h q => (h q).symm⟩
  | cons p b ih =>
    rcases debit t p with ⟨h,z⟩ | ⟨u,h,z⟩
    · have bad : ¬ ∀ q, demand (p::b) q = balance t q := by
        intro yes; have := yes p; simp [demand,z] at this
      simp [ok,Bt.decAll,h,bad]
    · have step : ok t (p::b) = ok u b := by simp [ok,Bt.decAll,h]
      rw [step,ih]
      constructor
      · intro yes q; rw [demand,z q,yes q]
      · intro yes q; have := yes q; rw [demand,z q] at this; omega

theorem prefix_excluded (t : Bt) (p tail : Name) (next : Bool) (h : 0 < balance t p) :
    balance t (p ++ next :: tail) = 0 := by
  induction t generalizing p with
  | none => cases p <;> simp [balance] at h
  | leaf w => cases p <;> simp_all [balance]
  | node l r il ir =>
    cases p with
    | nil => simp [balance] at h
    | cons b p => cases b with
      | false => exact il p h
      | true => exact ir p h

theorem incompatible_names (t : Bt) : ok t [[], [false]] = false := by
  cases h : ok t [[], [false]] with
  | false => rfl
  | true =>
    have spec := (exact_use_iff t _).1 h
    have a := spec []; have b := spec [false]
    simp [demand] at a b
    have := prefix_excluded t [] [] false (by omega)
    simp at this
    omega

theorem two_one_bit_leaves : ok (.node (.leaf [true]) (.leaf [true])) [[false],[true]] = true := by decide


/-- Reserve a stop bit after each name and a continuation bit before each data bit. -/
def frame : Name → Name
  | [] => [false]
  | b::p => true :: b :: frame p

theorem frame_length (p : Name) : (frame p).length = 2*p.length + 1 := by
  induction p with
  | nil => rfl
  | cons b p ih => simp [frame,ih]; omega

def unframe : Name → Option Name
  | [false] => some []
  | true::b::q => (unframe q).map (b :: ·)
  | _ => none

theorem unframe_frame (p : Name) : unframe (frame p) = some p := by
  induction p with
  | nil => rfl
  | cons b p ih => simp [frame,unframe,ih]

private theorem frame_of_unframe (q : Name) (p : Name) (h : unframe q = some p) : frame p = q := by
  match q with
  | [] => simp [unframe] at h
  | false::[] => simp [unframe] at h; subst p; rfl
  | false::_::_ => simp [unframe] at h
  | true::[] => simp [unframe] at h
  | true::b::s =>
    simp only [unframe,Option.map_eq_some_iff] at h
    obtain ⟨v,h,rfl⟩ := h
    rw [frame,frame_of_unframe s v h]

private def inc : List Bool → List Bool
  | [] => [true]
  | false::w => true::w
  | true::w => false::inc w

private theorem inc_value (w : List Bool) : KT.val (inc w) = KT.val w + 1 := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [inc,KT.val,ih] <;> omega

private def digits : Nat → List Bool
  | 0 => []
  | n+1 => inc (digits n)

private theorem digits_value (n : Nat) : KT.val (digits n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [digits,inc_value,ih]

/-- This construction allocates a full name tree up to the stated raw length. -/
def build : Nat → (Name → Nat) → Bt
  | 0, f => .node (.leaf (digits (f []))) .none
  | k+1, f => .node (.leaf (digits (f [])))
      (.node (build k (fun p => f (false::p))) (build k (fun p => f (true::p))))

theorem build_balance (k : Nat) (f : Name → Nat) (q : Name) :
    balance (build k f) q = match unframe q with
      | none => 0
      | some p => if p.length ≤ k then f p else 0 := by
  induction k generalizing f q with
  | zero =>
    match q with
    | [] | false::[] | false::_::_ | true::[] => simp [build,balance,unframe,digits_value]
    | true::b::s =>
      cases v : unframe s <;> simp [build,balance,unframe,v]
  | succ k ih =>
    match q with
    | [] | false::[] | false::_::_ | true::[] => simp [build,balance,unframe,digits_value]
    | true::b::s =>
      cases b <;> cases v : unframe s <;> simp [build,balance,unframe,ih,v]

private theorem framed_demand (bill : List Name) (q : Name) :
    demand (bill.map frame) q = ((unframe q).map (demand bill)).getD 0 := by
  induction bill with
  | nil => cases h : unframe q <;> rfl
  | cons p b ih =>
    cases h : unframe q with
    | none =>
      have ne : q ≠ frame p := fun eq => by rw [eq,unframe_frame] at h; contradiction
      simp [demand,ne,ih,h]
    | some v =>
      have iff : q = frame p ↔ v = p := by
        constructor
        · rintro rfl; rw [unframe_frame] at h; exact (Option.some.inj h).symm
        · rintro rfl; exact (frame_of_unframe q v h).symm
      simp [demand,iff,ih,h]

private theorem demand_zero (bill : List Name) (q : Name) (absent : q ∉ bill) : demand bill q = 0 := by
  induction bill with
  | nil => rfl
  | cons p b ih =>
    simp only [List.mem_cons,not_or] at absent
    simp [demand,absent.1,ih absent.2]

theorem framed_budget (bill : List Name) (k : Nat) (bound : ∀ p ∈ bill, p.length ≤ k) :
    ok (build k (demand bill)) (bill.map frame) = true := by
  apply (exact_use_iff _ _).2
  intro q
  rw [framed_demand,build_balance]
  cases hp : unframe q with
  | none => rfl
  | some p =>
    by_cases hk : p.length ≤ k
    · simp [hk]
    · have absent : p ∉ bill := fun h => hk (bound p h)
      simp [hk,demand_zero bill p absent]

def leafCount : Bt → Nat
  | .none => 0
  | .leaf _ => 1
  | .node l r => leafCount l + leafCount r

theorem build_leaf_count (k : Nat) (f : Name → Nat) : leafCount (build k f) + 1 = 2^(k+1) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    have left := ih (fun p => f (false::p))
    have right := ih (fun p => f (true::p))
    simp only [build,leafCount]
    rw [Nat.pow_succ 2 (k+1)]
    omega


private def longest : List Name → Nat
  | [] => 0
  | p::ps => max p.length (longest ps)

private theorem length_le_longest {p : Name} {bill : List Name} (h : p ∈ bill) : p.length ≤ longest bill := by
  induction bill with
  | nil => simp at h
  | cons q qs ih =>
    cases List.mem_cons.mp h with
    | inl eq => subst p; exact Nat.le_max_left _ _
    | inr mem => exact Nat.le_trans (ih mem) (Nat.le_max_right _ _)

/-- After encoding the names, the answers to all exact-budget tests determine all multiplicities. -/
theorem tests_determine_counts (a b : List Name) :
    (∀ t, ok t (a.map frame) = ok t (b.map frame)) ↔ ∀ p, demand a p = demand b p := by
  constructor
  · intro agree
    let t := build (longest a) (demand a)
    have ha : ok t (a.map frame) = true := framed_budget a _ fun _ h => length_le_longest h
    have hb : ok t (b.map frame) = true := (agree t).symm.trans ha
    intro p
    have eq := ((exact_use_iff _ _).1 ha (frame p)).trans (((exact_use_iff _ _).1 hb (frame p)).symm)
    simpa only [framed_demand,unframe_frame,Option.map_some,Option.getD_some] using eq
  · intro counts t
    have profile (q : Name) : demand (a.map frame) q = demand (b.map frame) q := by
      rw [framed_demand,framed_demand]
      cases unframe q <;> simp [counts]
    have iff : ok t (a.map frame) = true ↔ ok t (b.map frame) = true := by
      rw [exact_use_iff,exact_use_iff]; simp only [profile]
    simpa using iff

end ComputationReview.NamedBudget
