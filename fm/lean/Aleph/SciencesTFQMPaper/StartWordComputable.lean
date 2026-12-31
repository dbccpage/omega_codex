import GenesisCompUniv

/-!
# A computable start word for the fixed rewriting rule set

AuthorityEffect: None.

`GenesisCompUniv.lean` defines `startWord x` as `Classical.choose` of some word
that represents the initial configuration. That definition gives no information
about the word beyond `Rep`, so it cannot be used to show that `x ↦ startWord x`
is computable. This file does not prove or refute that. It writes down another
representing word, `canonicalStartWord x`, and works with that one.

Coding of marks: the mark type `Sym G1 (TM1to0.Λ' M1)` gets no `Primcodable`
instance. Only the finitely many marks in `markSet` occur in the start words and
in every word reachable from them. A coded word is a `List (Fin N)` with the
standard `Primcodable` instance, read back through a numbering
`e : {y // y ∈ markSet} ≃ Fin N`. The results hold for every such numbering.
The numbering is a bijection that exists (`markSet.equivFin`); it is not
computed, and `markSet` itself is not computed.

Proved:
* `canonicalStartWord` represents the initial configuration;
* `x ↦ codedStartWord e x` is primitive recursive;
* no computable predicate on all coded words decides whether an irreducible
  word is reachable under `Rules M0`;
* words over `markSet` stay over `markSet` under rewriting.

Not proved: anything about `startWord` itself; that the rules with marks in
`markSet` are listed by a program; any bound on `N`.
-/

open Turing

namespace GenesisComputation
namespace Universal

open TMEncoding PartrecToTM2
open Nat.Partrec (Code)

/-! ## The initial word written out -/

/-- The state of every initial configuration. It does not depend on the input. -/
noncomputable def startState : TM1to0.Λ' M1 := (initCfg0 0).q

/-- The scanned mark: the bottom cell, holding the `cons` separator on the main stack. -/
def headMark : G1 :=
  (true, Function.update (fun _ : K' => (none : Option Γ')) K'.main (some Γ'.cons))

/-- The main-stack cell holding one binary digit. -/
def bitCell (b : Bool) : ∀ _ : K', Option Γ' :=
  Function.update (fun _ : K' => (none : Option Γ')) K'.main (some (cond b Γ'.bit1 Γ'.bit0))

/-- The mark of one binary digit of the input. -/
def bitMark (b : Bool) : G1 := (false, bitCell b)

/-- The start word: empty left half, the start state, the separator, then the binary
digits of `x`, most significant first. -/
noncomputable def canonicalStartWord (x : ℕ) : List (Sym G1 (TM1to0.Λ' M1)) :=
  cfgWord [] startState headMark (x.bits.reverse.map bitMark)

theorem trPosNum_eq_bits (p : PosNum) :
    trPosNum p = (p : ℕ).bits.map (fun b => cond b Γ'.bit1 Γ'.bit0) := by
  induction p with
  | one => simp [trPosNum]
  | bit0 p ih =>
    have h : ((PosNum.bit0 p : PosNum) : ℕ) = 2 * (p : ℕ) := by
      rw [PosNum.cast_bit0]; omega
    have h0 : (p : ℕ) ≠ 0 := (PosNum.to_nat_pos p).ne'
    rw [h, Nat.bit0_bits _ h0]
    simp [trPosNum, ih]
  | bit1 p ih =>
    have h : ((PosNum.bit1 p : PosNum) : ℕ) = 2 * (p : ℕ) + 1 := by
      rw [PosNum.cast_bit1]; omega
    rw [h, Nat.bit1_bits]
    simp [trPosNum, ih]

theorem trNat_eq_bits (x : ℕ) :
    trNat x = x.bits.map (fun b => cond b Γ'.bit1 Γ'.bit0) := by
  have h : ∀ n : Num, trNum n = (n : ℕ).bits.map (fun b => cond b Γ'.bit1 Γ'.bit0) := by
    intro n
    cases n with
    | zero => simp [trNum]
    | pos p => exact trPosNum_eq_bits p
  have := h (x : Num)
  rwa [Num.to_of_nat] at this

theorem addBottom_mk_cons (a : ∀ _ : K', Option Γ') (t : List (∀ _ : K', Option Γ')) :
    TM2to1.addBottom (ListBlank.mk (a :: t)) =
      ListBlank.mk ((true, a) :: t.map (Prod.mk false)) := by
  rfl

theorem canonicalStartWord_rep (x : ℕ) : Rep (initCfg0 x) (canonicalStartWord x) := by
  have hl : initL (trList [x]) = ListBlank.mk
      (Function.update (fun _ : K' => (none : Option Γ')) K'.main (some Γ'.cons) ::
        x.bits.reverse.map bitCell) := by
    unfold initL
    congr 1
    simp [trList, trNat_eq_bits, List.map_reverse, List.map_map, Function.comp_def]
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  have htape : TM2to1.addBottom (initL (trList [x])) =
      ListBlank.mk (headMark :: x.bits.reverse.map bitMark) := by
    rw [hl, addBottom_mk_cons, List.map_map]
    rfl
  have hT : (initCfg0 x).Tape =
      Tape.mk' ∅ (ListBlank.mk (headMark :: x.bits.reverse.map bitMark)) := by
    rw [← htape]; rfl
  have hhead : (initCfg0 x).Tape.head = headMark := by
    rw [hT]; simp [Tape.mk', ListBlank.head_mk]
  refine ⟨[], x.bits.reverse.map bitMark, ?_, ?_, ?_⟩
  · rw [hT]; rfl
  · rw [hT]; simp [Tape.mk', ListBlank.tail_mk]
  · rw [hhead]; rfl

/-- The written word and the chosen word give the same reachability question. -/
theorem canonical_nfReach_iff (x : ℕ) :
    (∃ w', Reach (Rules M0) (canonicalStartWord x) w' ∧ Irreducible (Rules M0) w') ↔
      NFReach x := by
  rw [nfReach_iff, ← halts_iff (canonicalStartWord_rep x), halts_iff_dom, dom_chain]

/-! ## The finite alphabet -/

open scoped Classical

theorem lend_mem_markSet : (Sym.lend : Sym G1 (TM1to0.Λ' M1)) ∈ markSet := by
  unfold markSet
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))

theorem rend_mem_markSet : (Sym.rend : Sym G1 (TM1to0.Λ' M1)) ∈ markSet := by
  unfold markSet
  exact Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))

theorem sym_mem_markSet (a : G1) : (Sym.sym a : Sym G1 (TM1to0.Λ' M1)) ∈ markSet := by
  unfold markSet
  exact Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image.2 ⟨a, Finset.mem_univ a, rfl⟩))

theorem st_mem_markSet_iff (q : TM1to0.Λ' M1) :
    (Sym.st q : Sym G1 (TM1to0.Λ' M1)) ∈ markSet ↔ q ∈ S0 := by
  unfold markSet
  constructor
  · intro h
    rcases Finset.mem_union.1 h with h | h
    · rcases Finset.mem_union.1 h with h | h
      · rcases Finset.mem_insert.1 h with h | h
        · cases h
        · cases Finset.mem_singleton.1 h
      · obtain ⟨a, _, ha⟩ := Finset.mem_image.1 h
        cases ha
    · obtain ⟨q', hq', hq⟩ := Finset.mem_image.1 h
      exact Sym.st.inj hq ▸ hq'
  · intro h
    exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨q, h, rfl⟩)

theorem startState_mem : startState ∈ S0 := Finset.mem_coe.1 (init_mem 0)

theorem step_stays_in_markSet {w w' : List (Sym G1 (TM1to0.Λ' M1))}
    (h : Step (Rules M0) w w') (hw : ∀ y ∈ w, y ∈ markSet) : ∀ y ∈ w', y ∈ markSet := by
  obtain ⟨l, r, u, v, hr, rfl, rfl⟩ := h
  have hu : ∀ y ∈ u, y ∈ markSet := fun y hy => hw y (by simp [hy])
  have hv : ∀ y ∈ v, y ∈ markSet := fun y hy => hw y (by simp [hy])
  have hl : ∀ y ∈ l, y ∈ markSet := fun y hy => hw y (by simp [hy])
  have next : ∀ {q : TM1to0.Λ' M1} {a : G1} {q' : TM1to0.Λ' M1} {s : TM0.Stmt G1},
      M0 q a = some (q', s) → Sym.st q ∈ l → (Sym.st q' : Sym G1 (TM1to0.Λ' M1)) ∈ markSet := by
    intro q a q' s hM hq
    exact (st_mem_markSet_iff q').2 (Finset.mem_coe.1 (state_closed (by rw [hM]; rfl)
      (Finset.mem_coe.2 ((st_mem_markSet_iff q).1 (hl _ hq)))))
  have hr' : ∀ y ∈ r, y ∈ markSet := by
    cases hr with
    | write hM =>
      have := next hM (by simp)
      simp [this, sym_mem_markSet]
    | right hM =>
      have := next hM (by simp)
      simp [this, sym_mem_markSet]
    | rightEnd hM =>
      have := next hM (by simp)
      simp [this, sym_mem_markSet, rend_mem_markSet]
    | left hM =>
      have := next hM (by simp)
      simp [this, sym_mem_markSet]
    | leftEnd hM =>
      have := next hM (by simp)
      simp [this, sym_mem_markSet, lend_mem_markSet]
  intro y hy
  rcases List.mem_append.1 hy with hy | hy
  · rcases List.mem_append.1 hy with hy | hy
    · exact hu y hy
    · exact hr' y hy
  · exact hv y hy

theorem reach_stays_in_markSet {w w' : List (Sym G1 (TM1to0.Λ' M1))}
    (h : Reach (Rules M0) w w') (hw : ∀ y ∈ w, y ∈ markSet) : ∀ y ∈ w', y ∈ markSet := by
  induction h with
  | refl => exact hw
  | tail _ hs ih => exact step_stays_in_markSet hs ih

/-! ## Coded words -/

section Coded

variable {N : ℕ} (e : {y // y ∈ (markSet : Finset (Sym G1 (TM1to0.Λ' M1)))} ≃ Fin N)

/-- A coded word read back as a word of marks. -/
noncomputable def decodeWord (w : List (Fin N)) : List (Sym G1 (TM1to0.Λ' M1)) :=
  w.map fun i => (e.symm i).1

/-- The code of the start word of `x`. -/
noncomputable def codedStartWord (x : ℕ) : List (Fin N) :=
  [e ⟨.lend, lend_mem_markSet⟩,
    e ⟨.st startState, (st_mem_markSet_iff _).2 startState_mem⟩,
    e ⟨.sym headMark, sym_mem_markSet _⟩] ++
  x.bits.reverse.map (fun b => e ⟨.sym (bitMark b), sym_mem_markSet _⟩) ++
  [e ⟨.rend, rend_mem_markSet⟩]

theorem decode_codedStartWord (x : ℕ) :
    decodeWord e (codedStartWord e x) = canonicalStartWord x := by
  simp [decodeWord, codedStartWord, canonicalStartWord, cfgWord, Function.comp_def]

/-- The reversed binary digits of `x`, mapped letter by letter, are primitive recursive. -/
theorem primrec_revBits {γ : Type*} [Primcodable γ] (h : Bool → γ) :
    Primrec (fun x : ℕ => x.bits.reverse.map h) := by
  let step : ℕ × List γ → ℕ × List γ := fun p =>
    if p.1 = 0 then p else (p.1.div2, h p.1.bodd :: p.2)
  have hstep : Primrec step := by
    refine Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) Primrec.id ?_
    exact Primrec.pair (Primrec.nat_div2.comp Primrec.fst)
      (Primrec.list_cons.comp
        ((Primrec.dom_bool h).comp (Primrec.nat_bodd.comp Primrec.fst)) Primrec.snd)
  have run : ∀ (k n : ℕ) (acc : List γ), n ≤ k →
      step^[k] (n, acc) = (0, n.bits.reverse.map h ++ acc) := by
    intro k
    induction k with
    | zero =>
      intro n acc hn
      obtain rfl : n = 0 := by omega
      simp
    | succ k ih =>
      intro n acc hn
      rw [Function.iterate_succ_apply]
      by_cases h0 : n = 0
      · subst h0
        have : step (0, acc) = (0, acc) := by simp [step]
        rw [this, ih 0 acc (Nat.zero_le _)]
      · have : step (n, acc) = (n.div2, h n.bodd :: acc) := by simp [step, h0]
        have hbits : n.bits = n.bodd :: n.div2.bits := by
          conv_lhs => rw [← Nat.bit_bodd_div2 n]
          refine Nat.bits_append_bit _ _ fun hd => ?_
          have := Nat.bit_bodd_div2 n
          rw [hd] at this
          cases hb : n.bodd with
          | true => rfl
          | false => rw [hb] at this; exact absurd this.symm (by simpa using h0)
        rw [this, ih _ _ (by rw [Nat.div2_val]; omega), hbits]
        simp
  refine (Primrec.snd.comp (Primrec.nat_iterate (f := fun x : ℕ => x)
    (g := fun x : ℕ => (x, ([] : List γ))) (h := fun _ p => step p) Primrec.id
    (Primrec.pair Primrec.id (Primrec.const [])) (hstep.comp Primrec.snd).to₂)).of_eq fun x => ?_
  rw [run x x [] le_rfl]
  simp

theorem codedStartWord_primrec : Primrec (codedStartWord e) :=
  Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.const _)
      (primrec_revBits fun b => e ⟨.sym (bitMark b), sym_mem_markSet _⟩))
    (Primrec.const _)

/-- No computable predicate on coded words over the finite alphabet decides whether an
irreducible word is reachable under the fixed rule set. -/
theorem coded_reach_not_computable :
    ¬ ComputablePred (fun w : List (Fin N) =>
      ∃ w', Reach (Rules M0) (decodeWord e w) w' ∧ Irreducible (Rules M0) w') := by
  rintro ⟨inst, h⟩
  refine nfReach_not_computable ?_
  have h1 : ComputablePred (fun x : ℕ =>
      ∃ w', Reach (Rules M0) (decodeWord e (codedStartWord e x)) w' ∧
        Irreducible (Rules M0) w') :=
    ⟨fun x => inst _, h.comp (codedStartWord_primrec e).to_comp⟩
  exact h1.of_eq fun x => by rw [decode_codedStartWord]; exact canonical_nfReach_iff x

end Coded

/-- A numbering of the finite alphabet exists, so the results above are not empty. -/
theorem exists_markNumbering :
    Nonempty ({y // y ∈ (markSet : Finset (Sym G1 (TM1to0.Λ' M1)))} ≃
      Fin (markSet : Finset (Sym G1 (TM1to0.Λ' M1))).card) :=
  ⟨Finset.equivFin _⟩

end Universal
end GenesisComputation

#print axioms GenesisComputation.Universal.canonicalStartWord_rep
#print axioms GenesisComputation.Universal.canonical_nfReach_iff
#print axioms GenesisComputation.Universal.reach_stays_in_markSet
#print axioms GenesisComputation.Universal.codedStartWord_primrec
#print axioms GenesisComputation.Universal.coded_reach_not_computable
#print axioms GenesisComputation.Universal.exists_markNumbering
