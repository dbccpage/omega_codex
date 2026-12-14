import GenesisCompUniv
import ExternalHosts.KleeneEvaluation
import Computation.CanonicalStartWord
import Aleph.«0.8.4.0.0.BoundedMachineEvaluation»

/-! The fixed TM0 on its finite set of supported states. The configuration
map forgets only the two finite representatives of blank-padded tape halves.
`bounded_evaluation_agrees` sends that halting law to the Aleph bounded
evaluator. A finite fuel cutoff still leaves later halting open. -/
namespace ExternalHosts.FixedInterpreter

open Turing GenesisComputation.Universal
open OmegaCodex.Computation
open KleeneDeciders CanonicalStartWord
open ExternalHosts.KleeneEvaluation

noncomputable section

abbrev State := {q // q ∈ S0}
abbrev Mark := TuringRewriting.Sym G1 State

private def inst (s : TM0.Stmt G1) : TuringRewriting.Stmt G1 :=
  match s with
  | .write b => .write b
  | .move .left => .moveLeft
  | .move .right => .moveRight

def machine : TuringRewriting.Machine G1 State := fun q a =>
  match h : M0 q.val a with
  | none => none
  | some (r,s) => some (⟨r,state_closed h q.property⟩,inst s)

def forget (c : TuringRewriting.Cfg G1 State) : TM0.Cfg G1 (TM1to0.Λ' M1) :=
  ⟨c.q.val,⟨c.head,ListBlank.mk c.left,ListBlank.mk c.right⟩⟩

private theorem machine_none (q : State) (a : G1) (h : M0 q.val a=none) : machine q a=none := by
  unfold machine; split <;> simp_all

private theorem machine_some (q : State) (a : G1) (s : TM1to0.Λ' M1) (i : TM0.Stmt G1)
    (h : M0 q.val a=some (s,i)) :
    machine q a=some (⟨s,state_closed h q.property⟩,inst i) := by
  unfold machine; split
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i r j h'; rw [h] at h'; cases h'; rfl

theorem step_agrees (c : TuringRewriting.Cfg G1 State) :
    TM0.step M0 (forget c) = (TuringRewriting.step machine c).map forget := by
  obtain ⟨q,a,l,r⟩ := c
  rcases h : M0 q.val a with _ | ⟨s,i⟩
  · simp [TM0.step,forget,TuringRewriting.step,machine_none q a h,h]
  · cases i with
    | write b => simp [TM0.step,forget,TuringRewriting.step,machine_some q a _ _ h,h,inst,Tape.write]
    | move dir =>
      cases dir <;> cases l <;> cases r <;>
        simp [TM0.step,forget,TuringRewriting.step,machine_some q a _ _ h,h,inst,Tape.move,List.headI]

theorem halts_agrees (c : TuringRewriting.Cfg G1 State) :
    TuringRewriting.Halts machine c ↔ GenesisComputation.TMEncoding.Halts M0 (forget c) := by
  constructor
  · rintro ⟨z,run,halt⟩
    refine ⟨forget z,?_,by rw [step_agrees,halt]; rfl⟩
    clear halt
    induction run with
    | refl => exact .refl
    | tail _ hs ih => exact ih.tail (by rw [step_agrees,hs]; rfl)
  · rintro ⟨z,run,halt⟩
    have lift : ∃ d, TuringRewriting.Reaches machine c d ∧ forget d=z := by
      clear halt
      induction run with
      | refl => exact ⟨_,.refl _,rfl⟩
      | tail _ hs ih =>
        obtain ⟨d,path,rfl⟩ := ih
        change TM0.step M0 (forget d)=some _ at hs
        rw [step_agrees] at hs
        cases eq : TuringRewriting.step machine d with
        | none => simp [eq] at hs
        | some u =>
          simp only [eq,Option.map_some,Option.some.injEq] at hs
          exact ⟨u,.tail path eq,hs⟩
    obtain ⟨d,path,rfl⟩ := lift
    refine ⟨d,path,?_⟩
    rw [step_agrees] at halt
    cases eq : TuringRewriting.step machine d <;> simp_all

open PartrecToTM2

def entry : State := ⟨(initCfg0 0).q, init_mem 0⟩
private def symbol (b : Bool) : Γ' := if b then .bit1 else .bit0
private def mainTrack (a : Γ') := Function.update (fun _ : K' => (none : Option Γ')) K'.main (some a)
def bottom : G1 := (true,mainTrack .cons)
def digit (b : Bool) : G1 := (false,mainTrack (symbol b))

private theorem pos_bits (p : PosNum) : trPosNum p=(bits (p : Nat)).map symbol := by
  induction p with
  | one => change [Γ'.bit1]=(bits 1).map symbol; simp [bits,symbol]
  | bit0 p ih =>
    rw [PosNum.cast_bit0,bits]
    have hp := PosNum.to_nat_pos p
    simp only [show (p : Nat)+p≠0 by omega,
      show ((p : Nat)+p)%2=0 by omega,show ((p : Nat)+p)/2=p by omega]
    simp [trPosNum,ih,symbol]
  | bit1 p ih =>
    rw [PosNum.cast_bit1,bits]
    simp only [show (p : Nat)+p+1≠0 by omega,
      show ((p : Nat)+p+1)%2=1 by omega,show ((p : Nat)+p+1)/2=p by omega]
    simp [trPosNum,ih,symbol]

private theorem nat_bits (x : Nat) : trNat x=(bits x).map symbol := by
  have allNum : ∀ p : Num, trNum p=(bits (p : Nat)).map symbol := by
    intro p; cases p with
    | zero => change []=(bits 0).map symbol; simp [bits]
    | pos p => exact pos_bits p
  simpa only [Num.to_of_nat,trNat] using allNum (x : Num)

theorem canonical_eq (x : Nat) :
    forget (canonical entry bottom (digit false) (digit true) x)=initCfg0 x := by
  apply congrArg (TM0.Cfg.mk entry.val)
  change (⟨bottom,ListBlank.mk [],ListBlank.mk _⟩ : Tape G1)=
    Tape.mk' ∅ (TM2to1.addBottom (initL (trList [x])))
  rw [initL,trList,trList,nat_bits,List.reverse_append,List.map_append]
  simp [Tape.mk',TM2to1.addBottom,canonical,bottom,digit,mainTrack,symbol,List.map_reverse,
    List.map_map,Function.comp_def]
  congr 2
  change ((bits x).map (fun b => if b then digit true else digit false)).reverse =
    (List.map (Prod.mk false) ((bits x).map (fun b => mainTrack (symbol b))).reverse)
  rw [List.map_reverse,List.map_map]
  apply congrArg List.reverse
  apply List.map_congr_left
  intro b _; cases b <;> rfl

theorem machine_law (e : Code) (n : Nat) :
    (∃ v, Eval e n v) ↔ TuringRewriting.Halts machine
      (canonical entry bottom (digit false) (digit true) (pair (encode e) n)) := by
  rw [halts_agrees,canonical_eq,pair_eq,code_eq,halts_iff_eval_dom,Part.dom_iff_mem]
  exact exists_congr fun v => eval_agrees e n v

private def markEquiv : Mark ≃ (Unit ⊕ Unit) ⊕ (State ⊕ G1) where
  toFun
    | .lend => .inl (.inl ())
    | .rend => .inl (.inr ())
    | .st q => .inr (.inl q)
    | .sym a => .inr (.inr a)
  invFun
    | .inl (.inl _) => .lend
    | .inl (.inr _) => .rend
    | .inr (.inl q) => .st q
    | .inr (.inr a) => .sym a
  left_inv m := by cases m <;> rfl
  right_inv m := by rcases m with (⟨⟩ | ⟨⟩) | (_ | _) <;> rfl

private noncomputable instance : Fintype Mark := Fintype.ofEquiv _ markEquiv.symm
def radix := Fintype.card Mark + 2
def tag (m : Mark) : Nat := (Fintype.equivFin Mark m).val

theorem faithful_names : Function.Injective (nameWord radix tag) := by
  intro a b h
  apply name_injective radix (by unfold radix; omega) tag _ _ a b h
  · intro m; have b := (Fintype.equivFin Mark m).isLt; unfold radix tag; omega
  · intro m n eq; exact (Fintype.equivFin Mark).injective (Fin.ext eq)

theorem fixed_bundle :
    DiagonalHalting.fixed_interpreter_in_rewriting_model system (Computes encode)
      (TuringRewriting.Rules machine)
      (fun e => TuringRewriting.cfgWord (canonical entry bottom (digit false) (digit true)
        (pair (encode e) (encode e)))) (Computes (nameWord radix tag)) :=
  interpreter_bundle machine entry bottom (digit false) (digit true) radix tag
    (fun e => machine_law e (encode e))

/-- Quantification ranges over all words of the finite mark type. -/
theorem undecidable :
    DiagonalHalting.NoTotalDecider (Computes (nameWord radix tag))
      (DiagonalHalting.NFReach (TuringRewriting.Rules machine)) :=
  DiagonalHalting.nfReach_undecidable_of_fixed_interpreter _ _ _ _ _ fixed_bundle

theorem no_mathlib_decider :
    ¬ ∃ (d : List Mark → Bool) (p : Nat.Partrec.Code),
      (∀ w n, n∈p.eval (nameWord radix tag w) ↔ n=bit (d w)) ∧
        DiagonalHalting.Decides (DiagonalHalting.NFReach (TuringRewriting.Rules machine)) d := by
  rintro ⟨d,p,h,dec⟩
  exact undecidable ⟨d,(computes_iff_mathlib _ _).mpr ⟨p,h⟩,dec⟩

/-- The fixed machine's halting law is the premise of the Aleph evaluator.
Some finite step budget returns a word exactly when this input evaluates. -/
theorem bounded_evaluation_agrees (e : Code) (n : Nat) :
    (∃ fuel w, Aleph.BoundedMachine.normalAt machine
        (canonical entry bottom (digit false) (digit true) (pair (encode e) n)) fuel = some w)
      ↔ ∃ v, Eval e n v :=
  Aleph.BoundedMachine.interpreter_accepts_iff machine entry bottom (digit false) (digit true)
    machine_law e n

end
end ExternalHosts.FixedInterpreter
