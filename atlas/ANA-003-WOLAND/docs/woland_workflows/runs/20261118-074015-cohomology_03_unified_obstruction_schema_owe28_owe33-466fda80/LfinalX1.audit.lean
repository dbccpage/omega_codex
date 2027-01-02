namespace DER14502

structure LocalGlobalSystem where
  Idx : Type
  LocalSec : Idx → Type
  GlobalSec : Type
  restrict : ∀ i : Idx, GlobalSec → LocalSec i
  ObstructionWitness : Type
  sound_obstruction : ObstructionWitness → Nonempty GlobalSec → False

def LocalFine (D : LocalGlobalSystem) : Prop :=
  ∀ i, Nonempty (D.LocalSec i)

def GlobalExists (D : LocalGlobalSystem) : Prop :=
  Nonempty D.GlobalSec

structure CompleteLocalGlobalSystem extends LocalGlobalSystem where
  complete : (ObstructionWitness → Empty) → Nonempty GlobalSec

theorem no_global_of_obstruction (D : LocalGlobalSystem) (o : D.ObstructionWitness) :
    ¬ GlobalExists D :=
  D.sound_obstruction o

theorem global_iff_obstruction_empty (D : CompleteLocalGlobalSystem) :
    GlobalExists D.toLocalGlobalSystem ↔ ¬ Nonempty D.ObstructionWitness := by
  constructor
  · intro g h
    obtain ⟨o⟩ := h
    exact D.sound_obstruction o g
  · intro h
    exact D.complete (fun o => False.elim (h ⟨o⟩))

structure TruthTerms (A : Type) where
  bot : A
  top : A
  meet : A → A → A
  join : A → A → A
  neg : A → A
  meetComm : ∀ x y, meet x y = meet y x
  meetIdem : ∀ x, meet x x = x
  meetBot : ∀ x, meet x bot = bot
  topMeet : ∀ x, meet top x = x
  topJoin : ∀ x, join top x = top
  joinTop : ∀ x, join x top = top
  absL : ∀ x y, meet x (join x y) = x
  absR : ∀ x y, meet y (join x y) = y
  pseudo : ∀ x y, meet y x = bot ↔ meet y (neg x) = y

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem collision4 : ∀ o a b j t : Fin 4,
    a = o ∨ b = o ∨ j = o ∨ o = t ∨ a = b ∨ j = a ∨ j = b ∨
    a = t ∨ b = t ∨ j = t := by decide

theorem small_wlem {A : Type} (T : TruthTerms A) (code : A → Fin 4)
    (inj : ∀ {x y : A}, code x = code y → x = y) (p : A) :
    T.join (T.neg p) (T.neg (T.neg p)) = T.top := by
  let a := T.neg p
  let b := T.neg a
  let j := T.join a b
  change j = T.top
  have n0 : T.neg T.bot = T.top :=
    (T.topMeet (T.neg T.bot)).symm.trans
      ((T.pseudo T.bot T.top).mp (T.meetBot T.top))
  have ann (q : A) : T.meet q (T.neg q) = T.bot :=
    (T.meetComm q (T.neg q)).trans
      ((T.pseudo q (T.neg q)).mpr (T.meetIdem (T.neg q)))
  have atp (h : a = T.top) : j = T.top :=
    (congrArg (fun x => T.join x b) h).trans (T.topJoin b)
  have btp (h : b = T.top) : j = T.top :=
    (congrArg (T.join a) h).trans (T.joinTop a)
  have az (h : a = T.bot) : j = T.top :=
    btp ((congrArg T.neg h).trans n0)
  have bz (h : b = T.bot) : j = T.top := by
    have pb : T.meet p b = p := (T.pseudo a p).mp (ann p)
    have pz := pb.symm.trans ((congrArg (T.meet p) h).trans (T.meetBot p))
    exact atp ((congrArg T.neg pz).trans n0)
  have ab0 : T.meet a b = T.bot := ann a
  have aj : T.meet a j = a := T.absL a b
  have bj : T.meet b j = b := T.absR a b
  rcases collision4 (code T.bot) (code a) (code b) (code j) (code T.top) with
    h | h | h | h | h | h | h | h | h | h
  · exact az (inj h)
  · exact bz (inj h)
  · exact az (aj.symm.trans ((congrArg (T.meet a) (inj h)).trans (T.meetBot a)))
  · have e : T.bot = T.top := inj h
    exact (T.topMeet j).symm.trans ((T.meetComm T.top j).trans
      ((congrArg (T.meet j) e.symm).trans ((T.meetBot j).trans e)))
  · exact az ((T.meetIdem a).symm.trans ((congrArg (T.meet a) (inj h)).trans ab0))
  · exact bz (bj.symm.trans ((congrArg (T.meet b) (inj h)).trans
      ((T.meetComm b a).trans ab0)))
  · exact az (aj.symm.trans ((congrArg (T.meet a) (inj h)).trans ab0))
  · exact atp (inj h)
  · exact btp (inj h)
  · exact inj h

theorem no_frozen_countermodel :
    ¬ ((∃ (T : TruthTerms (Fin 3)) (p : Fin 3),
          T.join (T.neg p) (T.neg (T.neg p)) ≠ T.top) ∨
       (∃ (T : TruthTerms (Fin 4)) (p : Fin 4),
          T.join (T.neg p) (T.neg (T.neg p)) ≠ T.top)) := by
  intro h
  rcases h with ⟨T, p, hp⟩ | ⟨T, p, hp⟩
  · let c : Fin 3 → Fin 4 := fun i =>
      ⟨i.val, Nat.lt_trans i.isLt (by decide : 3 < 4)⟩
    apply hp
    apply small_wlem T c _ p
    intro x y e
    exact Fin.ext (congrArg (fun z : Fin 4 => z.val) e)
  · exact hp (small_wlem T (fun x => x) (by intro x y e; exact e) p)

end DER14502

#check DER14502.LocalGlobalSystem
#print axioms DER14502.LocalGlobalSystem
#check DER14502.LocalFine
#print axioms DER14502.LocalFine
#check DER14502.GlobalExists
#print axioms DER14502.GlobalExists
#check DER14502.CompleteLocalGlobalSystem
#print axioms DER14502.CompleteLocalGlobalSystem
#check DER14502.no_global_of_obstruction
#print axioms DER14502.no_global_of_obstruction
#check DER14502.global_iff_obstruction_empty
#print axioms DER14502.global_iff_obstruction_empty
#check DER14502.TruthTerms
#print axioms DER14502.TruthTerms
#check DER14502.collision4
#print axioms DER14502.collision4
#check DER14502.small_wlem
#print axioms DER14502.small_wlem
#check DER14502.no_frozen_countermodel
#print axioms DER14502.no_frozen_countermodel
