namespace DER14502Census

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

theorem small_wlem {A : Type} (T : TruthTerms A) (x y : A)
    (cover : ∀ z : A, z = T.bot ∨ z = T.top ∨ z = x ∨ z = y)
    (p : A) : T.join (T.neg p) (T.neg (T.neg p)) = T.top := by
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
    (congrArg (fun t => T.join t b) h).trans (T.topJoin b)
  have btp (h : b = T.top) : j = T.top :=
    (congrArg (T.join a) h).trans (T.joinTop a)
  have az (h : a = T.bot) : j = T.top :=
    btp ((congrArg T.neg h).trans n0)
  have bz (h : b = T.bot) : j = T.top := by
    have pb : T.meet p b = p := (T.pseudo a p).mp (ann p)
    have pz : p = T.bot :=
      pb.symm.trans ((congrArg (T.meet p) h).trans (T.meetBot p))
    exact atp ((congrArg T.neg pz).trans n0)
  have ab0 : T.meet a b = T.bot := ann a
  have aj : T.meet a j = a := T.absL a b
  have bj : T.meet b j = b := T.absR a b
  have jz (h : j = T.bot) : j = T.top :=
    az (aj.symm.trans ((congrArg (T.meet a) h).trans (T.meetBot a)))
  have ja (h : j = a) : j = T.top :=
    bz (bj.symm.trans ((congrArg (T.meet b) h).trans
      ((T.meetComm b a).trans ab0)))
  have jb (h : j = b) : j = T.top :=
    az (aj.symm.trans ((congrArg (T.meet a) h).trans ab0))
  have ab (h : a = b) : j = T.top :=
    az ((T.meetIdem a).symm.trans ((congrArg (T.meet a) h).trans ab0))
  rcases cover a with ha | ha | ha
  · exact az ha
  · exact atp ha
  rcases cover b with hb | hb | hb
  · exact bz hb
  · exact btp hb
  rcases cover j with hj | hj | hj
  · exact jz hj
  · exact hj
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    rcases hj with hj | hj <;> first
    | exact ab (ha.trans hb.symm)
    | exact ja (hj.trans ha.symm)
    | exact jb (hj.trans hb.symm)

end DER14502Census

#check DER14502Census.TruthTerms
#print axioms DER14502Census.TruthTerms
#check DER14502Census.small_wlem
#print axioms DER14502Census.small_wlem
