import Aleph.«1.1.0.0.4.BridgeObligationReductions»
import WitnessedDifference.ComponentHolonomy
import Aleph.«1.1.0.0.152.RungDemandAndClassCount»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/TraceAndGluing.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


namespace WitnessedDifference.TraceAndGluing
open BridgeObligationReductions

abbrev Lift := Bool × Bool → Bool × Bool
def trace (f : Lift) (p : Bool × Bool) (n : Nat) := (iterStep f n p).1

/-- Even a reader of every initial state and every horizon cannot recover the hidden law. -/
theorem no_trace_classifier :
    ¬ ∃ read : ((Bool × Bool) → Nat → Bool) → Prop, ∀ f : Lift,
      (∀ p, (f p).1 = !p.1) → (read (trace f) ↔ ∀ p, f (f p) ≠ p) := by
  rintro ⟨read, spec⟩
  have eqv : trace step4Sheet = trace step4Triv := funext fun p => funext fun n =>
    (base_projection_indistinguishable_across_all_16_lifts false false false false n p).2
  obtain ⟨pos, neg⟩ := two_step_irreflexivity_uniquely_forces_sheet_flip
  have seen := (spec step4Sheet (fun _ => rfl)).mpr pos
  rw [eqv] at seen
  exact (spec step4Triv (fun _ => rfl)).mp seen (false,false) (neg _)

/-- Three distinct ordered three-slot windows and a separate anchor on six slots. -/
def window (p t : Fin 3) : Fin 6 := ⟨p.val + t.val, by omega⟩
theorem overlapping_allocation :
    (∀ p : Fin 3, ∀ a b, window p a = window p b → a = b) ∧
    (∀ p q, window p 0 = window q 0 → p = q) ∧
    (∀ p t, window p t ≠ 5) ∧ window 0 1 = window 1 0 := by decide

/-- Each of the nine local positions and the anchor can be set independently
    exactly when none share a physical slot. The tenth input denotes the anchor. -/
def independentlyWritable (slots : Fin 10 → Fin n) : Prop :=
  ∀ labels : Fin 10 → Bool, ∃ board : Fin n → Bool, ∀ i, board (slots i) = labels i

theorem independent_iff_disjoint (slots : Fin 10 → Fin n) :
    independentlyWritable slots ↔ ∀ i j, slots i = slots j → i = j := by
  constructor
  · intro h i j same
    obtain ⟨b,hb⟩ := h (fun x => decide (x = i))
    have e := (hb i).symm.trans ((congrArg b same).trans (hb j))
    exact (show j = i by simpa using e.symm).symm
  · intro inj labels
    let board (v : Fin n) := (List.finRange 10).any (fun j => slots j == v && labels j)
    refine ⟨board, fun i => ?_⟩
    apply Bool.eq_iff_iff.mpr
    simp only [board, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
    exact ⟨fun ⟨j,_,e,hj⟩ => inj j i e ▸ hj, fun hi => ⟨i,List.mem_finRange i,rfl,hi⟩⟩

theorem independent_ten_slot_floor (slots : Fin 10 → Fin n) (h : independentlyWritable slots) :
    10 ≤ n := by
  have inj := (independent_iff_disjoint slots).mp h
  have nd := RungDemandAndClassCount.nodup_map_inj_on slots (List.nodup_finRange 10)
  have le := RungIso.length_le_of_nodup_sub ((List.finRange 10).map slots) (List.finRange n)
    (nd (fun x _ y _ e => inj x y e)) (fun x _ => List.mem_finRange x)
  simpa using le

open FamilyClosureNaturality NaturalSectionHolonomy ComponentHolonomy

def walkSetoid (D : HFamily) : Setoid D.Obj where
  r a b := Nonempty (Walk D a b)
  iseqv := ⟨fun a => ⟨.nil a⟩, fun ⟨w⟩ => ⟨w.reverse⟩,
    fun ⟨u⟩ ⟨v⟩ => ⟨u.append v⟩⟩

/-- Classical choice selects one root per walk component and one route to each object. -/
theorem unrestricted_gluing_of_choice (choose : {A : Type} → Nonempty A → A) :
    UnrestrictedGluing := by
  intro D h
  obtain ⟨p, hp⟩ := h
  let S := walkSetoid D
  let point (c : Quotient S) : {a : D.Obj // Quotient.mk S a = c} :=
    choose ((Quotient.exists_rep c).elim fun a h => ⟨⟨a,h⟩⟩)
  let rep (c : Quotient S) := (point c).val
  have sectionEq (c : Quotient S) : Quotient.mk S (rep c) = c := (point c).property
  let route (a : D.Obj) : Walk D (rep (Quotient.mk S a)) a :=
    choose (show Nonempty (Walk D _ a) from Quotient.exact (sectionEq _))
  have same {a b : D.Obj} (e : D.Hom a b) : Quotient.mk S a = Quotient.mk S b :=
    Quotient.sound (s := S) (show Nonempty (Walk D a b) from ⟨.fwd e (.nil b)⟩)
  obtain ⟨s, hs, _, _⟩ :=
    (component_values_iff_unique_section rep (Quotient.mk S) sectionEq route same
      (fun c => p (rep c))).mp (fun c => hp (rep c))
  exact ⟨s, hs⟩


/-- Members of a class are tagged so every pointed fiber has a nonzero pair. -/
abbrev Tagged {A : Type} (S : Setoid A) (a : A) := {x : A // S.r a x} × Bool

def tagObs {A : Type} (S : Setoid A) (a : A) : DiffObs (Tagged S a) Bool where
  delta x y := x.2 == y.2
  Zero v := v = true
  zero_refl _ := by simp
  zero_symm h := beq_iff_eq.mpr (beq_iff_eq.mp h).symm
  zero_trans h k := beq_iff_eq.mpr ((beq_iff_eq.mp h).trans (beq_iff_eq.mp k))

private def rebase {A : Type} {S : Setoid A} {a b : A} (h : S.r a b)
    (x : Tagged S a) : Tagged S b := (⟨x.1.val, S.trans (S.symm h) x.1.property⟩, x.2)

def classFamily {A : Type} (S : Setoid A) : HFamily where
  Obj := A
  car := Tagged S
  res _ := Bool
  obs := tagObs S
  Hom a b := PLift (S.r a b)
  iso _ _ h := ⟨⟨rebase h.down, rebase (S.symm h.down), fun _ => rfl, fun _ => rfl⟩,
    Bij.rfl' _, fun _ _ => rfl, fun _ => Iff.rfl⟩

private def forgetPoint {A : Type} {S : Setoid A} {a : A}
    (x : NonZeroPair ((classFamily S).obs a)) : (A × Bool) × (A × Bool) :=
  ((x.val.1.1.val, x.val.1.2), (x.val.2.1.val, x.val.2.2))

private theorem forget_transport {A : Type} {S : Setoid A} {a b : A}
    (w : Walk (classFamily S) a b) (x : NonZeroPair ((classFamily S).obs a)) :
    forgetPoint (w.transport x) = forgetPoint x :=
  match w with
  | .nil _ => rfl
  | .fwd h tail => forget_transport tail (((classFamily S).iso _ _ h).mapPair x)
  | .bwd h tail => forget_transport tail (((classFamily S).iso _ _ h).symm.mapPair x)

theorem classFamily_local {A : Type} (S : Setoid A) : LocalLoopPairs (classFamily S) := by
  let p : HSec (classFamily S) := fun a =>
    ⟨((⟨a,S.refl a⟩,false), (⟨a,S.refl a⟩,true)), by change ¬ (false == true) = true; decide⟩
  refine ⟨p, fun a w => ?_⟩
  have e := forget_transport w (p a)
  apply Subtype.ext
  apply Prod.ext <;> apply Prod.ext
  · exact Subtype.ext (congrArg (fun z => z.1.1) e)
  · exact congrArg (fun z => z.1.2) e
  · exact Subtype.ext (congrArg (fun z => z.2.1) e)
  · exact congrArg (fun z => z.2.2) e

theorem gluing_selects_classes (glue : UnrestrictedGluing) {A : Type} (S : Setoid A) :
    ∃ rep : A → A, (∀ a, S.r a (rep a)) ∧ ∀ a b, S.r a b → rep a = rep b := by
  obtain ⟨s,hs⟩ := glue _ (classFamily_local S)
  exact ⟨fun a => (s a).val.1.1.val, fun a => (s a).val.1.1.property,
    fun a b h => congrArg (fun z => (forgetPoint z).1.1) (hs a b ⟨h⟩)⟩

/-- Diaconescu's two points: their classes coincide precisely when p holds. -/
theorem unrestricted_gluing_implies_em (glue : UnrestrictedGluing) (p : Prop) : p ∨ ¬p := by
  let S : Setoid Bool := ⟨fun a b => a = b ∨ p,
    ⟨fun _ => .inl rfl, fun h => h.imp Eq.symm id, fun h k =>
      h.elim (fun e => e ▸ k) Or.inr⟩⟩
  obtain ⟨rep, inside, same⟩ := gluing_selects_classes glue S
  by_cases e : rep false = rep true
  · have h := S.trans (inside false) (e ▸ S.symm (inside true))
    exact Or.inl (h.resolve_left Bool.false_ne_true)
  · exact Or.inr fun hp => e (same false true (.inr hp))

/-- Negation table on the three-element chain (`0 ↦ 2`, otherwise `0`); with meet
`chainMeet` and join `chainJoin` its lattice/Heyting laws are `chain3_heyting_laws` and
`chain3_heyting_completion` below. WLEM (`¬v ∨ ¬¬v`, join `chainJoin`) reaches `2` at
every element, while EM (`v ∨ ¬v`) at `1` does not. -/
def chainNeg (v : Fin 3) : Fin 3 := if v = 0 then 2 else 0

/-- Meet/join tables on the three-element chain. Local definitions rather than
`min`/`max` on `Fin 3`: the pinned toolchain (v4.33.0) has no `Min (Fin n)` /
`Max (Fin n)` instance, so the laws below are stated over these tables. -/
def chainMeet (a b : Fin 3) : Fin 3 := if a.val ≤ b.val then a else b

def chainJoin (a b : Fin 3) : Fin 3 := if a.val ≤ b.val then b else a

/-- Heyting implication table on the three-element chain: top `2` when `a ≤ b`,
otherwise `b`; the adjunction is proved in `chain3_heyting_completion`. -/
def chainImp (a b : Fin 3) : Fin 3 := if a.val ≤ b.val then 2 else b
theorem chain_separates_wlem_em :
    (∀ v, max (chainNeg v).val (chainNeg (chainNeg v)).val = 2) ∧
    max 1 (chainNeg 1).val ≠ 2 := by decide

/-- The three-chain operations (meet `chainMeet`, join `chainJoin`, `chainNeg`) satisfy exactly
these laws, checked exhaustively on `Fin 3`: associativity of `chainMeet` and `chainJoin`,
both absorption laws, meet-over-join distributivity, and `chainNeg` is
pseudocomplement (`chainMeet a b = 0 ↔ chainMeet b (chainNeg a) = b`). Commutativity, bounds,
join-over-meet distributivity, and the implication adjunction are in
`chain3_heyting_completion`; together the two conjunctions are the bounded
distributive-lattice + Heyting-implication laws for the three-element chain
(no structure instance is packaged). -/
theorem chain3_heyting_laws :
    (∀ a b c : Fin 3, chainMeet (chainMeet a b) c = chainMeet a (chainMeet b c)) ∧
    (∀ a b c : Fin 3, chainJoin (chainJoin a b) c = chainJoin a (chainJoin b c)) ∧
    (∀ a b : Fin 3, chainMeet a (chainJoin a b) = a) ∧
    (∀ a b : Fin 3, chainJoin a (chainMeet a b) = a) ∧
    (∀ a b c : Fin 3, chainMeet a (chainJoin b c) = chainJoin (chainMeet a b) (chainMeet a c)) ∧
    (∀ a b : Fin 3, chainMeet a b = 0 ↔ chainMeet b (chainNeg a) = b) := by
  decide

/-- Completion of the three-chain Heyting laws, checked exhaustively on `Fin 3`:
commutativity of `chainMeet`/`chainJoin`, bounds (`0` bottom, `2` top for both operations),
idempotence, join-over-meet distributivity, `chainNeg a = chainImp a 0`, and the
implication adjunction `chainMeet a b ≤ c ↔ b ≤ chainImp a c`. -/
theorem chain3_heyting_completion :
    (∀ a b : Fin 3, chainMeet a b = chainMeet b a) ∧
    (∀ a b : Fin 3, chainJoin a b = chainJoin b a) ∧
    (∀ a : Fin 3, chainMeet a 2 = a) ∧
    (∀ a : Fin 3, chainJoin a 0 = a) ∧
    (∀ a : Fin 3, chainMeet a 0 = 0) ∧
    (∀ a : Fin 3, chainJoin a 2 = 2) ∧
    (∀ a : Fin 3, chainMeet a a = a ∧ chainJoin a a = a) ∧
    (∀ a b c : Fin 3, chainJoin a (chainMeet b c) = chainMeet (chainJoin a b) (chainJoin a c)) ∧
    (∀ a : Fin 3, chainNeg a = chainImp a 0) ∧
    (∀ a b c : Fin 3, chainMeet a b ≤ c ↔ b ≤ chainImp a c) := by
  decide

end WitnessedDifference.TraceAndGluing
