/-!
# Representation and demand

`r : X → R` is the report, `A x y` says `y` is an acceptable answer at state `x`.

* A decoder into acceptable answers exists iff every occupied fibre has a common one.
  `Classical.choice` is used in the backward direction only.
* The single-valued factorization criterion is already proved in
  `fm/lean/Aleph/0.0.0.0.4.FiberObstruction.lean` (`recoverable_iff_fiberConstant`); only the
  reduction to it is given here.
* The operation-closed refinement of the demand kernel is already proved in
  `fm/lean/AlephIR/KernelCongruence.lean` (`thetaFam_congr`, `thetaFam_largest`).  Here: the
  definition `congruenceCore` of `extracted_mathematics.lean` is not that relation, and a repair.
-/

namespace Recovered.RepresentationAndDemand

universe u v v' w

section Fibre

variable {X : Type u} {R : Type v} {Y : Type w}

/-- The realized reports. -/
def Occupied (r : X → R) := { o : R // ∃ x, r x = o }

def occ (r : X → R) (x : X) : Occupied r := ⟨r x, x, rfl⟩

def CommonOnFibres (r : X → R) (A : X → Y → Prop) : Prop :=
  ∀ o : R, (∃ x, r x = o) → ∃ y, ∀ x, r x = o → A x y

theorem decoder_iff_commonOnFibres (r : X → R) (A : X → Y → Prop) :
    (∃ f : Occupied r → Y, ∀ x, A x (f (occ r x))) ↔ CommonOnFibres r A := by
  constructor
  · intro ⟨f, hf⟩ o ho
    refine ⟨f ⟨o, ho⟩, fun x hx => ?_⟩
    have e : occ r x = (⟨o, ho⟩ : Occupied r) := Subtype.ext hx
    exact e ▸ hf x
  · intro h
    exact ⟨fun o => Classical.choose (h o.1 o.2),
      fun x => Classical.choose_spec (h (r x) ⟨x, rfl⟩) x rfl⟩

/-- A decoder on all of `R` additionally needs a value for unoccupied reports. -/
theorem totalDecoder_iff_commonOnFibres [Nonempty Y] (r : X → R) (A : X → Y → Prop) :
    (∃ f : R → Y, ∀ x, A x (f (r x))) ↔ CommonOnFibres r A := by
  constructor
  · intro ⟨f, hf⟩ o _
    exact ⟨f o, fun x hx => hx ▸ hf x⟩
  · intro h
    have pick : ∀ o : R, ∃ y : Y, ∀ x, r x = o → A x y := by
      intro o
      by_cases ho : ∃ x, r x = o
      · exact h o ho
      · exact ⟨Classical.choice inferInstance, fun x hx => absurd ⟨x, hx⟩ ho⟩
    exact ⟨fun o => Classical.choose (pick o),
      fun x => Classical.choose_spec (pick (r x)) x rfl⟩

/-- `Nonempty Y` cannot be dropped: no state, one unoccupied report, no answers. -/
theorem totalDecoder_needs_answer :
    CommonOnFibres (nofun : Empty → Unit) (fun _ (_ : Empty) => True) ∧
      ¬ ∃ _ : Unit → Empty, True := by
  constructor
  · intro _ ⟨x, _⟩
    exact x.elim
  · intro ⟨f, _⟩
    exact (f ()).elim

theorem no_decoder_of_collision (r : X → R) (A : X → Y → Prop) {x x' : X}
    (hr : r x = r x') (hdis : ∀ y, ¬ (A x y ∧ A x' y)) :
    ¬ ∃ f : R → Y, ∀ x, A x (f (r x)) :=
  fun ⟨f, hf⟩ => hdis (f (r x)) ⟨hf x, hr ▸ hf x'⟩

/-- Refining the report never destroys existence of a rule. -/
theorem decoder_of_refinement {R' : Type v'} (r : X → R) (r' : X → R') (g : R' → R)
    (hg : ∀ x, r x = g (r' x)) (A : X → Y → Prop) (h : ∃ f : R → Y, ∀ x, A x (f (r x))) :
    ∃ f : R' → Y, ∀ x, A x (f (r' x)) :=
  let ⟨f, hf⟩ := h
  ⟨fun o => f (g o), fun x => by
    show A x (f (g (r' x)))
    rw [← hg x]
    exact hf x⟩

/-- With the single acceptable answer `d x`, the fibre condition is constancy of `d` on fibres. -/
theorem commonOnFibres_singleValued (r : X → R) (d : X → Y) :
    CommonOnFibres r (fun x y => y = d x) ↔ ∀ a b, r a = r b → d a = d b := by
  constructor
  · intro h a b hab
    obtain ⟨y, hy⟩ := h (r a) ⟨a, rfl⟩
    exact (hy a rfl).symm.trans (hy b hab.symm)
  · intro h _ ⟨x0, h0⟩
    exact ⟨d x0, fun x hx => h x0 x (h0.trans hx.symm)⟩

end Fibre

/-- A common repair exists although the diagnosis is not identifiable from the record. -/
theorem repair_without_identification :
    let B : Bool → Fin 3 → Prop := fun m a => if m then a = 0 ∨ a = 2 else a = 1 ∨ a = 2
    (∃ f : Unit → Fin 3, ∀ m, B m (f ())) ∧ ¬ ∃ g : Unit → Bool, ∀ m, g () = m := by
  refine ⟨⟨fun _ => 2, fun m => by cases m <;> simp⟩, ?_⟩
  intro ⟨g, hg⟩
  exact Bool.false_ne_true ((hg false).symm.trans (hg true))

/-! ## The operation-closed core -/

abbrev Rel (α : Type u) := α → α → Prop

def IsEquivRel {α : Type u} (r : Rel α) : Prop :=
  (∀ x, r x x) ∧ (∀ ⦃x y⦄, r x y → r y x) ∧ (∀ ⦃x y z⦄, r x y → r y z → r x z)

def Congruence {α : Type u} (ops : List (α → α)) (r : Rel α) : Prop :=
  IsEquivRel r ∧ ∀ f, f ∈ ops → ∀ x y, r x y → r (f x) (f y)

def runWord {α : Type u} : List (α → α) → α → α
  | [], x => x
  | f :: fs, x => runWord fs (f x)

/-- The source definition, verbatim: the words range over all functions and `ops` is unused. -/
def congruenceCore {α : Type u} (_ops : List (α → α)) (r : Rel α) : Rel α :=
  fun x y => ∀ word : List (α → α), r (runWord word x) (runWord word y)

/-- `congruenceCore` is not the greatest `ops`-congruence inside `r`. -/
theorem congruenceCore_not_greatest :
    ∃ (ops : List (Fin 3 → Fin 3)) (r : Rel (Fin 3)),
      Congruence ops r ∧ r 0 1 ∧ ¬ congruenceCore ops r 0 1 := by
  refine ⟨[], fun x y => (x = 2 ↔ y = 2), ?_, by decide, ?_⟩
  · exact ⟨⟨fun _ => Iff.rfl, fun _ _ h => h.symm, fun _ _ _ h k => h.trans k⟩,
      fun _ hf => nomatch hf⟩
  · intro h
    have bad := h [fun x => if x = 1 then 2 else 0]
    revert bad
    simp only [runWord]
    decide

/-- Repair: every letter of a word lies in `ops`. -/
def opCore {α : Type u} (ops : List (α → α)) (r : Rel α) : Rel α :=
  fun x y => ∀ word : List (α → α), (∀ f ∈ word, f ∈ ops) → r (runWord word x) (runWord word y)

theorem opCore_le {α : Type u} (ops : List (α → α)) (r : Rel α) :
    ∀ x y, opCore ops r x y → r x y :=
  fun _ _ h => h [] (fun _ hf => nomatch hf)

theorem opCore_congruence {α : Type u} (ops : List (α → α)) (r : Rel α) (hr : IsEquivRel r) :
    Congruence ops (opCore ops r) := by
  refine ⟨⟨fun x w _ => hr.1 _, fun x y h w hw => hr.2.1 (h w hw),
    fun x y z h k w hw => hr.2.2 (h w hw) (k w hw)⟩, ?_⟩
  intro f hf x y h word hw
  exact h (f :: word) (List.forall_mem_cons.mpr ⟨hf, hw⟩)

theorem opCore_greatest {α : Type u} (ops : List (α → α)) (r q : Rel α)
    (hq : Congruence ops q) (hqr : ∀ x y, q x y → r x y) :
    ∀ x y, q x y → opCore ops r x y := by
  intro x y h word
  induction word generalizing x y with
  | nil => exact fun _ => hqr x y h
  | cons f rest ih =>
    intro hw
    have hw' := List.forall_mem_cons.mp hw
    exact ih (f x) (f y) (hq.2 f hw'.1 x y h) hw'.2

end Recovered.RepresentationAndDemand

#print axioms Recovered.RepresentationAndDemand.decoder_iff_commonOnFibres
#print axioms Recovered.RepresentationAndDemand.totalDecoder_iff_commonOnFibres
#print axioms Recovered.RepresentationAndDemand.totalDecoder_needs_answer
#print axioms Recovered.RepresentationAndDemand.no_decoder_of_collision
#print axioms Recovered.RepresentationAndDemand.decoder_of_refinement
#print axioms Recovered.RepresentationAndDemand.commonOnFibres_singleValued
#print axioms Recovered.RepresentationAndDemand.repair_without_identification
#print axioms Recovered.RepresentationAndDemand.congruenceCore_not_greatest
#print axioms Recovered.RepresentationAndDemand.opCore_le
#print axioms Recovered.RepresentationAndDemand.opCore_congruence
#print axioms Recovered.RepresentationAndDemand.opCore_greatest
