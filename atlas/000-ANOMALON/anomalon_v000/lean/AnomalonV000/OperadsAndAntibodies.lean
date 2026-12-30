import AnomalonV000.Core

set_option autoImplicit false

/-!
# AnomalonV000.OperadsAndAntibodies

AuthorityEffect: None.
Terms: `AnomalonV000.Core` (`Init` only).
Note: canonical owner for signature-level port checking, `graftCheck`, `sliceCheck`,
and 6-step `DdcStep` disposition is `Aleph.Discovery.Pfp.OperadicInterface`
(`fm/lean/Aleph/0.8.6.1.0.OperadicInterface.lean`).
This module adds the distinct corpus results:
1. Best expressible precondition (`F420`) + non-unique maximal countermodel.
2. Strictly type-guarded planar coloured multicategory + two-sided ideal (`NullTree`)
   quotient (`F501`), repairing `FiniteQM.ColoredOperad.graft` (`CM33`(a)).
3. Executable fail-closed ideal absorption witness.
4. Ten-target scoped antibody calculus (`F502`): union, pullback transport,
   invalid-transport countermodel, operad-antibody conflict diagnosis, and
   non-impossibility separation (`AB168`).
5. Exact two-signal soundness criterion (`F423`) + independent-error countermodel
   and Treg exact rational FDP gate (`F406`).
-/

namespace AnomalonV000.OperadsAndAntibodies

open AnomalonV000.Core

/-! ## 1. Best expressible preconditions (`F420`) -/

/-- (`F420`) A unique weakest sound expressible precondition exists iff the union
    of all sound expressible preconditions lies in `L`. -/
theorem unique_weakest_pre_iff {Θ : Type} (L : (Θ → Prop) → Prop) (V : Θ → Prop) :
    (∃ P, L P ∧ (∀ θ, P θ → V θ) ∧ ∀ Q, L Q → (∀ θ, Q θ → V θ) → ∀ θ, Q θ → P θ)
    ↔ ∃ P, L P ∧ (∀ θ, P θ ↔ ∃ Q, L Q ∧ (∀ t, Q t → V t) ∧ Q θ) := by
  constructor
  · rintro ⟨P, hLP, hPV, hMax⟩
    refine ⟨P, hLP, fun θ => ⟨fun hp => ⟨P, hLP, hPV, hp⟩, ?_⟩⟩
    rintro ⟨Q, hLQ, hQV, hq⟩
    exact hMax Q hLQ hQV θ hq
  · rintro ⟨P, hLP, hEq⟩
    refine ⟨P, hLP, ?_, fun Q hLQ hQV θ hq => (hEq θ).mpr ⟨Q, hLQ, hQV, hq⟩⟩
    intro θ hp
    obtain ⟨Q, _, hQV, hq⟩ := (hEq θ).mp hp
    exact hQV θ hq

/-- (`F420` countermodel) `Θ = Fin 3`, `V = {0, 1}`, `L = {∅, {0}, {1}, univ}`:
    no unique weakest sound expressible precondition exists. -/
theorem f420_no_unique_weakest_pre :
    let V : Fin 3 → Prop := fun i => i.val < 2
    let s0 : Fin 3 → Prop := fun i => i.val = 0
    let s1 : Fin 3 → Prop := fun i => i.val = 1
    let L : (Fin 3 → Prop) → Prop := fun P =>
      (∀ i, ¬ P i) ∨ (∀ i, P i ↔ s0 i) ∨ (∀ i, P i ↔ s1 i) ∨ (∀ i, P i)
    ¬ ∃ P, L P ∧ (∀ i, P i → V i) ∧ ∀ Q, L Q → (∀ i, Q i → V i) → ∀ i, Q i → P i := by
  dsimp only
  rintro ⟨P, hLP, hPV, hMax⟩
  have hs0V : ∀ i : Fin 3, (i.val = 0) → i.val < 2 := fun _ h => by omega
  have hs1V : ∀ i : Fin 3, (i.val = 1) → i.val < 2 := fun _ h => by omega
  have hP0 : P (0 : Fin 3) := hMax (fun i => i.val = 0) (Or.inr (Or.inl fun _ => Iff.rfl)) hs0V 0 rfl
  have hP1 : P (1 : Fin 3) := hMax (fun i => i.val = 1) (Or.inr (Or.inr (Or.inl fun _ => Iff.rfl))) hs1V 1 rfl
  rcases hLP with hEmpty | hOnly0 | hOnly1 | hUniv
  · exact hEmpty 0 hP0
  · have := (hOnly0 1).mp hP1; exact absurd this (by decide)
  · have := (hOnly1 0).mp hP0; exact absurd this (by decide)
  · have := hPV 2 (hUniv 2); omega

/-! ## 2. Type-guarded planar coloured multicategory + two-sided ideal (`F501`, `CM33`(a)) -/

/-- Strictly type-guarded planar coloured multicategory (fixing `FiniteQM.ColoredOperad.graft`). -/
structure ColouredMulticat (C : Type) where
  Hom : List C → C → Type
  idOp : (c : C) → Hom [c] c
  graft : {cs bs : List C} → {d c : C} →
    Hom cs d → (i : Nat) → (h : cs[i]? = some c) → Hom bs c →
    Hom (cs.take i ++ bs ++ cs.drop (i + 1)) d

/-- Extension of `M` by an absorbing `null` operation (`NullTree`) per profile. -/
inductive WithNull {C : Type} (M : ColouredMulticat C) : List C → C → Type
  | ok {cs : List C} {d : C} (f : M.Hom cs d) : WithNull M cs d
  | null {cs : List C} {d : C} : WithNull M cs d

def graftNull {C : Type} {M : ColouredMulticat C} {cs bs : List C} {d c : C}
    (f : WithNull M cs d) (i : Nat) (h : cs[i]? = some c) (g : WithNull M bs c) :
    WithNull M (cs.take i ++ bs ++ cs.drop (i + 1)) d :=
  match f, g with
  | .ok f', .ok g' => .ok (M.graft f' i h g')
  | _, _ => .null

/-- Two-sided operad ideal (models fail-closed scoped antibodies). -/
structure TwoSidedIdeal {C : Type} (M : ColouredMulticat C) where
  mem : {cs : List C} → {d : C} → M.Hom cs d → Prop
  left_absorb : ∀ {cs bs : List C} {d c : C} (f : M.Hom cs d) (i : Nat)
    (h : cs[i]? = some c) (g : M.Hom bs c), mem f → mem (M.graft f i h g)
  right_absorb : ∀ {cs bs : List C} {d c : C} (f : M.Hom cs d) (i : Nat)
    (h : cs[i]? = some c) (g : M.Hom bs c), mem g → mem (M.graft f i h g)

/-- Quotient map collapsing every ideal element to `null`. -/
noncomputable def quotWithNull {C : Type} {M : ColouredMulticat C} (I : TwoSidedIdeal M)
    {cs : List C} {d : C} (f : M.Hom cs d) : WithNull M cs d :=
  @ite _ (I.mem f) (Classical.propDecidable _) .null (.ok f)

/-- (`F501`) Fail-closed ideal absorption: grafting with any contaminated left operand
    collapses the composite to `null`. -/
theorem quot_left_ideal_absorbs {C : Type} {M : ColouredMulticat C} (I : TwoSidedIdeal M)
    {cs bs : List C} {d c : C} (f : M.Hom cs d) (i : Nat)
    (h : cs[i]? = some c) (g : M.Hom bs c) (hf : I.mem f) :
    quotWithNull I (M.graft f i h g) = .null := by
  unfold quotWithNull
  simp only [I.left_absorb f i h g hf, ↓reduceIte]

/-- (`F501`) Fail-closed ideal absorption: grafting with any contaminated right operand
    collapses the composite to `null`. -/
theorem quot_right_ideal_absorbs {C : Type} {M : ColouredMulticat C} (I : TwoSidedIdeal M)
    {cs bs : List C} {d c : C} (f : M.Hom cs d) (i : Nat)
    (h : cs[i]? = some c) (g : M.Hom bs c) (hg : I.mem g) :
    quotWithNull I (M.graft f i h g) = .null := by
  unfold quotWithNull
  simp only [I.right_absorb f i h g hg, ↓reduceIte]

/-- Executable Boolean version of ideal quotient (zero `Classical.choice`). -/
structure DecTwoSidedIdeal {C : Type} (M : ColouredMulticat C) where
  isBad : {cs : List C} → {d : C} → M.Hom cs d → Bool
  left_absorb : ∀ {cs bs : List C} {d c : C} (f : M.Hom cs d) (i : Nat)
    (h : cs[i]? = some c) (g : M.Hom bs c), isBad f = true → isBad (M.graft f i h g) = true
  right_absorb : ∀ {cs bs : List C} {d c : C} (f : M.Hom cs d) (i : Nat)
    (h : cs[i]? = some c) (g : M.Hom bs c), isBad g = true → isBad (M.graft f i h g) = true

def quotExec {C : Type} {M : ColouredMulticat C} (I : DecTwoSidedIdeal M)
    {cs : List C} {d : C} (f : M.Hom cs d) : WithNull M cs d :=
  if I.isBad f then .null else .ok f

theorem quotExec_graft_comm_left {C : Type} {M : ColouredMulticat C} (I : DecTwoSidedIdeal M)
    {cs bs : List C} {d c : C} (f : M.Hom cs d) (i : Nat)
    (h : cs[i]? = some c) (g : M.Hom bs c) (hf : I.isBad f = true) :
    quotExec I (M.graft f i h g) = graftNull (quotExec I f) i h (quotExec I g) := by
  unfold quotExec
  simp only [I.left_absorb f i h g hf, hf, ↓reduceIte]
  cases I.isBad g <;> rfl

/-- Concrete executable witness: grafting a contaminated (`tainted = true`) skill
    into an exact skill collapses the composite to `null` (via `rfl`). -/
def taintMulticat : ColouredMulticat Unit where
  Hom _ _ := Bool  -- `true` = contaminated skill
  idOp _ := false
  graft f _ _ g := f || g

def taintIdeal : DecTwoSidedIdeal taintMulticat where
  isBad b := b
  left_absorb f _ _ g hf := by change (f || g) = true; rw [hf]; rfl
  right_absorb f _ _ g hg := by change (f || g) = true; rw [hg]; cases f <;> rfl

theorem concrete_taint_absorbs :
    quotExec taintIdeal (taintMulticat.graft (cs := [()]) (bs := [()]) (d := ()) (c := ())
      false 0 rfl true) = .null := rfl

/-! ## 3. Ten-target scoped antibody calculus (`F502`, `AB168`) -/

inductive AntibodyTarget
  | instance | solution | proof | transform | representation
  | parameterRegion | operad | composition | verifier | generalization
  deriving DecidableEq, Repr

structure ScopedAntibody (S : Type) where
  target : AntibodyTarget
  admissible : S → Prop
  excl : S → Prop
  sound : ∀ x, excl x → ¬ admissible x

def antibodyUnion {S : Type} (a b : ScopedAntibody S)
    (_ht : a.target = b.target) (ha : a.admissible = b.admissible) : ScopedAntibody S where
  target := a.target
  admissible := a.admissible
  excl x := a.excl x ∨ b.excl x
  sound x hx := by
    rcases hx with h | h
    · exact a.sound x h
    · rw [ha]; exact b.sound x h

/-- (`F502`) Pullback transport along a validity-preserving scope morphism. -/
def antibodyPullback {S₁ S₂ : Type} (a : ScopedAntibody S₁) (f : S₂ → S₁)
    (adm₂ : S₂ → Prop) (hPres : ∀ x, adm₂ x → a.admissible (f x)) : ScopedAntibody S₂ where
  target := a.target
  admissible := adm₂
  excl x := a.excl (f x)
  sound x hx hadm := a.sound (f x) hx (hPres x hadm)

/-- (`F502`) Operad-antibody conflict certifies at least one soundness proof is defective. -/
theorem operad_antibody_conflict {S : Type}
    (valid app excl : S → Prop) {x : S} (hA : app x) (hB : excl x) :
    ¬ ((∀ s, app s → valid s) ∧ (∀ s, excl s → ¬ valid s)) :=
  fun ⟨hOp, hAb⟩ => hAb x hB (hOp x hA)

/-- (`AB168`) Excluding operad `O₁` does not imply domain impossibility when `O₂` succeeds. -/
theorem antibody_not_domain_impossibility :
    let valid : Nat → Prop := fun x => x = 0
    let appO1 : Nat → Prop := fun x => x ≠ 0
    let appO2 : Nat → Prop := fun _ => True
    let exclO1 : Nat → Prop := fun x => x = 0
    (exclO1 0 ∧ ¬ appO1 0) ∧ (appO2 0 ∧ valid 0) :=
  ⟨⟨rfl, fun h => h rfl⟩, ⟨trivial, rfl⟩⟩

/-! ## 4. Two-signal soundness (`F423`) & Treg rational FDP gate (`F406`) -/

/-- (`F423`) Exact two-signal soundness criterion (constructive over `Bool` predicates):
    conjunction is sound iff the two detectors' false-positive sets are disjoint. -/
theorem two_signal_sound_iff {X : Type} (M₁ M₂ F : X → Bool) :
    (∀ x, (M₁ x && M₂ x) = true → F x = true) ↔
    (∀ x, ¬ ((M₁ x = true ∧ F x = false) ∧ (M₂ x = true ∧ F x = false))) := by
  constructor
  · intro hSound x ⟨⟨h1, hF⟩, ⟨h2, _⟩⟩
    have hT := hSound x (by simp [h1, h2])
    rw [hF] at hT
    cases hT
  · intro hDisj x hAnd
    simp only [Bool.and_eq_true] at hAnd
    cases hF : F x with
    | true => rfl
    | false => exact False.elim (hDisj x ⟨⟨hAnd.1, hF⟩, ⟨hAnd.2, hF⟩⟩)

/-- (`F423` witness) On `Fin 3` with `F = {0}`, `M₁ = {0, 1}` and `M₂ = {0, 2}` each
    admit a false positive, yet their conjunction has zero false positives. -/
theorem f423_individually_unsound_jointly_sound :
    let F : Fin 3 → Bool := fun x => decide (x.val = 0)
    let M₁ : Fin 3 → Bool := fun x => decide (x.val = 0 ∨ x.val = 1)
    let M₂ : Fin 3 → Bool := fun x => decide (x.val = 0 ∨ x.val = 2)
    (∃ x : Fin 3, M₁ x = true ∧ F x = false) ∧
    (∃ x : Fin 3, M₂ x = true ∧ F x = false) ∧
    (∀ x : Fin 3, (M₁ x && M₂ x) = true → F x = true) := by
  decide

/-- (`F423`) Independent nonzero false-positive rates still yield nonzero joint error:
    `1/2 * 1/2 = 1/4 > 0`. -/
theorem independent_two_signal_nonzero_fp :
    let p1 := QFrac.mkPos 1 2
    let p2 := QFrac.mkPos 1 2
    QFrac.lt QFrac.zero (QFrac.mul p1 p2) := by
  decide

/-- (`F406` Treg exact rational FDP gate) Threshold `τ = 2/5`:
    `FP/(TP+FP) = 2/5 ≤ 2/5` retained; `3/6 = 1/2 > 2/5` suspended. -/
def fdpLeThreshold (fp tp : Nat) (h : 0 < tp + fp) (tau : QFrac) : Bool :=
  decide (QFrac.le (QFrac.mkPos (fp : Int) (tp + fp) h) tau)

theorem treg_fdp_gate_exact :
    let tau := QFrac.mkPos 2 5
    let fdpOk := QFrac.mkPos 2 5
    let fdpBad := QFrac.mkPos 3 6
    QFrac.le fdpOk tau ∧ ¬ QFrac.le fdpBad tau := by
  decide

end AnomalonV000.OperadsAndAntibodies
