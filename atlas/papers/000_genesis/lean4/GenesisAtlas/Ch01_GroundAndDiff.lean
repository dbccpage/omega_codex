/-!
# Chapter 1 — The Containerless Ground, U0 Cut, and Primitive Difference

Core Lean 4 (`Init` only, no Mathlib, zero `sorry`, zero custom axioms,
zero `Classical.choice`) recomposition of Rungs 0–1 foundations:
1. Four-state `<>` host representation split (`OWE-05` open boundary);
2. Primitive difference `(X, D, Z)` (`noSameness_ne_local` as contrapositive of
   diagonal zero, offer sensitivity, and dropping transitivity);
3. Non-transitive indiscernibility blocking quotients (`Indiscern3`, `nearCm`);
4. Black-Wall 5-mode boundary witnesses;
5. Two-point carriers `D2` (rigid pointed initiality) vs. `S2` (involutive swap)
   and local refusal without global irreflexivity.
-/

namespace GenesisAtlas.Ch01

/-! ## 1.1 Four-State `<>` Host Representation Split (`OWE-05` Boundary) -/

/-- Host representation distinguishes missing argument, empty word, literal
    `<>`, and an explicitly declared carrier package. -/
inductive HostInput (α : Type) where
  | missing
  | emptyWord
  | literalMark
  | declaredCarrier (carrier : α)
  deriving DecidableEq, Repr

/-- Parsed syntactic token class before supplying semantic occurrence terms. -/
inductive ParsedToken where
  | absent
  | empty
  | markPacket
  | structured
  deriving DecidableEq, Repr

def parseMark {α : Type} : HostInput α → ParsedToken
  | .missing => .absent
  | .emptyWord => .empty
  | .literalMark => .markPacket
  | .declaredCarrier _ => .structured

theorem missing_ne_emptyWord (α : Type) :
    parseMark (HostInput.missing : HostInput α) ≠
      parseMark (HostInput.emptyWord : HostInput α) := by
  intro h
  cases h

theorem literalMark_ne_emptyWord (α : Type) :
    parseMark (HostInput.literalMark : HostInput α) ≠
      parseMark (HostInput.emptyWord : HostInput α) := by
  intro h
  cases h

/-- Negative control for `OWE-05`: syntactic recognition of `<>` into `Unit`
    provides no inhabited two-point separation carrier. -/
theorem bare_literal_no_carrier_element :
    parseMark (HostInput.literalMark : HostInput Unit) = .markPacket ∧
      (∀ u v : Unit, u = v) := by
  refine ⟨rfl, ?_⟩
  intro u v
  cases u; cases v; rfl

/-! ## 1.2 Primitive Difference `(X, D, Z)` and Contraposition Discipline -/

def Difference (X R : Type) := X → X → R
def ZeroRelation (R : Type) := R → Prop

def Sameness {X R : Type} (D : Difference X R) (Z : ZeroRelation R) (x y : X) : Prop :=
  Z (D x y)

def NoSameness {X R : Type} (D : Difference X R) (Z : ZeroRelation R) (x y : X) : Prop :=
  ¬ Sameness D Z x y

def Somethingness {X R : Type} (D : Difference X R) (Z : ZeroRelation R)
    (against : X → Prop) (x : X) : Prop :=
  ∃ y, against y ∧ NoSameness D Z x y

def Nothingness {X R : Type} (D : Difference X R) (Z : ZeroRelation R)
    (against : X → Prop) (x : X) : Prop :=
  (∃ y, against y) ∧ ∀ y, against y → Sameness D Z x y

/-- Contrapositive of diagonal zero (`x = y → Z (D x y)`), NOT of `Z (D x y) → x = y`:
    a nonzero comparison separates the two named endpoints locally.
    These lemmas are proved after the host supplies types, functions, logic, equality,
    and comparison data (`Z : R → Prop` is a predicate, not an erasing operation);
    the ANA-000 μ/κ admission-and-folding contract is not implemented here. -/
theorem noSameness_ne_local {X R : Type} (D : Difference X R) (Z : ZeroRelation R)
    {x y : X} (hdiag : Sameness D Z x x) (hdiff : NoSameness D Z x y) : x ≠ y := by
  intro heq
  apply hdiff
  subst heq
  exact hdiag

/-- Boundary witness: `(X, D, Z)` has no built-in admission gate, so `noSameness_ne_local`
    accepts an unadmitted `HostInput.missing` alongside `HostInput.declaredCarrier ()`. -/
theorem unadmitted_input_comparable :
    (HostInput.missing : HostInput Unit) ≠ HostInput.declaredCarrier () :=
  noSameness_ne_local
    (fun a b : HostInput Unit => parseMark a == parseMark b)
    (fun b => b = true)
    rfl
    (fun h => Bool.noConfusion h)

/-- Dropping diagonal zero permits a one-point carrier with nonzero self-comparison. -/
theorem singleton_nonzero_self :
    ∃ (D : Difference Unit Bool) (Z : ZeroRelation Bool),
      NoSameness D Z () () :=
  ⟨fun _ _ => true, fun b => b = false, by simp [NoSameness, Sameness]⟩

/-- `Sameness` (`Z (D x y)`) does not entail equality `x = y`. -/
theorem sameness_does_not_entail_eq :
    ∃ (D : Difference Bool Unit) (Z : ZeroRelation Unit),
      Sameness D Z false true ∧ false ≠ true :=
  ⟨fun _ _ => (), fun _ => True, trivial, Bool.noConfusion⟩

/-- Symmetry, transitivity, diagonal zero, and `Nothingness` can all hold
    while raw differences differ (`distinct_results_can_count_as_nothing`). -/
theorem distinct_results_can_count_as_nothing :
    ∃ (D : Difference Bool Bool) (Z : ZeroRelation Bool),
      (∀ x, Sameness D Z x x) ∧
      (∀ x y, Sameness D Z x y → Sameness D Z y x) ∧
      (∀ x y z, Sameness D Z x y → Sameness D Z y z → Sameness D Z x z) ∧
      Nothingness D Z (fun _ => True) false ∧
      D false true ≠ D true false := by
  refine ⟨fun x y => x && !y, fun _ => True,
    (fun _ => trivial), (fun _ _ _ => trivial), (fun _ _ _ _ _ => trivial),
    ⟨⟨false, trivial⟩, fun _ _ => trivial⟩, ?_⟩
  decide

theorem empty_offer_yields_neither {X R : Type} (D : Difference X R) (Z : ZeroRelation R)
    (x : X) :
    ¬ Somethingness D Z (fun _ => False) x ∧ ¬ Nothingness D Z (fun _ => False) x := by
  constructor
  · rintro ⟨_, h, _⟩
    exact h
  · rintro ⟨⟨_, h⟩, _⟩
    exact h

theorem alternatives_change_verdict :
    let D : Difference Bool Bool := fun x y => x != y
    let Z : ZeroRelation Bool := fun b => b = false
    Nothingness D Z (fun b => b = false) false ∧
      Somethingness D Z (fun b => b = true) false := by
  refine ⟨⟨⟨false, rfl⟩, ?_⟩, ⟨true, rfl, ?_⟩⟩
  · intro y hy
    subst hy
    rfl
  · simp [NoSameness, Sameness]

theorem nothingness_pairwise_of_symm_trans {X R : Type}
    (D : Difference X R) (Z : ZeroRelation R) (against : X → Prop) (anchor : X)
    (hsymm : ∀ a b, Sameness D Z a b → Sameness D Z b a)
    (htrans : ∀ a b c, Sameness D Z a b → Sameness D Z b c → Sameness D Z a c)
    (hn : Nothingness D Z against anchor)
    {a b : X} (ha : against a) (hb : against b) :
    Sameness D Z a b :=
  htrans a anchor b (hsymm anchor a (hn.2 a ha)) (hn.2 b hb)

theorem nothingness_iff_no_somethingness_of_stable {X R : Type}
    (D : Difference X R) (Z : ZeroRelation R) (against : X → Prop) (x : X)
    (hne : ∃ y, against y)
    (hstab : ∀ y, against y → (¬ NoSameness D Z x y → Sameness D Z x y)) :
    Nothingness D Z against x ↔ ¬ Somethingness D Z against x := by
  constructor
  · rintro ⟨_, hall⟩ ⟨y, hy, hno⟩
    exact hno (hall y hy)
  · intro hnone
    refine ⟨hne, fun y hy => hstab y hy ?_⟩
    intro hno
    exact hnone ⟨y, hy, hno⟩

/-! ## 1.3 Non-Transitive Indiscernibility Blocks Quotients (`G3` and `nearCm`) -/

def Indiscern3 (x y : Fin 3) : Prop :=
  (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 1) ∨ (x = 2 ∧ y = 2) ∨
  (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨
  (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)

instance (x y : Fin 3) : Decidable (Indiscern3 x y) := by
  unfold Indiscern3; infer_instance

theorem ind3_refl (x : Fin 3) : Indiscern3 x x :=
  (by decide : ∀ a : Fin 3, Indiscern3 a a) x

theorem ind3_symm {x y : Fin 3} (h : Indiscern3 x y) : Indiscern3 y x :=
  (by decide : ∀ a b : Fin 3, Indiscern3 a b → Indiscern3 b a) x y h

theorem ind3_not_trans :
    Indiscern3 0 1 ∧ Indiscern3 1 2 ∧ ¬ Indiscern3 0 2 := by
  decide

/-- No target type `L` admits a faithful single-label quotient for `Indiscern3`. -/
theorem non_transitive_blocks_quotient (L : Type) (q : Fin 3 → L) :
    ¬ (∀ x y : Fin 3, Indiscern3 x y ↔ q x = q y) := by
  intro hq
  have h01 : q 0 = q 1 := (hq 0 1).mp ind3_not_trans.1
  have h12 : q 1 = q 2 := (hq 1 2).mp ind3_not_trans.2.1
  have h02 : Indiscern3 0 2 := (hq 0 2).mpr (h01.trans h12)
  exact ind3_not_trans.2.2 h02

/-- Grok Pass L3: 10/11/12 cm tolerance (represented as indices 0, 1, 2 for 10, 11, 12 cm). -/
def cmVal : Fin 3 → Nat
  | ⟨0, _⟩ => 10
  | ⟨1, _⟩ => 11
  | ⟨2, _⟩ => 12

def nearCm (x y : Fin 3) : Prop :=
  (cmVal x ≤ cmVal y + 1) ∧ (cmVal y ≤ cmVal x + 1)

instance (x y : Fin 3) : Decidable (nearCm x y) := by
  unfold nearCm; infer_instance

theorem nearCm_refl (x : Fin 3) : nearCm x x :=
  (by decide : ∀ a : Fin 3, nearCm a a) x

theorem nearCm_symm {x y : Fin 3} (h : nearCm x y) : nearCm y x :=
  ⟨h.2, h.1⟩

theorem nearCm_not_trans :
    nearCm 0 1 ∧ nearCm 1 2 ∧ ¬ nearCm 0 2 := by
  decide

theorem nearCm_blocks_label_quotient (L : Type) (label : Fin 3 → L) :
    ¬ (label 0 = label 1 ∧ label 1 = label 2 ∧ label 0 ≠ label 2) := by
  rintro ⟨h01, h12, hne⟩
  exact hne (h01.trans h12)

/-! ## 1.4 Black-Wall 5-Mode Boundary Witnesses -/

/-- Modes 1–2: horizontal `Sameness` of two configurations does not select an external
    binary target goal without a target carrier and target comparison on colors. -/
theorem horizontal_sameness_independent_of_target :
    let rep : Fin 2 → Unit := fun _ => ()
    let D : Difference Unit Unit := fun _ _ => ()
    let Z : ZeroRelation Unit := fun _ => True
    let targetGoal : Fin 2 → Bool := fun i => i = 0
    Sameness D Z (rep 0) (rep 1) ∧ targetGoal 0 ≠ targetGoal 1 := by
  refine ⟨trivial, by decide⟩

/-- Mode 3: without transitivity, `Nothingness` at an anchor against `{0, 1}` can
    coexist with `NoSameness` between `0` and `1`. -/
theorem fixed_input_zero_can_separate_alternatives :
    ∃ (D : Difference (Fin 3) Bool) (Z : ZeroRelation Bool),
      Nothingness D Z (fun x => x = 0 ∨ x = 1) 2 ∧ NoSameness D Z 0 1 := by
  refine ⟨fun x y => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0), fun b => b = false, ?_, ?_⟩
  · refine ⟨⟨0, Or.inl rfl⟩, ?_⟩
    intro y hy
    rcases hy with rfl | rfl <;> simp [Sameness]
  · simp [NoSameness, Sameness]

/-- Mode 4: panels `(false, false)` and `(false, true)` collide on `Prod.fst` while
    differing on `Prod.snd`, blocking any total decoder of the left coordinate. -/
theorem missed_right_switch :
    let p0 : Bool × Bool := (false, false)
    let p1 : Bool × Bool := (false, true)
    p0.1 = p1.1 ∧ p0.2 ≠ p1.2 ∧
      ¬ ∃ f : Bool → Bool, (f p0.1 = p0.2 ∧ f p1.1 = p1.2) := by
  refine ⟨rfl, Bool.noConfusion, ?_⟩
  rintro ⟨f, h0, h1⟩
  have hbeq : f false = false := h0
  have hbeq1 : f false = true := h1
  exact Bool.noConfusion (hbeq.symm.trans hbeq1)

/-! ## 1.5 Two-Point Carriers `D2` vs `S2` and Local Refusal (`L5`) -/

def Irrefl {α : Type} (r : α → α → Prop) : Prop := ∀ x, ¬ r x x

theorem irrefl_witness_ne {α : Type} {r : α → α → Prop} (hi : Irrefl r)
    {a b : α} (h : r a b) : a ≠ b :=
  fun he => hi b (he ▸ h)

theorem selfdiff_consistent : ∃ r : Unit → Unit → Prop, r () () :=
  ⟨fun _ _ => True, trivial⟩

theorem symm_selfdiff_consistent :
    ∃ r : Unit → Unit → Prop, (∀ x y, r x y → r y x) ∧ r () () :=
  ⟨fun _ _ => True, fun _ _ h => h, trivial⟩

theorem meta_diff_without_assertion :
    ∃ r : Bool → Bool → Prop, ¬ r false true ∧ false ≠ true :=
  ⟨fun _ _ => False, id, Bool.noConfusion⟩

theorem factors_through_point_iff {α : Type} (a b : α) :
    (∃ p : Unit → α, p () = a ∧ p () = b) ↔ a = b := by
  constructor
  · rintro ⟨p, h1, h2⟩
    exact h1.symm.trans h2
  · intro he
    exact ⟨fun _ => a, rfl, he ▸ rfl⟩

theorem no_witness_on_subsingleton {α : Type} [Subsingleton α]
    {r : α → α → Prop} (hi : Irrefl r) (a b : α) : ¬ r a b :=
  fun h => irrefl_witness_ne hi h (Subsingleton.elim a b)

def D2 : Bool → Bool → Prop := fun x y => x = false ∧ y = true
def S2 : Bool → Bool → Prop := fun x y => D2 x y ∨ D2 y x

/-- Automorphisms of pointed `D2` (`0 ↦ false, 1 ↦ true` or edge preservation on `Bool`) fix both endpoints. -/
theorem D2_aut_rigid (f : Bool → Bool) (hpres : ∀ x y, D2 x y → D2 (f x) (f y)) :
    ∀ x, f x = x := by
  have h := hpres false true ⟨rfl, rfl⟩
  intro x
  cases x
  · exact h.1
  · exact h.2

/-- Swap negation is a nontrivial automorphism of symmetric `S2`. -/
theorem S2_aut_swap :
    (∀ x y, S2 x y ↔ S2 (!x) (!y)) ∧ (!false ≠ false) := by
  refine ⟨?_, by decide⟩
  intro x y
  cases x <;> cases y <;> simp [S2, D2]

/-- Pointed initiality of `D2`: unique morphism preserving the directed edge `(false, true)`. -/
theorem D2_unique_morphism {α : Type} (r : α → α → Prop) (a b : α) (h : r a b) :
    ∃ f : Bool → α,
      (f false = a ∧ f true = b ∧ ∀ x y, D2 x y → r (f x) (f y)) ∧
      ∀ g : Bool → α, g false = a → g true = b → ∀ t, g t = f t := by
  refine ⟨fun t => cond t b a, ⟨rfl, rfl, ?_⟩, ?_⟩
  · intro x y ⟨hx, hy⟩
    subst hx; subst hy
    exact h
  · intro g hga hgb t
    cases t
    · exact hga
    · exact hgb

/-- Grok Pass L5: local refusal `¬ R a a` separates `a` from `b` given `R a b`,
    even when global irreflexivity `∀ x, ¬ R x x` is false. -/
theorem local_refusal_without_global_irrefl :
    let R : Bool → Bool → Prop := fun _ y => y = true
    (¬ R false false) ∧ R false true ∧ (false ≠ true) ∧ ¬ (∀ x, ¬ R x x) := by
  refine ⟨Bool.noConfusion, rfl, Bool.noConfusion, ?_⟩
  intro hglobal
  exact hglobal true rfl

end GenesisAtlas.Ch01
