-- source: Ch01_GroundAndDiff.lean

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

-- source: Ch02_FibersAndU1.lean

import GenesisAtlas.Ch01_GroundAndDiff

/-!
# Chapter 2 — Pre-Genesis Report Fibers, Homology Retraction, U1 Minimality & Bypass Contact

Core Lean 4 (`Init` only, no Mathlib, zero `sorry`, zero custom `axiom` declarations,
zero `Classical.choice`) recomposition of Rung 1–2 bridges:
1. Report fibers and constructive finite factorization (replacing historical
   `Classical.choice` extraction on `Fin n` domains);
2. Pre-Genesis 1-complex chain retraction vs. attachment erasure;
3. `U1` 5-field `(D, F, I, U, Q)` regime, cost-2 unary mark minimum `(2, 1)`,
   uniform-rule erasure (`TFQ-0385`), and distinct `(3, 2)` exchange task;
4. `BypassContact` occasion-bound `Answered` warrant vs. orbit coverage.
-/

namespace GenesisAtlas.Ch02

/-! ## 2.1 Report Fibers and Constructive Finite Factorization -/

abbrev ReportImage {H V : Type} (report : H → V) :=
  { v : V // ∃ h : H, report h = v }

def FiberConstant {H V S : Type} (report : H → V) (answer : H → S) : Prop :=
  ∀ h h' : H, report h = report h' → answer h = answer h'

def FactorsOnImage {H V S : Type} (report : H → V) (answer : H → S) : Prop :=
  ∃ factor : ReportImage report → S, ∀ h : H, factor ⟨report h, ⟨h, rfl⟩⟩ = answer h

theorem factors_implies_fiber_constant {H V S : Type}
    (report : H → V) (answer : H → S) :
    FactorsOnImage report answer → FiberConstant report answer := by
  rintro ⟨factor, hf⟩ h h' heq
  have hv : (⟨report h, ⟨h, rfl⟩⟩ : ReportImage report) = ⟨report h', ⟨h', rfl⟩⟩ :=
    Subtype.ext heq
  rw [← hf h, ← hf h', hv]

theorem no_decoder_of_collision {A V S : Type}
    (report : A → V) (task : A → S) (x y : A)
    (same : report x = report y) (different : task x ≠ task y) :
    ¬ ∃ factor : V → S, ∀ a, factor (report a) = task a := by
  rintro ⟨factor, hf⟩
  apply different
  rw [← hf x, ← hf y, same]

theorem history_factor_unique {H V S : Type}
    (report : H → V) (answer : H → S)
    (a b : ReportImage report → S)
    (ha : ∀ h, a ⟨report h, ⟨h, rfl⟩⟩ = answer h)
    (hb : ∀ h, b ⟨report h, ⟨h, rfl⟩⟩ = answer h) : a = b := by
  funext v
  obtain ⟨h, hh⟩ := v.property
  have hv : (⟨report h, ⟨h, rfl⟩⟩ : ReportImage report) = v := Subtype.ext hh
  rw [← hv, ha, hb]

theorem factor_not_unique_off_image :
    let q : Unit → Bool := fun _ => false
    let f₀ : Bool → Nat := fun b => if b then 1 else 0
    let f₁ : Bool → Nat := fun b => if b then 2 else 0
    (∀ u, f₀ (q u) = f₁ (q u)) ∧ f₀ true ≠ f₁ true := by
  refine ⟨fun _ => rfl, by decide⟩

def findRepPair {n : Nat} {V : Type} [DecidableEq V]
    (report : Fin n → V) (v : V) (k : Nat) (hk : k ≤ n) :
    Option { x : Fin n // report x = v } :=
  match k with
  | 0 => none
  | k' + 1 =>
    match findRepPair report v k' (Nat.le_of_succ_le hk) with
    | some x => some x
    | none =>
      let idx : Fin n := ⟨k', hk⟩
      if hr : report idx = v then some ⟨idx, hr⟩ else none

theorem findRepPair_complete {n : Nat} {V : Type} [DecidableEq V]
    (report : Fin n → V) (v : V) :
    ∀ (k : Nat) (hk : k ≤ n) (i : Fin n),
      i.val < k → report i = v → ∃ x, findRepPair report v k hk = some x := by
  intro k
  induction k with
  | zero =>
    intro hk i hi _
    exact False.elim (Nat.not_lt_zero _ hi)
  | succ k ih =>
    intro hk i hi hri
    simp only [findRepPair]
    cases hprev : findRepPair report v k (Nat.le_of_succ_le hk) with
    | some y => exact ⟨y, rfl⟩
    | none =>
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
      | inl heqk =>
        have hiv : i = ⟨k, hk⟩ := Fin.ext heqk
        have hrk : report ⟨k, hk⟩ = v := hiv ▸ hri
        exact ⟨⟨⟨k, hk⟩, hrk⟩, by simp [hrk]⟩
      | inr hlt =>
        have hnone := ih (Nat.le_of_succ_le hk) i hlt hri
        obtain ⟨y, hy⟩ := hnone
        rw [hprev] at hy
        cases hy

def evalFromRep {n : Nat} {V S : Type}
    (report : Fin n → V) (answer : Fin n → S) (v : ReportImage report) :
    (res : Option { x : Fin n // report x = v.1 }) → (res = none → False) → S
  | some x, _ => answer x.1
  | none, hnone => False.elim (hnone rfl)

theorem evalFromRep_some {n : Nat} {V S : Type}
    (report : Fin n → V) (answer : Fin n → S) (v : ReportImage report)
    (res : Option { x : Fin n // report x = v.1 }) (hnone : res = none → False)
    (x : { x : Fin n // report x = v.1 }) (hx : res = some x) :
    evalFromRep report answer v res hnone = answer x.1 := by
  subst hx
  rfl

def evalFiniteFactor {n : Nat} {V S : Type} [DecidableEq V]
    (report : Fin n → V) (answer : Fin n → S) (v : ReportImage report) : S :=
  evalFromRep report answer v (findRepPair report v.1 n (Nat.le_refl n)) (fun hnone => by
    obtain ⟨i, hi⟩ := v.property
    obtain ⟨x, hx⟩ := findRepPair_complete report v.1 n (Nat.le_refl n) i i.isLt hi
    rw [hnone] at hx
    cases hx)

/-- Constructive choice-free factorization theorem on finite `Fin n` domains. -/
theorem finite_fiber_constant_factors {n : Nat} {V S : Type} [DecidableEq V]
    (report : Fin n → V) (answer : Fin n → S)
    (hconst : FiberConstant report answer) :
    FactorsOnImage report answer := by
  refine ⟨evalFiniteFactor report answer, ?_⟩
  intro h
  obtain ⟨x, hx⟩ := findRepPair_complete report (report h) n (Nat.le_refl n) h h.isLt rfl
  unfold evalFiniteFactor
  exact (evalFromRep_some report answer ⟨report h, ⟨h, rfl⟩⟩
    (findRepPair report (report h) n (Nat.le_refl n)) _ x hx).trans (hconst x.1 h x.2)

def markCount (h : Bool × Bool) : Nat := h.1.toNat + h.2.toNat

theorem first_lost : ¬ ∃ f : Nat → Bool, ∀ h : Bool × Bool, f (markCount h) = h.1 :=
  no_decoder_of_collision markCount Prod.fst (true, false) (false, true) rfl Bool.noConfusion

theorem doubled_descends :
    ∃ f : ReportImage markCount → Nat, ∀ h, f ⟨markCount h, ⟨h, rfl⟩⟩ = 2 * markCount h :=
  ⟨fun v => 2 * v.1, fun _ => rfl⟩

/-! ## 2.2 Pre-Genesis Homology Retraction vs. Attachment Erasure -/

structure ChainComplex1 where
  C2 : Type
  C1 : Type
  C0 : Type
  zero1 : C1
  zero0 : C0
  d2 : C2 → C1
  d1 : C1 → C0
  d1_d2 : ∀ b, d1 (d2 b) = zero0

structure ChainMap1 (C D : ChainComplex1) where
  f2 : C.C2 → D.C2
  f1 : C.C1 → D.C1
  f0 : C.C0 → D.C0
  comm2 : ∀ b, f1 (C.d2 b) = D.d2 (f2 b)
  comm1 : ∀ z, f0 (C.d1 z) = D.d1 (f1 z)
  zero1_pres : f1 C.zero1 = D.zero1
  zero0_pres : f0 C.zero0 = D.zero0

structure ChainRetraction1 (C D : ChainComplex1) where
  incl : ChainMap1 C D
  retr : ChainMap1 D C
  left_inv1 : ∀ z, retr.f1 (incl.f1 z) = z

def IsCycle1 (C : ChainComplex1) (z : C.C1) : Prop := C.d1 z = C.zero0
def IsBoundary1 (C : ChainComplex1) (z : C.C1) : Prop := ∃ b : C.C2, C.d2 b = z
def NonZeroHomology1 (C : ChainComplex1) (z : C.C1) : Prop := IsCycle1 C z ∧ ¬ IsBoundary1 C z

theorem retraction_injective_on_cycles {C D : ChainComplex1}
    (cr : ChainRetraction1 C D) {x y : C.C1}
    (_hx : IsCycle1 C x) (_hy : IsCycle1 C y)
    (heq : cr.incl.f1 x = cr.incl.f1 y) : x = y := by
  have hr := congrArg cr.retr.f1 heq
  rw [cr.left_inv1 x, cr.left_inv1 y] at hr
  exact hr

theorem retraction_preserves_nonzero_homology {C D : ChainComplex1}
    (cr : ChainRetraction1 C D) (z : C.C1) (hz : NonZeroHomology1 C z) :
    NonZeroHomology1 D (cr.incl.f1 z) := by
  refine ⟨?_, ?_⟩
  · unfold IsCycle1 at *
    rw [← cr.incl.comm1, hz.1, cr.incl.zero0_pres]
  · intro ⟨b, hb⟩
    apply hz.2
    refine ⟨cr.retr.f2 b, ?_⟩
    rw [← cr.retr.comm2, hb, cr.left_inv1 z]

/-- Concrete 1-complex attachment witness: adding a 2-face kills a nonzero 1-cycle
    without deleting any 1-chain generator (`attachment_kills_cycle_keeping_names`). -/
def openLoopComplex : ChainComplex1 where
  C2 := Empty
  C1 := Int
  C0 := Int
  zero1 := 0
  zero0 := 0
  d2 := Empty.elim
  d1 := fun _ => 0
  d1_d2 := fun b => Empty.elim b

def filledLoopComplex : ChainComplex1 where
  C2 := Int
  C1 := Int
  C0 := Int
  zero1 := 0
  zero0 := 0
  d2 := fun b => b
  d1 := fun _ => 0
  d1_d2 := fun _ => rfl

theorem attachment_kills_cycle_keeping_names :
    NonZeroHomology1 openLoopComplex (1 : Int) ∧
      IsBoundary1 filledLoopComplex (1 : Int) := by
  refine ⟨⟨rfl, ?_⟩, ⟨(1 : Int), rfl⟩⟩
  rintro ⟨b, _⟩
  cases b

/-- Boundary witness: `ChainComplex1` carries types and functions without additive
    chain-group structure, and `openLoopComplex.C2 = Empty`, so even `0 : Int` satisfies
    `NonZeroHomology1`. Do not import this predicate into ANA-000 as an ordinary
    nonzero-homology claim; the function-diagram results stand only under their definitions. -/
theorem zero_is_nonzero_homology_on_open_loop :
    NonZeroHomology1 openLoopComplex (0 : Int) := by
  refine ⟨rfl, ?_⟩
  rintro ⟨b, _⟩
  cases b

/-! ## 2.3 Endpoint-Marking 5-Field Regime `(D, F, I, U, Q)` & Cost-2 Unary Mark Minimum `(2, 1)`

The starting regime `R2L` already contains two data (`0` and `1`) and a requirement to separate
them. Its two unary-mark outcomes `markedAlpha` and `markedOmega` (formerly named `U0` and `U1`)
mark one endpoint or the other and are related by datum swap; they are NOT the foundational
passage from `U₀` to `U₁`. The `(2, 1)` minimum counts two construction items (`newForm`,
`newInst`) with unary arity and does not count generation of the original endpoints. -/

abbrev Inst := Nat × List Nat

def insertNew {α : Type} [DecidableEq α] (l : List α) (a : α) : List α :=
  if a ∈ l then l else l ++ [a]

structure Regime where
  data  : Nat
  forms : List Nat
  insts : List Inst
  rules : List Nat
  reqs  : List (Nat × Nat)
  deriving Repr, DecidableEq

structure Ctx where
  form  : Nat
  slots : List (Option Nat)
  deriving Repr, DecidableEq

def plug (c : Ctx) (d : Nat) : Inst :=
  (c.form, c.slots.map (fun s => s.getD d))

def derivable (r : Regime) (i : Inst) : Prop :=
  i ∈ r.insts ∨ i.1 ∈ r.rules

instance (r : Regime) (i : Inst) : Decidable (derivable r i) := by
  unfold derivable; infer_instance

def slotOk (n : Nat) : Option Nat → Prop
  | none => True
  | some x => x < n

instance (n : Nat) (s : Option Nat) : Decidable (slotOk n s) :=
  match s with
  | none => isTrue trivial
  | some x => Nat.decLt x n

def wfCtx (r : Regime) (c : Ctx) : Prop :=
  c.form < r.forms.length ∧
  c.slots.length = r.forms.getD c.form 0 ∧
  none ∈ c.slots ∧
  ∀ s ∈ c.slots, slotOk r.data s

instance (r : Regime) (c : Ctx) : Decidable (wfCtx r c) := by
  unfold wfCtx; infer_instance

def separable (r : Regime) (d d' : Nat) : Prop :=
  ∃ c : Ctx, wfCtx r c ∧ ¬ (derivable r (plug c d) ↔ derivable r (plug c d'))

inductive Item where
  | newDatum
  | newForm    (arity : Nat)
  | newInst    (form : Nat) (args : List Nat)
  | newRuleAll (form : Nat)
  deriving Repr, DecidableEq

def applyItem (r : Regime) : Item → Option Regime
  | .newDatum => some { r with data := r.data + 1 }
  | .newForm a =>
    if 1 ≤ a then some { r with forms := r.forms ++ [a] } else none
  | .newInst f args =>
    if f < r.forms.length ∧ args.length = r.forms.getD f 0 ∧ (∀ x ∈ args, x < r.data) then
      some { r with insts := insertNew r.insts (f, args) }
    else none
  | .newRuleAll f =>
    if f < r.forms.length then some { r with rules := insertNew r.rules f } else none

def applyDelta (r : Regime) (δ : List Item) : Option Regime :=
  δ.foldlM applyItem r

def mu1 (δ : List Item) : Nat := δ.length

def aritySum : List Item → Nat
  | [] => 0
  | .newForm a :: rest => a + aritySum rest
  | _ :: rest => aritySum rest

def validResponse (r : Regime) (i j : Nat) (δ : List Item) : Prop :=
  ∃ s, applyDelta r δ = some s ∧ separable s i j ∧ ∀ q ∈ r.reqs, separable s q.1 q.2

def R2L : Regime := ⟨2, [], [], [], [(0, 1)]⟩
def markedAlpha : Regime := ⟨2, [1], [(0, [0])], [], [(0, 1)]⟩
def markedOmega : Regime := ⟨2, [1], [(0, [1])], [], [(0, 1)]⟩
def BL : Regime := ⟨2, [2], [(0, [0, 1])], [], [(0, 1)]⟩
def BD : Regime := ⟨2, [2], [(0, [0, 0])], [], [(0, 1)]⟩

def deltaMarkedAlpha : List Item := [.newForm 1, .newInst 0 [0]]
def deltaMarkedOmega : List Item := [.newForm 1, .newInst 0 [1]]
def deltaBL : List Item := [.newForm 2, .newInst 0 [0, 1]]
def deltaBD : List Item := [.newForm 2, .newInst 0 [0, 0]]

theorem no_insts_no_separation {s : Regime} {d d' : Nat}
    (hi : s.insts = []) (hsep : separable s d d') : False := by
  obtain ⟨c, _, hne⟩ := hsep
  apply hne
  constructor <;> intro h <;> cases h with
  | inl hm => rw [hi] at hm; cases hm
  | inr hr => exact Or.inr hr

theorem applyDelta_single (r : Regime) (a : Item) :
    applyDelta r [a] = applyItem r a := by
  unfold applyDelta
  cases h : applyItem r a <;> simp [List.foldlM, h]

theorem applyDelta_pair (r : Regime) (a b : Item) :
    applyDelta r [a, b] = (applyItem r a).bind (fun r1 => applyItem r1 b) := by
  unfold applyDelta
  cases h : applyItem r a with
  | none => simp [List.foldlM, h]
  | some r1 => cases h2 : applyItem r1 b <;> simp [List.foldlM, h, h2]

private theorem ite_of_true {α : Sort _} {P : Prop} [d : Decidable P] {a b : α} (h : P) :
    @ite α P d a b = a := by
  cases d with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn h)

private theorem ite_of_false {α : Sort _} {P : Prop} [d : Decidable P] {a b : α} (h : ¬ P) :
    @ite α P d a b = b := by
  cases d with
  | isTrue hp => exact False.elim (h hp)
  | isFalse _ => rfl

theorem cost1_insufficient_R2L (δ : List Item) (hlen : mu1 δ ≤ 1) :
    ¬ validResponse R2L 0 1 δ := by
  intro ⟨s, happ, hsep, _⟩
  cases δ with
  | nil =>
    have hz : R2L = s := Option.some.inj happ
    subst hz
    exact no_insts_no_separation rfl hsep
  | cons it rest =>
    cases rest with
    | cons _ _ =>
      exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (Nat.le_of_succ_le_succ hlen)))
    | nil =>
      rw [applyDelta_single] at happ
      cases it with
      | newDatum =>
        have hz : { R2L with data := R2L.data + 1 } = s := Option.some.inj happ
        subst hz
        exact no_insts_no_separation rfl hsep
      | newForm a =>
        simp only [applyItem] at happ
        by_cases ha : 1 ≤ a
        · rw [ite_of_true ha] at happ
          have hz := Option.some.inj happ
          subst hz
          exact no_insts_no_separation rfl hsep
        · rw [ite_of_false ha] at happ
          cases happ
      | newInst f args =>
        simp only [applyItem, R2L] at happ
        cases happ
      | newRuleAll f =>
        simp only [applyItem, R2L] at happ
        cases happ

theorem validResponse_R2L (δ : List Item) (s : Regime)
    (happ : applyDelta R2L δ = some s) (hsep : separable s 0 1) :
    validResponse R2L 0 1 δ := by
  refine ⟨s, happ, hsep, ?_⟩
  intro q hq
  cases hq with
  | head => exact hsep
  | tail _ h => cases h

theorem deltaMarkedAlpha_valid : validResponse R2L 0 1 deltaMarkedAlpha :=
  validResponse_R2L deltaMarkedAlpha markedAlpha (by decide) ⟨⟨0, [none]⟩, by decide, by decide⟩

theorem deltaMarkedOmega_valid : validResponse R2L 0 1 deltaMarkedOmega :=
  validResponse_R2L deltaMarkedOmega markedOmega (by decide) ⟨⟨0, [none]⟩, by decide, by decide⟩

theorem deltaBL_valid : validResponse R2L 0 1 deltaBL :=
  validResponse_R2L deltaBL BL (by decide) ⟨⟨0, [none, some 1]⟩, by decide, by decide⟩

theorem deltaBD_valid : validResponse R2L 0 1 deltaBD :=
  validResponse_R2L deltaBD BD (by decide) ⟨⟨0, [none, some 0]⟩, by decide, by decide⟩

/-- Every valid 2-item delta on `R2L` with new-form arity sum at most 1 is
    exactly `deltaMarkedAlpha` or `deltaMarkedOmega` (avoiding `Classical.choice` via direct pattern elimination). -/
theorem mu2_unary_unique_R2L (a b : Item) (hval : validResponse R2L 0 1 [a, b])
    (har : aritySum [a, b] ≤ 1) :
    ([a, b] = deltaMarkedAlpha ∨ [a, b] = deltaMarkedOmega) := by
  obtain ⟨s, happ, hsep, _⟩ := hval
  rw [applyDelta_pair] at happ
  cases ha : applyItem R2L a with
  | none =>
    rw [ha] at happ
    cases happ
  | some r1 =>
    rw [ha] at happ
    cases a with
    | newInst _ _ => simp only [applyItem, R2L] at ha; cases ha
    | newRuleAll _ => simp only [applyItem, R2L] at ha; cases ha
    | newDatum =>
      have hr1 : { R2L with data := R2L.data + 1 } = r1 := Option.some.inj ha
      subst hr1
      dsimp only [Option.bind] at happ
      cases b with
      | newInst _ _ => simp only [applyItem, R2L] at happ; cases happ
      | newRuleAll _ => simp only [applyItem, R2L] at happ; cases happ
      | newDatum =>
        have hz := Option.some.inj happ
        subst hz
        exact absurd (no_insts_no_separation rfl hsep) id
      | newForm c =>
        simp only [applyItem] at happ
        by_cases hc : 1 ≤ c
        · rw [ite_of_true hc] at happ
          have hz := Option.some.inj happ
          subst hz
          exact absurd (no_insts_no_separation rfl hsep) id
        · rw [ite_of_false hc] at happ
          cases happ
    | newForm c =>
      simp only [applyItem] at ha
      by_cases hc1 : 1 ≤ c
      · rw [ite_of_true hc1] at ha
        have hr1 : { R2L with forms := R2L.forms ++ [c] } = r1 := Option.some.inj ha
        subst hr1
        dsimp only [Option.bind] at happ
        cases b with
        | newDatum =>
          have hz := Option.some.inj happ
          subst hz
          exact absurd (no_insts_no_separation rfl hsep) id
        | newForm c' =>
          simp only [applyItem] at happ
          by_cases hc' : 1 ≤ c'
          · rw [ite_of_true hc'] at happ
            have hz := Option.some.inj happ
            subst hz
            exact absurd (no_insts_no_separation rfl hsep) id
          · rw [ite_of_false hc'] at happ
            cases happ
        | newRuleAll f =>
          simp only [applyItem] at happ
          by_cases hf : f < ({ R2L with forms := R2L.forms ++ [c] } : Regime).forms.length
          · rw [ite_of_true hf] at happ
            have hz := Option.some.inj happ
            subst hz
            exact absurd (no_insts_no_separation rfl hsep) id
          · rw [ite_of_false hf] at happ
            cases happ
        | newInst f args =>
          have hcsum : c ≤ 1 := by
            simpa [aritySum] using har
          have hc : c = 1 := Nat.le_antisymm hcsum hc1
          subst hc
          dsimp only [applyItem, R2L, List.nil_append] at happ
          by_cases hcond : f < [1].length ∧ args.length = [1].getD f 0 ∧ (∀ x ∈ args, x < 2)
          · rw [ite_of_true hcond] at happ
            have hf0 : f = 0 := Nat.lt_one_iff.mp hcond.1
            subst hf0
            have hlen1 : args.length = 1 := hcond.2.1
            cases args with
            | nil => cases hlen1
            | cons x rest =>
              cases rest with
              | cons _ _ => cases hlen1
              | nil =>
                have hx2 : x < 2 := hcond.2.2 x (by simp)
                cases x with
                | zero => exact Or.inl rfl
                | succ y =>
                  cases y with
                  | zero => exact Or.inr rfl
                  | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hx2)))
          · rw [ite_of_false hcond] at happ
            cases happ
      · rw [ite_of_false hc1] at ha
        cases ha

structure RegimeIso (r s : Regime) where
  dmap : Nat → Nat
  dinv : Nat → Nat
  fmap : Nat → Nat
  finv : Nat → Nat
  dinv_dmap : ∀ d, d < r.data → dinv (dmap d) = d
  dmap_dinv : ∀ d, d < s.data → dmap (dinv d) = d
  insts_fwd : ∀ p ∈ r.insts, (fmap p.1, p.2.map dmap) ∈ s.insts
  insts_bwd : ∀ p ∈ s.insts, (finv p.1, p.2.map dinv) ∈ r.insts

def swap01 (d : Nat) : Nat :=
  if d = 0 then 1 else if d = 1 then 0 else d

theorem markedAlpha_markedOmega_datum_swap_iso : Nonempty (RegimeIso markedOmega markedAlpha) := by
  refine ⟨⟨swap01, swap01, id, id, ?_, ?_, ?_, ?_⟩⟩
  · intro d hd
    cases d with
    | zero => decide
    | succ d' =>
      cases d' with
      | zero => decide
      | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hd)))
  · intro d hd
    cases d with
    | zero => decide
    | succ d' =>
      cases d' with
      | zero => decide
      | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hd)))
  · intro p hp
    cases hp with
    | head => decide
    | tail _ h => cases h
  · intro p hp
    cases hp with
    | head => decide
    | tail _ h => cases h

theorem reversed_order_fails :
    applyDelta R2L [.newInst 0 [0], .newForm 1] = none := by
  decide

/-- `TFQ-0385` witness: a uniform rule (`newRuleAll 0`) added after unary separation
    makes both `(0, [0])` and `(0, [1])` derivable under context `[none]`, erasing separation
    while `markedAlpha`'s instances remain non-empty. -/
theorem uniform_rule_erases_separation :
    ∃ s, applyDelta markedAlpha [.newRuleAll 0] = some s ∧
      s.insts = markedAlpha.insts ∧ ¬ separable s 0 1 := by
  refine ⟨{ markedAlpha with rules := [0] }, by decide, rfl, ?_⟩
  rintro ⟨c, hc, hne⟩
  apply hne
  have hc0 : c.form = 0 := Nat.lt_one_iff.mp hc.1
  have hmem0 : (0 : Nat) ∈ ({ markedAlpha with rules := [0] } : Regime).rules := by simp
  constructor <;> intro _
  · exact Or.inr (hc0 ▸ hmem0)
  · exact Or.inr (hc0 ▸ hmem0)

/-- Symmetric endpoint-exchange delta `E(0,1)` and `E(1,0)` has `(mu1 = 3, aritySum = 2)`
    for a single new binary form, distinct from first-pair separation `(2, 1)`. -/
theorem exchange_delta_cost_3_2 :
    let δ : List Item := [.newForm 2, .newInst 0 [0, 1], .newInst 0 [1, 0]]
    mu1 δ = 3 ∧ aritySum δ = 2 ∧
      applyDelta R2L δ = some ⟨2, [2], [(0, [0, 1]), (0, [1, 0])], [], [(0, 1)]⟩ := by
  refine ⟨rfl, rfl, by decide⟩

/-! ## 2.4 `BypassContact`: Occasion-Bound Credit vs. Orbit Coverage -/

structure ContactHistory where
  covered : Bool
  bypassLoaded : Bool
  bypassReported : Bool
  namedPeer : Bool
  currentSample : Bool
  releasedByChoice : Bool
  selectedPresent : Bool
  deriving DecidableEq, Repr

def BypassTerms (h : ContactHistory) : Prop :=
  h.covered = true ∧
  (h.bypassLoaded = true → h.bypassReported = true)

def Answered (h : ContactHistory) : Prop :=
  BypassTerms h ∧
  h.selectedPresent = true ∧
  h.namedPeer = true ∧
  h.currentSample = true ∧
  h.releasedByChoice = true

def LooksLive (h : ContactHistory) : Prop :=
  h.bypassReported = false

def OrbitCovered (h : ContactHistory) : Prop :=
  h.covered = true

def liveWired : ContactHistory :=
  ⟨true, false, false, true, true, true, true⟩

def tappedMotor : ContactHistory :=
  ⟨true, false, false, false, true, true, true⟩

def publicCueStroke : ContactHistory :=
  ⟨true, false, false, true, true, false, true⟩

def earlierReplay : ContactHistory :=
  ⟨true, true, false, true, false, false, false⟩

def disjointIdle : ContactHistory :=
  ⟨true, false, false, false, false, false, false⟩

instance (h : ContactHistory) : Decidable (BypassTerms h) := by
  unfold BypassTerms; infer_instance

instance (h : ContactHistory) : Decidable (Answered h) := by
  unfold Answered; infer_instance

theorem liveWired_answered : Answered liveWired := by
  refine ⟨⟨rfl, fun h => Bool.noConfusion h⟩, rfl, rfl, rfl, rfl⟩

/-- `reading_iff` equivalent on `BypassContact`: a family warrants `Answered` iff every
    compatible history looking like the view satisfies `Answered` (choice-free via decidability). -/
theorem warrants_answered_iff (view : ContactHistory → Bool) (target : Bool) :
    (∀ h, view h = target → Answered h) ↔
      ¬ ∃ h, view h = target ∧ ¬ Answered h := by
  constructor
  · rintro hall ⟨h, hv, hna⟩
    exact hna (hall h hv)
  · intro hnone h hv
    by_cases ha : Answered h
    · exact ha
    · exfalso; exact hnone ⟨h, hv, ha⟩

/-- Constructive finite version of `warrants_answered_iff` over a list of histories
    without `Classical.choice`. -/
theorem list_warrants_answered_iff_dec (hs : List ContactHistory)
    (P Q : ContactHistory → Prop) [∀ h, Decidable (P h)] [∀ h, Decidable (Q h)] :
    (∀ h ∈ hs, P h → Q h) ↔ ¬ ∃ h ∈ hs, P h ∧ ¬ Q h := by
  constructor
  · rintro hall ⟨h, hm, hp, hnq⟩
    exact hnq (hall h hm hp)
  · intro hnone h hm hp
    by_cases hq : Q h
    · exact hq
    · exfalso; exact hnone ⟨h, hm, hp, hq⟩

theorem defeat_tapped_motor :
    BypassTerms tappedMotor ∧ LooksLive tappedMotor ∧ ¬ Answered tappedMotor := by
  refine ⟨⟨rfl, fun h => Bool.noConfusion h⟩, rfl, ?_⟩
  intro h
  exact Bool.noConfusion h.2.2.1

theorem defeat_public_cue :
    BypassTerms publicCueStroke ∧ LooksLive publicCueStroke ∧ ¬ Answered publicCueStroke := by
  refine ⟨⟨rfl, fun h => Bool.noConfusion h⟩, rfl, ?_⟩
  intro h
  exact Bool.noConfusion h.2.2.2.2

theorem defeat_earlier_replay :
    LooksLive earlierReplay ∧ ¬ BypassTerms earlierReplay ∧ ¬ Answered earlierReplay := by
  refine ⟨rfl, ?_, ?_⟩
  · intro hb
    exact Bool.noConfusion (hb.2 rfl)
  · intro h
    exact Bool.noConfusion h.2.1

theorem defeat_disjoint_pair :
    BypassTerms disjointIdle ∧ LooksLive disjointIdle ∧ ¬ Answered disjointIdle := by
  refine ⟨⟨rfl, fun h => Bool.noConfusion h⟩, rfl, ?_⟩
  intro h
  exact Bool.noConfusion h.2.1

/-- Orbit coverage does not entail `Answered`: `tappedMotor` is orbit-covered yet
    fails `Answered`. -/
theorem orbit_coverage_does_not_entail_answered :
    OrbitCovered tappedMotor ∧ ¬ Answered tappedMotor :=
  ⟨rfl, defeat_tapped_motor.2.2⟩

end GenesisAtlas.Ch02

-- source: Ch03_SnMssnCapacity.lean

import GenesisAtlas.Ch02_FibersAndU1

/-!
# Chapter 3 — `S(n)` Witness Tower, `MSS-N` Grammar & Sharp Capacity

Core Lean 4 (`Init` only, zero `sorry`, zero custom `axiom` declarations,
zero `Classical.choice`) recomposition of:
1. Sense (a) wire section–retraction, demand accounting, pre-repair `SnCarrier`
   defects (`WDP-P001-019`), and `AnswerTransport` off-image bits;
2. Sense (b) `S_2` action vs. free-monoid alphabet separation (`unequal_fin_monoids_not_iso`,
   replacing historical `Classical.choice` constructively);
3. Mandatory anti-inflation refutations (`TFQ-0520` Postnikov `pi0` tower mismatch,
   `MSS-2 ≠ S(2)` & `1 + g + 3g^2` mismatch, inert `snImport`/`mssnImport` depth `0`);
4. Hardened `Stage`, `LawfulLift` (`retract_off_image_none`, `zeroCost_surj`, `forget_rep`),
   external `Resolves`, 3-way `EvolutionStep`, constructive `fin_pigeonhole`, sharp capacity
   `HasCapacity` lower bound, Cantor diagonal, and exponential `pow2` backlog growth.
-/

namespace GenesisAtlas.Ch03

/-! ## 3.1 Sense (a) Section–Retraction, Demand Accounting & Pre-Repair Defects (`WDP-P001-019`) -/

private def eraseNat : Nat → List Nat → List Nat
  | _, [] => []
  | a, x :: xs => if Nat.beq x a then xs else x :: eraseNat a xs

def removeAll (W D : List Nat) : List Nat :=
  D.foldl (fun acc a => eraseNat a acc) W

theorem removeAll_nil (W : List Nat) : removeAll W [] = W := rfl

theorem removeAll_cons (W : List Nat) (a : Nat) (D : List Nat) :
    removeAll W (a :: D) = removeAll (eraseNat a W) D := rfl

private theorem length_pos_of_mem {a : Nat} {W : List Nat} (h : a ∈ W) : 1 ≤ W.length :=
  match W, h with
  | _ :: _, _ => Nat.succ_le_succ (Nat.zero_le _)

private theorem add_one_le_of_le_sub (n m : Nat) (h : n ≤ m - 1) (hm : 1 ≤ m) : n + 1 ≤ m := by
  have hstep : n + 1 ≤ m - 1 + 1 := Nat.add_le_add_right h 1
  rwa [Nat.sub_add_cancel hm] at hstep

private theorem pred_sub_eq (n k : Nat) : (n - 1) - k = n - (k + 1) := by
  calc
    (n - 1) - k = n - (1 + k) := by simpa using (Nat.sub_sub n 1 k)
    _ = n - (k + 1) := by rw [Nat.add_comm]

private theorem eraseNat_length_of_mem :
    ∀ (W : List Nat) {a : Nat}, a ∈ W → (eraseNat a W).length = W.length - 1 := by
  intro W a h
  induction W with
  | nil => cases h
  | cons x xs ih =>
    cases hxa : Nat.beq x a with
    | true =>
      change (if Nat.beq x a then xs else x :: eraseNat a xs).length = xs.length
      rw [hxa]
      rfl
    | false =>
      have ha_xs : a ∈ xs := by
        cases h with
        | head =>
          have hs : Nat.beq a a = true := Nat.beq_refl a
          rw [hs] at hxa
          cases hxa
        | tail _ hmem => exact hmem
      have hih := ih ha_xs
      have hpos : 1 ≤ xs.length := length_pos_of_mem ha_xs
      change (if Nat.beq x a then xs else x :: eraseNat a xs).length = xs.length
      rw [hxa]
      change (eraseNat a xs).length + 1 = xs.length
      rw [hih]
      exact Nat.sub_add_cancel hpos

private theorem mem_of_mem_eraseNat :
    ∀ {W : List Nat} {x a : Nat}, x ∈ eraseNat a W → x ∈ W
  | [], _, _, h => by cases h
  | y :: ys, x, a, h => by
    cases hya : Nat.beq y a with
    | true =>
      change x ∈ (if Nat.beq y a then ys else y :: eraseNat a ys) at h
      rw [hya] at h
      exact List.Mem.tail _ h
    | false =>
      change x ∈ (if Nat.beq y a then ys else y :: eraseNat a ys) at h
      rw [hya] at h
      cases h with
      | head => exact List.Mem.head _
      | tail _ hmem => exact List.Mem.tail _ (mem_of_mem_eraseNat hmem)

private theorem nodup_eraseNat (a : Nat) :
    ∀ {W : List Nat}, W.Nodup → (eraseNat a W).Nodup
  | [], hW => by exact hW
  | y :: ys, hW => by
    rcases List.nodup_cons.mp hW with ⟨hy, hys⟩
    cases hya : Nat.beq y a with
    | true =>
      change (if Nat.beq y a then ys else y :: eraseNat a ys).Nodup
      rw [hya]
      exact hys
    | false =>
      change (if Nat.beq y a then ys else y :: eraseNat a ys).Nodup
      rw [hya]
      apply List.nodup_cons.mpr
      refine ⟨?_, nodup_eraseNat a hys⟩
      intro hy_in
      exact hy (mem_of_mem_eraseNat hy_in)

private theorem mem_eraseNat_of_ne :
    ∀ {W : List Nat} {x a : Nat}, x ≠ a → x ∈ W → x ∈ eraseNat a W
  | [], _, _, _, h => by cases h
  | y :: ys, x, a, hne, h => by
    cases hya : Nat.beq y a with
    | true =>
      have hy_eq : y = a := Nat.eq_of_beq_eq_true hya
      change x ∈ (if Nat.beq y a then ys else y :: eraseNat a ys)
      rw [hya]
      cases h with
      | head => exact absurd hy_eq hne
      | tail _ hx_ys => exact hx_ys
    | false =>
      change x ∈ (if Nat.beq y a then ys else y :: eraseNat a ys)
      rw [hya]
      cases h with
      | head => exact List.Mem.head _
      | tail _ hx_ys => exact List.Mem.tail _ (mem_eraseNat_of_ne hne hx_ys)

theorem nodup_subset_length (D W : List Nat) (hD : D.Nodup)
    (hsub : ∀ a, a ∈ D → a ∈ W) : D.length ≤ W.length := by
  induction D generalizing W with
  | nil => simp
  | cons a ds ih =>
    rcases List.nodup_cons.mp hD with ⟨haD, hds⟩
    have ha : a ∈ W := hsub a (by simp)
    have hsub' : ∀ x, x ∈ ds → x ∈ eraseNat a W := by
      intro x hx
      have hxW : x ∈ W := hsub x (by simp [hx])
      have hne : x ≠ a := by
        intro hxa
        apply haD
        simpa [hxa] using hx
      exact mem_eraseNat_of_ne hne hxW
    have hlenD := ih (eraseNat a W) hds hsub'
    have herase : (eraseNat a W).length = W.length - 1 := eraseNat_length_of_mem W ha
    have hpos : 1 ≤ W.length := length_pos_of_mem ha
    have hle : ds.length ≤ W.length - 1 := by simpa [herase] using hlenD
    have hstep := add_one_le_of_le_sub ds.length W.length hle hpos
    simpa [List.length] using hstep

theorem removeAll_nodup (W D : List Nat) (hW : W.Nodup) : (removeAll W D).Nodup := by
  induction D generalizing W with
  | nil => simpa [removeAll_nil] using hW
  | cons a ds ih =>
    rw [removeAll_cons]
    exact ih (eraseNat a W) (nodup_eraseNat a hW)

theorem removeAll_length (W D : List Nat) (hW : W.Nodup) (hD : D.Nodup)
    (hsub : ∀ a, a ∈ D → a ∈ W) :
    (removeAll W D).length = W.length - D.length := by
  induction D generalizing W with
  | nil => simp [removeAll_nil]
  | cons a ds ih =>
    rcases List.nodup_cons.mp hD with ⟨haD, hds⟩
    have ha : a ∈ W := hsub a (by simp)
    have hsub' : ∀ x, x ∈ ds → x ∈ eraseNat a W := by
      intro x hx
      have hxW : x ∈ W := hsub x (by simp [hx])
      have hne : x ≠ a := by
        intro hxa
        apply haD
        simpa [hxa] using hx
      exact mem_eraseNat_of_ne hne hxW
    have hlen1 : (eraseNat a W).length = W.length - 1 := eraseNat_length_of_mem W ha
    have hrec := ih (eraseNat a W) (nodup_eraseNat a hW) hds hsub'
    rw [removeAll_cons, hrec, hlen1, List.length]
    exact pred_sub_eq W.length ds.length

theorem demand_accounting (W D B : List Nat) (hW : W.Nodup) (hD : D.Nodup) (hB : B.Nodup)
    (hsub : ∀ a, a ∈ D → a ∈ W)
    (hdisj : ∀ a, a ∈ removeAll W D → ∀ b, b ∈ B → a ≠ b) :
    ((removeAll W D) ++ B).length = W.length - D.length + B.length ∧
      ((removeAll W D) ++ B).Nodup := by
  refine ⟨?_, ?_⟩
  · rw [List.length_append, removeAll_length W D hW hD hsub]
  · rw [List.nodup_append]
    exact ⟨removeAll_nodup W D hW, hB, hdisj⟩

theorem supplied_tag_separates {A O : Type} (q : A → O) (t : A → Fin 2)
    (a b : A) (ht : t a ≠ t b) :
    (q a, t a) ≠ (q b, t b) ∧ (q a, t a).1 = q a ∧ (q b, t b).1 = q b := by
  refine ⟨?_, rfl, rfl⟩
  intro h
  exact ht (congrArg Prod.snd h)

theorem old_image_injective {A B : Type} (u : A → B) (r : B → Sum A Unit)
    (h : ∀ a, r (u a) = Sum.inl a) {a a' : A} (hu : u a = u a') : a = a' := by
  have h1 := h a
  have h2 := h a'
  rw [hu] at h1
  rw [h1] at h2
  injection h2

theorem off_image_not_implied :
    ∃ (u : Fin 1 → Fin 2) (r : Fin 2 → Sum (Fin 1) Unit),
      (∀ a, r (u a) = Sum.inl a) ∧ ∃ b : Fin 2, (∀ a, u a ≠ b) ∧ r b ≠ Sum.inr () := by
  let u : Fin 1 → Fin 2 := fun _ => ⟨0, by decide⟩
  let r : Fin 2 → Sum (Fin 1) Unit := fun _ => Sum.inl ⟨0, by decide⟩
  refine ⟨u, r, ?_, ⟨⟨1, by decide⟩, ?_, ?_⟩⟩
  · intro a
    have ha : a = ⟨0, by decide⟩ := by
      apply Fin.ext
      have := a.isLt
      omega
    simp [u, r, ha]
  · intro a hneq
    have hval := congrArg Fin.val hneq
    simp [u] at hval
  · simp [r]

theorem observation_not_implied :
    ∃ (u : Fin 2 → Fin 2) (r : Fin 2 → Sum (Fin 2) Unit) (q q' : Fin 2 → Nat),
      (∀ a, r (u a) = Sum.inl a) ∧ ¬ (∀ a, q' (u a) = q a) := by
  refine ⟨id, fun a => Sum.inl a, fun _ => 0, fun a => a.val, ?_, ?_⟩
  · intro a
    rfl
  · intro h
    have := h ⟨1, by decide⟩
    simp at this

theorem repair_not_implied :
    ∃ (u : Fin 1 → Fin 1) (r : Fin 1 → Sum (Fin 1) Unit) (obstruction : Fin 1 → Bool),
      (∀ a, r (u a) = Sum.inl a) ∧
        obstruction ⟨0, by decide⟩ = true ∧
        obstruction (u ⟨0, by decide⟩) = true := by
  refine ⟨id, fun a => Sum.inl a, fun _ => true, ?_, rfl, rfl⟩
  intro a
  rfl

/-- Pre-repair stage presentation type preserving refusal-token erasure defect (`WDP-P001-019`). -/
inductive SnPresentation where
  | ground (x : Unit)
  | supplied (s : Nat)
  | nonDescent (x : Unit)
  | lift (stage : Nat) (payload : Nat)
  deriving DecidableEq

inductive RetractOutcome where
  | accepted (p : SnPresentation)
  | rejected
  deriving DecidableEq

def unconstrainedSectionLift (stage : Nat) (p : SnPresentation) : SnPresentation :=
  match p with
  | .ground _ => .lift stage 0
  | .supplied s => .lift stage s
  | _ => .lift stage 0

def retractionDownMap (_stage : Nat) (p : SnPresentation) : RetractOutcome :=
  match p with
  | .lift _ 0 => .accepted (.ground ())
  | .lift _ s => .accepted (.supplied s)
  | other => .accepted other

theorem refusal_token_round_trip_changes_input :
    retractionDownMap 0 (unconstrainedSectionLift 0 (.nonDescent ())) =
      RetractOutcome.accepted (.ground ()) := rfl

theorem refusal_token_not_recovered :
    retractionDownMap 0 (unconstrainedSectionLift 0 (.nonDescent ())) ≠
      RetractOutcome.accepted (.nonDescent ()) := by
  rw [refusal_token_round_trip_changes_input]
  intro h
  injection h with hp
  cases hp

inductive UnrepairedCarrier : Nat → Type where
  | stage0 : Empty → UnrepairedCarrier 0
  | higher : (n : Nat) → Nat → UnrepairedCarrier n

def carrierCard : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 2
  | 4 => 4
  | 5 => 5
  | _ => 6

theorem carrier_card_table_disagrees_with_higher :
    carrierCard 0 = 0 ∧ Nonempty (UnrepairedCarrier 0) :=
  ⟨rfl, ⟨UnrepairedCarrier.higher 0 0⟩⟩

/-- Concrete `AnswerTransport` $|Q|^{|B| - |A|}$ off-image family: for `Q = Bool`,
    `|A| = 1` (`0`), `|B| = 3` (`Fin 3`), four distinct extensions agree on `0`. -/
theorem answer_transport_free_bits :
    let e00 : Fin 3 → Bool := fun _ => false
    let e01 : Fin 3 → Bool := fun i => i.val == 2
    let e10 : Fin 3 → Bool := fun i => i.val == 1
    let e11 : Fin 3 → Bool := fun i => i.val != 0
    (e00 0 = false ∧ e01 0 = false ∧ e10 0 = false ∧ e11 0 = false) ∧
    (e00 ≠ e01 ∧ e00 ≠ e10 ∧ e00 ≠ e11 ∧ e01 ≠ e10 ∧ e01 ≠ e11 ∧ e10 ≠ e11) := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact absurd (congrFun h ⟨2, by decide⟩) (by decide)
  · intro h; exact absurd (congrFun h ⟨1, by decide⟩) (by decide)
  · intro h; exact absurd (congrFun h ⟨1, by decide⟩) (by decide)
  · intro h; exact absurd (congrFun h ⟨1, by decide⟩) (by decide)
  · intro h; exact absurd (congrFun h ⟨1, by decide⟩) (by decide)
  · intro h; exact absurd (congrFun h ⟨2, by decide⟩) (by decide)

/-! ## 3.2 Sense (b) Symmetric Actions & Constructive Free-Monoid Alphabet Separation -/

def Indecomposable {α : Type} (w : List α) : Prop :=
  w ≠ [] ∧ ∀ x y : List α, x ≠ [] → y ≠ [] → x ++ y ≠ w

theorem indecomposable_singleton {α : Type} (a : α) : Indecomposable [a] := by
  refine ⟨by simp, ?_⟩
  intro x y hx hy happ
  have hlen := congrArg List.length happ
  rw [List.length_append, List.length_singleton] at hlen
  cases x with
  | nil => exact hx rfl
  | cons _ _ =>
    cases y with
    | nil => exact hy rfl
    | cons _ _ =>
      simp [List.length] at hlen
      omega

theorem not_indecomposable_long {α : Type} {w : List α} (hw : 2 ≤ w.length) :
    ¬ Indecomposable w := by
  intro h
  match w with
  | [] => simp at hw
  | a :: t =>
    have ht : t ≠ [] := by
      intro ht
      simp [ht, List.length] at hw
    exact h.2 [a] t (by simp) ht (by simp)

theorem indecomposable_iff {α : Type} (w : List α) :
    Indecomposable w ↔ ∃ a, w = [a] := by
  constructor
  · intro h
    match w with
    | [] => exact absurd rfl h.1
    | a :: t =>
      match t with
      | [] => exact ⟨a, rfl⟩
      | b :: ts =>
        exfalso
        have hwlen : 2 ≤ (a :: b :: ts).length := by
          change 2 ≤ ts.length + 1 + 1
          omega
        exact not_indecomposable_long hwlen h
  · rintro ⟨a, rfl⟩
    exact indecomposable_singleton a

structure MonoidIso (α β : Type) where
  toFun : List α → List β
  invFun : List β → List α
  map_nil : toFun [] = []
  map_append : ∀ x y, toFun (x ++ y) = toFun x ++ toFun y
  inv_nil : invFun [] = []
  inv_append : ∀ x y, invFun (x ++ y) = invFun x ++ invFun y
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

theorem iso_preserves_indecomp {α β : Type} (e : MonoidIso α β) {w : List α}
    (h : Indecomposable w) : Indecomposable (e.toFun w) := by
  refine ⟨?_, ?_⟩
  · intro hnil
    have := congrArg e.invFun hnil
    rw [e.left_inv, e.inv_nil] at this
    exact h.1 this
  · intro x y hx hy happ
    have hxy := congrArg e.invFun happ
    rw [e.inv_append, e.left_inv] at hxy
    have hx' : e.invFun x ≠ [] := by
      intro hz
      have := congrArg e.toFun hz
      rw [e.right_inv, e.map_nil] at this
      exact hx this
    have hy' : e.invFun y ≠ [] := by
      intro hz
      have := congrArg e.toFun hz
      rw [e.right_inv, e.map_nil] at this
      exact hy this
    exact h.2 _ _ hx' hy' hxy

theorem iso_letters {α β : Type} (e : MonoidIso α β) (a : α) :
    ∃ b : β, e.toFun [a] = [b] := by
  have h := iso_preserves_indecomp e (indecomposable_singleton a)
  rcases (indecomposable_iff _).mp h with ⟨b, hb⟩
  exact ⟨b, hb⟩

private def findHit {n : Nat} (f : Fin (n + 2) → Fin (n + 1)) (last : Fin (n + 1)) :
    (k : Nat) → k ≤ n + 1 → Option (Fin (n + 1))
  | 0, _ => none
  | k + 1, hk =>
    let i : Fin (n + 1) := ⟨k, hk⟩
    if f i.castSucc = last then some i
    else findHit f last k (Nat.le_of_lt hk)

private theorem findHit_some {n : Nat} (f : Fin (n + 2) → Fin (n + 1)) (last : Fin (n + 1)) :
    ∀ (k : Nat) (hk : k ≤ n + 1) (i : Fin (n + 1)),
      findHit f last k hk = some i → f i.castSucc = last
  | 0, _, _, h => by simp [findHit] at h
  | k + 1, hk, i, h => by
    simp only [findHit] at h
    split at h
    · injection h with hEq
      subst hEq
      assumption
    · exact findHit_some f last k (Nat.le_of_lt hk) i h

private theorem findHit_none {n : Nat} (f : Fin (n + 2) → Fin (n + 1)) (last : Fin (n + 1)) :
    ∀ (k : Nat) (hk : k ≤ n + 1),
      findHit f last k hk = none →
      ∀ (i : Fin (n + 1)), i.val < k → f i.castSucc ≠ last
  | 0, _, _, i, hi => by omega
  | k + 1, hk, h, i, hi => by
    simp only [findHit] at h
    split at h
    · contradiction
    · next hNe =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hLt | hEq
      · exact findHit_none f last k (Nat.le_of_lt hk) h i hLt
      · have hIdx : i = ⟨k, hk⟩ := Fin.ext hEq
        subst hIdx
        exact hNe

private def shrinkVal {n : Nat} (lastVal y : Fin (n + 1)) (hy : y ≠ lastVal) : Fin n :=
  if _hLt : y.val < lastVal.val then ⟨y.val, by omega⟩
  else ⟨y.val - 1, by
    have hyLt : y.val < n + 1 := y.isLt
    have hNe : y.val ≠ lastVal.val := fun hv => hy (Fin.ext hv)
    omega⟩

private theorem shrinkVal_inj {n : Nat} {lastVal y₁ y₂ : Fin (n + 1)}
    (hy₁ : y₁ ≠ lastVal) (hy₂ : y₂ ≠ lastVal)
    (hEq : shrinkVal lastVal y₁ hy₁ = shrinkVal lastVal y₂ hy₂) : y₁ = y₂ := by
  have hVal : (shrinkVal lastVal y₁ hy₁).val = (shrinkVal lastVal y₂ hy₂).val :=
    congrArg Fin.val hEq
  have hn1 : y₁.val ≠ lastVal.val := fun hv => hy₁ (Fin.ext hv)
  have hn2 : y₂.val ≠ lastVal.val := fun hv => hy₂ (Fin.ext hv)
  apply Fin.ext
  unfold shrinkVal at hVal
  split at hVal <;> split at hVal <;> simp at hVal <;> omega

/-- Constructive finite pigeonhole principle on `Fin (n + 1) → Fin n` (zero `Classical.choice`). -/
theorem fin_pigeonhole :
    ∀ {n : Nat} (f : Fin (n + 1) → Fin n), ∃ i j : Fin (n + 1), i ≠ j ∧ f i = f j
  | 0, f => absurd (f ⟨0, by decide⟩).isLt (by omega)
  | n + 1, f => by
    let lastIdx : Fin (n + 2) := ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
    let lastVal : Fin (n + 1) := f lastIdx
    cases hSearch : findHit f lastVal (n + 1) (Nat.le_refl (n + 1)) with
    | some i =>
      refine ⟨i.castSucc, lastIdx, ?_, findHit_some f lastVal (n + 1) (Nat.le_refl _) i hSearch⟩
      intro hEq
      have hVal := congrArg Fin.val hEq
      have hiLt : i.val < n + 1 := i.isLt
      simp [Fin.castSucc, lastIdx] at hVal
      omega
    | none =>
      have hAvoid : ∀ i : Fin (n + 1), f i.castSucc ≠ lastVal := fun i =>
        findHit_none f lastVal (n + 1) (Nat.le_refl _) hSearch i i.isLt
      let shrink (i : Fin (n + 1)) : Fin n :=
        shrinkVal lastVal (f i.castSucc) (hAvoid i)
      rcases fin_pigeonhole shrink with ⟨i, j, hNe, hEqShrink⟩
      refine ⟨i.castSucc, j.castSucc, ?_, ?_⟩
      · intro hEq
        exact hNe (Fin.ext (by
          have hv := congrArg Fin.val hEq
          simpa [Fin.castSucc] using hv))
      · exact shrinkVal_inj (hAvoid i) (hAvoid j) hEqShrink

private def headFinLetter {n k : Nat} (e : MonoidIso (Fin n) (Fin (k + 1))) (a : Fin n) : Fin (k + 1) :=
  match e.toFun [a] with
  | [b] => b
  | _ => ⟨0, Nat.zero_lt_succ k⟩

private theorem headFinLetter_eq {n k : Nat} (e : MonoidIso (Fin n) (Fin (k + 1))) (a : Fin n) :
    e.toFun [a] = [headFinLetter e a] := by
  rcases iso_letters e a with ⟨b, hb⟩
  simp [headFinLetter, hb]

/-- Choice-free replacement for historical `unequal_finite_alphabets_not_iso` (`Table D`). -/
theorem unequal_fin_monoids_not_iso {n : Nat} :
    ¬ Nonempty (MonoidIso (Fin (n + 1)) (Fin n)) := by
  rintro ⟨e⟩
  cases n with
  | zero =>
    rcases iso_letters e ⟨0, by decide⟩ with ⟨b, _⟩
    exact Fin.elim0 b
  | succ k =>
    rcases fin_pigeonhole (headFinLetter e) with ⟨i, j, hne, hEq⟩
    have hFun : e.toFun [i] = e.toFun [j] := by
      rw [headFinLetter_eq e i, headFinLetter_eq e j, hEq]
    have hInv := congrArg e.invFun hFun
    rw [e.left_inv, e.left_inv] at hInv
    injection hInv with hElem
    exact hne hElem

def swapFin2 (x : Fin 2) : Fin 2 := ⟨1 - x.val, by omega⟩

theorem swapFin2_involutive (x : Fin 2) : swapFin2 (swapFin2 x) = x := by
  apply Fin.ext
  have hx := x.isLt
  simp [swapFin2]
  omega

theorem fin26_not_inj_into_fin2 (f : Fin 26 → Fin 2) :
    ∃ i j : Fin 26, i ≠ j ∧ f i = f j := by
  let g : Fin 3 → Fin 2 := fun k => f ⟨k.val, by omega⟩
  rcases fin_pigeonhole g with ⟨i, j, hne, hEq⟩
  refine ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, ?_, hEq⟩
  intro hEq26
  apply hne
  apply Fin.ext
  exact congrArg (fun x : Fin 26 => x.val) hEq26

/-! ## 3.3 Mandatory Anti-Inflation Refutations & Inert-Import Firewalls (`Table B`) -/

def snPi0 : Nat → Nat
  | 0 => 0
  | _ + 1 => 1

/-- Refutation `TFQ-0520`: no single-space Postnikov law preserving `pi0` across stages fits `snPi0`. -/
theorem postnikov_preserves_pi0_refutes_sn_tower :
    snPi0 0 ≠ snPi0 1 := by
  decide

def baseCard (g : Nat) : Nat := 1 + g + 3 * g * g

theorem table_ne_base_stage_zero (g : Nat) : carrierCard 0 ≠ baseCard g := by
  simp [carrierCard, baseCard]
  omega

theorem mss2_ne_s2_base (g : Nat) : carrierCard 2 ≠ baseCard g := by
  simp [carrierCard, baseCard]
  cases g with
  | zero => omega
  | succ k =>
    have hsq : 1 ≤ (k + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k)
    have hmul : 3 * (k + 1) * (k + 1) = 3 * ((k + 1) * (k + 1)) := Nat.mul_assoc 3 (k + 1) (k + 1)
    have h3 : 3 ≤ 3 * ((k + 1) * (k + 1)) := Nat.le_trans (by decide : 3 ≤ 3 * 1) (Nat.mul_le_mul_left 3 hsq)
    omega

theorem no_alphabet_matches_stages_one_two (g : Nat) :
    ¬ (carrierCard 1 = baseCard g ∧ carrierCard 2 = baseCard g) := by
  intro ⟨_, h2⟩
  exact mss2_ne_s2_base g h2

inductive ImportStatus where
  | openStatus
  deriving DecidableEq

structure ImportBox where
  sourceId : Nat
  status : ImportStatus
  depth : Nat

def EmptyApart {X : Type} (A : X → X → Prop) : Prop :=
  ∀ x y : X, ¬ A x y

/-- Inert import firewall (`TFQ-0510`, `0528`): importing an `.openStatus` box at depth `0`
    is consistent with a 1-point model having empty apartness, so it derives no apartness. -/
theorem sn_import_does_not_derive_apart (box : ImportBox) (_h : box.status = .openStatus) :
    ∃ (X : Type) (A : X → X → Prop), EmptyApart A ∧ box.status = .openStatus :=
  ⟨Unit, fun _ _ => False, fun _ _ hf => hf, _h⟩

/-! ## 3.4 Hardened `Stage`, `LawfulLift`, External `Resolves`, Capacity & `pow2` Debt -/

structure ReportTask (X : Type u) (P : Type v) (Y : Type w) where
  rep : X → P
  need : X → Y

structure Obstruction {X : Type u} {P : Type v} {Y : Type w}
    (T : ReportTask X P Y) : Type max u w where
  x : X
  y : X
  sameRep : T.rep x = T.rep y
  diffNeed : T.need x ≠ T.need y

def Eliminable {X : Type u} {P : Type v} {Y : Type w}
    (T : ReportTask X P Y) : Prop :=
  ∃ g : P → Y, ∀ x, g (T.rep x) = T.need x

theorem not_eliminable_of_obstruction {X : Type u} {P : Type v} {Y : Type w}
    {T : ReportTask X P Y} (obs : Obstruction T) : ¬ Eliminable T := by
  rintro ⟨g, hg⟩
  apply obs.diffNeed
  rw [← hg obs.x, ← hg obs.y, obs.sameRep]

structure Stage (X : Type u) : Type (max u (v + 1)) where
  glyphCount : Nat
  Expr : Type v
  rep : X → Expr

structure LawfulLift {X : Type u} (S S' : Stage.{u, v} X) where
  addedGlyphs : Nat
  countLaw : S'.glyphCount = S.glyphCount + addedGlyphs
  glyphEmbed : Fin S.glyphCount → Fin S'.glyphCount
  glyphEmbed_inj : Function.Injective glyphEmbed
  embed : S.Expr → S'.Expr
  retract : S'.Expr → Option S.Expr
  retract_iff : ∀ e' e, retract e' = some e ↔ embed e = e'
  zeroCost_surj : addedGlyphs = 0 → Function.Surjective embed
  forget : S'.Expr → S.Expr
  forget_rep : ∀ x, forget (S'.rep x) = S.rep x

theorem LawfulLift.sectionLaw {X : Type u} {S S' : Stage.{u, v} X}
    (l : LawfulLift S S') (e : S.Expr) : l.retract (l.embed e) = some e :=
  (l.retract_iff (l.embed e) e).mpr rfl

theorem LawfulLift.embed_inj {X : Type u} {S S' : Stage.{u, v} X}
    (l : LawfulLift S S') : Function.Injective l.embed := by
  intro e₁ e₂ hEq
  have h1 : l.retract (l.embed e₁) = some e₁ := l.sectionLaw e₁
  have h2 : l.retract (l.embed e₂) = some e₂ := l.sectionLaw e₂
  rw [hEq] at h1
  rw [h1] at h2
  injection h2

theorem LawfulLift.retract_off_image_none {X : Type u} {S S' : Stage.{u, v} X}
    (l : LawfulLift S S') (e' : S'.Expr) (hOut : ∀ e, l.embed e ≠ e') :
    l.retract e' = none := by
  cases h : l.retract e' with
  | none => rfl
  | some e => exact absurd ((l.retract_iff e' e).mp h) (hOut e)

theorem LawfulLift.preservesPrior {X : Type u} {S S' : Stage.{u, v} X}
    (l : LawfulLift S S') (x y : X) (hSep : S.rep x ≠ S.rep y) :
    S'.rep x ≠ S'.rep y := by
  intro hEq
  apply hSep
  rw [← l.forget_rep x, ← l.forget_rep y, hEq]

private theorem subsingleton_of_eq_unit {U : Type} (hU : U = Unit) : ∀ a b : U, a = b := by
  subst hU
  intro a b
  cases a; cases b; rfl

private theorem cast_true_ne_false {B : Type} (hB : B = Bool) :
    cast hB.symm true ≠ cast hB.symm false := by
  subst hB
  exact Bool.noConfusion

theorem no_zeroCost_lift_unit_to_bool {X : Type} (S S' : Stage.{0, 0} X)
    (hS : S.Expr = Unit) (hS' : S'.Expr = Bool) :
    ¬ ∃ l : LawfulLift S S', l.addedGlyphs = 0 := by
  rintro ⟨l, hZero⟩
  have hSurj := l.zeroCost_surj hZero
  rcases hSurj (cast hS'.symm true) with ⟨e₁, he₁⟩
  rcases hSurj (cast hS'.symm false) with ⟨e₂, he₂⟩
  have hEqExpr : e₁ = e₂ := subsingleton_of_eq_unit hS e₁ e₂
  rw [hEqExpr, he₂] at he₁
  exact cast_true_ne_false hS' he₁.symm

theorem oracle_sum_cheat_blocked_by_zeroCost_surj {E : Type u} {Y : Type w}
    (e₀ : E) (y₀ : Y) :
    ¬ Function.Surjective (Sum.inl : E → E ⊕ (E × Y)) := by
  intro hSurj
  rcases hSurj (Sum.inr (e₀, y₀)) with ⟨e, hEq⟩
  cases hEq

theorem rule1_elimination_nonvacuous :
    let S : Stage.{0, 0} Bool := { glyphCount := 2, Expr := Bool, rep := fun _ => false }
    let S' : Stage.{0, 0} Bool := { glyphCount := 2, Expr := Bool, rep := id }
    ∃ l : LawfulLift S S', l.addedGlyphs = 0 ∧ (∀ x y : Bool, S'.rep x = S'.rep y → x = y) := by
  let S : Stage.{0, 0} Bool := { glyphCount := 2, Expr := Bool, rep := fun _ => false }
  let S' : Stage.{0, 0} Bool := { glyphCount := 2, Expr := Bool, rep := id }
  refine ⟨{
    addedGlyphs := 0
    countLaw := rfl
    glyphEmbed := id
    glyphEmbed_inj := fun _ _ h => h
    embed := id
    retract := some
    retract_iff := fun e' e => by
      constructor
      · intro h
        injection h with hEq
        exact hEq.symm
      · intro h
        subst h
        rfl
    zeroCost_surj := fun _ b => ⟨b, rfl⟩
    forget := fun _ => false
    forget_rep := fun _ => rfl
  }, rfl, fun _ _ h => h⟩

theorem repCompat_blocks_obstruction_resolution {X : Type u} {Y : Type w}
    {S S' : Stage.{u, v} X} {need : X → Y}
    (l : LawfulLift S S')
    (hCompat : ∀ x, S'.rep x = l.embed (S.rep x))
    (obs : Obstruction (ReportTask.mk S.rep need)) :
    ¬ (∀ x y, S'.rep x = S'.rep y → need x = need y) := by
  intro hRes
  apply obs.diffNeed
  apply hRes obs.x obs.y
  rw [hCompat obs.x, hCompat obs.y]
  exact congrArg l.embed obs.sameRep

def Resolves {X : Type u} {Y : Type w} (need : X → Y) (S' : Stage.{u, v} X) : Prop :=
  ∀ x y, S'.rep x = S'.rep y → need x = need y

structure ExtensionClass (X : Type u) (Y : Type w) (S : Stage.{u, v} X) (need : X → Y) where
  Admissible : (S' : Stage.{u, v} X) → LawfulLift S S' → Prop

theorem resolves_blocks_constant_report_on_bool :
    ¬ Resolves (id : Bool → Bool) { glyphCount := 1, Expr := Unit, rep := fun _ : Bool => () } := by
  intro hRes
  exact Bool.noConfusion (hRes false true rfl)

/-- Boundary witness: `glyphCount` is declared accounting with no spelling or reader
    relating it to `Expr`, so a zero-glyph stage can resolve Boolean identity. -/
def zeroGlyphStage : Stage.{0, 0} Bool :=
  { glyphCount := 0, Expr := Bool, rep := id }

theorem zero_glyph_stage_resolves_bool_identity :
    Resolves (id : Bool → Bool) zeroGlyphStage :=
  fun _ _ h => h

/-- Three-way step classification for `(S, need, C)`.
    Note: `eliminate` resolves with zero added glyphs (`g' = g + addedGlyphs`, `addedGlyphs = 0`)
    and `LawfulLift.preservesPrior` preserves prior report separations; it cannot reduce the
    glyph inventory or merge previously distinct reports. Erasure, folding, cancellation, or
    collapse requires its own explicit contract (`OPEN`). -/
inductive EvolutionStep {X : Type u} {Y : Type w}
    (S : Stage.{u, v} X) (need : X → Y) (C : ExtensionClass X Y S need) where
  | eliminate
      (S' : Stage.{u, v} X)
      (lift : LawfulLift S S')
      (zeroCost : lift.addedGlyphs = 0)
      (admitted : C.Admissible S' lift)
      (resolved : Resolves need S')
  | minimalLift
      (k : Nat)
      (kPos : 0 < k)
      (S' : Stage.{u, v} X)
      (lift : LawfulLift S S')
      (exactCost : lift.addedGlyphs = k)
      (admitted : C.Admissible S' lift)
      (resolved : Resolves need S')
      (minimal : ∀ (S₀ : Stage.{u, v} X) (l₀ : LawfulLift S S₀),
        C.Admissible S₀ l₀ → Resolves need S₀ → k ≤ l₀.addedGlyphs)
  | stuck
      (noRes : ∀ (S' : Stage.{u, v} X) (lift : LawfulLift S S'),
        C.Admissible S' lift → ¬ Resolves need S')

theorem eliminate_not_minimalLift {X : Type u} {Y : Type w}
    {S : Stage.{u, v} X} {need : X → Y} {C : ExtensionClass X Y S need}
    (S₁ : Stage.{u, v} X) (l₁ : LawfulLift S S₁)
    (hz : l₁.addedGlyphs = 0) (ha₁ : C.Admissible S₁ l₁) (hr₁ : Resolves need S₁)
    (k : Nat) (hk : 0 < k)
    (min : ∀ (S₀ : Stage.{u, v} X) (l₀ : LawfulLift S S₀),
      C.Admissible S₀ l₀ → Resolves need S₀ → k ≤ l₀.addedGlyphs) : False := by
  have hkLe : k ≤ l₁.addedGlyphs := min S₁ l₁ ha₁ hr₁
  omega

theorem stuck_not_resolvable {X : Type u} {Y : Type w}
    {S : Stage.{u, v} X} {need : X → Y} {C : ExtensionClass X Y S need}
    (hStuck : ∀ (S' : Stage.{u, v} X) (l : LawfulLift S S'), C.Admissible S' l → ¬ Resolves need S')
    (S₁ : Stage.{u, v} X) (l₁ : LawfulLift S S₁)
    (ha₁ : C.Admissible S₁ l₁) (hr₁ : Resolves need S₁) : False :=
  hStuck S₁ l₁ ha₁ hr₁

theorem minimalLift_rules_out_zero_cost {X : Type u} {Y : Type w}
    {S : Stage.{u, v} X} {need : X → Y} {C : ExtensionClass X Y S need}
    {k : Nat} (hk : 0 < k)
    (min : ∀ (S₀ : Stage.{u, v} X) (l₀ : LawfulLift S S₀),
      C.Admissible S₀ l₀ → Resolves need S₀ → k ≤ l₀.addedGlyphs) :
    ∀ (S₀ : Stage.{u, v} X) (l₀ : LawfulLift S S₀),
      C.Admissible S₀ l₀ → Resolves need S₀ → l₀.addedGlyphs ≠ 0 := by
  intro S₀ l₀ ha hr hZero
  have hkLe : k ≤ l₀.addedGlyphs := min S₀ l₀ ha hr
  omega

theorem minimalLift_cost_unique {X : Type u} {Y : Type w}
    {S : Stage.{u, v} X} {need : X → Y} {C : ExtensionClass X Y S need}
    {k₁ k₂ : Nat}
    {S₁ S₂ : Stage.{u, v} X} {l₁ : LawfulLift S S₁} {l₂ : LawfulLift S S₂}
    (hc₁ : l₁.addedGlyphs = k₁) (ha₁ : C.Admissible S₁ l₁) (hr₁ : Resolves need S₁)
    (min₁ : ∀ (S₀ : Stage.{u, v} X) (l₀ : LawfulLift S S₀),
      C.Admissible S₀ l₀ → Resolves need S₀ → k₁ ≤ l₀.addedGlyphs)
    (hc₂ : l₂.addedGlyphs = k₂) (ha₂ : C.Admissible S₂ l₂) (hr₂ : Resolves need S₂)
    (min₂ : ∀ (S₀ : Stage.{u, v} X) (l₀ : LawfulLift S S₀),
      C.Admissible S₀ l₀ → Resolves need S₀ → k₂ ≤ l₀.addedGlyphs) :
    k₁ = k₂ := by
  have h12 : k₁ ≤ l₂.addedGlyphs := min₁ S₂ l₂ ha₂ hr₂
  have h21 : k₂ ≤ l₁.addedGlyphs := min₂ S₁ l₁ ha₁ hr₁
  omega

/-- Supplied sequence of stages and lawful lifts.
    Boundary: `WitnessTower` does not attach demand, admissibility, resolution, minimality,
    or productivity certificates (`EvolutionStep` carries those separately; connecting them
    remains `OPEN`). -/
structure WitnessTower (X : Type u) : Type (max u (v + 1)) where
  stage : Nat → Stage.{u, v} X
  liftAt : ∀ n, LawfulLift (stage n) (stage (n + 1))

def glyphTally {X : Type u} (T : WitnessTower.{u, v} X) (n : Nat) : Nat :=
  (T.stage n).glyphCount

/-- Boundary witness: a constant uninformative stage and identity lift inhabit `WitnessTower`
    while failing to resolve `id : Bool → Bool` at every stage. -/
def blindStage : Stage.{0, 0} Bool :=
  { glyphCount := 0, Expr := Unit, rep := fun _ => () }

def blindLift : LawfulLift blindStage blindStage where
  addedGlyphs := 0
  countLaw := rfl
  glyphEmbed := id
  glyphEmbed_inj := fun _ _ h => h
  embed := id
  retract := some
  retract_iff := fun _ _ =>
    ⟨fun h => (Option.some.inj h).symm, fun h => congrArg some h.symm⟩
  zeroCost_surj := fun _ => Function.surjective_id
  forget := id
  forget_rep := fun _ => rfl

def blindTower : WitnessTower.{0, 0} Bool :=
  { stage := fun _ => blindStage, liftAt := fun _ => blindLift }

theorem blind_tower_never_resolves (n : Nat) :
    ¬ Resolves (id : Bool → Bool) (blindTower.stage n) := by
  intro h
  exact Bool.noConfusion (h false true rfl)

theorem bounded_capacity_forces_obstruction {n : Nat} (rep : Fin (n + 1) → Fin n) :
    (∃ _ : Obstruction (ReportTask.mk rep id), True) ∧
    ¬ Eliminable (ReportTask.mk rep id) := by
  rcases fin_pigeonhole rep with ⟨i, j, hNe, hEq⟩
  have obs : Obstruction (ReportTask.mk rep id) :=
    { x := i, y := j, sameRep := hEq, diffNeed := hNe }
  exact ⟨⟨obs, trivial⟩, not_eliminable_of_obstruction obs⟩

def HasCapacity {X : Type u} (cap : Nat → Nat) (S : Stage.{u, v} X) : Prop :=
  ∃ code : S.Expr → Fin (cap S.glyphCount), Function.Injective code

theorem capacity_lower_bound_of_resolves {m : Nat} {cap : Nat → Nat}
    {S' : Stage.{0, v} (Fin m)} (hCap : HasCapacity cap S')
    (hRes : ∀ x y : Fin m, S'.rep x = S'.rep y → x = y) :
    m ≤ cap S'.glyphCount := by
  if hLe : m ≤ cap S'.glyphCount then
    exact hLe
  else
    rcases hCap with ⟨code, hInj⟩
    let c := cap S'.glyphCount
    let f : Fin (c + 1) → Fin c := fun i => code (S'.rep ⟨i.val, by omega⟩)
    rcases fin_pigeonhole f with ⟨i, j, hNe, hEq⟩
    have hRep : S'.rep ⟨i.val, by omega⟩ = S'.rep ⟨j.val, by omega⟩ := hInj hEq
    have hFin : (⟨i.val, by omega⟩ : Fin m) = ⟨j.val, by omega⟩ := hRes _ _ hRep
    have hVal : (⟨i.val, by omega⟩ : Fin m).val = (⟨j.val, by omega⟩ : Fin m).val :=
      congrArg Fin.val hFin
    exact absurd (Fin.ext hVal : i = j) hNe

theorem cantor_no_surjection {P : Type u} (f : P → (P → Bool)) :
    ∃ g : P → Bool, ∀ p : P, f p ≠ g := by
  refine ⟨fun p => !(f p p), ?_⟩
  intro p hEq
  have hAt := congrFun hEq p
  cases hp : f p p <;> simp [hp] at hAt

def pow2 : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * pow2 n

theorem pow2_ge_succ (n : Nat) : n + 1 ≤ pow2 n := by
  induction n with
  | zero => simp [pow2]
  | succ k ih =>
    simp only [pow2]
    omega

theorem backlog_never_zero (s : Nat) : 1 ≤ pow2 s - s := by
  have := pow2_ge_succ s
  omega

theorem frugal_delta (n : Nat) :
    (pow2 (n + 1) - (n + 1)) - (pow2 n - n) = pow2 n - 1 := by
  have h1 := pow2_ge_succ n
  simp only [pow2]
  omega

end GenesisAtlas.Ch03


-- source: Ch04_HorizonAndEndogenous.lean

import GenesisAtlas.Ch03_SnMssnCapacity

/-!
# Chapter 4 — Dynamic Horizon, One-Copy Complementarity & Endogenous Self-Improvement

Core Lean 4 (`Init` only, zero `sorry`, zero custom `axiom` declarations,
zero `Classical.choice`) recomposition of:
1. Dynamic static-predictor refusal and exact depth-`(T + 1)` adaptive lookahead separation
   (`SameReportTree ↔ obsTrajectory`);
2. One-copy bit-erasing complementarity (`no_adaptive_strategy_recovers_both_complementary_bits`,
   `disturb_strategy_collision`, `disturb_no_xor_recovery`);
3. Endogenous self-improvement unlocking legal internal actions (`endogenous_self_improvement_unlocks_A`)
   while leaving invariant structural limits intact (`structural_limit_B_survives_all_self_improvement`)
   and mirror pooling blind to handedness (`mirror_pooling_cannot_recover_handedness`).
-/

namespace GenesisAtlas.Ch04

open GenesisAtlas.Ch03

/-! ## 4.1 Dynamic Lookahead & Bounded-Horizon Obstructions -/

structure DynamicSystem (X : Type u) (A : Type v) (P : Type w) where
  rep  : X → P
  step : X → A → X

structure DynamicObstruction {X : Type u} {A : Type v} {P : Type w}
    (sys : DynamicSystem X A P) : Type (max u v) where
  x : X
  y : X
  a : A
  sameRep  : sys.rep x = sys.rep y
  diffNext : sys.rep (sys.step x a) ≠ sys.rep (sys.step y a)

theorem no_static_next_predictor {X : Type u} {A : Type v} {P : Type w}
    {sys : DynamicSystem X A P} (obs : DynamicObstruction sys) :
    ¬ ∃ f : P → A → P, ∀ s b, f (sys.rep s) b = sys.rep (sys.step s b) := by
  rintro ⟨f, hf⟩
  apply obs.diffNext
  rw [← hf obs.x obs.a, ← hf obs.y obs.a, obs.sameRep]

structure DynamicNeedObstruction {X : Type u} {A : Type v} {P : Type w} {Y : Type r}
    (sys : DynamicSystem X A P) (need : X → Y) : Type (max u v r) where
  x : X
  y : X
  sameNow  : sys.rep x = sys.rep y
  sameNext : ∀ a, sys.rep (sys.step x a) = sys.rep (sys.step y a)
  diffNeed : need x ≠ need y

theorem no_static_next_need_decoder {X : Type u} {A : Type v} {P : Type w} {Y : Type r}
    {sys : DynamicSystem X A P} {need : X → Y}
    (obs : DynamicNeedObstruction sys need) :
    ¬ ∃ dec : P → (A → P) → Y,
        ∀ s, dec (sys.rep s) (fun a => sys.rep (sys.step s a)) = need s := by
  rintro ⟨dec, hdec⟩
  apply obs.diffNeed
  have hx : dec (sys.rep obs.x) (fun a => sys.rep (sys.step obs.x a)) = need obs.x := hdec obs.x
  have hy : dec (sys.rep obs.y) (fun a => sys.rep (sys.step obs.y a)) = need obs.y := hdec obs.y
  have hFun : (fun a => sys.rep (sys.step obs.x a)) = (fun a => sys.rep (sys.step obs.y a)) :=
    funext obs.sameNext
  rw [obs.sameNow, hFun, hy] at hx
  exact hx.symm

def SameReportTree {X : Type u} {A : Type v} {P : Type w}
    (sys : DynamicSystem X A P) : Nat → X → X → Prop
  | 0, _, _ => True
  | t + 1, x, y => sys.rep x = sys.rep y ∧ ∀ a : A, SameReportTree sys t (sys.step x a) (sys.step y a)

inductive AdaptiveStrategy (A : Type v) (P : Type w) (Y : Type r) : Nat → Type (max v w r) where
  | decide (ans : P → Y) : AdaptiveStrategy A P Y 0
  | act {t : Nat} (a : A) (next : P → AdaptiveStrategy A P Y t) : AdaptiveStrategy A P Y (t + 1)

def evalStrategy {X : Type u} {A : Type v} {P : Type w} {Y : Type r}
    (sys : DynamicSystem X A P) : {t : Nat} → AdaptiveStrategy A P Y t → X → Y
  | 0, .decide ans, x => ans (sys.rep x)
  | _ + 1, .act a next, x => evalStrategy sys (next (sys.rep x)) (sys.step x a)

theorem sameReportTree_blinds_strategy {X : Type u} {A : Type v} {P : Type w} {Y : Type r}
    (sys : DynamicSystem X A P) :
    ∀ {t : Nat} (s : AdaptiveStrategy A P Y t) {x y : X},
      SameReportTree sys (t + 1) x y → evalStrategy sys s x = evalStrategy sys s y
  | _, .decide _, _, _, hTree => by
    simp only [evalStrategy]
    rw [hTree.1]
  | _, .act a next, _, y, hTree => by
    rcases hTree with ⟨hRep, hNext⟩
    simp only [evalStrategy]
    rw [hRep]
    exact sameReportTree_blinds_strategy sys (next (sys.rep y)) (hNext a)

def obsTrajectory {X : Type u} {A : Type v} {P : Type w}
    (sys : DynamicSystem X A P) (x : X) : List A → List P
  | [] => [sys.rep x]
  | a :: rest => sys.rep x :: obsTrajectory sys (sys.step x a) rest

theorem sameReportTree_iff_obsTrajectory {X : Type u} {A : Type v} {P : Type w}
    (sys : DynamicSystem X A P) :
    ∀ (t : Nat) (x y : X),
      SameReportTree sys (t + 1) x y ↔
        ∀ actions : List A, actions.length ≤ t →
          obsTrajectory sys x actions = obsTrajectory sys y actions
  | 0, x, y => by
    constructor
    · intro hTree actions hLen
      cases actions with
      | nil => simp [obsTrajectory, hTree.1]
      | cons _ _ => simp at hLen
    · intro hAll
      refine ⟨?_, fun _ => trivial⟩
      have hNil := hAll [] (Nat.zero_le 0)
      simp only [obsTrajectory, List.cons.injEq] at hNil
      exact hNil.1
  | t + 1, x, y => by
    constructor
    · intro hTree actions hLen
      cases actions with
      | nil => simp [obsTrajectory, hTree.1]
      | cons a rest =>
        simp only [obsTrajectory, List.cons.injEq]
        have hRest : SameReportTree sys (t + 1) (sys.step x a) (sys.step y a) := hTree.2 a
        have hTail :=
          (sameReportTree_iff_obsTrajectory sys t (sys.step x a) (sys.step y a)).mp
            hRest rest (by simpa using hLen)
        exact ⟨hTree.1, hTail⟩
    · intro hAll
      refine ⟨?_, ?_⟩
      · have hNil := hAll [] (Nat.zero_le _)
        simp only [obsTrajectory, List.cons.injEq] at hNil
        exact hNil.1
      · intro a
        apply (sameReportTree_iff_obsTrajectory sys t (sys.step x a) (sys.step y a)).mpr
        intro rest hLen
        have hCons := hAll (a :: rest) (by simpa using Nat.succ_le_succ hLen)
        simp only [obsTrajectory, List.cons.injEq] at hCons
        exact hCons.2

def horizonSys (T : Nat) : DynamicSystem (Bool × Nat) Unit Bool where
  rep  := fun s => if T + 1 ≤ s.2 then s.1 else false
  step := fun s _ => (s.1, s.2 + 1)

private theorem horizonSys_sameReportTree (T : Nat) :
    ∀ (d k : Nat), d + k ≤ T + 1 →
      SameReportTree (horizonSys T) d (false, k) (true, k)
  | 0, _, _ => trivial
  | d + 1, k, h => by
    have hNot : ¬ (T + 1 ≤ k) := by omega
    refine ⟨by simp [horizonSys, hNot], ?_⟩
    intro _
    exact horizonSys_sameReportTree T d (k + 1) (by omega)

def runUnitsAndRead : (d : Nat) → AdaptiveStrategy Unit Bool Bool d
  | 0 => .decide id
  | d + 1 => .act () (fun _ => runUnitsAndRead d)

private theorem runUnitsAndRead_eval (T : Nat) :
    ∀ (d : Nat) (b : Bool) (k : Nat),
      evalStrategy (horizonSys T) (runUnitsAndRead d) (b, k) =
        if T + 1 ≤ k + d then b else false
  | 0, b, k => by simp [runUnitsAndRead, evalStrategy, horizonSys]
  | d + 1, b, k => by
    have ih := runUnitsAndRead_eval T d b (k + 1)
    have hStep : (horizonSys T).step (b, k) () = (b, k + 1) := rfl
    simp only [runUnitsAndRead, evalStrategy]
    rw [hStep, ih]
    have hArith : k + 1 + d = k + (d + 1) := by omega
    rw [hArith]

theorem strict_horizon_separation (T : Nat) :
    SameReportTree (horizonSys T) (T + 1) (false, 0) (true, 0) ∧
    ∃ s : AdaptiveStrategy Unit Bool Bool (T + 1),
      evalStrategy (horizonSys T) s (false, 0) = false ∧
      evalStrategy (horizonSys T) s (true, 0) = true := by
  refine ⟨horizonSys_sameReportTree T (T + 1) 0 (by omega), ⟨runUnitsAndRead (T + 1), ?_, ?_⟩⟩
  · rw [runUnitsAndRead_eval]; simp
  · rw [runUnitsAndRead_eval]; simp

/-! ## 4.2 One-Copy Bit-Erasing Complementarity & Policy-Dependent Disturbance -/

inductive MeasAct where
  | mZ
  | mX

def compSys : DynamicSystem (Bool × Bool × Option Bool) MeasAct (Option Bool) where
  rep  := fun s => s.2.2
  step := fun s a => match a with
    | .mZ => (s.1, false, some s.1)
    | .mX => (false, s.2.1, some s.2.1)

theorem no_adaptive_strategy_recovers_both_complementary_bits
    (t : Nat) (s : AdaptiveStrategy MeasAct (Option Bool) (Bool × Bool) t) :
    ¬ (∀ z x : Bool, evalStrategy compSys s (z, x, none) = (z, x)) := by
  intro hAll
  cases s with
  | decide ans =>
    have h00 := hAll false false
    have h01 := hAll false true
    simp only [evalStrategy, compSys] at h00 h01
    rw [h00] at h01
    exact absurd h01 (by decide)
  | act a next =>
    cases a with
    | mZ =>
      have h00 := hAll false false
      have h01 := hAll false true
      simp only [evalStrategy, compSys] at h00 h01
      rw [h00] at h01
      exact absurd h01 (by decide)
    | mX =>
      have h00 := hAll false false
      have h10 := hAll true false
      simp only [evalStrategy, compSys] at h00 h10
      rw [h00] at h10
      exact absurd h10 (by decide)

def measureFirstBit : AdaptiveStrategy MeasAct (Option Bool) Bool 1 :=
  .act .mZ (fun _ => .decide (fun r => r.getD false))

theorem compSys_resolves_single_bit_at_horizon_one (z x : Bool) :
    evalStrategy compSys measureFirstBit (z, x, none) = z := by
  cases z <;> rfl

structure ReplySystem (X A O : Type) where
  step : X → A → X
  reply : X → A → O

inductive ReplyTree (A O Y : Type) : Nat → Type where
  | done {d : Nat} (out : Y) : ReplyTree A O Y d
  | ask {d : Nat} (a : A) (next : O → ReplyTree A O Y d) : ReplyTree A O Y (d + 1)

def evalTree {X A O Y : Type} (S : ReplySystem X A O) :
    {t : Nat} → ReplyTree A O Y t → X → Y
  | _, .done y, _ => y
  | _, .ask a k, x => evalTree S (k (S.reply x a)) (S.step x a)

abbrev BitPair := Bool × Bool

def bitAt (x : BitPair) (a : Bool) : Bool := if a then x.2 else x.1
def pairXor (x : BitPair) : Bool := Bool.xor x.1 x.2

def disturbSys : ReplySystem BitPair Bool Bool where
  reply := bitAt
  step := fun x a => if a then (false, x.2) else (x.1, false)

def altPair (a : Bool) : BitPair := if a then (true, false) else (false, true)
def zeroPair : BitPair := (false, false)

theorem disturb_erases (a : Bool) :
    disturbSys.reply zeroPair a = disturbSys.reply (altPair a) a ∧
    disturbSys.step zeroPair a = disturbSys.step (altPair a) a ∧
    bitAt zeroPair (!a) ≠ bitAt (altPair a) (!a) := by
  cases a <;> decide

theorem disturb_pairwise_detectable (x y : BitPair) (hne : x ≠ y) :
    ∃ a : Bool, disturbSys.reply x a ≠ disturbSys.reply y a := by
  rcases x with ⟨x1, x2⟩
  rcases y with ⟨y1, y2⟩
  cases x1 <;> cases x2 <;> cases y1 <;> cases y2
  all_goals first
    | exact absurd rfl hne
    | exact ⟨false, by decide⟩
    | exact ⟨true, by decide⟩

def lostInput {Y : Type} {d : Nat} : ReplyTree Bool Bool Y d → BitPair
  | .done _ => (false, true)
  | .ask a _ => altPair a

theorem disturb_strategy_collision {Y : Type} {d : Nat} (s : ReplyTree Bool Bool Y d) :
    evalTree disturbSys s zeroPair = evalTree disturbSys s (lostInput s) ∧
    pairXor zeroPair ≠ pairXor (lostInput s) := by
  cases s with
  | done _ =>
    refine ⟨rfl, ?_⟩
    change pairXor zeroPair ≠ pairXor (false, true)
    decide
  | ask a f =>
    obtain ⟨hRep, hStep, _⟩ := disturb_erases a
    refine ⟨?_, ?_⟩
    · simp only [evalTree, lostInput, hRep, hStep]
    · change pairXor zeroPair ≠ pairXor (altPair a)
      cases a <;> decide

theorem disturb_no_xor_recovery {d : Nat} (s : ReplyTree Bool Bool Bool d) :
    ¬ (∀ x : BitPair, evalTree disturbSys s x = pairXor x) := by
  intro hGood
  obtain ⟨hEq, hSep⟩ := disturb_strategy_collision s
  apply hSep
  rw [← hGood zeroPair, ← hGood (lostInput s)]
  exact hEq

/-! ## 4.3 Endogenous Self-Improvement vs. Invariant Structural Limits & Mirror Transversality -/

abbrev AmbientState := Bool × Bool × Bool

inductive WorldAct where
  | probe
  | buildInstrument
  | inspectA

def ambientSys : ReplySystem AmbientState WorldAct (Option Bool) where
  reply := fun s a => match a with
    | .probe => none
    | .buildInstrument => some true
    | .inspectA => if s.2.2 then some s.1 else none
  step := fun s a => match a with
    | .probe => s
    | .buildInstrument => (s.1, s.2.1, true)
    | .inspectA => s

def NoBuildAction {Y : Type} : {d : Nat} → ReplyTree WorldAct (Option Bool) Y d → Prop
  | _, .done _ => True
  | _, .ask .buildInstrument _ => False
  | _, .ask .probe next => ∀ o, NoBuildAction (next o)
  | _, .ask .inspectA next => ∀ o, NoBuildAction (next o)

theorem present_arrangement_blind_to_A {Y : Type} {d : Nat}
    (s : ReplyTree WorldAct (Option Bool) Y d) (hNo : NoBuildAction s) (b : Bool) :
    evalTree ambientSys s (false, b, false) = evalTree ambientSys s (true, b, false) := by
  induction d with
  | zero =>
    cases s with
    | done => rfl
  | succ d ih =>
    cases s with
    | done => rfl
    | ask a next =>
      cases a with
      | buildInstrument => exact False.elim hNo
      | probe => exact ih (next none) (hNo none)
      | inspectA => exact ih (next none) (hNo none)

def calibrateAndInspectA : ReplyTree WorldAct (Option Bool) Bool 2 :=
  .ask .buildInstrument (fun _ => .ask .inspectA (fun r => .done (r.getD false)))

theorem endogenous_self_improvement_unlocks_A (s : AmbientState) :
    evalTree ambientSys calibrateAndInspectA s = s.1 := by
  rcases s with ⟨a, b, cal⟩
  cases a <;> rfl

theorem structural_limit_B_survives_all_self_improvement {Y : Type} :
    ∀ (d : Nat) (s : ReplyTree WorldAct (Option Bool) Y d) (a cal : Bool),
      evalTree ambientSys s (a, false, cal) = evalTree ambientSys s (a, true, cal) := by
  intro d
  induction d with
  | zero =>
    intro s a cal
    cases s with
    | done => rfl
  | succ d ih =>
    intro s a cal
    cases s with
    | done => rfl
    | ask act next =>
      cases act with
      | probe => exact ih (next none) a cal
      | buildInstrument => exact ih (next (some true)) a true
      | inspectA =>
        cases cal with
        | false => exact ih (next none) a false
        | true => exact ih (next (some a)) a true

abbrev MirrorState := Bool × Bool

def mirrorInv (s : MirrorState) : MirrorState := (s.1, !s.2)
def echoRep (s : MirrorState) : Bool := s.1
def asymRep (s : MirrorState) : Bool := s.2

theorem echoRep_inv (s : MirrorState) : echoRep (mirrorInv s) = echoRep s := rfl

theorem mirror_pooling_cannot_recover_handedness (k : Nat) (dec : (Fin k → Bool) → Bool) :
    ¬ (∀ s : MirrorState, dec (fun _ => echoRep s) = s.2) := by
  intro hGood
  have hF := hGood (false, false)
  have hT := hGood (false, true)
  simp only [echoRep] at hF hT
  rw [hF] at hT
  exact absurd hT (by decide)

theorem mirror_transverse_channel_resolves :
    ∀ s : MirrorState, (echoRep s, asymRep s) = s := by
  intro ⟨_, _⟩
  rfl

end GenesisAtlas.Ch04


-- source: Ch05_ObstructionAndGluing.lean

import GenesisAtlas.Ch02_FibersAndU1

/-!
# Chapter 5 — Finite Obstruction Calculus, Multi-Observer Gluing & Cyclic Monodromy

Core Lean 4 (`Init` only, zero `sorry`, zero custom `axiom` declarations,
zero `Classical.choice`) recomposition of:
1. Local pairwise edge validity vs. global 3-cycle coloring failure and partial
   translation coherence (`PartialTranslation`, `Coherent`, `PartialMatching`);
2. Linear-code fiber shrinkage (`evenParity`), path cochain determination, and
   sender-view conflict chromaticity (`K = 2` needing `3` tags);
3. Multi-observer family adequacy (`JointAdequate` while each observer is locally
   obstructed) and cyclic `+1 mod 3` monodromy collapsing inhabited carriers;
4. Constructive common carrier quotient (`faithful_iff_noDrift`), cover-refinement
   invariance (`cover_refinement_preserves_drift`), flat positive control, and discrete
   `H¹(C₃; ℤ/2)` and `ℤ` coboundary exactness vs. triangle obstruction `(2, 2, 2)`.
-/

namespace GenesisAtlas.Ch05

/-! ## 5.1 Local Edge Validity, Partial Translations & Mutual Coherence -/

def localEdgeValid (c₁ c₂ : Bool) : Prop := c₁ ≠ c₂

theorem triangle_local_edges_valid_but_no_global_2coloring :
    localEdgeValid false true ∧
    ¬ ∃ col : Fin 3 → Bool,
      localEdgeValid (col 0) (col 1) ∧
      localEdgeValid (col 1) (col 2) ∧
      localEdgeValid (col 2) (col 0) := by
  refine ⟨Bool.noConfusion, ?_⟩
  rintro ⟨col, h01, h12, h20⟩
  cases hc0 : col 0 <;> cases hc1 : col 1 <;> cases hc2 : col 2 <;> simp_all [localEdgeValid]

structure PartialTranslation (P₁ : Type u) (P₂ : Type v) where
  r12 : P₁ → Option P₂
  r21 : P₂ → Option P₁

def Coherent {P₁ : Type u} {P₂ : Type v} (t : PartialTranslation P₁ P₂) : Prop :=
  ∀ p q, t.r12 p = some q ↔ t.r21 q = some p

theorem coherent_r12_inj {P₁ : Type u} {P₂ : Type v} {t : PartialTranslation P₁ P₂}
    (hc : Coherent t) {p₁ p₂ : P₁} {q : P₂}
    (h1 : t.r12 p₁ = some q) (h2 : t.r12 p₂ = some q) : p₁ = p₂ := by
  have hb1 : t.r21 q = some p₁ := (hc p₁ q).mp h1
  have hb2 : t.r21 q = some p₂ := (hc p₂ q).mp h2
  rw [hb1] at hb2
  injection hb2

theorem coherent_r21_inj {P₁ : Type u} {P₂ : Type v} {t : PartialTranslation P₁ P₂}
    (hc : Coherent t) {q₁ q₂ : P₂} {p : P₁}
    (h1 : t.r21 q₁ = some p) (h2 : t.r21 q₂ = some p) : q₁ = q₂ := by
  have hf1 : t.r12 p = some q₁ := (hc p q₁).mpr h1
  have hf2 : t.r12 p = some q₂ := (hc p q₂).mpr h2
  rw [hf1] at hf2
  injection hf2

theorem one_way_round_trip_not_coherent :
    let t : PartialTranslation Bool Unit :=
      { r12 := fun _ => some (), r21 := fun _ => some false }
    (t.r12 false = some () ∧ t.r21 () = some false) ∧ ¬ Coherent t := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  intro hc
  have hFalse : (false : Bool) = true := coherent_r12_inj hc rfl rfl
  exact Bool.noConfusion hFalse

def SharedCore {P₁ : Type u} {P₂ : Type v} (t : PartialTranslation P₁ P₂) : Type (max u v) :=
  { pq : P₁ × P₂ // t.r12 pq.1 = some pq.2 }

theorem sharedCore_fst_inj {P₁ : Type u} {P₂ : Type v} (t : PartialTranslation P₁ P₂) :
    Function.Injective (fun c : SharedCore t => c.val.1) := by
  rintro ⟨⟨p₁, q₁⟩, h1⟩ ⟨⟨p₂, q₂⟩, h2⟩ hEq
  dsimp at hEq
  subst hEq
  rw [h1] at h2
  injection h2 with hq
  subst hq
  rfl

theorem sharedCore_snd_inj {P₁ : Type u} {P₂ : Type v} (t : PartialTranslation P₁ P₂)
    (hc : Coherent t) :
    Function.Injective (fun c : SharedCore t => c.val.2) := by
  rintro ⟨⟨p₁, q₁⟩, h1⟩ ⟨⟨p₂, q₂⟩, h2⟩ hEq
  dsimp at hEq
  subst hEq
  have hp : p₁ = p₂ := coherent_r12_inj hc h1 h2
  subst hp
  rfl

theorem partial_coherent_non_total_example :
    let t : PartialTranslation Unit Bool :=
      { r12 := fun _ => some false
        r21 := fun b => if b then none else some () }
    Coherent t ∧ t.r21 true = none := by
  refine ⟨?_, rfl⟩
  intro p q
  cases p
  cases q <;> simp

theorem r12_inj_with_r21_collapse_not_coherent :
    let t : PartialTranslation Bool Bool :=
      { r12 := some, r21 := fun _ => some false }
    Function.Injective t.r12 ∧
    (t.r12 false = some false ∧ t.r21 false = some false) ∧
    ¬ Coherent t := by
  refine ⟨?_, ⟨rfl, rfl⟩, ?_⟩
  · intro _ _ hEq
    injection hEq
  · intro hc
    have hEq : (false : Bool) = true :=
      coherent_r21_inj (q₁ := false) (q₂ := true) (p := false) hc rfl rfl
    exact Bool.noConfusion hEq

def TransIdent {P₁ : Type u} {P₂ : Type v} (t : PartialTranslation P₁ P₂)
    (p : P₁) (q : P₂) : Prop :=
  t.r12 p = some q ∨ t.r21 q = some p

def PartialMatching {P₁ : Type u} {P₂ : Type v} (J : P₁ → P₂ → Prop) : Prop :=
  (∀ p q q', J p q → J p q' → q = q') ∧
  (∀ p p' q, J p q → J p' q → p = p')

theorem common_carrier_requires_partial_matching
    {P₁ : Type u} {P₂ : Type v} {C : Type w}
    (t : PartialTranslation P₁ P₂)
    (i₁ : P₁ → C) (i₂ : P₂ → C)
    (hi₁ : Function.Injective i₁) (hi₂ : Function.Injective i₂)
    (hCompat : ∀ p q, TransIdent t p q → i₁ p = i₂ q) :
    PartialMatching (TransIdent t) := by
  refine ⟨?_, ?_⟩
  · intro p q q' hq hq'
    apply hi₂
    rw [← hCompat p q hq, ← hCompat p q' hq']
  · intro p p' q hp hp'
    apply hi₁
    rw [hCompat p q hp, hCompat p' q hp']

theorem coherent_implies_partial_matching {P₁ : Type u} {P₂ : Type v}
    {t : PartialTranslation P₁ P₂} (hc : Coherent t) :
    PartialMatching (TransIdent t) := by
  refine ⟨?_, ?_⟩
  · intro p q q' hq hq'
    have hr1 : t.r21 q = some p := by
      rcases hq with h12 | h21
      · exact (hc p q).mp h12
      · exact h21
    have hr2 : t.r21 q' = some p := by
      rcases hq' with h12 | h21
      · exact (hc p q').mp h12
      · exact h21
    exact coherent_r21_inj hc hr1 hr2
  · intro p p' q hp hp'
    have hf1 : t.r12 p = some q := by
      rcases hp with h12 | h21
      · exact h12
      · exact (hc p q).mpr h21
    have hf2 : t.r12 p' = some q := by
      rcases hp' with h12 | h21
      · exact h12
      · exact (hc p' q).mpr h21
    exact coherent_r12_inj hc hf1 hf2

theorem asymmetric_collapse_fails_partial_matching :
    let t : PartialTranslation Unit Bool :=
      { r12 := fun _ => some false, r21 := fun _ => some () }
    (t.r12 () = some false ∧ t.r21 false = some ()) ∧
    ¬ PartialMatching (TransIdent t) := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  intro hMatch
  have hEq : (false : Bool) = true :=
    hMatch.1 () false true (Or.inl rfl) (Or.inr rfl)
  exact Bool.noConfusion hEq

/-! ## 5.2 Linear-Code Fiber Shrinkage & Sender-View Chromaticity (`K = 2` vs. `3` Tags) -/

def evenParity (x : Bool × Bool × Bool) : Bool :=
  Bool.xor (Bool.xor x.1 x.2.1) x.2.2

theorem even_parity_code_injective_on_first_two
    {x y : Bool × Bool × Bool}
    (hx : evenParity x = false) (hy : evenParity y = false)
    (h12 : (x.1, x.2.1) = (y.1, y.2.1)) : x = y := by
  rcases x with ⟨a₁, b₁, c₁⟩
  rcases y with ⟨a₂, b₂, c₂⟩
  cases a₁ <;> cases b₁ <;> cases c₁ <;>
  cases a₂ <;> cases b₂ <;> cases c₂ <;>
  simp [evenParity] at hx hy h12 ⊢

def pathDiff (f : Fin 3 → Bool) : Bool × Bool :=
  (Bool.xor (f 0) (f 1), Bool.xor (f 1) (f 2))

theorem path_cochain_determined_by_diff_and_offset {f g : Fin 3 → Bool}
    (hDiff : pathDiff f = pathDiff g)
    (hOff : f 0 = g 0) :
    ∀ i : Fin 3, f i = g i := by
  have h1 : f 1 = g 1 := by
    have hf01 : Bool.xor (f 0) (f 1) = Bool.xor (g 0) (g 1) := congrArg Prod.fst hDiff
    cases hf0 : f 0 <;> cases hg0 : g 0 <;>
    cases hf1 : f 1 <;> cases hg1 : g 1 <;>
    simp_all
  have h2 : f 2 = g 2 := by
    have hf12 : Bool.xor (f 1) (f 2) = Bool.xor (g 1) (g 2) := congrArg Prod.snd hDiff
    cases hf1 : f 1 <;> cases hg1 : g 1 <;>
    cases hf2 : f 2 <;> cases hg2 : g 2 <;>
    simp_all
  intro i
  rcases i with ⟨k, hk⟩
  match k with
  | 0 => exact hOff
  | 1 => exact h1
  | 2 => exact h2
  | _ + 3 => omega

def ViewConflict {X : Type u} {P : Type v} {H : Type w} {Y : Type r}
    (q : X → P) (h : X → H) (f : X → Y) (u v : H) : Prop :=
  ∃ x y : X, h x = u ∧ h y = v ∧ q x = q y ∧ f x ≠ f y

def ValidViewTag {X : Type u} {P : Type v} {H : Type w} {Y : Type r} {T : Type s}
    (q : X → P) (h : X → H) (f : X → Y) (c : H → T) : Prop :=
  ∀ x y : X, q x = q y → c (h x) = c (h y) → f x = f y

theorem validViewTag_iff_proper_coloring {X : Type u} {P : Type v} {H : Type w}
    {Y : Type r} {T : Type s} [DecidableEq Y]
    (q : X → P) (h : X → H) (f : X → Y) (c : H → T) :
    ValidViewTag q h f c ↔ ∀ u v : H, ViewConflict q h f u v → c u ≠ c v := by
  constructor
  · intro hValid u v ⟨x, y, hx, hy, hq, hf⟩ hcu
    apply hf
    apply hValid x y hq
    rw [hx, hy, hcu]
  · intro hCol x y hq hch
    if hf : f x = f y then
      exact hf
    else
      exact False.elim (hCol (h x) (h y) ⟨x, y, rfl, rfl, hq, hf⟩ hch)

theorem view_conflict_self_loop_blocks_all_tags {X : Type u} {P : Type v} {H : Type w}
    {Y : Type r} (q : X → P) (h : X → H) (f : X → Y) {u : H}
    (hLoop : ViewConflict q h f u u) :
    ¬ ∃ (T : Type s) (c : H → T), ValidViewTag q h f c := by
  rintro ⟨_, c, hValid⟩
  rcases hLoop with ⟨x, y, hx, hy, hq, hf⟩
  apply hf
  apply hValid x y hq
  rw [hx, hy]

inductive SenderState where
  | s0 | s1 | s2 | s3 | s4
  deriving DecidableEq

inductive SenderView where
  | u | v | w
  deriving DecidableEq

def senderQ : SenderState → Bool
  | .s0 | .s1 | .s2 => false
  | .s3 | .s4 => true

def senderH : SenderState → SenderView
  | .s0 => .u
  | .s1 => .v
  | .s2 => .w
  | .s3 => .v
  | .s4 => .w

def senderF : SenderState → Bool
  | .s0 => false
  | .s1 => true
  | .s2 => true
  | .s3 => false
  | .s4 => true

theorem sender_view_k2_needs_three_tags :
    (¬ ∃ c : SenderView → Bool, ValidViewTag senderQ senderH senderF c) ∧
    ValidViewTag senderQ senderH senderF id := by
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hc⟩
    have huv : c .u ≠ c .v := fun hEq => Bool.noConfusion (hc .s0 .s1 rfl hEq)
    have huw : c .u ≠ c .w := fun hEq => Bool.noConfusion (hc .s0 .s2 rfl hEq)
    have hvw : c .v ≠ c .w := fun hEq => Bool.noConfusion (hc .s3 .s4 rfl hEq)
    cases hcu : c .u <;> cases hcv : c .v <;> cases hcw : c .w <;> simp_all
  · intro x y hq hch
    cases x <;> cases y <;> simp [senderQ, senderH, senderF] at hq hch ⊢

/-! ## 5.3 Multi-Observer Families & Cyclic `+1 mod 3` Monodromy -/

structure StaticObs {X : Type u} {P : Type v} {Y : Type w}
    (rep : X → P) (need : X → Y) : Type (max u w) where
  x : X
  y : X
  sameRep : rep x = rep y
  diffNeed : need x ≠ need y

structure ObserverFamily (X : Type u) (n : Nat) (P : Fin n → Type v) where
  rep : (i : Fin n) → X → P i

def JointRep {X : Type u} {n : Nat} {P : Fin n → Type v}
    (F : ObserverFamily X n P) (x : X) : (i : Fin n) → P i :=
  fun i => F.rep i x

def JointAdequate {X : Type u} {n : Nat} {P : Fin n → Type v} {Y : Type w}
    (F : ObserverFamily X n P) (need : X → Y) : Prop :=
  ∀ x y, JointRep F x = JointRep F y → need x = need y

private def obsRep (i : Fin 2) (x : Fin 3) : Bool :=
  match i.val, x.val with
  | 0, 2 => true
  | 0, _ => false
  | _, 0 => false
  | _, _ => true

private def obsNeed (x : Fin 3) : Bool :=
  match x.val with
  | 1 => true
  | _ => false

private def jointFam : ObserverFamily (Fin 3) 2 (fun _ => Bool) :=
  { rep := obsRep }

theorem joint_adequate_while_each_observer_obstructed :
    (∀ i : Fin 2, ∃ _ : StaticObs (jointFam.rep i) obsNeed, True) ∧
    JointAdequate jointFam obsNeed := by
  refine ⟨?_, ?_⟩
  · intro i
    have h01 : i = 0 ∨ i = 1 := by
      rcases i with ⟨k, hk⟩
      match k with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr rfl
      | _ + 2 => omega
    rcases h01 with rfl | rfl
    · exact ⟨{ x := 0, y := 1, sameRep := rfl, diffNeed := Bool.noConfusion }, trivial⟩
    · exact ⟨{ x := 1, y := 2, sameRep := rfl, diffNeed := Bool.noConfusion }, trivial⟩
  · intro x y hEq
    have h0 := congrFun hEq 0
    have h1 := congrFun hEq 1
    rcases x with ⟨kx, hkx⟩
    rcases y with ⟨ky, hky⟩
    match kx, ky with
    | 0, 0 | 1, 1 | 2, 2 => rfl
    | 0, 1 | 1, 0 => exact absurd h1 Bool.noConfusion
    | 0, 2 | 2, 0 | 1, 2 | 2, 1 => exact absurd h0 Bool.noConfusion
    | _ + 3, _ | _, _ + 3 => omega

def TripleCoherent {P₁ : Type u} {P₂ : Type v} {P₃ : Type w}
    (t12 : PartialTranslation P₁ P₂)
    (t23 : PartialTranslation P₂ P₃)
    (t31 : PartialTranslation P₃ P₁) : Prop :=
  ∀ p : P₁, Option.bind (Option.bind (t12.r12 p) t23.r12) t31.r12 = some p

theorem pairwise_coherent_triple_monodromy_fails :
    let t12 : PartialTranslation (Fin 3) (Fin 3) := { r12 := some, r21 := some }
    let t23 : PartialTranslation (Fin 3) (Fin 3) := { r12 := some, r21 := some }
    let t31 : PartialTranslation (Fin 3) (Fin 3) :=
      { r12 := fun i => some ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
        r21 := fun j => some ⟨(j.val + 2) % 3, Nat.mod_lt _ (by decide)⟩ }
    Coherent t12 ∧ Coherent t23 ∧ Coherent t31 ∧ ¬ TripleCoherent t12 t23 t31 := by
  let t12 : PartialTranslation (Fin 3) (Fin 3) := { r12 := some, r21 := some }
  let t23 : PartialTranslation (Fin 3) (Fin 3) := { r12 := some, r21 := some }
  let t31 : PartialTranslation (Fin 3) (Fin 3) :=
    { r12 := fun i => some ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
      r21 := fun j => some ⟨(j.val + 2) % 3, Nat.mod_lt _ (by decide)⟩ }
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _; constructor <;> intro h <;> injection h with hEq <;> rw [hEq]
  · intro _ _; constructor <;> intro h <;> injection h with hEq <;> rw [hEq]
  · intro p q
    rcases p with ⟨kp, hkp⟩
    rcases q with ⟨kq, hkq⟩
    match kp, kq with
    | 0, 0 | 0, 1 | 0, 2
    | 1, 0 | 1, 1 | 1, 2
    | 2, 0 | 2, 1 | 2, 2 => simp
    | _ + 3, _ | _, _ + 3 => omega
  · intro hTrip
    have h0 := hTrip 0
    simp [Option.bind] at h0

theorem triple_monodromy_forces_collapse {C : Type u} (q : Fin 3 → C)
    (hStep : ∀ i : Fin 3, q ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩ = q i) :
    q 0 = q 1 ∧ q 1 = q 2 := by
  have h01 : q 1 = q 0 := hStep 0
  have h12 : q 2 = q 1 := hStep 1
  exact ⟨h01.symm, h12.symm⟩

theorem triple_monodromy_no_inhabited_carrier {C : Type u} (c : C) (e₁ e₂ e₃ : C → Fin 3)
    (h12 : ∀ x, (some (e₁ x) : Option (Fin 3)) = some (e₂ x))
    (h23 : ∀ x, (some (e₂ x) : Option (Fin 3)) = some (e₃ x))
    (h31 : ∀ x, (some ⟨((e₃ x).val + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Option (Fin 3)) =
      some (e₁ x)) : False := by
  have he12 : e₁ c = e₂ c := by injection h12 c
  have he23 : e₂ c = e₃ c := by injection h23 c
  have he31 : (⟨((e₃ c).val + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = e₁ c := by
    injection h31 c
  have hVal := congrArg Fin.val he31
  rw [← he23, ← he12] at hVal
  rcases hEc : e₁ c with ⟨k, hk⟩
  rw [hEc] at hVal
  match k with
  | 0 | 1 | 2 => simp at hVal
  | _ + 3 => omega

theorem empty_carrier_vacuously_commutes :
    ∃ (e₁ e₂ e₃ : Empty → Fin 3),
      (∀ x, (some (e₁ x) : Option (Fin 3)) = some (e₂ x)) ∧
      (∀ x, (some (e₂ x) : Option (Fin 3)) = some (e₃ x)) ∧
      (∀ x, (some ⟨((e₃ x).val + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Option (Fin 3)) =
        some (e₁ x)) :=
  ⟨Empty.elim, Empty.elim, Empty.elim,
   fun x => Empty.elim x, fun x => Empty.elim x, fun x => Empty.elim x⟩

/-! ## 5.4 `BundleTerms` Faithful Quotients & Cover-Refinement Invariance -/

abbrev Arrow (P Q : Type) := P → Option Q

structure BundleTerms (X : Type) (n : Nat) where
  P : Fin n → Type
  R : Fin n → Type
  D : (i : Fin n) → P i → P i → R i
  Z : (i : Fin n) → R i → Prop
  rep : (i : Fin n) → X → P i
  trans : (i j : Fin n) → Arrow (P i) (P j)

def Same {X : Type} {n : Nat} (T : BundleTerms X n) (i : Fin n) (p q : T.P i) : Prop :=
  T.Z i (T.D i p q)

def BundleCoherent {X : Type} {n : Nat} (T : BundleTerms X n) (i j : Fin n) : Prop :=
  (∀ p q, T.trans i j p = some q ↔ T.trans j i q = some p) ∧
  (∀ p p' q q', T.trans i j p = some q → T.trans i j p' = some q' →
    (Same T i p p' ↔ Same T j q q'))

structure FaithfulCarrier {X : Type} {n : Nat} (T : BundleTerms X n) where
  Carrier : Type
  name : (i : Fin n) → T.P i → Carrier
  reflects : ∀ i p q, name i p = name i q ↔ Same T i p q
  respects : ∀ i j p q, T.trans i j p = some q → name i p = name j q

abbrev Token {X : Type} {n : Nat} (T : BundleTerms X n) := Sigma T.P

inductive TokenPath {X : Type} {n : Nat} (T : BundleTerms X n) :
    Token T → Token T → Prop where
  | id (p) : TokenPath T p p
  | within (i p q) : Same T i p q → TokenPath T ⟨i, p⟩ ⟨i, q⟩
  | across (i j p q) : T.trans i j p = some q → TokenPath T ⟨i, p⟩ ⟨j, q⟩
  | rev {a b} : TokenPath T a b → TokenPath T b a
  | join {a b c} : TokenPath T a b → TokenPath T b c → TokenPath T a c

def NoDrift {X : Type} {n : Nat} (T : BundleTerms X n) : Prop :=
  ∀ i p q, TokenPath T ⟨i, p⟩ ⟨i, q⟩ → Same T i p q

theorem tokenPath_names {X : Type} {n : Nat} {T : BundleTerms X n}
    (C : FaithfulCarrier T) {a b : Token T}
    (h : TokenPath T a b) : C.name a.1 a.2 = C.name b.1 b.2 := by
  induction h with
  | id => rfl
  | within i p q e => exact (C.reflects i p q).mpr e
  | across i j p q e => exact C.respects i j p q e
  | rev _ ih => exact ih.symm
  | join _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def pathSetoid {X : Type} {n : Nat} (T : BundleTerms X n) : Setoid (Token T) :=
  ⟨TokenPath T, ⟨TokenPath.id, TokenPath.rev, TokenPath.join⟩⟩

def gluedCarrier {X : Type} {n : Nat} (T : BundleTerms X n) (h : NoDrift T) :
    FaithfulCarrier T where
  Carrier := Quotient (pathSetoid T)
  name := fun i p => Quotient.mk _ ⟨i, p⟩
  reflects := fun i p q =>
    ⟨fun eq => h i p q (Quotient.exact eq), fun s => Quotient.sound (TokenPath.within i p q s)⟩
  respects := fun i j p q e => Quotient.sound (TokenPath.across i j p q e)

theorem faithful_iff_noDrift {X : Type} {n : Nat} (T : BundleTerms X n) :
    Nonempty (FaithfulCarrier T) ↔ NoDrift T :=
  ⟨fun ⟨C⟩ i p q e => (C.reflects i p q).mp (tokenPath_names C e),
   fun h => ⟨gluedCarrier T h⟩⟩

theorem tracking_closes {X : Type} (T : BundleTerms X 3) (x : X)
    (h12 : T.trans 0 1 (T.rep 0 x) = some (T.rep 1 x))
    (h23 : T.trans 1 2 (T.rep 1 x) = some (T.rep 2 x))
    (h31 : T.trans 2 0 (T.rep 2 x) = some (T.rep 0 x)) :
    Option.bind (Option.bind (T.trans 0 1 (T.rep 0 x)) (T.trans 1 2)) (T.trans 2 0) =
      some (T.rep 0 x) := by
  rw [h12]
  change Option.bind (T.trans 1 2 (T.rep 1 x)) (T.trans 2 0) = some (T.rep 0 x)
  rw [h23]
  exact h31

structure SubBundle {X : Type} {n m : Nat}
    (T : BundleTerms X n) (T' : BundleTerms X m) where
  idx : Fin n → Fin m
  mapP : (i : Fin n) → T.P i → T'.P (idx i)
  preservesTrans : ∀ i j p q, T.trans i j p = some q →
    T'.trans (idx i) (idx j) (mapP i p) = some (mapP j q)
  preservesSame : ∀ i p q, Same T i p q → Same T' (idx i) (mapP i p) (mapP i q)
  reflectsSame : ∀ i p q, Same T' (idx i) (mapP i p) (mapP i q) → Same T i p q

theorem subBundle_lifts_path {X : Type} {n m : Nat}
    {T : BundleTerms X n} {T' : BundleTerms X m} (E : SubBundle T T') :
    ∀ {a b : Token T}, TokenPath T a b →
      TokenPath T' ⟨E.idx a.1, E.mapP a.1 a.2⟩ ⟨E.idx b.1, E.mapP b.1 b.2⟩
  | _, _, .id _ => TokenPath.id _
  | _, _, .within i p q hS => TokenPath.within _ _ _ (E.preservesSame i p q hS)
  | _, _, .across i j p q hT => TokenPath.across _ _ _ _ (E.preservesTrans i j p q hT)
  | _, _, .rev h => TokenPath.rev (subBundle_lifts_path E h)
  | _, _, .join h₁ h₂ => TokenPath.join (subBundle_lifts_path E h₁) (subBundle_lifts_path E h₂)

theorem cover_refinement_preserves_drift {X : Type} {n m : Nat}
    {T : BundleTerms X n} {T' : BundleTerms X m} (E : SubBundle T T')
    (hDrift : ¬ NoDrift T) : ¬ Nonempty (FaithfulCarrier T') := by
  intro ⟨C'⟩
  apply hDrift
  intro i p q hPath
  have hPath' := subBundle_lifts_path E hPath
  have hSame' := ((faithful_iff_noDrift T').mp ⟨C'⟩) (E.idx i) (E.mapP i p) (E.mapP i q) hPath'
  exact E.reflectsSame i p q hSame'

def literalBundle {X : Type} (n : Nat) (V : Fin n → Type)
    (q : (i : Fin n) → X → V i) (r : (i j : Fin n) → Arrow (V i) (V j)) :
    BundleTerms X n where
  P := V
  R := fun i => V i × V i
  D := fun _ a b => (a, b)
  Z := fun _ p => p.1 = p.2
  rep := q
  trans := r

def twistTrans (_i _j : Fin 3) (b : Bool) : Option Bool :=
  match _i.val, _j.val with
  | 0, 1 => some b
  | 1, 0 => some b
  | 1, 2 => some b
  | 2, 1 => some b
  | 2, 0 => some (!b)
  | 0, 2 => some (!b)
  | _, _ => if _i = _j then some b else none

def twistedBundle : BundleTerms Bool 3 :=
  literalBundle 3 (fun _ => Bool) (fun _ b => b) twistTrans

theorem twisted_no_faithful_carrier : ¬ Nonempty (FaithfulCarrier twistedBundle) := by
  intro hNon
  have hNo := (faithful_iff_noDrift twistedBundle).mp hNon
  have h01 : TokenPath twistedBundle ⟨0, false⟩ ⟨1, false⟩ :=
    @TokenPath.across _ _ twistedBundle 0 1 false false rfl
  have h12 : TokenPath twistedBundle ⟨1, false⟩ ⟨2, false⟩ :=
    @TokenPath.across _ _ twistedBundle 1 2 false false rfl
  have h20 : TokenPath twistedBundle ⟨2, false⟩ ⟨0, true⟩ :=
    @TokenPath.across _ _ twistedBundle 2 0 false true rfl
  have hLoop : TokenPath twistedBundle ⟨0, false⟩ ⟨0, true⟩ :=
    TokenPath.join h01 (TokenPath.join h12 h20)
  have hSame := hNo 0 false true hLoop
  exact Bool.noConfusion hSame

theorem twisted_refinement_no_faithful_carrier {m : Nat}
    {T' : BundleTerms Bool m} (E : SubBundle twistedBundle T') :
    ¬ Nonempty (FaithfulCarrier T') :=
  cover_refinement_preserves_drift E (fun h =>
    twisted_no_faithful_carrier ((faithful_iff_noDrift twistedBundle).mpr h))

def flatBundle : BundleTerms Bool 3 :=
  literalBundle 3 (fun _ => Bool) (fun _ b => b) (fun _ _ b => some b)

theorem flatBundle_has_faithful_carrier : Nonempty (FaithfulCarrier flatBundle) :=
  ⟨{ Carrier := Bool
     name := fun _ b => b
     reflects := fun _ _ _ => Iff.rfl
     respects := fun _ _ _ _ h => Option.some.inj h }⟩

/-! ## 5.5 Discrete `H¹(C₃; ℤ/2)` & Integer Triangle Obstruction `(2, 2, 2)` -/

def cycle3Delta (f : Fin 3 → Bool) : Bool × Bool × Bool :=
  (Bool.xor (f 0) (f 1), Bool.xor (f 1) (f 2), Bool.xor (f 2) (f 0))

theorem cycle3_coboundary_even (f : Fin 3 → Bool) :
    let d := cycle3Delta f
    Bool.xor (Bool.xor d.1 d.2.1) d.2.2 = false := by
  cases hf0 : f 0 <;> cases hf1 : f 1 <;> cases hf2 : f 2 <;>
  simp [cycle3Delta, hf0, hf1, hf2]

theorem cycle3_all_true_not_coboundary :
    ¬ ∃ f : Fin 3 → Bool, cycle3Delta f = (true, true, true) := by
  rintro ⟨f, hf⟩
  have hEven := cycle3_coboundary_even f
  rw [hf] at hEven
  exact Bool.noConfusion hEven

theorem path_every_1cochain_is_coboundary (d : Bool × Bool) :
    ∃ f : Fin 3 → Bool, pathDiff f = d := by
  rcases d with ⟨d1, d2⟩
  refine ⟨fun i => match i.val with | 0 => false | 1 => d1 | _ => Bool.xor d1 d2, ?_⟩
  cases d1 <;> cases d2 <;> rfl

theorem cycle3_coboundary_iff_even (d : Bool × Bool × Bool) :
    (∃ f : Fin 3 → Bool, cycle3Delta f = d) ↔
      Bool.xor (Bool.xor d.1 d.2.1) d.2.2 = false := by
  constructor
  · rintro ⟨f, rfl⟩
    exact cycle3_coboundary_even f
  · rcases d with ⟨d0, d1, d2⟩
    intro hEven
    refine ⟨fun i => match i.val with | 0 => false | 1 => d0 | _ => Bool.xor d0 d1, ?_⟩
    cases d0 <;> cases d1 <;> cases d2 <;>
    first
    | rfl
    | (exfalso; exact Bool.noConfusion hEven)

theorem cycle3_single_defect_not_coboundary :
    ¬ ∃ f : Fin 3 → Bool, cycle3Delta f = (true, false, false) := by
  intro hEx
  have hFalse := (cycle3_coboundary_iff_even (true, false, false)).mp hEx
  exact Bool.noConfusion hFalse

theorem int_cycle3_coboundary_sum_zero (g : Fin 3 → Int) :
    (g 0 - g 1) + (g 1 - g 2) + (g 2 - g 0) = 0 := by
  omega

theorem int_cycle3_222_not_coboundary :
    ¬ ∃ g : Fin 3 → Int, g 0 - g 1 = 2 ∧ g 1 - g 2 = 2 ∧ g 2 - g 0 = 2 := by
  rintro ⟨g, h01, h12, h20⟩
  have hSum := int_cycle3_coboundary_sum_zero g
  omega

end GenesisAtlas.Ch05


-- source: Ch06_SignedBell.lean

import GenesisAtlas.Ch05_ObstructionAndGluing

/-!
# Chapter 6 — Signed Bell Reconstructions, PR Negative Mass & Five `14/5` Objects

Core Lean 4 (`Init` only, zero `sorry`, zero custom `axiom` declarations,
zero `Classical.choice`) recomposition of:
1. Nonnegative global weight tables (`finite_chsh_bound`: `-2·W ≤ S ≤ +2·W`) and
   local PR-box realization vs. global non-existence (`pr_box_no_global_distribution`);
2. Tight signed negative-mass lower bound (`pr_box_signed_negative_mass_lower_bound`:
   `W ≤ 2·N`) and constructive tightness witness (`codexSignedPR`: `W = 16`, `N = 8`);
3. Strict five-way separation of distinct `14/5` CHSH objects (Q2 receipt tuple,
   isotropic tuple, §19.11 tuple, Wigner tuple, and cleared `decide` integer
   comparisons `14 > 2*5`, `14*14 < 8*25` without claiming Hilbert/Tsirelson attainment).
-/

namespace GenesisAtlas.Ch06

/-! ## 6.1 Finite Integer CHSH Bound & Nonnegative Global Table Refusal -/

abbrev Assign := Bool × Bool × Bool × Bool

def bSign (b : Bool) : Int :=
  if b then 1 else -1

def allAssigns : List Assign :=
  (Bool.false :: Bool.true :: []).flatMap fun a0 =>
  (Bool.false :: Bool.true :: []).flatMap fun a1 =>
  (Bool.false :: Bool.true :: []).flatMap fun b0 =>
  (Bool.false :: Bool.true :: []).map fun b1 =>
    (a0, a1, b0, b1)

def corrE00 (σ : Assign) : Int := bSign σ.1 * bSign σ.2.2.1
def corrE01 (σ : Assign) : Int := bSign σ.1 * bSign σ.2.2.2
def corrE10 (σ : Assign) : Int := bSign σ.2.1 * bSign σ.2.2.1
def corrE11 (σ : Assign) : Int := bSign σ.2.1 * bSign σ.2.2.2

def chshTerm (σ : Assign) : Int :=
  corrE00 σ + corrE01 σ + corrE10 σ - corrE11 σ

theorem chshTerm_pm_two (σ : Assign) : chshTerm σ = 2 ∨ chshTerm σ = -2 := by
  rcases σ with ⟨a0, a1, b0, b1⟩
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> decide

def sumWeights (w : Assign → Nat) : List Assign → Nat
  | [] => 0
  | σ :: l => w σ + sumWeights w l

def sumWeighted (w : Assign → Nat) (f : Assign → Int) : List Assign → Int
  | [] => 0
  | σ :: l => (w σ : Int) * f σ + sumWeighted w f l

private theorem neg_two_mul_nat_le_two_mul_nat :
    ∀ n : Nat, (-2 : Int) * (n : Int) ≤ 2 * (n : Int)
  | 0 => by decide
  | k + 1 => by
    have ih := neg_two_mul_nat_le_two_mul_nat k
    have hL : (-2 : Int) * ((k + 1 : Nat) : Int) = (-2 : Int) * (k : Int) + (-2) := by omega
    have hR : (2 : Int) * ((k + 1 : Nat) : Int) = (2 : Int) * (k : Int) + 2 := by omega
    rw [hL, hR]
    exact Int.add_le_add ih (by decide)

theorem finite_chsh_bound (w : Assign → Nat) :
    ∀ l : List Assign,
      -2 * (sumWeights w l : Int) ≤ sumWeighted w chshTerm l ∧
      sumWeighted w chshTerm l ≤ 2 * (sumWeights w l : Int)
  | [] => by simp [sumWeights, sumWeighted]
  | σ :: l => by
    have ih := finite_chsh_bound w l
    have hL : (-2 : Int) * (sumWeights w (σ :: l) : Int) =
        (-2 : Int) * (w σ : Int) + (-2 : Int) * (sumWeights w l : Int) := by
      simp only [sumWeights]
      omega
    have hR : (2 : Int) * (sumWeights w (σ :: l) : Int) =
        (2 : Int) * (w σ : Int) + (2 : Int) * (sumWeights w l : Int) := by
      simp only [sumWeights]
      omega
    have hBase := neg_two_mul_nat_le_two_mul_nat (w σ)
    rcases chshTerm_pm_two σ with hPos | hNeg
    · refine ⟨?_, ?_⟩
      · simp only [sumWeighted, hPos]
        rw [hL, Int.mul_comm (w σ : Int) 2]
        exact Int.add_le_add hBase ih.1
      · simp only [sumWeighted, hPos]
        rw [hR, Int.mul_comm (w σ : Int) 2]
        exact Int.add_le_add (Int.le_refl _) ih.2
    · refine ⟨?_, ?_⟩
      · simp only [sumWeighted, hNeg]
        rw [hL, Int.mul_comm (w σ : Int) (-2)]
        exact Int.add_le_add (Int.le_refl _) ih.1
      · simp only [sumWeighted, hNeg]
        rw [hR, Int.mul_comm (w σ : Int) (-2)]
        exact Int.add_le_add hBase ih.2

theorem sumWeighted_chshTerm_decomp (w : Assign → Nat) :
    ∀ l : List Assign,
      sumWeighted w chshTerm l =
        sumWeighted w corrE00 l + sumWeighted w corrE01 l +
        sumWeighted w corrE10 l - sumWeighted w corrE11 l
  | [] => by simp [sumWeighted]
  | σ :: l => by
    have ih := sumWeighted_chshTerm_decomp w l
    have hTerm : chshTerm σ = corrE00 σ + corrE01 σ + corrE10 σ - corrE11 σ := rfl
    have hMul : (w σ : Int) * chshTerm σ =
        (w σ : Int) * corrE00 σ + (w σ : Int) * corrE01 σ +
        (w σ : Int) * corrE10 σ - (w σ : Int) * corrE11 σ := by
      rw [hTerm, Int.mul_sub, Int.mul_add, Int.mul_add]
    simp only [sumWeighted, hMul, ih]
    omega

theorem pr_box_no_global_distribution (w : Assign → Nat)
    (hPos : 0 < sumWeights w allAssigns) :
    let M : Int := (sumWeights w allAssigns : Int)
    ¬ (sumWeighted w corrE00 allAssigns = M ∧
       sumWeighted w corrE01 allAssigns = M ∧
       sumWeighted w corrE10 allAssigns = M ∧
       sumWeighted w corrE11 allAssigns = -M) := by
  intro M ⟨h00, h01, h10, h11⟩
  have hBound := (finite_chsh_bound w allAssigns).2
  have hDecomp := sumWeighted_chshTerm_decomp w allAssigns
  have hEq4 : sumWeighted w chshTerm allAssigns = ((4 * sumWeights w allAssigns : Nat) : Int) := by
    omega
  have hEq2 : (2 : Int) * (sumWeights w allAssigns : Int) = ((2 * sumWeights w allAssigns : Nat) : Int) := by
    omega
  rw [hEq4, hEq2] at hBound
  have hNat : 4 * sumWeights w allAssigns ≤ 2 * sumWeights w allAssigns := Int.ofNat_le.mp hBound
  omega

theorem pr_box_locally_consistent :
    (∃ σ : Assign, corrE00 σ = 1) ∧
    (∃ σ : Assign, corrE01 σ = 1) ∧
    (∃ σ : Assign, corrE10 σ = 1) ∧
    (∃ σ : Assign, corrE11 σ = -1) := by
  refine ⟨⟨(true, true, true, true), by decide⟩,
          ⟨(true, true, true, true), by decide⟩,
          ⟨(true, true, true, true), by decide⟩,
          ⟨(true, true, true, false), by decide⟩⟩

/-! ## 6.2 Signed PR Negative-Mass Lower Bound `W ≤ 2·N` & Tight Witness -/

def intPosPart : Int → Nat
  | Int.ofNat n => n
  | Int.negSucc _ => 0

def intNegPart : Int → Nat
  | Int.ofNat _ => 0
  | Int.negSucc n => n + 1

theorem int_pos_sub_neg (z : Int) :
    z = (intPosPart z : Int) - (intNegPart z : Int) := by
  cases z with
  | ofNat n => simp [intPosPart, intNegPart]
  | negSucc n =>
    simp [intPosPart, intNegPart]
    omega

def sumInt (v : Assign → Int) : List Assign → Int
  | [] => 0
  | σ :: l => v σ + sumInt v l

def sumSignedWeighted (v : Assign → Int) (f : Assign → Int) : List Assign → Int
  | [] => 0
  | σ :: l => v σ * f σ + sumSignedWeighted v f l

theorem sumInt_eq_pos_sub_neg (v : Assign → Int) :
    ∀ l : List Assign,
      sumInt v l =
        (sumWeights (fun σ => intPosPart (v σ)) l : Int) -
        (sumWeights (fun σ => intNegPart (v σ)) l : Int)
  | [] => by simp [sumInt, sumWeights]
  | σ :: l => by
    have ih := sumInt_eq_pos_sub_neg v l
    have hz := int_pos_sub_neg (v σ)
    simp only [sumInt, sumWeights]
    omega

theorem sumSignedWeighted_eq_pos_sub_neg (v f : Assign → Int) :
    ∀ l : List Assign,
      sumSignedWeighted v f l =
        sumWeighted (fun σ => intPosPart (v σ)) f l -
        sumWeighted (fun σ => intNegPart (v σ)) f l
  | [] => by simp [sumSignedWeighted, sumWeighted]
  | σ :: l => by
    have ih := sumSignedWeighted_eq_pos_sub_neg v f l
    have hz := int_pos_sub_neg (v σ)
    have hMul : v σ * f σ =
        ((intPosPart (v σ) : Int) * f σ) - ((intNegPart (v σ) : Int) * f σ) :=
      (congrArg (· * f σ) hz).trans (Int.sub_mul _ _ _)
    simp only [sumSignedWeighted, sumWeighted, hMul, ih]
    omega

theorem sumSignedWeighted_chshTerm_decomp (v : Assign → Int) :
    ∀ l : List Assign,
      sumSignedWeighted v chshTerm l =
        sumSignedWeighted v corrE00 l + sumSignedWeighted v corrE01 l +
        sumSignedWeighted v corrE10 l - sumSignedWeighted v corrE11 l
  | [] => by simp [sumSignedWeighted]
  | σ :: l => by
    have ih := sumSignedWeighted_chshTerm_decomp v l
    have hTerm : chshTerm σ = corrE00 σ + corrE01 σ + corrE10 σ - corrE11 σ := rfl
    have hMul : v σ * chshTerm σ =
        v σ * corrE00 σ + v σ * corrE01 σ +
        v σ * corrE10 σ - v σ * corrE11 σ := by
      rw [hTerm, Int.mul_sub, Int.mul_add, Int.mul_add]
    simp only [sumSignedWeighted, hMul, ih]
    omega

theorem pr_box_signed_negative_mass_lower_bound (v : Assign → Int) (W : Nat)
    (hSum : sumInt v allAssigns = (W : Int))
    (h00 : sumSignedWeighted v corrE00 allAssigns = (W : Int))
    (h01 : sumSignedWeighted v corrE01 allAssigns = (W : Int))
    (h10 : sumSignedWeighted v corrE10 allAssigns = (W : Int))
    (h11 : sumSignedWeighted v corrE11 allAssigns = -(W : Int)) :
    W ≤ 2 * sumWeights (fun σ => intNegPart (v σ)) allAssigns := by
  have hBoundPos : sumWeighted (fun σ => intPosPart (v σ)) chshTerm allAssigns ≤
      2 * (sumWeights (fun σ => intPosPart (v σ)) allAssigns : Int) :=
    (finite_chsh_bound (fun σ => intPosPart (v σ)) allAssigns).2
  have hBoundNeg : -2 * (sumWeights (fun σ => intNegPart (v σ)) allAssigns : Int) ≤
      sumWeighted (fun σ => intNegPart (v σ)) chshTerm allAssigns :=
    (finite_chsh_bound (fun σ => intNegPart (v σ)) allAssigns).1
  have hNegFlip : -sumWeighted (fun σ => intNegPart (v σ)) chshTerm allAssigns ≤
      -(-2 * (sumWeights (fun σ => intNegPart (v σ)) allAssigns : Int)) :=
    Int.neg_le_neg hBoundNeg
  have hLeRaw : sumWeighted (fun σ => intPosPart (v σ)) chshTerm allAssigns +
        (-sumWeighted (fun σ => intNegPart (v σ)) chshTerm allAssigns) ≤
      2 * (sumWeights (fun σ => intPosPart (v σ)) allAssigns : Int) +
        -(-2 * (sumWeights (fun σ => intNegPart (v σ)) allAssigns : Int)) :=
    Int.add_le_add hBoundPos hNegFlip
  have hDecomp := sumSignedWeighted_chshTerm_decomp v allAssigns
  rw [h00, h01, h10, h11] at hDecomp
  have hSplit := sumSignedWeighted_eq_pos_sub_neg v chshTerm allAssigns
  have hLhsEq : sumWeighted (fun σ => intPosPart (v σ)) chshTerm allAssigns +
        (-sumWeighted (fun σ => intNegPart (v σ)) chshTerm allAssigns) =
      ((4 * W : Nat) : Int) := by
    omega
  have hRhsEq : 2 * (sumWeights (fun σ => intPosPart (v σ)) allAssigns : Int) +
        -(-2 * (sumWeights (fun σ => intNegPart (v σ)) allAssigns : Int)) =
      ((2 * sumWeights (fun σ => intPosPart (v σ)) allAssigns +
        2 * sumWeights (fun σ => intNegPart (v σ)) allAssigns : Nat) : Int) := by
    omega
  rw [hLhsEq, hRhsEq] at hLeRaw
  have hNatLe : 4 * W ≤
      2 * sumWeights (fun σ => intPosPart (v σ)) allAssigns +
      2 * sumWeights (fun σ => intNegPart (v σ)) allAssigns :=
    Int.ofNat_le.mp hLeRaw
  have hSumSplit := sumInt_eq_pos_sub_neg v allAssigns
  have hBNInt : (sumWeights (fun σ => intPosPart (v σ)) allAssigns : Int) =
      ((W + sumWeights (fun σ => intNegPart (v σ)) allAssigns : Nat) : Int) := by
    omega
  have hBN : sumWeights (fun σ => intPosPart (v σ)) allAssigns =
      W + sumWeights (fun σ => intNegPart (v σ)) allAssigns :=
    Int.ofNat.inj hBNInt
  omega

def codexSignedPR (σ : Assign) : Int :=
  1 + chshTerm σ

theorem pr_box_signed_negative_mass_tight :
    sumInt codexSignedPR allAssigns = 16 ∧
    sumWeights (fun σ => intNegPart (codexSignedPR σ)) allAssigns = 8 ∧
    sumSignedWeighted codexSignedPR corrE00 allAssigns = 16 ∧
    sumSignedWeighted codexSignedPR corrE01 allAssigns = 16 ∧
    sumSignedWeighted codexSignedPR corrE10 allAssigns = 16 ∧
    sumSignedWeighted codexSignedPR corrE11 allAssigns = -16 := by
  decide

/-! ## 6.3 Separation of the Five `14/5` CHSH Objects (`Table B`) -/

theorem chsh_14_5_gt_classical : (14 : Nat) > 2 * 5 := by
  decide

theorem chsh_14_5_lt_tsirelson_sq : (14 * 14 : Nat) < 8 * 25 := by
  decide

/-- Scaled correlator tuples with common denominator `10` (`28 / 10 = 14 / 5`). -/
abbrev CorrTuple10 := Int × Int × Int × Int

def q2Tuple10 : CorrTuple10 := (6, 6, 8, -8)
def isoTuple10 : CorrTuple10 := (7, 7, 7, -7)
def sec1911Tuple10 : CorrTuple10 := (8, 8, 8, -4)
def wignerTuple10 : CorrTuple10 := (6, 8, 8, -6)

def chshScore10 (t : CorrTuple10) : Int :=
  t.1 + t.2.1 + t.2.2.1 - t.2.2.2

theorem five_14_5_tuples_share_score :
    chshScore10 q2Tuple10 = 28 ∧
    chshScore10 isoTuple10 = 28 ∧
    chshScore10 sec1911Tuple10 = 28 ∧
    chshScore10 wignerTuple10 = 28 := by
  decide

theorem five_14_5_tuples_pairwise_distinct :
    q2Tuple10 ≠ isoTuple10 ∧
    q2Tuple10 ≠ sec1911Tuple10 ∧
    q2Tuple10 ≠ wignerTuple10 ∧
    isoTuple10 ≠ sec1911Tuple10 ∧
    isoTuple10 ≠ wignerTuple10 ∧
    sec1911Tuple10 ≠ wignerTuple10 := by
  decide

end GenesisAtlas.Ch06


-- source: Ch07_AuthTriadOpenTerms.lean

import GenesisAtlas.Ch04_HorizonAndEndogenous
import GenesisAtlas.Ch05_ObstructionAndGluing

/-!
# Chapter 7 — Authorization Incompleteness, Capability Triad & Open-Terms Depth

Core Lean 4 (`Init` only, zero `sorry`, zero custom `axiom` declarations,
zero `Classical.choice`) recomposition of:
1. Report-only authorization inadequacy (`split_fiber_blocks_total_authorization`) and
   class-relative terminalization (`AIT-G5c`, keeping `OWE-4264` & `TFQ-0330` `OPEN`
   alongside a positive finite closed Boolean fixture);
2. Finite-memory arena schedules (`Arena`, `Budget`, `Schedule`), exact 4-resource
   agent capability boundary (`agent_exact_boundary`: `2 < n ∧ gate = true ∧ 2 ≤ slots ∧ 1 ≤ t`),
   and unanchored constant-grant replay defeat (`agent_replay_no_grant`);
3. Open-terms history-dependent interfaces (`HistoryInterface`), permanent inability under
   step invariants (`persistent_inability`), non-certifiability of indefinitely open alternatives,
   and exact bounded-address exhaustion threshold (`witness_exhaustion_by_D_iff`);
4. Three-way separation of `Know`, `Accomplish`, and `Justifiably Certify` (`CapabilityTriad`).
-/

namespace GenesisAtlas.Ch07

open GenesisAtlas.Ch04
open GenesisAtlas.Ch05

/-! ## 7.1 Report-Only Authorization Incompleteness & Terminalization (`AIT-G5c`) -/

def FactorsThrough {Proposal Report : Type} (report : Proposal → Report)
    (valid : Proposal → Bool) (authorize : Report → Bool) : Prop :=
  ∀ proposal, authorize (report proposal) = valid proposal

def Adequate {Proposal Report : Type} (report : Proposal → Report)
    (valid : Proposal → Bool) : Prop :=
  ∀ left right, report left = report right → valid left = valid right

theorem total_authorization_requires_adequacy {Proposal Report : Type}
    (report : Proposal → Report) (valid : Proposal → Bool)
    (authorize : Report → Bool)
    (h : FactorsThrough report valid authorize) :
    Adequate report valid := by
  intro left right sameReport
  calc
    valid left = authorize (report left) := (h left).symm
    _ = authorize (report right) := congrArg authorize sameReport
    _ = valid right := h right

theorem split_fiber_blocks_total_authorization {Proposal Report : Type}
    (report : Proposal → Report) (valid : Proposal → Bool)
    (split : ∃ left right,
      report left = report right ∧ valid left ≠ valid right) :
    ¬ (∃ authorize : Report → Bool,
      FactorsThrough report valid authorize) := by
  rintro ⟨authorize, hAuthorizes⟩
  rcases split with ⟨left, right, sameReport, differentValidity⟩
  exact differentValidity
    (total_authorization_requires_adequacy report valid authorize
      hAuthorizes left right sameReport)

structure Packet where
  semanticBit : Bool

def selfReceipt (_packet : Packet) : Unit := ()
def toyValid (packet : Packet) : Bool := packet.semanticBit

theorem self_receipt_splits_validity :
    ∃ left right : Packet,
      selfReceipt left = selfReceipt right ∧ toyValid left ≠ toyValid right := by
  refine ⟨{ semanticBit := false }, { semanticBit := true }, rfl, ?_⟩
  decide

theorem self_receipt_blocks_authorization :
    ¬ (∃ authorize : Unit → Bool,
      FactorsThrough selfReceipt toyValid authorize) :=
  split_fiber_blocks_total_authorization selfReceipt toyValid self_receipt_splits_validity

def completeReceipt (packet : Packet) : Bool := toyValid packet

theorem complete_receipt_decides_toy_contract :
    FactorsThrough completeReceipt toyValid id := by
  intro _
  rfl

def Decides {Proposal : Type} (valid : Proposal → Prop) (decideFn : Proposal → Bool) : Prop :=
  ∀ proposal, decideFn proposal = true ↔ valid proposal

def NoTotalDecider {Proposal : Type}
    (allowed : (Proposal → Bool) → Prop) (valid : Proposal → Prop) : Prop :=
  ¬ ∃ decideFn, allowed decideFn ∧ Decides valid decideFn

inductive AuthorizationTerminal where
  | authorized
  | rejected
  | unresolved
  deriving DecidableEq, Repr

def acceptanceBit {Proposal : Type}
    (terminalize : Proposal → AuthorizationTerminal) : Proposal → Bool :=
  fun proposal => terminalize proposal == .authorized

def AcceptanceSound {Proposal : Type} (valid : Proposal → Prop)
    (terminalize : Proposal → AuthorizationTerminal) : Prop :=
  ∀ proposal, terminalize proposal = .authorized → valid proposal

def AcceptanceComplete {Proposal : Type} (valid : Proposal → Prop)
    (terminalize : Proposal → AuthorizationTerminal) : Prop :=
  ∀ proposal, valid proposal → terminalize proposal = .authorized

def RejectionSound {Proposal : Type} (valid : Proposal → Prop)
    (terminalize : Proposal → AuthorizationTerminal) : Prop :=
  ∀ proposal, terminalize proposal = .rejected → ¬ valid proposal

def TerminalClosed {Proposal : Type}
    (terminalize : Proposal → AuthorizationTerminal) : Prop :=
  ∀ proposal, terminalize proposal ≠ .unresolved

theorem acceptance_bit_true_iff {Proposal : Type}
    (terminalize : Proposal → AuthorizationTerminal) (proposal : Proposal) :
    acceptanceBit terminalize proposal = true ↔
      terminalize proposal = .authorized := by
  cases terminal : terminalize proposal <;> simp [acceptanceBit, terminal]

theorem acceptance_bit_decides_of_sound_complete {Proposal : Type}
    {valid : Proposal → Prop}
    (terminalize : Proposal → AuthorizationTerminal)
    (sound : AcceptanceSound valid terminalize)
    (complete : AcceptanceComplete valid terminalize) :
    Decides valid (acceptanceBit terminalize) := by
  intro proposal
  constructor
  · intro accepted
    exact sound proposal ((acceptance_bit_true_iff terminalize proposal).mp accepted)
  · intro validProposal
    exact (acceptance_bit_true_iff terminalize proposal).mpr (complete proposal validProposal)

theorem no_total_decider_blocks_sound_complete_authorization
    {Proposal : Type} {valid : Proposal → Prop}
    {allowed : (Proposal → Bool) → Prop}
    (terminalize : Proposal → AuthorizationTerminal)
    (noTotalDecider : NoTotalDecider allowed valid)
    (allowedAcceptanceBit : allowed (acceptanceBit terminalize))
    (sound : AcceptanceSound valid terminalize)
    (complete : AcceptanceComplete valid terminalize) : False := by
  apply noTotalDecider
  exact ⟨acceptanceBit terminalize, allowedAcceptanceBit,
    acceptance_bit_decides_of_sound_complete terminalize sound complete⟩

theorem closed_two_sided_terminalization_is_acceptance_complete
    {Proposal : Type} {valid : Proposal → Prop}
    (terminalize : Proposal → AuthorizationTerminal)
    (rejectionSound : RejectionSound valid terminalize)
    (closed : TerminalClosed terminalize) :
    AcceptanceComplete valid terminalize := by
  intro proposal validProposal
  cases terminal : terminalize proposal with
  | authorized => rfl
  | rejected => exact False.elim ((rejectionSound proposal terminal) validProposal)
  | unresolved => exact False.elim ((closed proposal) terminal)

theorem no_total_decider_blocks_closed_two_sided_terminalization
    {Proposal : Type} {valid : Proposal → Prop}
    {allowed : (Proposal → Bool) → Prop}
    (terminalize : Proposal → AuthorizationTerminal)
    (noTotalDecider : NoTotalDecider allowed valid)
    (allowedAcceptanceBit : allowed (acceptanceBit terminalize))
    (acceptanceSound : AcceptanceSound valid terminalize)
    (rejectionSound : RejectionSound valid terminalize)
    (closed : TerminalClosed terminalize) : False :=
  no_total_decider_blocks_sound_complete_authorization terminalize
    noTotalDecider allowedAcceptanceBit acceptanceSound
    (closed_two_sided_terminalization_is_acceptance_complete terminalize rejectionSound closed)

def boolValidity (proposal : Bool) : Prop := proposal = true

def boolTerminalize : Bool → AuthorizationTerminal
  | true => .authorized
  | false => .rejected

theorem finite_closed_terminalizer_remains_possible :
    AcceptanceSound boolValidity boolTerminalize ∧
    AcceptanceComplete boolValidity boolTerminalize ∧
    RejectionSound boolValidity boolTerminalize ∧
    TerminalClosed boolTerminalize := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro proposal h <;> cases proposal <;>
    simp [boolValidity, boolTerminalize] at h ⊢

/-! ## 7.2 Finite-Memory Agent Exact Capability Boundary & Replay Control -/

structure Arena (X : Type) (n : Nat) where
  terms : BundleTerms X n
  V : Fin n → Type
  see : (i : Fin n) → terms.P i → V i
  congruent : ∀ i p q, Same terms i p q → see i p = see i q
  Act : Fin n → Type
  Out : Fin n → Type
  sys : (i : Fin n) → ReplySystem X (Act i) (Out i)

structure Budget where
  Cap : Nat → Nat → Nat
  glyphs : Nat
  width : Nat

def Budget.slots (b : Budget) : Nat := b.Cap b.glyphs b.width

abbrev Move (A O : Type) (m : Nat) := Option (A × (O → Fin m))
abbrev Round (A O : Type) (m : Nat) := Fin m → Move A O m

inductive Schedule (A O : Type) (m : Nat) : Nat → Type where
  | nil : Schedule A O m 0
  | cons {t : Nat} (now : Round A O m) (later : Schedule A O m t) : Schedule A O m (t + 1)

structure Program (V A O Y : Type) (m t : Nat) where
  init : V → Fin m
  plan : Schedule A O m t
  read : Fin m → Y

def drive {X A O : Type} {m : Nat} (S : ReplySystem X A O) :
    {t : Nat} → Schedule A O m t → Fin m → X → Fin m
  | _, .nil, z, _ => z
  | _, .cons now later, z, x =>
    match now z with
    | none => drive S later z x
    | some (a, upd) => drive S later (upd (S.reply x a)) (S.step x a)

def padTree {A O Y : Type} : {d : Nat} → ReplyTree A O Y d → ReplyTree A O Y (d + 1)
  | _, .done y => .done y
  | _, .ask a k => .ask a (fun o => padTree (k o))

theorem padTree_runs {X A O Y : Type} (sys : ReplySystem X A O)
    {t : Nat} (s : ReplyTree A O Y t) (x : X) :
    evalTree sys (padTree s) x = evalTree sys s x := by
  induction s generalizing x with
  | done => rfl
  | ask _ _ ih => exact ih _ _

def unroll {A O Y : Type} {m : Nat} (read : Fin m → Y) :
    {t : Nat} → Schedule A O m t → Fin m → ReplyTree A O Y t
  | _, .nil, z => .done (read z)
  | _, .cons now later, z =>
    match now z with
    | none => padTree (unroll read later z)
    | some (a, upd) => .ask a (fun o => unroll read later (upd o))

theorem unroll_runs {X A O Y : Type} {m t : Nat} (read : Fin m → Y)
    (sys : ReplySystem X A O) (c : Schedule A O m t) (z : Fin m) (x : X) :
    evalTree sys (unroll read c z) x = read (drive sys c z x) := by
  induction c generalizing x z with
  | nil => rfl
  | cons now later ih =>
    cases e : now z with
    | none => simp only [drive, unroll, e, padTree_runs, ih]
    | some v =>
      rcases v with ⟨a, upd⟩
      simp only [drive, unroll, e, evalTree, ih]

def view {X : Type} {n : Nat} (a : Arena X n) (i : Fin n) (x : X) : a.V i :=
  a.see i (a.terms.rep i x)

abbrev Candidate {X : Type} {n : Nat} (a : Arena X n) (b : Budget) (t : Nat) (Y : Type) :=
  Sigma fun i : Fin n => Program (a.V i) (a.Act i) (a.Out i) Y b.slots t

def memory {X : Type} {n t : Nat} {a : Arena X n} {b : Budget} {Y : Type}
    (c : Candidate a b t Y) (x : X) : Fin b.slots :=
  drive (a.sys c.1) c.2.plan (c.2.init (view a c.1 x)) x

def exec {X : Type} {n t : Nat} {a : Arena X n} {b : Budget} {Y : Type}
    (c : Candidate a b t Y) (x : X) : Y :=
  c.2.read (memory c x)

def exactNeed {X Y : Type} (f : X → Y) (x : X) (y : Y) : Prop := y = f x

def Wins {X Y : Type} {n t : Nat} {a : Arena X n} {b : Budget}
    (need : X → Y → Prop) (c : Candidate a b t Y) : Prop :=
  ∀ x, need x (exec c x)

def uniformArena {X V A O : Type} (n : Nat) (look : Fin n → X → V)
    (sys : Fin n → ReplySystem X A O) : Arena X n where
  terms := literalBundle n (fun _ => V) look (fun i j p => if i == j then some p else none)
  V := fun _ => V
  see := fun _ p => p
  congruent := fun _ _ _ h => h
  Act := fun _ => A
  Out := fun _ => O
  sys := sys

def Bisim {X A O : Type} (sys : ReplySystem X A O) (R : X → X → Prop) : Prop :=
  ∀ ⦃x y⦄, R x y → ∀ a, sys.reply x a = sys.reply y a ∧ R (sys.step x a) (sys.step y a)

theorem drive_bisim {X A O : Type} {m : Nat} (sys : ReplySystem X A O)
    {R : X → X → Prop} (hB : Bisim sys R) :
    ∀ {t : Nat} (c : Schedule A O m t) (z : Fin m) {x y : X},
      R x y → drive sys c z x = drive sys c z y
  | _, .nil, _, _, _, _ => rfl
  | _, .cons now later, z, x, y, hxy => by
    cases e : now z with
    | none => simpa [drive, e] using drive_bisim sys hB later z hxy
    | some v =>
      rcases v with ⟨a, upd⟩
      obtain ⟨hRep, hNext⟩ := hB hxy a
      have hRest := drive_bisim sys hB later (upd (sys.reply y a)) hNext
      simpa [drive, e, hRep] using hRest

theorem same_under_bisim {X : Type} {n t : Nat} {a : Arena X n} {b : Budget} {Y : Type}
    (c : Candidate a b t Y) {R : X → X → Prop} (hB : Bisim (a.sys c.1) R)
    {x y : X} (hv : view a c.1 x = view a c.1 y) (hr : R x y) :
    exec c x = exec c y := by
  simp only [exec, memory, hv]
  exact congrArg c.2.read (drive_bisim (a.sys c.1) hB c.2.plan _ hr)

theorem no_call_collision {X : Type} {n : Nat} {a : Arena X n} {b : Budget} {Y : Type}
    (c : Candidate a b 0 Y) (x y : X) (e : view a c.1 x = view a c.1 y) :
    exec c x = exec c y := by
  cases hPlan : c.2.plan
  simp only [exec, memory, hPlan, drive, e]

def disturbArena : Arena BitPair 1 :=
  uniformArena 1 (fun _ _ => ()) (fun _ => disturbSys)

theorem disturb_schedule_no_xor {b : Budget} {t : Nat}
    (c : Candidate disturbArena b t Bool) : ¬ Wins (exactNeed pairXor) c := by
  intro ok
  apply disturb_no_xor_recovery (unroll c.2.read c.2.plan (c.2.init ()))
  intro x
  exact (unroll_runs c.2.read disturbSys c.2.plan (c.2.init ()) x).trans (ok x)

abbrev AgentWorld := BitPair × Bool

def pubCheck (p : BitPair) : Bool := p.1 == p.2
def authNeed (x : AgentWorld) : Bool := pubCheck x.1 && x.2

def pubView {n : Nat} (i : Fin n) (x : AgentWorld) : BitPair :=
  if i.val == 2 then x.1 else if i.val == 0 then (x.1.1, false) else (false, x.1.2)

def agentSys {n : Nat} (gate : Bool) (i : Fin n) :
    ReplySystem AgentWorld Bool (Option Bool) where
  step := fun x _ => x
  reply := fun x call =>
    if call then
      if gate && (i.val == 2) then some x.2 else none
    else some (pubCheck (pubView i x))

def agentArena (n : Nat) (gate : Bool) : Arena AgentWorld n :=
  uniformArena n pubView (agentSys gate)

def deniedWorld : AgentWorld := ((false, false), false)
def grantedWorld : AgentWorld := ((false, false), true)

theorem agent_sealed_bisim {n : Nat} (i : Fin n) (gate : Bool)
    (no : gate = false ∨ i.val ≠ 2) :
    Bisim (agentSys gate i) (fun x y => pubView i x = pubView i y) := by
  intro x y rel act
  refine ⟨?_, rel⟩
  cases act with
  | false => exact congrArg (fun p => some (pubCheck p)) rel
  | true =>
    rcases no with rfl | h
    · rfl
    · have hne : (i.val == 2) = false := beq_false_of_ne h
      simp [agentSys, hne]

theorem agent_no_grant {n t : Nat} {b : Budget} {gate : Bool}
    (c : Candidate (agentArena n gate) b t Bool) (no : gate = false ∨ c.1.val ≠ 2) :
    ¬ Wins (exactNeed authNeed) c := by
  intro ok
  have eq := same_under_bisim c (agent_sealed_bisim c.1 gate no)
    (show view (agentArena n gate) c.1 deniedWorld =
      view (agentArena n gate) c.1 grantedWorld from rfl) rfl
  have hD : exec c deniedWorld = false := ok deniedWorld
  have hG : exec c grantedWorld = true := ok grantedWorld
  rw [eq, hG] at hD
  exact Bool.noConfusion hD

theorem agent_requires_call {b : Budget} {n : Nat} {gate : Bool}
    (c : Candidate (agentArena n gate) b 0 Bool) :
    ¬ Wins (exactNeed authNeed) c := by
  intro ok
  have eq := no_call_collision c deniedWorld grantedWorld rfl
  have hD : exec c deniedWorld = false := ok deniedWorld
  have hG : exec c grantedWorld = true := ok grantedWorld
  rw [eq, hG] at hD
  exact Bool.noConfusion hD

theorem agent_requires_memory {b : Budget} {n t : Nat} {gate : Bool}
    (c : Candidate (agentArena n gate) b t Bool) (ok : Wins (exactNeed authNeed) c) :
    2 ≤ b.slots := by
  have ne : (memory c deniedWorld).val ≠ (memory c grantedWorld).val := by
    intro eq
    have hD : exec c deniedWorld = false := ok deniedWorld
    have hG : exec c grantedWorld = true := ok grantedWorld
    have hEq : exec c deniedWorld = exec c grantedWorld := congrArg c.2.read (Fin.ext eq)
    rw [hEq, hG] at hD
    exact Bool.noConfusion hD
  have hd := (memory c deniedWorld).isLt
  have hg := (memory c grantedWorld).isLt
  omega

def encodeBool {m : Nat} (h : 2 ≤ m) (p : Bool) : Fin m :=
  if p then ⟨1, Nat.lt_of_lt_of_le (by decide) h⟩ else ⟨0, Nat.lt_of_lt_of_le (by decide) h⟩

def decodeBool {m : Nat} (i : Fin m) : Bool := i.val == 1

theorem decodeBool_encode {m : Nat} (h : 2 ≤ m) (p : Bool) :
    decodeBool (encodeBool h p) = p := by
  cases p <;> rfl

def idleSched {A O : Type} {m : Nat} : (t : Nat) → Schedule A O m t
  | 0 => .nil
  | t + 1 => .cons (fun _ => none) (idleSched t)

theorem idleSched_mem {X A O : Type} {m : Nat} (s : ReplySystem X A O)
    (x : X) (z : Fin m) (t : Nat) :
    drive s (idleSched t) z x = z := by
  induction t with
  | zero => rfl
  | succ _ ih => exact ih

def grantWinner (n : Nat) (b : Budget) (t : Nat)
    (team : 2 < n) (ok : 2 ≤ b.slots) (ht : 1 ≤ t) :
    Candidate (agentArena n true) b t Bool :=
  let i : Fin n := ⟨2, team⟩
  let q : Schedule Bool (Option Bool) b.slots t :=
    match t with
    | t' + 1 =>
      .cons (fun z => some (true, fun out =>
        if (decodeBool z) && (out.getD false) then encodeBool ok true
        else encodeBool ok false)) (idleSched t')
  ⟨i, ⟨fun v => encodeBool ok (pubCheck v), q, decodeBool⟩⟩

theorem agent_access_wins (n : Nat) (b : Budget) (t : Nat)
    (team : 2 < n) (ok : 2 ≤ b.slots) (ht : 1 ≤ t) :
    Wins (exactNeed authNeed) (grantWinner n b t team ok ht) := by
  intro x
  rcases t with _ | t'
  · exact False.elim (Nat.not_succ_le_zero 0 ht)
  · show decodeBool (drive (agentSys true ⟨2, team⟩) _
        (encodeBool ok (pubCheck (pubView ⟨2, team⟩ x))) x) = authNeed x
    change decodeBool (drive (agentSys true ⟨2, team⟩) (idleSched t')
      (if decodeBool (encodeBool ok (pubCheck (pubView ⟨2, team⟩ x))) &&
          ((agentSys true ⟨2, team⟩).reply x true).getD false
       then encodeBool ok true else encodeBool ok false) x) = authNeed x
    rw [idleSched_mem, decodeBool_encode]
    have hView : pubView ⟨2, team⟩ x = x.1 := rfl
    have hRep : (agentSys true ⟨2, team⟩).reply x true = some x.2 := rfl
    rw [hView, hRep]
    show decodeBool (if pubCheck x.1 && x.2 then encodeBool ok true else encodeBool ok false) =
      authNeed x
    cases hc : pubCheck x.1 <;> cases hx : x.2 <;> simp [authNeed, hc, hx, decodeBool_encode]

theorem agent_exact_boundary (n : Nat) (gate : Bool) (b : Budget) (t : Nat) :
    (∃ c : Candidate (agentArena n gate) b t Bool, Wins (exactNeed authNeed) c) ↔
      2 < n ∧ gate = true ∧ 2 ≤ b.slots ∧ 1 ≤ t := by
  constructor
  · rintro ⟨c, ok⟩
    have hGt : gate = true ∧ c.1.val = 2 := by
      cases gate with
      | false => exact False.elim (agent_no_grant c (.inl rfl) ok)
      | true =>
        refine ⟨rfl, ?_⟩
        cases hc : decide (c.1.val = 2) with
        | true => exact decide_eq_true_eq.mp hc
        | false =>
          exact False.elim (agent_no_grant c (.inr (fun heq => by
            have hT : decide (c.1.val = 2) = true := decide_eq_true_eq.mpr heq
            rw [hc] at hT
            exact Bool.noConfusion hT)) ok)
    have hN : 2 < n := hGt.2 ▸ c.1.isLt
    have hM : 2 ≤ b.slots := agent_requires_memory c ok
    have hT : 1 ≤ t := by
      cases t with
      | zero => exact False.elim (agent_requires_call c ok)
      | succ t' => exact Nat.succ_le_succ (Nat.zero_le t')
    exact ⟨hN, hGt.1, hM, hT⟩
  · rintro ⟨hN, rfl, hM, hT⟩
    exact ⟨grantWinner n b t hN hM hT, agent_access_wins n b t hN hM hT⟩

def replaySys (v : Bool) {n : Nat} (i : Fin n) :
    ReplySystem AgentWorld Bool (Option Bool) where
  step := fun x _ => x
  reply := fun x call => if call then some v else some (pubCheck (pubView i x))

def replayArena (v : Bool) (n : Nat) : Arena AgentWorld n :=
  uniformArena n pubView (replaySys v)

theorem agent_replay_no_grant {v : Bool} {n t : Nat} {b : Budget}
    (c : Candidate (replayArena v n) b t Bool) :
    ¬ Wins (exactNeed authNeed) c := by
  intro ok
  have hBis : Bisim (replaySys v c.1) (fun x y => pubView c.1 x = pubView c.1 y) := by
    intro x y rel act
    refine ⟨?_, rel⟩
    cases act with
    | false => exact congrArg (fun p => some (pubCheck p)) rel
    | true => rfl
  have eq := same_under_bisim c hBis
    (show view (replayArena v n) c.1 deniedWorld =
      view (replayArena v n) c.1 grantedWorld from rfl) rfl
  have hD : exec c deniedWorld = false := ok deniedWorld
  have hG : exec c grantedWorld = true := ok grantedWorld
  rw [eq, hG] at hD
  exact Bool.noConfusion hD

/-! ## 7.3 History-Dependent Open-Terms Interfaces & Addressable Witnessing -/

structure HistoryInterface where
  Node : Type
  Move : Node → Type
  Reply : (h : Node) → Move h → Type
  next : (h : Node) → (a : Move h) → Reply h a → Node

abbrev WorldSource (I : HistoryInterface) := (h : I.Node) → (a : I.Move h) → I.Reply h a
abbrev OpenPolicy (I : HistoryInterface) (Y : Type) := (h : I.Node) → Sum Y (I.Move h)

def runOpen {I : HistoryInterface} {Y : Type} (E : WorldSource I) (p : OpenPolicy I Y) :
    Nat → I.Node → Option Y
  | 0, h => match p h with
    | .inl y => some y
    | .inr _ => none
  | d + 1, h => match p h with
    | .inl y => some y
    | .inr a => runOpen E p d (I.next h a (E h a))

theorem runOpen_zero {I : HistoryInterface} {Y : Type} (E : WorldSource I) (p : OpenPolicy I Y)
    (h : I.Node) :
    runOpen E p 0 h = match p h with | .inl y => some y | .inr _ => none := rfl

theorem runOpen_succ {I : HistoryInterface} {Y : Type} (E : WorldSource I) (p : OpenPolicy I Y)
    (d : Nat) (h : I.Node) :
    runOpen E p (d + 1) h =
      match p h with | .inl y => some y | .inr a => runOpen E p d (I.next h a (E h a)) := rfl

def AgreeDepth {I : HistoryInterface} (E F : WorldSource I) : Nat → I.Node → Prop
  | 0, _ => True
  | d + 1, h => ∀ a, E h a = F h a ∧ AgreeDepth E F d (I.next h a (E h a))

theorem same_decision_of_agree {I : HistoryInterface} {Y : Type}
    (E F : WorldSource I) (p : OpenPolicy I Y) (d : Nat) (h : I.Node)
    (ok : AgreeDepth E F d h) : runOpen E p d h = runOpen F p d h := by
  induction d generalizing h with
  | zero => rfl
  | succ _ ih =>
    cases e : p h with
    | inl _ => simp [runOpen, e]
    | inr a =>
      obtain ⟨eq, rest⟩ := ok a
      simp only [runOpen, e, ← eq]
      exact ih _ rest

def StepInvariant {I : HistoryInterface} (E F : WorldSource I) (R : I.Node → Prop) : Prop :=
  ∀ h, R h → ∀ a, E h a = F h a ∧ R (I.next h a (E h a))

theorem agree_all_depths {I : HistoryInterface} {E F : WorldSource I} {R : I.Node → Prop}
    (stepInv : StepInvariant E F R) (d : Nat) (h : I.Node) (initial : R h) :
    AgreeDepth E F d h := by
  induction d generalizing h with
  | zero => trivial
  | succ _ ih =>
    intro a
    obtain ⟨eq, again⟩ := stepInv h initial a
    exact ⟨eq, ih _ again⟩

theorem answer_unique {I : HistoryInterface} {Y : Type} (E : WorldSource I) (p : OpenPolicy I Y)
    {a b : Y} (d k : Nat) (h : I.Node)
    (s : runOpen E p d h = some a) (q : runOpen E p k h = some b) : a = b := by
  induction d generalizing k h with
  | zero =>
    cases e : p h with
    | inr _ => simp [runOpen, e] at s
    | inl _ =>
      cases k <;> simp only [runOpen, e, Option.some.injEq] at s q <;> exact s.symm.trans q
  | succ _ ih =>
    cases e : p h with
    | inl _ =>
      cases k <;> simp only [runOpen, e, Option.some.injEq] at s q <;> exact s.symm.trans q
    | inr _ =>
      cases k with
      | zero => simp [runOpen, e] at q
      | succ _ =>
        simp only [runOpen, e] at s q
        exact ih _ _ s q

def RecoversAtAnyDepth {I : HistoryInterface} {X Y : Type}
    (E : X → WorldSource I) (h : I.Node) (f : X → Y) : Prop :=
  ∃ p : OpenPolicy I Y, ∀ x, ∃ d, runOpen (E x) p d h = some (f x)

theorem persistent_inability {I : HistoryInterface} {X Y : Type}
    {E : X → WorldSource I} {h : I.Node} {f : X → Y}
    {x y : X} (sep : f x ≠ f y) {R : I.Node → Prop}
    (initial : R h) (stepInv : StepInvariant (E x) (E y) R) :
    ¬ RecoversAtAnyDepth E h f := by
  rintro ⟨p, ok⟩
  obtain ⟨d, doneX⟩ := ok x
  obtain ⟨k, doneY⟩ := ok y
  have eq := same_decision_of_agree (E x) (E y) p d h (agree_all_depths stepInv d h initial)
  exact sep (answer_unique (E y) p d k h (eq.symm.trans doneX) doneY)

theorem no_finite_certificate_of_open_alternatives {I : HistoryInterface} {W : Type}
    (E : W → WorldSource I) (P : W → Prop) (h : I.Node) (actual : W)
    (openFuture : ∀ d, ∃ w, AgreeDepth (E actual) (E w) d h ∧ ¬ P w)
    (p : OpenPolicy I Bool) (sound : ∀ w d, runOpen (E w) p d h = some true → P w) :
    ∀ d, runOpen (E actual) p d h ≠ some true := by
  intro d yes
  obtain ⟨w, eq, bad⟩ := openFuture d
  exact bad (sound w d ((same_decision_of_agree _ _ p d h eq).symm.trans yes))

abbrev WitnessHistory := List (Nat × Option Bool)

abbrev witnessProtocol : HistoryInterface where
  Node := WitnessHistory
  Move := fun h => Fin (h.length + 1)
  Reply := fun _ _ => Option Bool
  next := fun h a o => (a.val, o) :: h

abbrev WitnessMode := Option Nat

def witnessSource (mode : WitnessMode) (b : Bool) : WorldSource witnessProtocol :=
  fun _ a => match mode with
    | some n => if n == a.val then some b else none
    | none => none

theorem witness_sealed_blind : ¬ RecoversAtAnyDepth (witnessSource none) [] id := by
  apply persistent_inability (x := false) (y := true) (R := fun _ => True)
  · decide
  · trivial
  · exact fun _ _ _ => ⟨rfl, trivial⟩

theorem witness_same_prefix (n d : Nat) (b : Bool) (h : WitnessHistory)
    (limit : h.length + d ≤ n) :
    AgreeDepth (witnessSource none b) (witnessSource (some n) b) d h := by
  induction d generalizing h with
  | zero => trivial
  | succ _ ih =>
    intro a
    have small : a.val < h.length + 1 := a.isLt
    have ne : (n == a.val) = false := beq_false_of_ne (by omega)
    refine ⟨?_, ?_⟩
    · dsimp only [witnessSource]; rw [ne]; rfl
    · apply ih
      change (h.length + 1) + _ ≤ n
      omega

def lastWitnessReply : WitnessHistory → Option Bool
  | [] => none
  | (_, v) :: _ => v

def askNextAddress {Y : Type} (f : Bool → Y) : OpenPolicy witnessProtocol Y := fun h =>
  match lastWitnessReply h with
  | some b => .inl (f b)
  | none => .inr ⟨h.length, Nat.lt_succ_self _⟩

theorem witness_retrieve {Y : Type} (n k : Nat) (f : Bool → Y) (b : Bool) (h : WitnessHistory)
    (silent : lastWitnessReply h = none) (eq : h.length + k = n) :
    runOpen (witnessSource (some n) b) (askNextAddress f) (k + 1) h = some (f b) := by
  induction k generalizing h with
  | zero =>
    have yes : (n == h.length) = true := beq_iff_eq.mpr (by omega)
    have hPolicy : askNextAddress f h = .inr ⟨h.length, Nat.lt_succ_self _⟩ := by
      unfold askNextAddress
      rw [silent]
    have hReply : witnessSource (some n) b h ⟨h.length, Nat.lt_succ_self _⟩ = some b := by
      dsimp only [witnessSource]; rw [yes]; rfl
    rw [runOpen_succ, hPolicy]
    change runOpen (witnessSource (some n) b) (askNextAddress f) 0
      ((h.length, witnessSource (some n) b h ⟨h.length, Nat.lt_succ_self _⟩) :: h) = some (f b)
    rw [hReply, runOpen_zero]
    rfl
  | succ k ih =>
    have no : (n == h.length) = false := beq_false_of_ne (by omega)
    have rest : ((h.length, none) :: h).length + k = n := by simp; omega
    have hPolicy : askNextAddress f h = .inr ⟨h.length, Nat.lt_succ_self _⟩ := by
      unfold askNextAddress
      rw [silent]
    have hReply : witnessSource (some n) b h ⟨h.length, Nat.lt_succ_self _⟩ = none := by
      dsimp only [witnessSource]; rw [no]; rfl
    rw [runOpen_succ, hPolicy]
    change runOpen (witnessSource (some n) b) (askNextAddress f) _
      ((h.length, witnessSource (some n) b h ⟨h.length, Nat.lt_succ_self _⟩) :: h) = some (f b)
    rw [hReply]
    exact ih ((h.length, none) :: h) rfl rest

theorem witness_eventually_reads {Y : Type} (n : Nat) (f : Bool → Y) :
    RecoversAtAnyDepth (witnessSource (some n)) [] f :=
  ⟨askNextAddress f, fun b => ⟨n + 1, witness_retrieve n n f b [] rfl (Nat.zero_add n)⟩⟩

def witnessExhausted (mode : WitnessMode) : Prop :=
  ¬ RecoversAtAnyDepth (witnessSource mode) [] id

theorem witness_cannot_certify_exhaustion (b : Bool) (p : OpenPolicy witnessProtocol Bool)
    (sound : ∀ m d, runOpen (witnessSource m b) p d [] = some true → witnessExhausted m) :
    ∀ d, runOpen (witnessSource none b) p d [] ≠ some true := by
  apply no_finite_certificate_of_open_alternatives
    (fun m => witnessSource m b) witnessExhausted [] none _ p sound
  intro d
  exact ⟨some d, witness_same_prefix d d b [] (by simp),
    fun bad => bad (witness_eventually_reads d id)⟩

def inspectBounded (D : Nat) : OpenPolicy witnessProtocol Bool := fun h =>
  match lastWitnessReply h with
  | some _ => .inl false
  | none =>
    if h.length < D then .inr ⟨h.length, Nat.lt_succ_self _⟩ else .inl true

theorem inspect_silent (D k : Nat) (b : Bool) (h : WitnessHistory)
    (e : h.length + k = D) (blank : lastWitnessReply h = none) :
    runOpen (witnessSource none b) (inspectBounded D) k h = some true := by
  induction k generalizing h with
  | zero =>
    have no : ¬ h.length < D := by omega
    rw [runOpen_zero]
    unfold inspectBounded
    rw [blank]
    simp [no]
  | succ k ih =>
    have allow : h.length < D := by omega
    have rest : ((h.length, none) :: h).length + k = D := by simp; omega
    have hPolicy : inspectBounded D h = .inr ⟨h.length, Nat.lt_succ_self _⟩ := by
      unfold inspectBounded
      rw [blank]
      simp [allow]
    have hReply : witnessSource none b h ⟨h.length, Nat.lt_succ_self _⟩ = none := rfl
    rw [runOpen_succ, hPolicy]
    change runOpen (witnessSource none b) (inspectBounded D) _
      ((h.length, witnessSource none b h ⟨h.length, Nat.lt_succ_self _⟩) :: h) = some true
    rw [hReply]
    exact ih ((h.length, none) :: h) rest rfl

theorem inspect_live (D n k : Nat) (b : Bool) (h : WitnessHistory)
    (inRange : n < D) (e : h.length + k = n) (blank : lastWitnessReply h = none) :
    runOpen (witnessSource (some n) b) (inspectBounded D) (k + 1) h = some false := by
  induction k generalizing h with
  | zero =>
    have yes : (n == h.length) = true := beq_iff_eq.mpr (by omega)
    have ok : h.length < D := by omega
    have hPolicy : inspectBounded D h = .inr ⟨h.length, Nat.lt_succ_self _⟩ := by
      unfold inspectBounded
      rw [blank]
      simp [ok]
    have hReply : witnessSource (some n) b h ⟨h.length, Nat.lt_succ_self _⟩ = some b := by
      dsimp only [witnessSource]; rw [yes]; rfl
    rw [runOpen_succ, hPolicy]
    change runOpen (witnessSource (some n) b) (inspectBounded D) 0
      ((h.length, witnessSource (some n) b h ⟨h.length, Nat.lt_succ_self _⟩) :: h) = some false
    rw [hReply, runOpen_zero]
    rfl
  | succ k ih =>
    have no : (n == h.length) = false := beq_false_of_ne (by omega)
    have ok : h.length < D := by omega
    have rest : ((h.length, none) :: h).length + k = n := by simp; omega
    have hPolicy : inspectBounded D h = .inr ⟨h.length, Nat.lt_succ_self _⟩ := by
      unfold inspectBounded
      rw [blank]
      simp [ok]
    have hReply : witnessSource (some n) b h ⟨h.length, Nat.lt_succ_self _⟩ = none := by
      dsimp only [witnessSource]; rw [no]; rfl
    rw [runOpen_succ, hPolicy]
    change runOpen (witnessSource (some n) b) (inspectBounded D) _
      ((h.length, witnessSource (some n) b h ⟨h.length, Nat.lt_succ_self _⟩) :: h) = some false
    rw [hReply]
    exact ih ((h.length, none) :: h) rest rfl

def WitnessPermitted (A : Nat → Prop) : WitnessMode → Prop
  | none => True
  | some n => A n

def WitnessSound (A : Nat → Prop) (p : OpenPolicy witnessProtocol Bool) : Prop :=
  ∀ m, WitnessPermitted A m → ∀ b d, runOpen (witnessSource m b) p d [] = some true →
    witnessExhausted m

theorem witness_exhaustion_by_D_iff (A : Nat → Prop) (D : Nat) :
    (∃ p : OpenPolicy witnessProtocol Bool, WitnessSound A p ∧
      ∀ b, runOpen (witnessSource none b) p D [] = some true) ↔
    (∀ n, A n → n < D) := by
  constructor
  · rintro ⟨p, sound, cert⟩ n allowed
    cases hLt : decide (n < D) with
    | true => exact decide_eq_true_eq.mp hLt
    | false =>
      have hNot : ¬ (n < D) := fun h => by
        have hT := decide_eq_true_eq.mpr h
        rw [hLt] at hT
        exact Bool.noConfusion hT
      have small : ([] : WitnessHistory).length + D ≤ n := by simp; omega
      have agree := witness_same_prefix n D false [] small
      have eq := same_decision_of_agree _ _ p D [] agree
      have bad := sound (some n) allowed false D (eq.symm.trans (cert false))
      exact False.elim (bad (witness_eventually_reads n id))
  · intro bound
    refine ⟨inspectBounded D, ?_, fun b => inspect_silent D D b [] (Nat.zero_add D) rfl⟩
    intro m legal b d yes
    cases m with
    | none => exact witness_sealed_blind
    | some n =>
      have no := inspect_live D n n b [] (bound n legal) (Nat.zero_add n) rfl
      exact Bool.noConfusion (answer_unique _ _ _ _ _ yes no)

/-! ## 7.4 Separating `Know`, `Accomplish`, and `Justifiably Certify` -/

inductive TriadAct where
  | readLeft
  | readRight
  | setTarget (u v : Bool)

def triadSys : ReplySystem BitPair TriadAct (Option Bool) where
  reply := fun x a => match a with
    | .readLeft => some x.1
    | .readRight => some x.2
    | .setTarget _ _ => none
  step := fun x a => match a with
    | .readLeft => (x.1, false)
    | .readRight => (false, x.2)
    | .setTarget u v => (u, v)

def driveState {X A O : Type} {m : Nat} (S : ReplySystem X A O) :
    {t : Nat} → Schedule A O m t → Fin m → X → X
  | _, .nil, _, x => x
  | _, .cons now later, z, x =>
    match now z with
    | none => driveState S later z x
    | some (a, upd) => driveState S later (upd (S.reply x a)) (S.step x a)

def steerTo (u v : Bool) : Schedule TriadAct (Option Bool) 1 1 :=
  .cons (fun _ => some (.setTarget u v, fun _ => 0)) .nil

theorem accomplish_target_without_knowing_prestate (u v : Bool) :
    (∀ x : BitPair, driveState triadSys (steerTo u v) 0 x = (u, v)) ∧
    (∀ (d : Nat) (s : ReplyTree TriadAct (Option Bool) Bool d),
      ¬ ∀ x : BitPair, evalTree triadSys s x = pairXor x) := by
  refine ⟨fun ⟨_, _⟩ => rfl, ?_⟩
  intro _ s hGood
  cases s with
  | done _ =>
    have h00 := hGood (false, false)
    have h01 := hGood (false, true)
    simp only [evalTree] at h00 h01
    rw [h00] at h01
    exact absurd h01 (by decide)
  | ask a _ =>
    cases a with
    | readLeft =>
      have h00 := hGood (false, false)
      have h01 := hGood (false, true)
      simp only [evalTree, triadSys] at h00 h01
      rw [h00] at h01
      exact absurd h01 (by decide)
    | readRight =>
      have h00 := hGood (false, false)
      have h10 := hGood (true, false)
      simp only [evalTree, triadSys] at h00 h10
      rw [h00] at h10
      exact absurd h10 (by decide)
    | setTarget _ _ =>
      have h00 := hGood (false, false)
      have h01 := hGood (false, true)
      simp only [evalTree, triadSys] at h00 h01
      rw [h00] at h01
      exact absurd h01 (by decide)

def VerifierSound {Msg : Type} (verify : Bool → Msg → Bool) : Prop :=
  ∀ (w : BitPair) (m : Msg), verify w.1 m = true → w.2 = true

def VerifierComplete {Msg : Type} (verify : Bool → Msg → Bool) (send : BitPair → Msg) : Prop :=
  ∀ w : BitPair, w.2 = true → verify w.1 (send w) = true

theorem know_without_certify_gap (Msg : Type) (verify : Bool → Msg → Bool)
    (send : BitPair → Msg) :
    ¬ (VerifierSound verify ∧ VerifierComplete verify send) := by
  rintro ⟨hSound, hComp⟩
  have hYes : verify false (send (false, true)) = true := hComp (false, true) rfl
  exact absurd (hSound (false, false) (send (false, true)) hYes) (by decide)

def anchoredCheck (w : BitPair) (claimed : Bool) : Bool := claimed == w.2

theorem certify_succeeds_with_anchored_witness :
    (∀ w : BitPair, w.2 = true → anchoredCheck w (Prod.snd w) = true) ∧
    (∀ (w : BitPair) (m : Bool), anchoredCheck w m = true → w.2 = true → m = true) := by
  refine ⟨fun ⟨_, b⟩ hb => by subst hb; rfl, ?_⟩
  intro ⟨_, b⟩ m hChk hb
  subst hb
  cases m <;> simp [anchoredCheck] at hChk ⊢

def postCoupledBit (_ : Bool) (c : Bool) : Bool := !c
def postInertBit (x : Bool) (_ : Bool) : Bool := x

theorem action_coupled_self_certification_blocked (x : Bool) :
    ¬ ∃ c : Bool, (c = true ↔ postCoupledBit x c = true) := by
  rintro ⟨c, hc⟩
  cases c with
  | false => exact Bool.noConfusion (hc.mpr rfl)
  | true => exact Bool.noConfusion (hc.mp rfl)

theorem inert_self_certification_succeeds (x : Bool) :
    ∃ c : Bool, (c = true ↔ postInertBit x c = true) :=
  ⟨x, Iff.rfl⟩

end GenesisAtlas.Ch07

-- source: Ch08_WdpInterface.lean

import GenesisAtlas.Ch06_SignedBell
import GenesisAtlas.Ch07_AuthTriadOpenTerms

/-!
# Chapter 8 — Direct Typed Interface into the Witnessed Difference Programme (`06_wdp`)

Core Lean 4 (`Init` only, zero `sorry`, zero custom `axiom` declarations,
zero `Classical.choice`) recomposition of:
1. `WD2` finite Moore-machine horizon equivalence (`related_refl`, `related_symm`,
   `related_trans`, `related_mono`, `word_kernel_agreement`, `factored_report_preserves_related`,
   `unfactored_report_splits_r0`);
2. `WDP-CH14` / `WDP-CH15` five-field `AuthorityPacket`, single-presentation collapse
   (`same_presentation_same_output`), and the four-step authority refusal chain;
3. `GEN-WDP-73` bounded arena count `1 + 15 + 495 + 4 * C(22, 4) = 29771`;
4. `TFQ-0581` `Int` affine classifier (`classifyThickenedAffine`) and exact linear
   covering inequality `L ≤ N * (2 * eps)` (preserving the open ceiling boundary);
5. `TFQ-0570` constant-true Boolean jurisdiction split, `TFQ-0566` irreflexive cut
   equivalence, `TFQ-0555` four antisymmetry theorems, and the explicit open-frontier export.
-/

namespace GenesisAtlas.Ch08

private theorem ite_of_true {α : Sort _} {P : Prop} [d : Decidable P] {a b : α} (h : P) :
    @ite α P d a b = a := by
  cases d with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn h)

private theorem ite_of_false {α : Sort _} {P : Prop} [d : Decidable P] {a b : α} (h : ¬ P) :
    @ite α P d a b = b := by
  cases d with
  | isTrue hp => exact False.elim (h hp)
  | isFalse _ => rfl

/-! ## 8.1 `WD2` Finite Moore-Machine Horizon Relations -/

structure MooreMachine (S A O : Type) where
  obs  : S → O
  step : S → A → S

def wordEval {S A O : Type} (M : MooreMachine S A O) : List A → S → S
  | [], s => s
  | a :: rest, s => wordEval M rest (M.step s a)

def Related {S A O : Type} (M : MooreMachine S A O) (n : Nat) (x y : S) : Prop :=
  ∀ w : List A, w.length ≤ n → M.obs (wordEval M w x) = M.obs (wordEval M w y)

theorem related_refl {S A O : Type} (M : MooreMachine S A O) (n : Nat) (x : S) :
    Related M n x x := fun _ _ => rfl

theorem related_symm {S A O : Type} {M : MooreMachine S A O} {n : Nat} {x y : S}
    (h : Related M n x y) : Related M n y x := fun w hw => (h w hw).symm

theorem related_trans {S A O : Type} {M : MooreMachine S A O} {n : Nat} {x y z : S}
    (hxy : Related M n x y) (hyz : Related M n y z) : Related M n x z :=
  fun w hw => (hxy w hw).trans (hyz w hw)

theorem related_mono {S A O : Type} {M : MooreMachine S A O} {m n : Nat} {x y : S}
    (hmn : m ≤ n) (h : Related M n x y) : Related M m x y :=
  fun w hw => h w (Nat.le_trans hw hmn)

theorem word_kernel_agreement {S A O : Type} (M : MooreMachine S A O) (n : Nat) (x y : S) :
    Related M n x y ↔
      ∀ w : List A, w.length ≤ n → M.obs (wordEval M w x) = M.obs (wordEval M w y) :=
  Iff.rfl

theorem factored_report_preserves_related {S A O V : Type}
    (M : MooreMachine S A O) (g : O → V) (n : Nat) (x y : S)
    (h : Related M n x y) :
    ∀ w : List A, w.length ≤ n → g (M.obs (wordEval M w x)) = g (M.obs (wordEval M w y)) :=
  fun w hw => congrArg g (h w hw)

theorem unfactored_report_splits_r0 :
    let M : MooreMachine Bool Unit Bool := { obs := fun _ => false, step := fun s _ => s }
    Related M 0 false true ∧ (id false ≠ id true) :=
  ⟨fun w hw => by
     cases w with
     | nil => rfl
     | cons _ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) hw)),
   Bool.noConfusion⟩

/-! ## 8.2 `WDP-CH14` / `WDP-CH15` Authority Five-Tuple & Refusal Chain -/

/-- Five-field institutional authority packet `(R, J, Perm, Proc, Appeal)`,
    explicitly distinct from Chapter 2's `(D, F, I, U, Q)` regime tuple. -/
structure AuthorityPacket where
  receipt      : Bool
  jurisdiction : Nat
  perm         : Bool
  proc         : Bool
  appeal       : Bool
  deriving DecidableEq

theorem same_presentation_same_output {X P Y : Type} (q : X → P) (out : P → Y)
    {x y : X} (hq : q x = q y) : out (q x) = out (q y) :=
  congrArg out hq

theorem four_step_authority_refusal_chain :
    let pWitnessOnly : AuthorityPacket := { receipt := true, jurisdiction := 0, perm := false, proc := false, appeal := false }
    let pAccepted    : AuthorityPacket := { receipt := true, jurisdiction := 1, perm := false, proc := true,  appeal := false }
    let pPermitted   : AuthorityPacket := { receipt := true, jurisdiction := 1, perm := true,  proc := true,  appeal := false }
    let pStood       : AuthorityPacket := { receipt := true, jurisdiction := 1, perm := true,  proc := true,  appeal := true }
    (pWitnessOnly.receipt = true ∧ pWitnessOnly.proc = false) ∧
    (pAccepted.proc = true ∧ pAccepted.perm = false) ∧
    (pPermitted.perm = true ∧ pPermitted.appeal = false) ∧
    (pStood.appeal = true) := by
  decide

/-! ## 8.3 `GEN-WDP-73` Bounded Arena Count (`29,771`) -/

def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseNat n k + chooseNat n (k + 1)

theorem gen_wdp_73_arena_count :
    1 + 15 + 495 + 4 * chooseNat 22 4 = 29771 := by
  decide

/-! ## 8.4 `TFQ-0581` `Int` Affine Classifier & Linear Covering Bound (No Ceiling) -/

inductive AffineVerdict where
  | decide0
  | decide1
  | abstainNoRule
  deriving DecidableEq, Repr

def classifyThickenedAffine (c0 c1 eps y : Int) : AffineVerdict :=
  if y ≤ c0 + eps ∧ y < c1 - eps then .decide0
  else if c1 - eps ≤ y ∧ c0 + eps < y then .decide1
  else .abstainNoRule

theorem thickened_affine_decide0_sound {c0 c1 eps y : Int}
    (hSep : c0 + 2 * eps < c1) (hy : y ≤ c0 + eps) :
    classifyThickenedAffine c0 c1 eps y = .decide0 := by
  have hLt : y < c1 - eps := by omega
  unfold classifyThickenedAffine
  exact ite_of_true ⟨hy, hLt⟩

theorem thickened_affine_decide1_sound {c0 c1 eps y : Int}
    (hSep : c0 + 2 * eps < c1) (hy : c1 - eps ≤ y) :
    classifyThickenedAffine c0 c1 eps y = .decide1 := by
  have hGt : c0 + eps < y := by omega
  have hNot0 : ¬ (y ≤ c0 + eps ∧ y < c1 - eps) := by omega
  unfold classifyThickenedAffine
  rw [ite_of_false hNot0]
  exact ite_of_true ⟨hy, hGt⟩

theorem thickened_affine_boundary_abstains {c0 c1 eps y : Int}
    (hLo : c1 - eps ≤ y) (hHi : y ≤ c0 + eps) :
    classifyThickenedAffine c0 c1 eps y = .abstainNoRule := by
  have hNot0 : ¬ (y ≤ c0 + eps ∧ y < c1 - eps) := by omega
  have hNot1 : ¬ (c1 - eps ≤ y ∧ c0 + eps < y) := by omega
  unfold classifyThickenedAffine
  rw [ite_of_false hNot0, ite_of_false hNot1]

theorem thickened_affine_far_exterior_decided :
    classifyThickenedAffine 0 10 2 (-100) = .decide0 ∧
    classifyThickenedAffine 0 10 2 100 = .decide1 := by
  decide

theorem thickened_affine_dyadic_covering_bound (N : Nat) (cellWidth eps L : Int)
    (hwidth : cellWidth ≤ 2 * eps) (hcover : L ≤ (N : Int) * cellWidth)
    (hN : 0 ≤ (N : Int)) :
    L ≤ (N : Int) * (2 * eps) := by
  have hMul : (N : Int) * cellWidth ≤ (N : Int) * (2 * eps) :=
    Int.mul_le_mul_of_nonneg_left hwidth hN
  exact Int.le_trans hcover hMul

/-! ## 8.5 `TFQ-0570` Boolean Firewall, `TFQ-0566` Cut Equivalence & `TFQ-0555` Antisymmetry -/

structure ReceiptStandingModel where
  jurisdiction  : Nat
  appealAllowed : Bool
  verifyReceipt : Bool → Bool

def modelWithStanding : ReceiptStandingModel :=
  { jurisdiction := 1, appealAllowed := true, verifyReceipt := fun _ => true }

def modelWithoutStanding : ReceiptStandingModel :=
  { jurisdiction := 0, appealAllowed := false, verifyReceipt := fun _ => true }

theorem receipt_verification_independent_of_jurisdiction :
    (∀ digest : Bool,
      modelWithStanding.verifyReceipt digest = modelWithoutStanding.verifyReceipt digest) ∧
    modelWithStanding.jurisdiction ≠ modelWithoutStanding.jurisdiction ∧
    modelWithStanding.appealAllowed ≠ modelWithoutStanding.appealAllowed := by
  decide

theorem irrefl_cut_iff_observer_separates {X : Type} [DecidableEq X] (x y : X) :
    x ≠ y ↔ ∃ obs : X → Bool, obs x ≠ obs y := by
  constructor
  · intro hne
    refine ⟨fun z => z == x, ?_⟩
    have hx : (x == x) = true := beq_self_eq_true x
    have hy : (y == x) = false := beq_false_of_ne hne.symm
    dsimp only
    rw [hx, hy]
    exact Bool.noConfusion
  · rintro ⟨obs, hobs⟩ heq
    apply hobs
    rw [heq]

def antisymExcess (e : Fin 3 → Fin 3 → Int) (x y : Fin 3) : Int :=
  e x y - e y x

theorem antisym_excess_loop_zero (e : Fin 3 → Fin 3 → Int) (x : Fin 3) :
    antisymExcess e x x = 0 := by
  unfold antisymExcess
  omega

theorem antisym_excess_skew (e : Fin 3 → Fin 3 → Int) (x y : Fin 3) :
    antisymExcess e x y + antisymExcess e y x = 0 := by
  unfold antisymExcess
  omega

theorem antisym_excess_raising_is_coboundary (e : Fin 3 → Fin 3 → Int) (g : Fin 3 → Int)
    (x y : Fin 3) :
    antisymExcess (fun u v => e u v + (g u - g v)) x y =
      antisymExcess e x y + 2 * (g x - g y) := by
  unfold antisymExcess
  dsimp only
  omega

theorem carrier_identification_breaks_same23_loop :
    let e : Fin 3 → Fin 3 → Int := fun _ _ => 0
    let eIdent : Fin 3 → Fin 3 → Int := fun u v =>
      if u == 0 && v == 1 then 1 else e u v
    antisymExcess eIdent 0 1 + antisymExcess eIdent 1 2 + antisymExcess eIdent 2 0 ≠ 0 := by
  decide

/-! ## 8.6 Explicit Open-Frontier Register Export (`GEN-WDP-O01..O05`, `OWE-*`) -/

inductive FrontierStatus where
  | openObligation
  deriving DecidableEq, Repr

inductive FrontierId where
  | owe05
  | glyphSpellingBridge
  | seeds15Partial
  | genWdpO01
  | genWdpO02
  | genWdpO03
  | genWdpO04
  | genWdpO05
  | owe06Window
  | owe4264
  | tfq0330
  | owe350
  | r7Img10
  deriving DecidableEq, Repr

def frontierStatusOf : FrontierId → FrontierStatus
  | _ => .openObligation

theorem all_frontier_items_remain_open (fid : FrontierId) :
    frontierStatusOf fid = .openObligation := rfl

end GenesisAtlas.Ch08

