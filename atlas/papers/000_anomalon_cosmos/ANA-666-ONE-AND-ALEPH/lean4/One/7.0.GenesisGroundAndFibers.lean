import Init

namespace Aleph.Models.Genesis

namespace Ch01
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
end Ch01

namespace Ch02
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
end Ch02

end Aleph.Models.Genesis
