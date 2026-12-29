import Init

/-!
Extracted mathematical core from `foundations_v1.md` and its corrections.
Historical source identifiers are kept in comments (D1, D2, D3, D4, D5,
R1--R7, CM1--CM11, AB1--AB9). Claims marked only REPORTED or OPEN in the
register are not silently converted into theorems here.
-/

set_option autoImplicit false

namespace Anomalon.Foundations

universe u v w

/-! ## Primitive relations and derived indistinguishability (D1; CM1, CM3) -/

abbrev Rel (α : Type u) := α → α → Prop

def Symmetric {α : Type u} (r : Rel α) : Prop :=
  ∀ ⦃x y⦄, r x y → r y x

def Irreflexive {α : Type u} (r : Rel α) : Prop :=
  ∀ x, ¬ r x x

def Transitive {α : Type u} (r : Rel α) : Prop :=
  ∀ ⦃x y z⦄, r x y → r y z → r x z

def Cotransitive {α : Type u} (apart : Rel α) : Prop :=
  ∀ ⦃x y z⦄, apart x z → apart x y ∨ apart y z

def Indist {α : Type u} (apart : Rel α) : Rel α :=
  fun x y => ¬ apart x y

def IsEquivalence {α : Type u} (r : Rel α) : Prop :=
  (∀ x, r x x) ∧ Symmetric r ∧ Transitive r

/-- D1a: symmetry + irreflexivity + cotransitivity make `¬ apart` an
    equivalence relation. This is not identity and gives no new-predicate
    substitutivity without a separate congruence premise. -/
theorem indist_isEquivalence_of_apart
    {α : Type u} (apart : Rel α)
    (hirr : Irreflexive apart) (hsym : Symmetric apart)
    (hco : Cotransitive apart) : IsEquivalence (Indist apart) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    exact hirr x
  · intro x y hxy
    intro hyx
    exact hxy (hsym hyx)
  · intro x y z hxy hyz
    intro hxz
    rcases hco hxz with h | h
    · exact hxy h
    · exact hyz h

/-- A criterion-relative equivalence only preserves predicates proved
    constant on its classes. -/
theorem respects_of_equiv
    {α : Type u} {β : Type v} (r : Rel α) (P : α → β)
    (hP : ∀ ⦃x y⦄, r x y → P x = P y) {x y : α} (hxy : r x y) :
    P x = P y := hP hxy

/-- Classical/decidable converse for cotransitivity. The decision procedure
    is explicit: this is not an intuitionistic theorem without decidability. -/
theorem cotransitive_of_transitive_indist
    {α : Type u} (apart : Rel α) [DecidablePred (fun p : α × α => apart p.1 p.2)]
    (htrans : Transitive (Indist apart)) : Cotransitive apart := by
  intro x y z hxz
  by_cases hxy : apart x y
  · exact Or.inl hxy
  · by_cases hyz : apart y z
    · exact Or.inr hyz
    · exact False.elim (hxz (htrans hxy hyz))

/-! ### Finite tolerance counterexample (D1b / CM1 / CM3) -/

inductive World3 where | a | b | c deriving DecidableEq, Repr

def apart3 : Rel World3
  | .a, .c => True
  | .c, .a => True
  | _, _ => False

theorem apart3_symmetric : Symmetric apart3 := by
  intro x y h
  cases x <;> cases y <;> cases h <;> trivial

theorem apart3_irreflexive : Irreflexive apart3 := by
  intro x h
  cases x <;> exact h

theorem a_indist_b : Indist apart3 .a .b := by
  intro h
  exact h

theorem b_indist_c : Indist apart3 .b .c := by
  intro h
  exact h

theorem a_not_indist_c : ¬ Indist apart3 .a .c := by
  intro h
  exact h trivial

def laterPredicate : World3 → Bool
  | .a => false
  | .b => true
  | .c => false

theorem indist_does_not_preserve_new_predicate :
    laterPredicate .a ≠ laterPredicate .b := by
  decide

/-! ## Demands, residual equivalence, and state lower bound (R2) -/

/-- Supplied transition/concatenation operation on histories. -/
def ResidualEq {H : Type u} {C : Type v} {D : Type w} {Y : Type _}
    (join : H → C → H) (eval : D → H → Y) (h h' : H) : Prop :=
  ∀ d c, eval d (join h c) = eval d (join h' c)

theorem residual_refl {H : Type u} {C : Type v} {D : Type w} {Y : Type _}
    (join : H → C → H) (eval : D → H → Y) (h : H) :
    ResidualEq join eval h h := by
  intro d c
  rfl

theorem residual_symm {H : Type u} {C : Type v} {D : Type w} {Y : Type _}
    (join : H → C → H) (eval : D → H → Y) {h h' : H} :
    ResidualEq join eval h h' → ResidualEq join eval h' h := by
  intro heq d c
  exact (heq d c).symm

theorem residual_trans {H : Type u} {C : Type v} {D : Type w} {Y : Type _}
    (join : H → C → H) (eval : D → H → Y) {h h' h'' : H} :
    ResidualEq join eval h h' → ResidualEq join eval h' h'' →
      ResidualEq join eval h h'' := by
  intro h₁ h₂ d c
  exact (h₁ d c).trans (h₂ d c)

/-- R2 lower bound in its exact form: equal machine states imply equal
    residual behavior, when the evaluator is exact. -/
theorem state_kernel_refines_residual
    {H : Type u} {C : Type v} {D : Type w} {Y : Type _} {Q : Type _}
    (join : H → C → H) (eval : D → H → Y)
    (state : H → Q) (run : D → Q → C → Y)
    (exact : ∀ d h c, run d (state h) c = eval d (join h c))
    {h h' : H} (same : state h = state h') :
    ResidualEq join eval h h' := by
  intro d c
  calc
    eval d (join h c) = run d (state h) c := (exact d h c).symm
    _ = run d (state h') c := congrArg (fun q => run d q c) same
    _ = eval d (join h' c) := exact d h' c

/-- A quotient-level update is legitimate only when residual equivalence is
    stable under every permitted update. -/
def RightStable {H : Type u} {C : Type v} {D : Type w} {Y : Type _}
    (join : H → C → H) (eval : D → H → Y) : Prop :=
  ∀ h h' a, ResidualEq join eval h h' →
    ResidualEq join eval (join h a) (join h' a)

theorem update_preserves_residual
    {H : Type u} {C : Type v} {D : Type w} {Y : Type _}
    (join : H → C → H) (eval : D → H → Y)
    (stable : RightStable join eval) {h h' : H} (hh' : ResidualEq join eval h h')
    (a : C) : ResidualEq join eval (join h a) (join h' a) :=
  stable h h' a hh'

/-! ### Static adequacy does not imply update adequacy (review counterexample) -/

inductive TinyHistory where | a | b | c | d deriving DecidableEq, Repr

def tinyJoin : TinyHistory → Unit → TinyHistory
  | .a, _ => .c
  | .b, _ => .d
  | .c, _ => .c
  | .d, _ => .d

def tinyEval : Unit → TinyHistory → Bool
  | _, .a => false
  | _, .b => false
  | _, .c => false
  | _, .d => true

theorem tiny_a_residual_b : ResidualEq tinyJoin tinyEval .a .b := by
  intro d c
  cases c
  rfl

theorem tiny_updated_not_residual :
    ¬ ResidualEq tinyJoin tinyEval .c .d := by
  intro h
  have bad := h () ()
  cases bad

/-! ## Admissible correspondences and demand-relative answers (R3/R4) -/

def CommonAnswer {Φ : Type u} {Y : Type v}
    (admissible : Φ → Prop) (acceptable : Φ → Y → Prop) : Prop :=
  ∃ y, (∃ φ, admissible φ) ∧ ∀ φ, admissible φ → acceptable φ y

theorem commonAnswer_iff_nonempty_and_uniform
    {Φ : Type u} {Y : Type v}
    (admissible : Φ → Prop) (acceptable : Φ → Y → Prop) :
    CommonAnswer admissible acceptable ↔
      (∃ φ, admissible φ) ∧ ∃ y, ∀ φ, admissible φ → acceptable φ y := by
  constructor
  · rintro ⟨y, hnonempty, hgood⟩
    exact ⟨hnonempty, y, hgood⟩
  · rintro ⟨hnonempty, y, hgood⟩
    exact ⟨y, hnonempty, hgood⟩

theorem invariant_single_answer
    {Φ : Type u} {Y : Type v}
    (admissible : Φ → Prop) (demand : Φ → Y)
    (φ₀ : Φ) (h₀ : admissible φ₀)
    (constant : ∀ φ, admissible φ → demand φ = demand φ₀) :
    ∀ φ, admissible φ → demand φ = demand φ₀ := constant

/-! ### Two admissible bridges: invariant and demand-sensitive answers (CM4) -/

inductive TwoBridge where | left | right deriving DecidableEq, Repr

def bridgeAdmissible (_ : TwoBridge) : Prop := True

def invariantDemand (_ : TwoBridge) : Bool := false

def sensitiveDemand : TwoBridge → Bool
  | .left => false
  | .right => true

theorem two_bridges_are_admissible :
    bridgeAdmissible .left ∧ bridgeAdmissible .right := ⟨True.intro, True.intro⟩

theorem invariant_under_ambiguous_bridge :
    ∀ φ, bridgeAdmissible φ → invariantDemand φ = false := by
  intro φ _
  rfl

theorem sensitive_demand_disagrees :
    sensitiveDemand .left ≠ sensitiveDemand .right := by
  decide

/-! ### Existence, uniqueness, and adequacy are separate (R3/CM5/CM6) -/

def NoBridge (_ : Bool) : Prop := False

theorem empty_admissible_bridge_space : ¬ ∃ b : Bool, NoBridge b := by
  rintro ⟨_, h⟩
  exact h

def UnitAdmissible (_ : Unit) : Prop := True
def UnitAdequate (_ : Unit) : Prop := False

theorem unique_bridge_can_fail_adequacy :
    ∃ b : Unit, (∀ b', b' = b) ∧ UnitAdmissible b ∧ ¬ UnitAdequate b := by
  refine ⟨(), ?_, True.intro, ?_⟩
  · intro b'
    cases b'
    rfl
  · intro h
    exact h

/-! ### An incomplete enumeration cannot certify universal validity (CM8) -/

def agreesWithSample (φ : TwoBridge) : Prop := φ = .left

theorem sample_passes : agreesWithSample .left := rfl

theorem omitted_bridge_fails_sample_claim : ¬ agreesWithSample .right := by
  decide

/-! ## Higher-arity obstruction family (R5 / AB5) -/

/-- `excludedAnswer i y` means answer `y` is acceptable for every constraint
    except possibly the constraint indexed by `y`. -/
def excludedAnswer {n : Nat} (i y : Fin n) : Prop := y ≠ i

theorem proper_subfamily_has_common_answer
    {n : Nat} (T : Fin n → Prop) (j : Fin n) (missing : ¬ T j) :
    ∀ i, T i → excludedAnswer i j := by
  intro i hi
  unfold excludedAnswer
  intro hji
  subst i
  exact missing hi

theorem full_excluded_family_has_no_answer
    {n : Nat} : ¬ ∃ y : Fin n, ∀ i, excludedAnswer i y := by
  rintro ⟨y, hall⟩
  exact hall y rfl

/-! ### Exact three-constraint / three-answer obstruction (D4 / R5a, n=3) -/

inductive Constraint3 where | c₁ | c₂ | c₃ deriving DecidableEq, Repr
inductive Answer3 where | a₀ | a₁ | a₂ deriving DecidableEq, Repr

def acceptable3 : Constraint3 → Answer3 → Prop
  | .c₁, .a₁ => True
  | .c₁, .a₂ => True
  | .c₂, .a₀ => True
  | .c₂, .a₂ => True
  | .c₃, .a₀ => True
  | .c₃, .a₁ => True
  | _, _ => False

theorem c₁_c₂_compatible :
    ∃ y, acceptable3 .c₁ y ∧ acceptable3 .c₂ y :=
  ⟨.a₂, True.intro, True.intro⟩

theorem c₁_c₃_compatible :
    ∃ y, acceptable3 .c₁ y ∧ acceptable3 .c₃ y :=
  ⟨.a₁, True.intro, True.intro⟩

theorem c₂_c₃_compatible :
    ∃ y, acceptable3 .c₂ y ∧ acceptable3 .c₃ y :=
  ⟨.a₀, True.intro, True.intro⟩

theorem no_joint_acceptable3 :
    ¬ ∃ y, acceptable3 .c₁ y ∧ acceptable3 .c₂ y ∧ acceptable3 .c₃ y := by
  rintro ⟨y, h₁, h₂, h₃⟩
  cases y <;> cases h₁ <;> cases h₂ <;> cases h₃

/-! ## Source association and filtered alternatives -/

/-- Product-space update: an observed report filters explicit prior-world /
    association pairs. The candidate association space is an input, not derived. -/
def CompatiblePairs {W : Type u} {A : Type v}
    (worldOK : W → Prop) (assocOK : A → Prop)
    (fits : W → A → Prop) : W × A → Prop
  | (w, a) => worldOK w ∧ assocOK a ∧ fits w a

def FilteredWorldAnswer {W : Type u} {A : Type v} {Y : Type w}
    (worldOK : W → Prop) (assocOK : A → Prop)
    (fits : W → A → Prop) (answer : W → Y) : Y → Prop :=
  fun y => ∃ w a, CompatiblePairs worldOK assocOK fits (w, a) ∧ answer w = y

/-! ## Failure notions: predicates kept distinct -/

def CriterionFailure {X : Type u} {Y : Type v}
    (acceptable : X → Y → Prop) (x : X) (y : Y) : Prop :=
  ¬ acceptable x y

def JointInconsistent {I : Type u} {Y : Type v}
    (acceptable : I → Y → Prop) : Prop :=
  ¬ ∃ y, ∀ i, acceptable i y

def ExactLabel {X : Type u} {L : Type v}
    (r : Rel X) (q : X → L) : Prop :=
  ∀ x y, (q x = q y ↔ r x y)

theorem exact_label_implies_equivalence
    {X : Type u} {L : Type v} (r : Rel X) (q : X → L)
    (h : ExactLabel r q) : IsEquivalence r := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    exact (h x x).mp rfl
  · intro x y hxy
    exact (h y x).mp ((h x y).mpr hxy).symm
  · intro x y z hxy hyz
    exact (h x z).mp (((h x y).mpr hxy).trans ((h y z).mpr hyz))

/-! ## Finite identity-free retention examples (R6 / CM11) -/

/-- Two source histories can have the same anonymous per-time multisets but
    different source-wise trajectories. Each world is a 2×2 Boolean matrix. -/
inductive TrajectoryWorld where | stable | swap deriving DecidableEq, Repr

def trajectoryAnswer : TrajectoryWorld → Bool
  | .stable => false
  | .swap => true

def anonymousReport (_ : TrajectoryWorld) : Bool × Bool := (false, true)

theorem anonymous_reports_agree :
    anonymousReport .stable = anonymousReport .swap := rfl

theorem trajectory_answers_disagree :
    trajectoryAnswer .stable ≠ trajectoryAnswer .swap := by
  decide

/-! ## Executable finite checks -/

/-- Boolean checker for the three-answer obstruction table. -/
def acceptable3b : Constraint3 → Answer3 → Bool
  | .c₁, .a₁ => true
  | .c₁, .a₂ => true
  | .c₂, .a₀ => true
  | .c₂, .a₂ => true
  | .c₃, .a₀ => true
  | .c₃, .a₁ => true
  | _, _ => false

theorem checker_matches_spec (i : Constraint3) (y : Answer3) :
    acceptable3 i y ↔ acceptable3b i y = true := by
  cases i <;> cases y <;> rfl

end Anomalon.Foundations


import Init

/-!
# Extracted mathematics from `foundations_v0.1.md` and `foundations_v2.md`

Identifiers in comments trace the source (D1--D5, R1--R7, CM1--CM11,
AB1--AB9, C0--C7, CODA/COGOPS claims). This module formalizes reusable
mathematical cores and finite countermodels. It does not formalize empirical
warrant, source-boundary completeness, or external companion-code claims.
No compilation was run for this delivery: UNCOMPILED.
-/

set_option autoImplicit false

namespace Anomalon.Extracted

universe u v w z

/-! ## Primitive relations; apartness and relative indistinguishability
    Source: D1, R1, CM1, CM2, CM3, AB1, AB2. -/

abbrev Rel (α : Type u) := α → α → Prop

def Symmetric {α : Type u} (r : Rel α) : Prop :=
  ∀ ⦃x y⦄, r x y → r y x

def Irreflexive {α : Type u} (r : Rel α) : Prop :=
  ∀ x, ¬ r x x

def Transitive {α : Type u} (r : Rel α) : Prop :=
  ∀ ⦃x y z⦄, r x y → r y z → r x z

def Cotransitive {α : Type u} (apart : Rel α) : Prop :=
  ∀ ⦃x y z⦄, apart x z → apart x y ∨ apart y z

def Indist {α : Type u} (apart : Rel α) : Rel α :=
  fun x y => ¬ apart x y

def IsEquivalence {α : Type u} (r : Rel α) : Prop :=
  (∀ x, r x x) ∧ Symmetric r ∧ Transitive r

/-- D1a: cotransitive symmetric irreflexive apartness induces an equivalence
    relation `¬ apart`; no identity or unrestricted substitutivity follows. -/
theorem indist_isEquivalence_of_apart
    {α : Type u} (apart : Rel α)
    (hirr : Irreflexive apart) (hsym : Symmetric apart)
    (hco : Cotransitive apart) : IsEquivalence (Indist apart) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    exact hirr x
  · intro x y hxy hyx
    exact hxy (hsym hyx)
  · intro x y z hxy hyz hxz
    rcases hco hxz with h | h
    · exact hxy h
    · exact hyz h

/-- Converse needs a decision principle: decidable apartness suffices. -/
theorem cotransitive_of_transitive_indist
    {α : Type u} (apart : Rel α)
    (htrans : Transitive (Indist apart)) : Cotransitive apart := by
  classical
  intro x y z hxz
  by_cases hxy : apart x y
  · exact Or.inl hxy
  · by_cases hyz : apart y z
    · exact Or.inr hyz
    · exact False.elim ((htrans hxy hyz) hxz)

/-- A relative equivalence preserves only observations separately proved
    constant on its classes. -/
theorem predicate_respects_equivalence
    {α : Type u} {β : Type v} (r : Rel α) (P : α → β)
    (hP : ∀ ⦃x y⦄, r x y → P x = P y) {x y : α} (hxy : r x y) :
    P x = P y := hP hxy

/-! ### Finite tolerance countermodel (D1b / CM1 / CM3) -/

inductive World3 where | a | b | c deriving DecidableEq, Repr

def apart3 : Rel World3
  | .a, .c => True
  | .c, .a => True
  | _, _ => False

theorem apart3_symmetric : Symmetric apart3 := by
  intro x y h
  cases x <;> cases y <;> cases h <;> trivial

theorem apart3_irreflexive : Irreflexive apart3 := by
  intro x h
  cases x <;> exact h

theorem a_indist_b : Indist apart3 .a .b := by
  intro h
  exact h

theorem b_indist_c : Indist apart3 .b .c := by
  intro h
  exact h

theorem a_not_indist_c : ¬ Indist apart3 .a .c := by
  intro h
  exact h trivial

def laterPredicate : World3 → Bool
  | .a => false
  | .b => true
  | .c => false

theorem relative_indist_not_identity_or_new_substitution :
    laterPredicate .a ≠ laterPredicate .b := by
  decide

/-! ## Demands, residual equivalence and static state lower bounds
    Source: R2; corrected by the static-vs-sequential review. -/

/-- Supplied histories, continuation operation, demand family and evaluator. -/
def ResidualEq {H : Type u} {C : Type v} {D : Type w} {Y : Type z}
    (join : H → C → H) (eval : D → H → Y) (h h' : H) : Prop :=
  ∀ d c, eval d (join h c) = eval d (join h' c)

theorem residual_refl {H : Type u} {C : Type v} {D : Type w} {Y : Type z}
    (join : H → C → H) (eval : D → H → Y) (h : H) :
    ResidualEq join eval h h := by
  intro d c
  rfl

theorem residual_symm {H : Type u} {C : Type v} {D : Type w} {Y : Type z}
    (join : H → C → H) (eval : D → H → Y) {h h' : H} :
    ResidualEq join eval h h' → ResidualEq join eval h' h := by
  intro hh' d c
  exact (hh' d c).symm

theorem residual_trans {H : Type u} {C : Type v} {D : Type w} {Y : Type z}
    (join : H → C → H) (eval : D → H → Y) {h h' h'' : H} :
    ResidualEq join eval h h' → ResidualEq join eval h' h'' →
      ResidualEq join eval h h'' := by
  intro h₁ h₂ d c
  exact (h₁ d c).trans (h₂ d c)

/-- Exact state evaluation forces equal states to have equal residual behavior. -/
theorem state_kernel_refines_residual
    {H : Type u} {C : Type v} {D : Type w} {Y : Type z} {Q : Type _}
    (join : H → C → H) (eval : D → H → Y)
    (state : H → Q) (run : D → Q → C → Y)
    (exact : ∀ d h c, run d (state h) c = eval d (join h c))
    {h h' : H} (same : state h = state h') :
    ResidualEq join eval h h' := by
  intro d c
  calc
    eval d (join h c) = run d (state h) c := (exact d h c).symm
    _ = run d (state h') c := congrArg (fun q => run d q c) same
    _ = eval d (join h' c) := exact d h' c

/-- Right-stability is the extra condition needed for quotient updates. -/
def RightStable {H : Type u} {C : Type v} {D : Type w} {Y : Type z}
    (join : H → C → H) (eval : D → H → Y) : Prop :=
  ∀ h h' a, ResidualEq join eval h h' →
    ResidualEq join eval (join h a) (join h' a)

theorem update_preserves_residual
    {H : Type u} {C : Type v} {D : Type w} {Y : Type z}
    (join : H → C → H) (eval : D → H → Y)
    (stable : RightStable join eval) {h h' : H}
    (hh' : ResidualEq join eval h h') (a : C) :
    ResidualEq join eval (join h a) (join h' a) := stable h h' a hh'

/-! ### Static adequacy need not support sequential update
    Source: reviewer counterexample following R2. -/

inductive TinyHistory where
  | a | b | c | d | e | f
deriving DecidableEq, Repr

def tinyJoin : TinyHistory → Unit → TinyHistory
  | .a, _ => .c
  | .b, _ => .d
  | .c, _ => .e
  | .d, _ => .f
  | .e, _ => .e
  | .f, _ => .f

def tinyEval : Unit → TinyHistory → Bool
  | _, .e => false
  | _, .f => true
  | _, _ => false

theorem tiny_a_residual_b : ResidualEq tinyJoin tinyEval .a .b := by
  intro demand continuation
  cases continuation
  rfl

theorem tiny_updated_not_residual :
    ¬ ResidualEq tinyJoin tinyEval .c .d := by
  intro h
  have bad := h () ()
  cases bad

/-! ## Partial mappings, exact reports, and projection obstructions
    Source: COGOPS D3/D4; CM4; `SymbolGame.probe_repairs_iff`. -/

def ReportKernel {X : Type u} {R : Type v} (p : X → R) (x y : X) : Prop :=
  p x = p y

def FiberConstant {X : Type u} {R : Type v} (p : X → R) {Y : Type w}
    (q : X → Y) : Prop :=
  ∀ x y, p x = p y → q x = q y

def ProjectionObstruction {X : Type u} {R : Type v} {Y : Type w}
    (p : X → R) (q : X → Y) (x y : X) : Prop :=
  p x = p y ∧ q x ≠ q y

def AdequateReport {X : Type u} {R : Type v} {Y : Type w}
    (p : X → R) (q : X → Y) : Prop := FiberConstant p q

/-- A total decoder exists exactly when the answer is constant on report fibres.
    The reverse direction uses classical choice and a default answer for unused
    labels; the nonempty answer type is necessary for a total decoder. -/
theorem factors_through_iff_fiber_constant
    {X : Type u} {R : Type v} {Y : Type w} [Nonempty Y]
    (p : X → R) (q : X → Y) :
    (∃ decode : R → Y, ∀ x, decode (p x) = q x) ↔ FiberConstant p q := by
  constructor
  · rintro ⟨decode, hdecode⟩ x y hxy
    calc
      q x = decode (p x) := (hdecode x).symm
      _ = decode (p y) := congrArg decode hxy
      _ = q y := hdecode y
  · intro hconstant
    classical
    let defaultAnswer : Y := Classical.choice ‹Nonempty Y›
    let decode : R → Y := fun r =>
      if hr : ∃ x, p x = r then q (Classical.choose hr) else defaultAnswer
    refine ⟨decode, ?_⟩
    intro x
    dsimp [decode]
    have hx : ∃ x', p x' = p x := ⟨x, rfl⟩
    rw [dif_pos hx]
    exact (hconstant x (Classical.choose hx)
      (Classical.choose_spec hx).symm).symm

/-- All Boolean demands factor through `p` iff `p` is injective.
    (Source: SymbolGame `all_boolean_demands_iff_injective`.) -/
theorem all_boolean_demands_factor_iff_injective
    {X : Type u} {R : Type v} (p : X → R) [DecidableEq X] :
    (∀ q : X → Bool, ∃ decode : R → Bool, ∀ x, decode (p x) = q x) ↔
      Function.Injective p := by
  constructor
  · intro hall x y hxy
    by_contra hne
    let q : X → Bool := fun z => if z = x then true else false
    obtain ⟨decode, hdecode⟩ := hall q
    have heq := congrArg decode hxy
    have qx : q x = true := by simp [q]
    have qy : q y = false := by simp [q, hne]
    rw [hdecode x, hdecode y, qx, qy] at heq
    cases heq
  · intro hinj q
    apply (factors_through_iff_fiber_constant p q).2
    intro x y hxy
    exact congrArg q (hinj hxy)

/-- A new probe repairs a deterministic report for an exact question iff it
    splits every old collision requiring different answers.
    Source: checked `probe_repairs_iff`; assumes an allowed probe on this world. -/
theorem probe_repairs_iff
    {X : Type u} {R : Type v} {V : Type w} {Y : Type z}
    (oldReport : X → R) (probe : X → V) (answer : X → Y) :
    FiberConstant (fun x => (oldReport x, probe x)) answer ↔
      ∀ x y, ProjectionObstruction oldReport answer x y → probe x ≠ probe y := by
  constructor
  · intro repaired x y clash sameProbe
    apply clash.2
    apply repaired x y
    exact Prod.ext clash.1 sameProbe
  · intro separates x y pairEq
    have hOld : oldReport x = oldReport y := congrArg Prod.fst pairEq
    have hProbe : probe x = probe y := congrArg Prod.snd pairEq
    by_cases hAnswer : answer x = answer y
    · exact hAnswer
    · exact False.elim (hAnswer (separates x y ⟨hOld, hAnswer⟩ hProbe))

/-! ## Admissible alternatives; existence, uniqueness, adequacy, access
    Source: R3/R4; CM4--CM10; AB3, AB4, AB6, AB7, AB8. -/

def CommonAnswer {Φ : Type u} {Y : Type v}
    (admissible : Φ → Prop) (acceptable : Φ → Y → Prop) : Prop :=
  ∃ y, (∃ φ, admissible φ) ∧ ∀ φ, admissible φ → acceptable φ y

theorem commonAnswer_iff_nonempty_and_uniform
    {Φ : Type u} {Y : Type v}
    (admissible : Φ → Prop) (acceptable : Φ → Y → Prop) :
    CommonAnswer admissible acceptable ↔
      (∃ φ, admissible φ) ∧ ∃ y, ∀ φ, admissible φ → acceptable φ y := by
  constructor
  · rintro ⟨y, hne, hall⟩
    exact ⟨hne, y, hall⟩
  · rintro ⟨hne, y, hall⟩
    exact ⟨y, hne, hall⟩

/-- Intensional certification: a nonempty witness plus a universal proof
    certifies an answer without enumerating the alternatives. -/
theorem certify_common_answer
    {Φ : Type u} {Y : Type v}
    (admissible : Φ → Prop) (acceptable : Φ → Y → Prop)
    (φ₀ : Φ) (h₀ : admissible φ₀) (y : Y)
    (valid : ∀ φ, admissible φ → acceptable φ y) :
    CommonAnswer admissible acceptable := ⟨y, ⟨φ₀, h₀⟩, valid⟩

/-! ### Ambiguous bridges can agree or disagree on a demand (CM4) -/

inductive TwoBridge where | left | right deriving DecidableEq, Repr

def bridgeAdmissible (_ : TwoBridge) : Prop := True

def invariantDemand (_ : TwoBridge) : Bool := false

def sensitiveDemand : TwoBridge → Bool
  | .left => false
  | .right => true

theorem two_bridges_admissible :
    bridgeAdmissible .left ∧ bridgeAdmissible .right := ⟨True.intro, True.intro⟩

theorem invariant_demand_resolved_without_unique_bridge :
    ∀ b, bridgeAdmissible b → invariantDemand b = false := by
  intro b _
  rfl

theorem another_demand_obstructed : sensitiveDemand .left ≠ sensitiveDemand .right := by
  decide

/-! ### No bridge, unique but inadequate bridge (CM5 / CM6) -/

def noBridge (_ : Bool) : Prop := False

theorem presentations_need_not_admit_bridge : ¬ ∃ b : Bool, noBridge b := by
  rintro ⟨_, h⟩
  exact h

def uniqueAdmissible (_ : Unit) : Prop := True
def adequateBridge (_ : Unit) : Prop := False

theorem unique_bridge_need_not_be_adequate :
    ∃ b : Unit, (∀ b', b' = b) ∧ uniqueAdmissible b ∧ ¬ adequateBridge b := by
  refine ⟨(), ?_, True.intro, ?_⟩
  · intro b'
    cases b'
    rfl
  · intro h
    exact h

/-! ### Incomplete enumeration is not universal certification (CM8) -/

def agreesWithSample : TwoBridge → Prop
  | .left => True
  | .right => False

theorem sample_accepts_left : agreesWithSample .left := True.intro

theorem omitted_alternative_refutes_claim : ¬ agreesWithSample .right := by
  simp [agreesWithSample]

/-! ## Higher-arity incompatibility; pairwise data are insufficient
    Source: D4, R5, AB5. -/

def excludedAnswer {n : Nat} (constraint answer : Fin n) : Prop :=
  answer ≠ constraint

theorem proper_subfamily_has_common_answer
    {n : Nat} (inSubfamily : Fin n → Prop) (omitted : Fin n)
    (hOmitted : ¬ inSubfamily omitted) :
    ∀ constraint, inSubfamily constraint → excludedAnswer constraint omitted := by
  intro constraint hIn hEq
  subst constraint
  exact hOmitted hIn

theorem full_excluded_family_has_no_answer
    {n : Nat} : ¬ ∃ answer : Fin n, ∀ constraint, excludedAnswer constraint answer := by
  rintro ⟨answer, hall⟩
  exact hall answer rfl

inductive Constraint3 where | c₁ | c₂ | c₃ deriving DecidableEq, Repr
inductive Answer3 where | a₀ | a₁ | a₂ deriving DecidableEq, Repr

def acceptable3 : Constraint3 → Answer3 → Prop
  | .c₁, .a₁ => True
  | .c₁, .a₂ => True
  | .c₂, .a₀ => True
  | .c₂, .a₂ => True
  | .c₃, .a₀ => True
  | .c₃, .a₁ => True
  | _, _ => False

theorem c₁_c₂_compatible :
    ∃ y, acceptable3 .c₁ y ∧ acceptable3 .c₂ y :=
  ⟨.a₂, True.intro, True.intro⟩

theorem c₁_c₃_compatible :
    ∃ y, acceptable3 .c₁ y ∧ acceptable3 .c₃ y :=
  ⟨.a₁, True.intro, True.intro⟩

theorem c₂_c₃_compatible :
    ∃ y, acceptable3 .c₂ y ∧ acceptable3 .c₃ y :=
  ⟨.a₀, True.intro, True.intro⟩

theorem no_joint_acceptable3 :
    ¬ ∃ y, acceptable3 .c₁ y ∧ acceptable3 .c₂ y ∧ acceptable3 .c₃ y := by
  rintro ⟨y, h₁, h₂, h₃⟩
  cases y <;> cases h₁ <;> cases h₂ <;> cases h₃

/-- Three pair-merged adequate reports from D4. -/
def report12 : Constraint3 → Bool
  | .c₁ => false | .c₂ => false | .c₃ => true

def report13 : Constraint3 → Bool
  | .c₁ => false | .c₂ => true | .c₃ => false

def report23 : Constraint3 → Bool
  | .c₁ => true | .c₂ => false | .c₃ => false

def PartitionAdequate (p : Constraint3 → Bool) : Prop :=
  ∀ x, ∃ answer, ∀ y, p y = p x → acceptable3 y answer

def Coarser (coarse fine : Constraint3 → Bool) : Prop :=
  ∀ x y, fine x = fine y → coarse x = coarse y

theorem report12_adequate : PartitionAdequate report12 := by
  intro x
  cases x with
  | c₁ =>
    refine ⟨.a₂, ?_⟩
    intro y hy
    cases y <;> simp [report12, acceptable3] at hy ⊢
  | c₂ =>
    refine ⟨.a₂, ?_⟩
    intro y hy
    cases y <;> simp [report12, acceptable3] at hy ⊢
  | c₃ =>
    refine ⟨.a₀, ?_⟩
    intro y hy
    cases y <;> simp [report12, acceptable3] at hy ⊢

theorem report13_adequate : PartitionAdequate report13 := by
  intro x
  cases x with
  | c₁ =>
    refine ⟨.a₁, ?_⟩
    intro y hy
    cases y <;> simp [report13, acceptable3] at hy ⊢
  | c₂ =>
    refine ⟨.a₀, ?_⟩
    intro y hy
    cases y <;> simp [report13, acceptable3] at hy ⊢
  | c₃ =>
    refine ⟨.a₁, ?_⟩
    intro y hy
    cases y <;> simp [report13, acceptable3] at hy ⊢

theorem report23_adequate : PartitionAdequate report23 := by
  intro x
  cases x with
  | c₁ =>
    refine ⟨.a₁, ?_⟩
    intro y hy
    cases y <;> simp [report23, acceptable3] at hy ⊢
  | c₂ =>
    refine ⟨.a₀, ?_⟩
    intro y hy
    cases y <;> simp [report23, acceptable3] at hy ⊢
  | c₃ =>
    refine ⟨.a₀, ?_⟩
    intro y hy
    cases y <;> simp [report23, acceptable3] at hy ⊢

/-- No adequate report is coarser than all three pair-merged reports;
    hence these data have no unique least adequate partition. -/
theorem no_common_coarsest_adequate_report :
    ¬ ∃ p : Constraint3 → Bool,
      PartitionAdequate p ∧ Coarser p report12 ∧
      Coarser p report13 ∧ Coarser p report23 := by
  rintro ⟨p, hpAdeq, hp12, hp13, hp23⟩
  have h12 : p .c₁ = p .c₂ := hp12 .c₁ .c₂ rfl
  have h23 : p .c₂ = p .c₃ := hp23 .c₂ .c₃ rfl
  obtain ⟨a, ha⟩ := hpAdeq .c₁
  have ha₁ : acceptable3 .c₁ a := ha .c₁ rfl
  have ha₂ : acceptable3 .c₂ a := ha .c₂ h12
  have ha₃ : acceptable3 .c₃ a := ha .c₃ (h12.trans h23)
  exact no_joint_acceptable3 ⟨a, ha₁, ha₂, ha₃⟩

/-! ## Explicit association product and report filtering (CM9/CM10)
    The candidate association space and closure are supplied inputs. -/

def CompatiblePair {W : Type u} {A : Type v}
    (worldOK : W → Prop) (associationOK : A → Prop)
    (fits : W → A → Prop) (w : W) (a : A) : Prop :=
  worldOK w ∧ associationOK a ∧ fits w a

def FilteredAnswer {W : Type u} {A : Type v} {Y : Type w}
    (worldOK : W → Prop) (associationOK : A → Prop)
    (fits : W → A → Prop) (answer : W → Y) (y : Y) : Prop :=
  ∃ w a, CompatiblePair worldOK associationOK fits w a ∧ answer w = y

/-! ## Finite memory: information versus persistent source identity (R6/CM11) -/

inductive TrajectoryWorld where | stable | swapped deriving DecidableEq, Repr

def anonymousReport (_ : TrajectoryWorld) : Bool × Bool := (false, true)

def sourceTrajectoryChanged : TrajectoryWorld → Bool
  | .stable => false
  | .swapped => true

theorem same_anonymous_records :
    anonymousReport .stable = anonymousReport .swapped := rfl

theorem anonymous_records_do_not_determine_source_trajectory :
    sourceTrajectoryChanged .stable ≠ sourceTrajectoryChanged .swapped := by
  decide

/-! ## Dynamic representation simulation (C0/C1)
    One-step readout + update compatibility imply correctness after any finite
    action word. Actions and transitions are supplied total deterministic data. -/

def runSource {X : Type u} {A : Type v}
    (step : A → X → X) : List A → X → X
  | [], x => x
  | a :: rest, x => runSource step rest (step a x)

def runMemory {Q : Type u} {A : Type v}
    (update : A → Q → Q) : List A → Q → Q
  | [], q => q
  | a :: rest, q => runMemory update rest (update a q)

theorem memory_simulates_source
    {X : Type u} {Q : Type v} {A : Type w}
    (step : A → X → X) (update : A → Q → Q) (encode : X → Q)
    (compatible : ∀ a x, update a (encode x) = encode (step a x)) :
    ∀ actions x, runMemory update actions (encode x) =
      encode (runSource step actions x) := by
  intro actions
  induction actions with
  | nil =>
    intro x
    rfl
  | cons a rest ih =>
    intro x
    simp [runMemory, runSource, compatible, ih]

theorem simulated_readout_correct
    {X : Type u} {Q : Type v} {A : Type w} {Y : Type z}
    (step : A → X → X) (update : A → Q → Q) (encode : X → Q)
    (decode : Q → Y) (target : X → Y)
    (compatible : ∀ a x, update a (encode x) = encode (step a x))
    (readCorrect : ∀ x, decode (encode x) = target x) :
    ∀ actions x,
      decode (runMemory update actions (encode x)) =
        target (runSource step actions x) := by
  intro actions x
  rw [memory_simulates_source step update encode compatible actions x]
  exact readCorrect _

/-! ## Memoryless-output counterexample and demand relativity (D2 correction) -/

def bothBitsOccurred (first second : Bool) : Bool := first != second

theorem no_last_input_only_checker :
    ¬ ∃ g : Bool → Bool, ∀ first second, g second = bothBitsOccurred first second := by
  rintro ⟨g, hg⟩
  have h₀ := hg false true
  have h₁ := hg true true
  simp [bothBitsOccurred] at h₀ h₁
  cases h₀.trans h₁.symm

theorem last_input_demand_needs_no_memory :
    ∃ g : Bool → Bool, ∀ first second, g second = second :=
  ⟨id, fun _ _ => rfl⟩

/-! ## Finite executable checking -/

def acceptable3b : Constraint3 → Answer3 → Bool
  | .c₁, .a₁ => true
  | .c₁, .a₂ => true
  | .c₂, .a₀ => true
  | .c₂, .a₂ => true
  | .c₃, .a₀ => true
  | .c₃, .a₁ => true
  | _, _ => false

theorem checker_matches_spec (i : Constraint3) (y : Answer3) :
    acceptable3 i y ↔ acceptable3b i y = true := by
  cases i <;> cases y <;> rfl

/-! ## Reported finite action/query, optimization, and proof-corpus results

These are retained in the Markdown register with source status. Companion
files, benchmark data, and code cited by the documents were not supplied as
attachments; they are not asserted or formalized here.
-/

end Anomalon.Extracted


import Init

/-!
Extracted mathematical core from the supplied foundations_v3.1, foundations_v3,
and foundations_v4 documents. Original identifiers (FL, F, CM, AB) are retained
in comments. This module formalizes selected exact cores and finite models.
It does not promote unmounted companion code or reported experiments to checks.
Verification status: UNCOMPILED.
-/

set_option autoImplicit false

namespace Anomalon.Foundations

universe u v w z

/-! ## Relations and contextual congruence envelopes (D1/R1; F336/F346)
Operations are total unary maps on a supplied fixed carrier. -/

abbrev Rel (α : Type u) := α → α → Prop

def IsEquivRel {α : Type u} (r : Rel α) : Prop :=
  (∀ x, r x x) ∧
  (∀ ⦃x y⦄, r x y → r y x) ∧
  (∀ ⦃x y z⦄, r x y → r y z → r x z)

def Congruence {α : Type u} (ops : List (α → α)) (r : Rel α) : Prop :=
  IsEquivRel r ∧
  ∀ f, f ∈ ops → ∀ x y, r x y → r (f x) (f y)

def runWord {α : Type u} : List (α → α) → α → α
  | [], x => x
  | f :: fs, x => runWord fs (f x)

def congruenceCore {α : Type u} (ops : List (α → α)) (r : Rel α) : Rel α :=
  fun x y => ∀ word : List (α → α), r (runWord word x) (runWord word y)

def congruenceHull {α : Type u} (ops : List (α → α)) (r : Rel α) : Rel α :=
  fun x y => ∀ q : Rel α, Congruence ops q →
    (∀ a b, r a b → q a b) → q x y

theorem congruenceCore_isEquiv
    {α : Type u} (ops : List (α → α)) (r : Rel α)
    (hr : IsEquivRel r) : IsEquivRel (congruenceCore ops r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x word
    exact hr.1 (runWord word x)
  · intro x y hxy word
    exact hr.2.1 (hxy word)
  · intro x y z hxy hyz word
    exact hr.2.2 (hxy word) (hyz word)

theorem congruenceCore_subset
    {α : Type u} (ops : List (α → α)) (r : Rel α) :
    ∀ x y, congruenceCore ops r x y → r x y := by
  intro x y h
  exact h []

theorem congruenceCore_isCongruence
    {α : Type u} (ops : List (α → α)) (r : Rel α)
    (hr : IsEquivRel r) : Congruence ops (congruenceCore ops r) := by
  refine ⟨congruenceCore_isEquiv ops r hr, ?_⟩
  intro f hf x y hxy word
  exact hxy (f :: word)

theorem congruenceCore_greatest
    {α : Type u} (ops : List (α → α)) (r q : Rel α)
    (hq : Congruence ops q)
    (hqr : ∀ x y, q x y → r x y) :
    ∀ x y, q x y → congruenceCore ops r x y := by
  intro x y hxy word
  induction word with
  | nil => exact hqr x y hxy
  | cons f rest ih =>
      apply ih
      exact hq.2 f (by simp) x y hxy

theorem congruenceHull_isEquiv
    {α : Type u} (ops : List (α → α)) (r : Rel α) :
    IsEquivRel (congruenceHull ops r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x q hq hr
    exact hq.1.1 x
  · intro x y hxy q hq hr
    exact hq.1.2.1 (hxy q hq hr)
  · intro x y z hxy hyz q hq hr
    exact hq.1.2.2 (hxy q hq hr) (hyz q hq hr)

theorem relation_subset_congruenceHull
    {α : Type u} (ops : List (α → α)) (r : Rel α) :
    ∀ x y, r x y → congruenceHull ops r x y := by
  intro x y hxy q hq hr
  exact hr x y hxy

theorem congruenceHull_isCongruence
    {α : Type u} (ops : List (α → α)) (r : Rel α) :
    Congruence ops (congruenceHull ops r) := by
  refine ⟨congruenceHull_isEquiv ops r, ?_⟩
  intro f hf x y hxy q hq hr
  exact hq.2 f hf x y (hxy q hq hr)

theorem congruenceHull_least
    {α : Type u} (ops : List (α → α)) (r q : Rel α)
    (hq : Congruence ops q)
    (hrq : ∀ x y, r x y → q x y) :
    ∀ x y, congruenceHull ops r x y → q x y := by
  intro x y h
  exact h q hq hrq

theorem congruenceCore_eq_self_iff
    {α : Type u} (ops : List (α → α)) (r : Rel α)
    (hr : IsEquivRel r) :
    (∀ x y, congruenceCore ops r x y ↔ r x y) ↔ Congruence ops r := by
  constructor
  · intro h
    refine ⟨hr, ?_⟩
    intro f hf x y hxy
    apply (h (f x) (f y)).mp
    intro word
    exact (h x y).mpr hxy (f :: word)
  · intro hc x y
    constructor
    · exact congruenceCore_subset ops r x y
    · intro hxy word
      induction word with
      | nil => exact hxy
      | cons f rest ih =>
          exact ih (hc.2 f (by simp) x y hxy)

/-! ## Relative apartness (D1a, CM1/CM3, AB1/AB2) -/

def Symmetric {α : Type u} (r : Rel α) : Prop :=
  ∀ ⦃x y⦄, r x y → r y x

def Irreflexive {α : Type u} (r : Rel α) : Prop :=
  ∀ x, ¬ r x x

def Cotransitive {α : Type u} (r : Rel α) : Prop :=
  ∀ ⦃x y z⦄, r x z → r x y ∨ r y z

def Indist {α : Type u} (r : Rel α) : Rel α := fun x y => ¬ r x y

theorem indist_equivalence_of_cotransitive
    {α : Type u} (r : Rel α) (hirr : Irreflexive r)
    (hsym : Symmetric r) (hco : Cotransitive r) :
    IsEquivRel (Indist r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    exact hirr x
  · intro x y hxy hyx
    exact hxy (hsym hyx)
  · intro x y z hxy hyz hxz
    rcases hco hxz with h | h
    · exact hxy h
    · exact hyz h

inductive Point3 where | a | b | c deriving DecidableEq, Repr

def apart3 : Rel Point3
  | .a, .c => True
  | .c, .a => True
  | _, _ => False

theorem apart3_symmetric : Symmetric apart3 := by
  intro x y h
  cases x <;> cases y <;> cases h <;> trivial

theorem apart3_irreflexive : Irreflexive apart3 := by
  intro x h
  cases x <;> exact h

theorem a_indist_b : Indist apart3 .a .b := by intro h; exact h
theorem b_indist_c : Indist apart3 .b .c := by intro h; exact h
theorem a_not_indist_c : ¬ Indist apart3 .a .c := by intro h; exact h trivial

def laterPred : Point3 → Bool
  | .a => false | .b => true | .c => false

theorem relative_indist_does_not_imply_new_predicate_agreement :
    laterPred .a ≠ laterPred .b := by decide

/-! ## Static residual summaries and update stability (R2/F341) -/

def ResidualEq {H : Type u} {C : Type v} {D : Type w} {Y : Type z}
    (join : H → C → H) (eval : D → H → Y) (h h' : H) : Prop :=
  ∀ d c, eval d (join h c) = eval d (join h' c)

theorem residual_refl {H : Type u} {C : Type v} {D : Type w} {Y : Type z}
    (join : H → C → H) (eval : D → H → Y) (h : H) : ResidualEq join eval h h := by
  intro d c; rfl

theorem residual_symm {H : Type u} {C : Type v} {D : Type w} {Y : Type z}
    (join : H → C → H) (eval : D → H → Y) {h h' : H} :
    ResidualEq join eval h h' → ResidualEq join eval h' h := by
  intro hrel d c; exact (hrel d c).symm

theorem residual_trans {H : Type u} {C : Type v} {D : Type w} {Y : Type z}
    (join : H → C → H) (eval : D → H → Y) {h h' h'' : H} :
    ResidualEq join eval h h' → ResidualEq join eval h' h'' → ResidualEq join eval h h'' := by
  intro h1 h2 d c; exact (h1 d c).trans (h2 d c)

def RightStable {H : Type u} {C : Type v} {D : Type w} {Y : Type z}
    (join : H → C → H) (eval : D → H → Y) : Prop :=
  ∀ h h' a, ResidualEq join eval h h' →
    ResidualEq join eval (join h a) (join h' a)

theorem residual_update_stable
    {H : Type u} {C : Type v} {D : Type w} {Y : Type z}
    (join : H → C → H) (eval : D → H → Y) (stable : RightStable join eval)
    {h h' : H} (hh : ResidualEq join eval h h') (a : C) :
    ResidualEq join eval (join h a) (join h' a) := stable h h' a hh

/-! ## Reports, exact decoders, and obstruction repair (COGOPS D3/D4; F345)
    Classical choice is required only to define a total decoder on unused labels. -/

def FiberConstant {X : Type u} {R : Type v} {Y : Type w}
    (p : X → R) (q : X → Y) : Prop :=
  ∀ x y, p x = p y → q x = q y

theorem factor_through_iff_fiber_constant
    {X : Type u} {R : Type v} {Y : Type w} [Nonempty Y]
    (p : X → R) (q : X → Y) :
    (∃ decode : R → Y, ∀ x, decode (p x) = q x) ↔ FiberConstant p q := by
  constructor
  · rintro ⟨decode, hd⟩ x y hxy
    calc q x = decode (p x) := (hd x).symm
      _ = decode (p y) := congrArg decode hxy
      _ = q y := hd y
  · intro hf
    classical
    let default : Y := Classical.choice ‹Nonempty Y›
    let decode : R → Y := fun r =>
      if hr : ∃ x, p x = r then q (Classical.choose hr) else default
    refine ⟨decode, ?_⟩
    intro x
    dsimp [decode]
    have hx : ∃ x', p x' = p x := ⟨x, rfl⟩
    rw [dif_pos hx]
    exact (hf x (Classical.choose hx) (Classical.choose_spec hx).symm).symm

def CommonRepair {D : Type u} {W : Type v} {E : Type w}
    (report : D → W) (accept : D → E → Prop) : Prop :=
  ∀ w, (∃ d, report d = w) → ∃ e, ∀ d, report d = w → accept d e

def RepairSelector {D : Type u} {W : Type v} {E : Type w}
    (report : D → W) (accept : D → E → Prop) : Prop :=
  ∃ choose : {w : W // ∃ d, report d = w} → E,
    ∀ d, accept d (choose ⟨report d, ⟨d, rfl⟩⟩)

theorem repair_selector_iff_common_fiber
    {D : Type u} {W : Type v} {E : Type w}
    (report : D → W) (accept : D → E → Prop) :
    RepairSelector report accept ↔ CommonRepair report accept := by
  constructor
  · rintro ⟨choose, hchoose⟩ w ⟨d₀, hd₀⟩
    refine ⟨choose ⟨w, ⟨d₀, hd₀⟩⟩, ?_⟩
    intro d hd
    have hs : (⟨report d, ⟨d, rfl⟩⟩ : {w : W // ∃ d, report d = w}) =
        ⟨w, ⟨d₀, hd₀⟩⟩ := by
      apply Subtype.ext
      exact hd
    rw [← hs]
    exact hchoose d
  · intro hc
    classical
    refine ⟨(fun w => Classical.choose (hc w.1 w.2)), ?_⟩
    intro d
    exact Classical.choose_spec (hc (report d) ⟨d, rfl⟩) d rfl

inductive RepairDemand where | left | right deriving DecidableEq, Repr
inductive RepairOp where | opLeft | opRight deriving DecidableEq, Repr

def sameFailureReport (_ : RepairDemand) : Bool := true
def acceptRepair : RepairDemand → RepairOp → Prop
  | .left, .opLeft => True
  | .right, .opRight => True
  | _, _ => False

theorem complete_failure_report_not_repair_sufficient :
    sameFailureReport .left = sameFailureReport .right ∧
    ¬ ∃ e, acceptRepair .left e ∧ acceptRepair .right e := by
  constructor
  · rfl
  · intro h
    rcases h with ⟨e, h₁, h₂⟩
    cases e <;> cases h₁ <;> cases h₂

/-! ## Higher-arity obstruction family (D4/R5/AB5) -/

def ExcludedAnswer {n : Nat} (constraint answer : Fin n) : Prop := answer ≠ constraint

theorem proper_subfamily_has_witness {n : Nat} (S : Fin n → Prop) (j : Fin n)
    (missing : ¬ S j) : ∀ i, S i → ExcludedAnswer i j := by
  intro i hi hEq
  subst i
  exact missing hi

theorem full_excluded_family_inconsistent {n : Nat} :
    ¬ ∃ y : Fin n, ∀ i, ExcludedAnswer i y := by
  rintro ⟨y, hall⟩
  exact hall y rfl

inductive Constraint3 where | c1 | c2 | c3 deriving DecidableEq, Repr
inductive Answer3 where | a0 | a1 | a2 deriving DecidableEq, Repr

def acceptable3 : Constraint3 → Answer3 → Prop
  | .c1, .a1 => True | .c1, .a2 => True
  | .c2, .a0 => True | .c2, .a2 => True
  | .c3, .a0 => True | .c3, .a1 => True
  | _, _ => False

theorem pair12 : ∃ y, acceptable3 .c1 y ∧ acceptable3 .c2 y := ⟨.a2, trivial, trivial⟩
theorem pair13 : ∃ y, acceptable3 .c1 y ∧ acceptable3 .c3 y := ⟨.a1, trivial, trivial⟩
theorem pair23 : ∃ y, acceptable3 .c2 y ∧ acceptable3 .c3 y := ⟨.a0, trivial, trivial⟩

theorem triple_inconsistent :
    ¬ ∃ y, acceptable3 .c1 y ∧ acceptable3 .c2 y ∧ acceptable3 .c3 y := by
  rintro ⟨y, h1, h2, h3⟩
  cases y <;> cases h1 <;> cases h2 <;> cases h3

/-! ## Finite generation, invariants, and fixed-carrier escape (F353)
The exact invariant-escape equivalence is stated for all target-excluding closed
invariants, not only maximal ones. Candidate extensions are supplied. -/

inductive Generated {α : Type u} (ops : List (α → α)) (seed : α → Prop) : α → Prop
  | seed {x} : seed x → Generated ops seed x
  | apply {f x} : f ∈ ops → Generated ops seed x → Generated ops seed (f x)

def Closed {α : Type u} (ops : List (α → α)) (I : α → Prop) : Prop :=
  ∀ f, f ∈ ops → ∀ x, I x → I (f x)

def ExcludingInvariant {α : Type u} (ops : List (α → α)) (seed target I : α → Prop) : Prop :=
  (∀ x, seed x → I x) ∧ Closed ops I ∧ (∀ x, target x → ¬ I x)

def Reaches {α : Type u} (ops : List (α → α)) (seed target : α → Prop) : Prop :=
  ∃ x, target x ∧ Generated ops seed x

def Escapes {α : Type u} (added : List (α → α)) (I : α → Prop) : Prop :=
  ∃ f, f ∈ added ∧ ∃ x, I x ∧ ¬ I (f x)

theorem generated_invariant
    {α : Type u} (ops : List (α → α)) (seed I : α → Prop)
    (hs : ∀ x, seed x → I x) (hc : Closed ops I) :
    ∀ x, Generated ops seed x → I x := by
  intro x hx
  induction hx with
  | seed h => exact hs _ h
  | apply hf _ ih => exact hc _ hf _ ih

theorem target_reach_iff_escape_all_invariants
    {α : Type u} (old added allOps : List (α → α)) (seed target : α → Prop)
    (oldIn : ∀ f, f ∈ old → f ∈ allOps)
    (addedIn : ∀ f, f ∈ added → f ∈ allOps)
    (cover : ∀ f, f ∈ allOps → f ∈ old ∨ f ∈ added) :
    Reaches allOps seed target ↔
      ∀ I, ExcludingInvariant old seed target I → Escapes added I := by
  constructor
  · rintro ⟨t, ht, hg⟩ I hI
    by_contra hNo
    have hclosed : Closed allOps I.1 := by
      intro f hf x hx
      rcases cover f hf with ho | ha
      · exact hI.2.1 f (oldIn f ho) x hx
      · by_contra hn
        exact hNo ⟨f, ha, x, hx, hn⟩
    exact hI.2.2 t ht (generated_invariant allOps seed I.1 hI.1 hclosed t hg)
  · intro hall
    by_contra hNo
    let I : α → Prop := Generated allOps seed
    have hI : ExcludingInvariant old seed target I := by
      refine ⟨?_, ?_, ?_⟩
      · intro x hx; exact Generated.seed hx
      · intro f hf x hx; exact Generated.apply (oldIn f hf) hx
      · intro x ht hx; exact hNo ⟨x, ht, hx⟩
    obtain ⟨f, hf, x, hx, hnot⟩ := hall I hI
    exact hnot (Generated.apply (addedIn f hf) hx)

/-! ## Finite signed obstruction checker (F356). -/

abbrev Assignment3 := Fin 3 → Bool
inductive SignedLiteral where | free | isFalse | isTrue deriving DecidableEq, Repr
abbrev Signed3 := Fin 3 → SignedLiteral

def signedMatch (s : Signed3) (a : Assignment3) : Bool :=
  (s 0 == .free || (s 0 == .isFalse && !(a 0)) || (s 0 == .isTrue && a 0)) &&
  (s 1 == .free || (s 1 == .isFalse && !(a 1)) || (s 1 == .isTrue && a 1)) &&
  (s 2 == .free || (s 2 == .isFalse && !(a 2)) || (s 2 == .isTrue && a 2))

def feasible3b (a : Assignment3) : Bool :=
  (a 0 && !(a 1)) || (a 0 && a 1 && a 2)

def signedObstruction3 (s : Signed3) : Bool :=
  decide (∀ a : Assignment3, signedMatch s a = true → feasible3b a = false)

theorem signed_checker_sound (s : Signed3) (hs : signedObstruction3 s = true)
    (a : Assignment3) (hm : signedMatch s a = true) : feasible3b a = false :=
  of_decide_eq_true hs a hm

/-! ## Deterministic representation update law (C0/C1) -/

def runSource {X : Type u} {A : Type v} (step : A → X → X) : List A → X → X
  | [], x => x
  | a :: rest, x => runSource step rest (step a x)

def runMemory {Q : Type u} {A : Type v} (update : A → Q → Q) : List A → Q → Q
  | [], q => q
  | a :: rest, q => runMemory update rest (update a q)

theorem memory_simulates_source
    {X : Type u} {Q : Type v} {A : Type w}
    (step : A → X → X) (update : A → Q → Q) (encode : X → Q)
    (compat : ∀ a x, update a (encode x) = encode (step a x)) :
    ∀ actions x, runMemory update actions (encode x) = encode (runSource step actions x) := by
  intro actions
  induction actions with
  | nil => intro x; rfl
  | cons a rest ih =>
      intro x
      simp [runMemory, runSource, compat, ih]

theorem memory_readout_after_run
    {X : Type u} {Q : Type v} {A : Type w} {Y : Type z}
    (step : A → X → X) (update : A → Q → Q) (encode : X → Q)
    (decode : Q → Y) (target : X → Y)
    (compat : ∀ a x, update a (encode x) = encode (step a x))
    (read : ∀ x, decode (encode x) = target x) :
    ∀ actions x, decode (runMemory update actions (encode x)) =
      target (runSource step actions x) := by
  intro actions x
  rw [memory_simulates_source step update encode compat actions x]
  exact read _

/-! ## Finite countermodels: trace vs transition, anonymous retention,
    last-input-only output, and reversible learned operation. -/

inductive S3 where | s0 | s1 | s2 deriving DecidableEq, Repr

def transF : S3 → S3 | .s0 => .s1 | .s1 => .s1 | .s2 => .s2
def transG : S3 → S3 | .s0 => .s1 | .s1 => .s1 | .s2 => .s0

def iterate {α : Type u} (f : α → α) : Nat → α → α
  | 0, x => x
  | n+1, x => iterate f n (f x)

theorem trace_agrees_but_transition_differs :
    (∀ n, iterate transF n .s0 = iterate transG n .s0) ∧ transF .s2 ≠ transG .s2 := by
  constructor
  · intro n
    cases n with
    | zero => rfl
    | succ k =>
      induction k with
      | zero => rfl
      | succ k ih => simpa [iterate, transF, transG] using ih
  · decide

inductive Trajectory where | stable | swapped deriving DecidableEq, Repr
def anonymousReport (_ : Trajectory) : Bool × Bool := (false, true)
def trajectoryAnswer : Trajectory → Bool | .stable => false | .swapped => true

theorem same_anonymous_history_different_labeled_answer :
    anonymousReport .stable = anonymousReport .swapped ∧
    trajectoryAnswer .stable ≠ trajectoryAnswer .swapped := by
  constructor <;> decide

def bothBits (x y : Bool) : Bool := x != y

theorem last_input_cannot_determine_both_bits :
    ¬ ∃ g : Bool → Bool, ∀ x y, g y = bothBits x y := by
  rintro ⟨g, hg⟩
  have h0 := hg false true
  have h1 := hg true true
  simp [bothBits] at h0 h1
  cases h0.trans h1.symm

theorem last_input_demand_has_memoryless_solution :
    ∃ g : Bool → Bool, ∀ x y, g y = y := ⟨id, fun _ _ => rfl⟩

/-- Reversible acquisition gate: `encounter` adds a learned bit to a clean
register; `execute` uses it on every future input. -/
def xor (a b : Bool) : Bool := Bool.xor a b

def learnGate (e s x y : Bool) : Bool × Bool × Bool × Bool :=
  let s' := xor s e
  (e, s', x, xor y (s' && x))

def unlearnGate (e s x y : Bool) : Bool × Bool × Bool × Bool :=
  (e, xor s e, x, xor y (s && x))

theorem reversible_gate_left_inverse (e s x y : Bool) :
    unlearnGate (learnGate e s x y).1 (learnGate e s x y).2.1
      (learnGate e s x y).2.2.1 (learnGate e s x y).2.2.2 = (e,s,x,y) := by
  cases e <;> cases s <;> cases x <;> cases y <;> rfl

theorem learned_bit_computes_family (w x : Bool) :
    (learnGate w false x false).2.1 = w ∧
    (learnGate w false x false).2.2.2 = (w && x) := by
  cases w <;> cases x <;> decide

/-! ## Exact three-set obstruction, checker, and D4 nonleast report witness. -/

def acceptable3b : Constraint3 → Answer3 → Bool
  | .c1, .a1 => true | .c1, .a2 => true
  | .c2, .a0 => true | .c2, .a2 => true
  | .c3, .a0 => true | .c3, .a1 => true
  | _, _ => false

theorem checker_agrees (c : Constraint3) (a : Answer3) :
    acceptable3 c a ↔ acceptable3b c a = true := by
  cases c <;> cases a <;> rfl

end Anomalon.Foundations
