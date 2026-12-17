import Std

-- Lawvere, One, and Aleph
-- Final consolidation — 2026-12-16. Lean 4 / Std; target v4.33.0.
-- AuthorityEffect: None. GenesisEffect: None. Build status: NOT RUN.
-- Active base: Lawvere.lean, itself distilled from lawvere(1).lean.
-- The finite tagged-wire codec is not the strict packet grammar in SymbolGame.
-- No statement here interprets One as a type or supplies its first distinction.
--
--
-- Source: the two Lean blocks in `_ow/lawvere.lean`
-- (Git blob 53dabbdc6248c8a2c69a8128a2f1a07c4fb0b62d).
-- The evaluation and categorical results, historical bridge terms, separation
-- countermodels, lifts, metric bounds, and finite counts use the first block.
-- The G38 wire and finite verifier use sections 5 and 6 of the second block.
-- The categorical proof, Boolean countermodel and report bridge, plus finite
-- checker guards, incorporate DeepSeek proof and review suggestions.
--
-- The carrier types and evaluator in the theorems are mathematical terms in
-- Aleph. A general theorem about the total union is proved for the explicitly
-- constructed table over Nat. Finite checker verdicts record conditions checked
-- on their input. The second block's all-size enumerator equality and a theorem
-- connecting every checker verdict to the corresponding proposition remain open.

namespace LAWVERE

-- SECTION 1: LAWVERE'S THEOREM — EVALUATION FORM & FINITE-PRODUCT CATEGORIES

namespace Core

universe u v

/-- Local diagonal-point terms: only agreement `E a a = t (E a a)` at a single
    index `a` is used to obtain a fixed point of `t`. -/
theorem fixed_of_diag_point {A : Type u} {Y : Type v}
    (E : A → A → Y) (t : Y → Y) (a : A) (h : E a a = t (E a a)) :
    ∃ y : Y, t y = y :=
  ⟨E a a, h.symm⟩

/-- Local row representability of `d_t(x) = t (E x x)` yields a fixed point of `t`. -/
theorem fixed_of_diag_repr {A : Type u} {Y : Type v}
    (E : A → A → Y) (t : Y → Y)
    (h : ∃ a : A, ∀ x : A, E a x = t (E x x)) :
    ∃ y : Y, t y = y :=
  let ⟨a, ha⟩ := h
  fixed_of_diag_point E t a (ha a)

/-- LV-01: Full row representability implies every endomorphism of `Y` has a fixed point. -/
theorem lawvere_eval {A : Type u} {Y : Type v}
    (E : A → A → Y)
    (cover : ∀ g : A → Y, ∃ a : A, ∀ x : A, E a x = g x)
    (t : Y → Y) :
    ∃ y : Y, t y = y :=
  fixed_of_diag_repr E t (cover (fun x => t (E x x)))

/-- LV-02 (strong pointwise form): Every row `a` disagrees with `d_t` at coordinate `a`. -/
theorem diagonal_missing_pointwise {A : Type u} {Y : Type v}
    (E : A → A → Y) (t : Y → Y) (free : ∀ y : Y, t y ≠ y) :
    ∀ a : A, t (E a a) ≠ E a a :=
  fun a => free (E a a)

/-- LV-02 (non-representability): No row of `E` represents `d_t`. -/
theorem diagonal_not_represented {A : Type u} {Y : Type v}
    (E : A → A → Y) (t : Y → Y) (free : ∀ y : Y, t y ≠ y) :
    ¬ (∃ a : A, ∀ x : A, E a x = t (E x x)) :=
  fun ⟨a, ha⟩ => free (E a a) (ha a).symm

/-- Contrapositive of LV-01: Existence of a fixed-point-free endomorphism obstructs
    full row representability. -/
theorem no_full_cover_of_fpf {A : Type u} {Y : Type v}
    (E : A → A → Y) (t : Y → Y) (free : ∀ y : Y, t y ≠ y) :
    ¬ (∀ g : A → Y, ∃ a : A, ∀ x : A, E a x = g x) :=
  fun cover =>
    let ⟨y, hy⟩ := lawvere_eval E cover t
    free y hy

end Core

namespace Categorical

universe u v

set_option linter.checkUnivs false in
/-- A category with a terminal object and binary products. -/
structure FinProdCat where
  Obj : Type u
  Hom : Obj → Obj → Type v
  id : ∀ A : Obj, Hom A A
  comp : ∀ {A B C : Obj}, Hom B C → Hom A B → Hom A C
  id_comp : ∀ {A B : Obj} (f : Hom A B), comp (id B) f = f
  comp_id : ∀ {A B : Obj} (f : Hom A B), comp f (id A) = f
  comp_assoc : ∀ {A B C D : Obj} (h : Hom C D) (g : Hom B C) (f : Hom A B),
    comp h (comp g f) = comp (comp h g) f
  term : Obj
  bang : ∀ A : Obj, Hom A term
  bang_unique : ∀ {A : Obj} (f : Hom A term), f = bang A
  prod : Obj → Obj → Obj
  fst : ∀ {A B : Obj}, Hom (prod A B) A
  snd : ∀ {A B : Obj}, Hom (prod A B) B
  pair : ∀ {X A B : Obj}, Hom X A → Hom X B → Hom X (prod A B)
  fst_pair : ∀ {X A B : Obj} (f : Hom X A) (g : Hom X B), comp fst (pair f g) = f
  snd_pair : ∀ {X A B : Obj} (f : Hom X A) (g : Hom X B), comp snd (pair f g) = g
  pair_unique : ∀ {X A B : Obj} (h : Hom X (prod A B)),
    pair (comp fst h) (comp snd h) = h

def diag (C : FinProdCat) (A : C.Obj) : C.Hom A (C.prod A A) :=
  C.pair (C.id A) (C.id A)

theorem pair_comp (C : FinProdCat) {Z X A B : C.Obj}
    (f : C.Hom X A) (g : C.Hom X B) (k : C.Hom Z X) :
    C.comp (C.pair f g) k = C.pair (C.comp f k) (C.comp g k) := by
  rw [← C.pair_unique (C.comp (C.pair f g) k)]
  rw [C.comp_assoc, C.fst_pair, C.comp_assoc, C.snd_pair]

/-- Categorical Lawvere Theorem requiring ONLY finite products and weak point-surjectivity
    of `E : A × A → Y` (no Cartesian closure required). -/
theorem cat_lawvere (C : FinProdCat) {A Y : C.Obj}
    (E : C.Hom (C.prod A A) Y)
    (weakPointSurj : ∀ g : C.Hom A Y,
      ∃ a : C.Hom C.term A, C.comp E (C.pair (C.comp a (C.bang A)) (C.id A)) = g)
    (t : C.Hom Y Y) :
    ∃ y : C.Hom C.term Y, C.comp t y = y := by
  let dt : C.Hom A Y := C.comp t (C.comp E (diag C A))
  let ⟨a, ha⟩ := weakPointSurj dt
  refine ⟨C.comp E (C.pair a a), ?_⟩
  have hdiag_a : C.comp (diag C A) a = C.pair a a := by
    unfold diag
    rw [pair_comp, C.id_comp]
  have hbang : C.comp (C.bang A) a = C.id C.term :=
    Eq.trans (C.bang_unique (C.comp (C.bang A) a)) (C.bang_unique (C.id C.term)).symm
  have hrow_a : C.comp (C.pair (C.comp a (C.bang A)) (C.id A)) a = C.pair a a := by
    rw [pair_comp, C.id_comp, ← C.comp_assoc, hbang, C.comp_id]
  have hAssoc :
      C.comp t (C.comp E (C.comp (diag C A) a)) = C.comp dt a := by
    rw [C.comp_assoc E (diag C A) a,
        C.comp_assoc t (C.comp E (diag C A)) a]
  calc C.comp t (C.comp E (C.pair a a))
      = C.comp t (C.comp E (C.comp (diag C A) a)) := by rw [hdiag_a]
    _ = C.comp dt a := hAssoc
    _ = C.comp (C.comp E (C.pair (C.comp a (C.bang A)) (C.id A))) a := by rw [← ha]
    _ = C.comp E (C.comp (C.pair (C.comp a (C.bang A)) (C.id A)) a) := by rw [← C.comp_assoc]
    _ = C.comp E (C.pair a a) := by rw [hrow_a]

/-- Countermodel (Section 2): An epimorphism is NOT a substitute for weak point-surjectivity.
    In `ℤ/2`-Sets (sets equipped with an involution), `f : Bool_swap → Unit_triv` is
    an epimorphism (right-cancellative), yet `Unit_triv` has a global point while
    `Bool_swap` has NO global points (no fixed points of `!`). -/
structure Z2Set where
  carrier : Type
  act : carrier → carrier
  involutive : ∀ x, act (act x) = x

structure Z2Hom (X Y : Z2Set) where
  fn : X.carrier → Y.carrier
  equivar : ∀ x, fn (X.act x) = Y.act (fn x)

def z2Term : Z2Set := ⟨Unit, fun _ => (), fun x => by cases x; rfl⟩
def z2Swap : Z2Set := ⟨Bool, fun b => !b, fun b => by cases b <;> rfl⟩

def epiSwapToTerm : Z2Hom z2Swap z2Term := ⟨fun _ => (), fun _ => rfl⟩

theorem epiSwapToTerm_is_epi :
    ∀ (Z : Z2Set) (g₁ g₂ : Z2Hom z2Term Z),
      (∀ x, g₁.fn (epiSwapToTerm.fn x) = g₂.fn (epiSwapToTerm.fn x)) →
      (∀ u, g₁.fn u = g₂.fn u) :=
  fun _ _ _ h _ => h false

theorem epiSwapToTerm_not_point_surjective :
    ¬ (∃ a : Z2Hom z2Term z2Swap, epiSwapToTerm.fn (a.fn ()) = ()) := by
  intro ⟨a, _⟩
  have h := a.equivar ()
  dsimp only [z2Term, z2Swap] at h
  cases hval : a.fn () <;> simp [hval] at h

end Categorical

-- SECTION 2: CORRECTIONS TO HISTORICAL SOURCES & CLASSICAL BRIDGES

namespace HistoricalCorrections

/-- Section 3 Table: Three Boolean rows have `8³ = 512` total maps and `8·7·6 = 336`
    injective maps, NOT `3! = 6`. -/
theorem three_bool_rows_map_counts :
    (2 ^ 3) ^ 3 = 512 ∧ 8 * 7 * 6 = 336 ∧ 3 * 2 * 1 = 6 := by
  decide

/-- Section 3 Table: `id : Y → Y` has a fixed point iff `Y` is inhabited. -/
theorem id_no_fixed_point_on_empty : ¬ ∃ y : Empty, id y = y :=
  fun ⟨y, _⟩ => Empty.elim y

theorem id_has_fixed_point_of_inhabited {Y : Type} (y0 : Y) : ∃ y : Y, id y = y :=
  ⟨y0, rfl⟩

/-- Section 3 Table: The finite carrier `Fin n` has a fixed-point-free endomorphism
    exactly when `n ≠ 1` (including `n = 0`, refuting the historical `|Y| ≥ 2` claim). -/
theorem fin_has_fpf_iff_ne_one (n : Nat) :
    (∃ t : Fin n → Fin n, ∀ y : Fin n, t y ≠ y) ↔ n ≠ 1 := by
  constructor
  · intro ⟨t, ht⟩ h1
    subst h1
    have h0 := ht ⟨0, by decide⟩
    apply h0
    apply Fin.ext
    have hlt := (t ⟨0, by decide⟩).isLt
    omega
  · intro hne1
    cases n with
    | zero => exact ⟨id, fun y => Fin.elim0 y⟩
    | succ m =>
        cases m with
        | zero => exact False.elim (hne1 rfl)
        | succ k =>
            refine ⟨fun y => ⟨(y.val + 1) % (k + 2), Nat.mod_lt _ (by omega)⟩, ?_⟩
            intro y heq
            have hval : (y.val + 1) % (k + 2) = y.val := congrArg Fin.val heq
            have hlt : y.val < k + 2 := y.isLt
            if h : y.val + 1 < k + 2 then
              rw [Nat.mod_eq_of_lt h] at hval
              omega
            else
              have heq_top : y.val + 1 = k + 2 := by omega
              rw [heq_top, Nat.mod_self] at hval
              omega

/-- Classical Bridge 1 (Cantor): Non-surjectivity onto `A → Bool`, including `A = Empty`. -/
theorem cantor_non_surjective {A : Type} (E : A → A → Bool) :
    ¬ (∀ g : A → Bool, ∃ a : A, ∀ x : A, E a x = g x) :=
  Core.no_full_cover_of_fpf E (fun b => !b) (fun b => by cases b <;> decide)

theorem cantor_empty_case (E : Empty → Empty → Bool) :
    ¬ (∀ g : Empty → Bool, ∃ a : Empty, ∀ x : Empty, E a x = g x) :=
  cantor_non_surjective E

/-- Classical Bridge 2 (Russell): Expressed with a membership evaluator `mem : U → U → Prop`
    and diagonal comprehension (NOT the unsupported `V^V = V` identification). -/
theorem russell_comprehension_obstruction {U : Type} (mem : U → U → Prop) :
    ¬ (∃ r : U, ∀ x : U, mem x r ↔ ¬ mem x x) := by
  intro ⟨r, hr⟩
  have hrr := hr r
  have hnot : ¬ mem r r := fun h => (hrr.mp h) h
  exact hnot (hrr.mpr hnot)

/-- Classical Bridge 3 (Gödel): Explicit proof-theoretic bridge separating
    object-language negation from metatheoretic non-provability, and unprovability
    of `G` from unrefutability of `G`. -/
structure FormalProofBridge (Code : Type) where
  Prov : Code → Prop
  Neg : Code → Code
  TrueP : Code → Prop
  G : Code
  diag_lemma : TrueP G ↔ ¬ Prov G

theorem goedel_unprovable {Code : Type} (B : FormalProofBridge Code)
    (hSoundG : B.Prov B.G → B.TrueP B.G) :
    ¬ B.Prov B.G :=
  fun hp => (B.diag_lemma.mp (hSoundG hp)) hp

theorem goedel_unrefutable {Code : Type} (B : FormalProofBridge Code)
    (hSoundG : B.Prov B.G → B.TrueP B.G)
    (hSoundNegG : B.Prov (B.Neg B.G) → ¬ B.TrueP B.G) :
    ¬ B.Prov (B.Neg B.G) :=
  fun hpn => hSoundNegG hpn (B.diag_lemma.mpr (goedel_unprovable B hSoundG))

/-- Countermodel showing unprovability of `G` alone does NOT entail `¬ Prov (Neg G)`
    without the additional soundness/1-consistency hypothesis on `Neg G`. -/
def unsoundForNegModel : FormalProofBridge Bool where
  Prov b := b = true
  Neg b := !b
  TrueP b := b = false
  G := false
  diag_lemma := by decide

theorem goedel_needs_extra_soundness_for_unrefutability :
    ¬ unsoundForNegModel.Prov unsoundForNegModel.G ∧
    unsoundForNegModel.Prov (unsoundForNegModel.Neg unsoundForNegModel.G) := by
  constructor
  · intro h
    cases h
  · rfl

/-- Classical Bridge 4 (Turing): Refutation of an assumed TOTAL halting decider `H`,
    distinct from partial universal evaluation. -/
theorem turing_no_total_halting_decider {Prog : Type}
    (Halts : Prog → Prog → Prop)
    (H : Prog → Prog → Bool)
    (hTotalCorrect : ∀ e x : Prog, H e x = true ↔ Halts e x)
    (D : Prog)
    (hOpposite : ∀ e : Prog, Halts D e ↔ H e e = false) :
    False := by
  cases hDD : H D D with
  | true =>
      have hH : Halts D D := (hTotalCorrect D D).mp hDD
      have hf : H D D = false := (hOpposite D).mp hH
      rw [hDD] at hf
      contradiction
  | false =>
      have hH : Halts D D := (hOpposite D).mpr hDD
      have ht : H D D = true := (hTotalCorrect D D).mpr hH
      rw [hDD] at ht
      contradiction

end HistoricalCorrections

-- SECTION 3: MISSING IMAGE VS. REPORT COLLISION (LV-Q03)

namespace ObstructionSeparation

def MissingImage {A Y : Type} (E : A → A → Y) (g : A → Y) : Prop :=
  ¬ (∃ a : A, ∀ x : A, E a x = g x)

def ProjectionObstruction {X R Z : Type} (π : X → R) (q : X → Z) : Prop :=
  ∃ x y : X, π x = π y ∧ q x ≠ q y

/-- Countermodel 1: Missing diagonal representation WITHOUT any projection obstruction
    under a lossless report `π = id`. -/
theorem missing_image_without_projection_obstruction :
    let E : Bool → Bool → Bool := fun _ _ => false
    let d : Bool → Bool := fun x => !(E x x)
    MissingImage E d ∧ ¬ ProjectionObstruction (id : (Bool → Bool) → (Bool → Bool)) (fun g => g false) := by
  refine ⟨Core.diagonal_not_represented (fun _ _ => false) (fun b => !b) (fun b => by cases b <;> decide), ?_⟩
  intro ⟨x, y, hxy, hne⟩
  exact hne (congrArg (fun g => g false) hxy)

/-- Countermodel 2: Projection obstruction WITHOUT any missing image
    (on `Y = Unit`, every function `Bool → Unit` is represented). -/
theorem projection_obstruction_without_missing_image :
    let E : Bool → Bool → Unit := fun _ _ => ()
    (∀ g : Bool → Unit, ¬ MissingImage E g) ∧
    ProjectionObstruction (fun _ : Bool => ()) (id : Bool → Bool) := by
  refine ⟨?_, ⟨false, true, rfl, by decide⟩⟩
  intro g hmiss
  exact hmiss ⟨false, fun x => by cases g x; rfl⟩

/-- Bridge Theorem: When a constant report `π` classifies all queries identically while
    the demand `q` distinguishes representability under `E`, any represented row `E a0`
    paired with the missing diagonal `d_t` induces an explicit `ProjectionObstruction`. -/
theorem constant_report_induces_projection_obstruction {A Y : Type}
    (E : A → A → Y) (a0 : A) (t : Y → Y) (free : ∀ y : Y, t y ≠ y) :
    ProjectionObstruction
      (fun _ : (A → Y) => ())
      (fun g : (A → Y) => ∃ a : A, ∀ x : A, E a x = g x) := by
  refine ⟨E a0, (fun x => t (E x x)), rfl, ?_⟩
  intro heq
  have hrep : ∃ a : A, ∀ x : A, E a x = E a0 x := ⟨a0, fun _ => rfl⟩
  have hdiag : ∃ a : A, ∀ x : A, E a x = t (E x x) := Eq.mp heq hrep
  exact Core.diagonal_not_represented E t free hdiag

end ObstructionSeparation

-- SECTION 4: FINITE LIFT (LV-03) & STAGED CHAIN SURVIVAL (LV-Q04, LV-Q06)

namespace FiniteLiftAndChain

/-- Typed lift with partial retraction obeying the Old-Image Law. -/
structure TypedLift (A B : Type) where
  lift : A → B
  forget : B → Option A
  old_image_law : ∀ a : A, forget (lift a) = some a

def optionLift (A : Type) : TypedLift A (Option A) where
  lift := some
  forget := id
  old_image_law _ := rfl

/-- General LV-03 Construction:
    Extend index carrier `A` to `Option A` (`some a` = old, `none` = new),
    preserve all old evaluations, represent the old diagonal on all old columns,
    and fill the new column arbitrarily with `filler : Y`. -/
def liftTable {A Y : Type} (E : A → A → Y) (t : Y → Y) (filler : Y) :
    Option A → Option A → Y
  | some a, some x => E a x
  | none,   some x => t (E x x)
  | _,      none   => filler

theorem liftTable_preserves_old {A Y : Type} (E : A → A → Y) (t : Y → Y) (filler : Y) :
    ∀ a x : A, liftTable E t filler (some a) (some x) = E a x :=
  fun _ _ => rfl

theorem liftTable_represents_old_diag {A Y : Type} (E : A → A → Y) (t : Y → Y) (filler : Y) :
    ∀ x : A, liftTable E t filler none (some x) = t (E x x) :=
  fun _ => rfl

theorem liftTable_still_misses_new_diag {A Y : Type}
    (E : A → A → Y) (t : Y → Y) (filler : Y) (free : ∀ y : Y, t y ≠ y) :
    ¬ (∃ a : Option A, ∀ x : Option A,
      liftTable E t filler a x = t (liftTable E t filler x x)) :=
  Core.diagonal_not_represented (liftTable E t filler) t free

-- --- Concrete Section 5.1 Positive Control (`E₂` → `E₃`) ---

def E2 : Fin 2 → Fin 2 → Bool
  | ⟨0, _⟩, _ => false
  | ⟨1, _⟩, _ => true

def E3 : Fin 3 → Fin 3 → Bool
  | ⟨0, _⟩, _      => false
  | ⟨1, _⟩, ⟨0, _⟩ => true
  | ⟨1, _⟩, ⟨1, _⟩ => true
  | ⟨1, _⟩, ⟨2, _⟩ => false
  | ⟨2, _⟩, ⟨0, _⟩ => true
  | ⟨2, _⟩, ⟨1, _⟩ => false
  | ⟨2, _⟩, ⟨2, _⟩ => false

theorem section51_concrete_lift_verified :
    -- E₂ misses d₂ = (true, false)
    (∀ a : Fin 2, ¬ (∀ x : Fin 2, E2 a x = !(E2 x x))) ∧
    -- E₃ preserves E₂ on old indices {0, 1}
    (∀ a x : Fin 2, E3 ⟨a.val, by omega⟩ ⟨x.val, by omega⟩ = E2 a x) ∧
    -- Row 2 of E₃ represents d₂ on old columns {0, 1}
    (∀ x : Fin 2, E3 ⟨2, by decide⟩ ⟨x.val, by omega⟩ = !(E2 x x)) ∧
    -- E₃ still misses its own diagonal d₃ = (true, false, true)
    (∀ a : Fin 3, ¬ (∀ x : Fin 3, E3 a x = !(E3 x x))) := by
  decide

-- --- LV-Q06: Infinite Staged Tower Where Every Stage's Diagonal Is Escaped,
-- Yet the Total Union Still Misses Its Global Diagonal ---

/-- Constructive total union table over `Nat` whose stage `n` is `{0, ..., n+1}`:
    Row `n + 2` represents stage `n`'s diagonal on every old column `x < n + 2`. -/
def towerEval (r c : Nat) : Bool :=
  match r with
  | 0 => false
  | 1 => true
  | k + 2 =>
      if _h : c < k + 2 then !(towerEval c c) else false
termination_by r

theorem towerEval_stage_diagonal_escaped (n x : Nat) (hx : x < n + 2) :
    towerEval (n + 2) x = !(towerEval x x) := by
  rw [towerEval]
  simp [hx]

/-- Even though EVERY finite stage's diagonal is represented at the very next stage,
    the total union table `towerEval : Nat → Nat → Bool` STILL misses its global diagonal! -/
theorem towerEval_union_still_misses_global_diagonal :
    ¬ (∃ a : Nat, ∀ x : Nat, towerEval a x = !(towerEval x x)) :=
  Core.diagonal_not_represented towerEval (fun b => !b) (fun b => by cases b <;> decide)

end FiniteLiftAndChain

-- SECTION 5: ESCAPES & WHAT EACH ESCAPE COSTS (LV-Q02, LV-Q05, LV-Q11)

namespace EscapesAndCosts

-- --- Escape 1: Refusal / Partiality (`Bool → Option Bool`, Section 5.2, LV-Q05) ---

def optNot : Option Bool → Option Bool
  | none => none
  | some b => some (!b)

theorem optNot_unique_fixed (y : Option Bool) : optNot y = y ↔ y = none := by
  cases y with
  | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | some b =>
      cases b <;> simp [optNot]

/-- Negative Control (LV-Q05): If an extended table represents its own `optNot`-diagonal
    at row `a`, then `E a a` MUST be refusal `none` — it cannot produce a Boolean truth value. -/
theorem refusal_diagonal_forces_none {A : Type}
    (E : A → A → Option Bool) (a : A)
    (hrepr : ∀ x : A, E a x = optNot (E x x)) :
    E a a = none :=
  (optNot_unique_fixed (E a a)).mp (hrepr a).symm

/-- No total Boolean decoder `dec : Option Bool → Bool` can preserve the complement twist
    across the refusal fixed point `none`. -/
theorem no_boolean_decoder_commuting_with_optNot :
    ¬ (∃ dec : Option Bool → Bool, ∀ y : Option Bool, dec (optNot y) = !(dec y)) := by
  intro ⟨dec, hcomm⟩
  have h := hcomm none
  dsimp only [optNot] at h
  cases hval : dec none <;> simp [hval] at h

-- --- Escape 2: Restricted Question Class (LV-Q02) ---

def IsConstant {A Y : Type} (g : A → Y) : Prop :=
  ∃ c : Y, ∀ x : A, g x = c

def constTable : Bool → Bool → Bool := fun a _ => a

/-- Positive Control (LV-Q02): Every constant question is represented,
    and no contradiction occurs because `d_not` leaves the specified question class. -/
theorem restricted_constant_questions_represented :
    (∀ g : Bool → Bool, IsConstant g → ∃ a : Bool, ∀ x : Bool, constTable a x = g x) ∧
    ¬ IsConstant (fun x : Bool => !(constTable x x)) := by
  constructor
  · intro g ⟨c, hc⟩
    exact ⟨c, fun x => (hc x).symm⟩
  · intro ⟨c, hc⟩
    have hf := hc false
    have ht := hc true
    dsimp only [constTable] at hf ht
    cases c <;> simp at hf ht

-- --- Escape 3: Removing Unrestricted Diagonal Reuse (`Row ≠ Col`, LV-Q01 / LV-Q11) ---

def bipartiteTable : Fin 4 → Fin 2 → Bool
  | ⟨0, _⟩, ⟨0, _⟩ => false
  | ⟨0, _⟩, ⟨1, _⟩ => false
  | ⟨1, _⟩, ⟨0, _⟩ => false
  | ⟨1, _⟩, ⟨1, _⟩ => true
  | ⟨2, _⟩, ⟨0, _⟩ => true
  | ⟨2, _⟩, ⟨1, _⟩ => false
  | ⟨3, _⟩, ⟨0, _⟩ => true
  | ⟨3, _⟩, ⟨1, _⟩ => true

/-- Separating Rows from Columns removes diagonal self-application (`Δ`), allowing
    100% surjective representation of `Fin 2 → Bool` alongside fixed-point-free `not`. -/
theorem bipartite_full_cover_without_diagonal_reuse :
    ∀ g : Fin 2 → Bool, ∃ r : Fin 4, ∀ c : Fin 2, bipartiteTable r c = g c := by
  intro g
  cases h0 : g ⟨0, by decide⟩ <;> cases h1 : g ⟨1, by decide⟩
  · refine ⟨⟨0, by decide⟩, fun c => ?_⟩
    match c with | ⟨0, _⟩ => exact h0.symm | ⟨1, _⟩ => exact h1.symm
  · refine ⟨⟨1, by decide⟩, fun c => ?_⟩
    match c with | ⟨0, _⟩ => exact h0.symm | ⟨1, _⟩ => exact h1.symm
  · refine ⟨⟨2, by decide⟩, fun c => ?_⟩
    match c with | ⟨0, _⟩ => exact h0.symm | ⟨1, _⟩ => exact h1.symm
  · refine ⟨⟨3, by decide⟩, fun c => ?_⟩
    match c with | ⟨0, _⟩ => exact h0.symm | ⟨1, _⟩ => exact h1.symm

end EscapesAndCosts

-- SECTION 6: QUANTITATIVE METRIC OBSTRUCTION & ZERO-INFIMUM COUNTEREXAMPLE
-- (LV-04, SECTION 5.3, LV-Q07)

namespace QuantitativeMetric

structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den
  deriving Repr

namespace Q
def zero : Q := ⟨0, 1, Nat.zero_lt_one⟩
def one : Q := ⟨1, 1, Nat.zero_lt_one⟩
def Equiv (a b : Q) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)
def le (a b : Q) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def lt (a b : Q) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

instance (a b : Q) : Decidable (Equiv a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))
instance (a b : Q) : Decidable (le a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))
instance (a b : Q) : Decidable (lt a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

def sub (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + (-b.num) * (a.den : Int), a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

def abs (a : Q) : Q := ⟨(a.num.natAbs : Int), a.den, a.den_pos⟩

def half (a : Q) : Q := ⟨a.num, 2 * a.den, Nat.mul_pos (by decide) a.den_pos⟩

theorem le_refl (a : Q) : le a a := Int.le_refl _

theorem int_le_of_mul_pos {a b c : Int} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  if hab : a ≤ b then exact hab
  else
    have hba : b + 1 ≤ a := by omega
    have hm := Int.mul_le_mul_of_nonneg_right hba (by omega : (0 : Int) ≤ c)
    rw [Int.add_mul, Int.one_mul] at hm
    omega

theorem le_trans {a b c : Q} (hab : le a b) (hbc : le b c) : le a c := by
  unfold le at *
  have hb : (0 : Int) < (b.den : Int) := by have := b.den_pos; omega
  apply int_le_of_mul_pos hb
  have h1 := Int.mul_le_mul_of_nonneg_right hab (by omega : (0 : Int) ≤ (c.den : Int))
  have h2 := Int.mul_le_mul_of_nonneg_right hbc (by omega : (0 : Int) ≤ (a.den : Int))
  have e1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
  have e2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have e3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  rw [e1]; rw [e2] at h1; rw [e3] at h2
  exact Int.le_trans h1 h2
end Q

/-- A downstream nonnegative rational-valued distance interface. Metric axioms
are not required by this bound and are not asserted here. -/
structure QMetric (Y : Type) where
  dist : Y → Y → Q
  dist_nonneg : ∀ x y : Y, Q.le Q.zero (dist x y)

/-- LV-04: A uniform displacement lower bound `ε ≤ d(y, t(y))` for all `y` forces
    every row `a`'s uniform diagonal error `R_t(a) ≥ d(E(a,a), t(E(a,a))) ≥ ε`. -/
theorem lv04_uniform_lower_bound {A Y : Type} (M : QMetric Y)
    (E : A → A → Y) (t : Y → Y) (eps bound : Q) (a : A)
    (hDisp : ∀ y : Y, Q.le eps (M.dist y (t y)))
    (hUniform : ∀ x : A, Q.le (M.dist (E a x) (t (E x x))) bound) :
    Q.le eps bound :=
  Q.le_trans (hDisp (E a a)) (hUniform a)

/-- Positive Control (Section 5.3): Discrete metric on `Bool` with complement yields `ε = 1`. -/
def boolDiscreteMetric : QMetric Bool where
  dist b₁ b₂ := if b₁ == b₂ then Q.zero else Q.one
  dist_nonneg b₁ b₂ := by cases b₁ <;> cases b₂ <;> decide

theorem bool_discrete_displacement_one :
    ∀ b : Bool, Q.le Q.one (boolDiscreteMetric.dist b (!b)) := by
  intro b; cases b <;> decide

/-- Zero-Infimum Counterexample (Section 5.3):
    On `Y = (0, 1] ∩ ℚ`, `t(y) = y / 2` is fixed-point-free, yet `inf_y |y - t(y)| = 0`. -/
abbrev UnitIntervalQ := { q : Q // Q.lt Q.zero q ∧ Q.le q Q.one }

def tHalf (y : UnitIntervalQ) : UnitIntervalQ :=
  ⟨Q.half y.val,
   by
     have hpos := y.property.1
     unfold Q.lt Q.zero at hpos ⊢; unfold Q.half; dsimp only at hpos ⊢
     omega,
   by
     have hle := y.property.2
     have hd := y.val.den_pos
     unfold Q.le Q.one at hle ⊢; unfold Q.half; dsimp only at hle ⊢
     omega⟩

theorem tHalf_fixed_point_free : ∀ y : UnitIntervalQ, ¬ Q.Equiv (tHalf y).val y.val := by
  intro ⟨⟨n, d, hd⟩, hpos, _⟩ heq
  unfold Q.Equiv tHalf Q.half at heq; dsimp only at heq
  unfold Q.lt Q.zero at hpos; dsimp only at hpos
  rw [Int.natCast_mul] at heq
  have h2 : ((2 : Nat) : Int) * (d : Int) = (d : Int) + (d : Int) := by omega
  rw [h2, Int.mul_add] at heq
  have hnd : 0 < n * (d : Int) := Int.mul_pos (by omega) (by omega)
  omega

private theorem half_step_lt (y : UnitIntervalQ) (δ : Q) (hδ : Q.lt Q.zero δ)
    (hle : Q.le y.val δ) :
    Q.lt (Q.abs (Q.sub y.val (tHalf y).val)) δ := by
  match y with
  | ⟨⟨n, d, hd⟩, hpos, _⟩ =>
      unfold Q.lt Q.zero at hpos hδ; dsimp only at hpos hδ
      unfold Q.le at hle; dsimp only at hle
      unfold Q.lt Q.abs Q.sub tHalf Q.half; dsimp only
      have hnum : n * ((2 * d : Nat) : Int) + (-n) * (d : Int) = n * (d : Int) := by
        rw [Int.natCast_mul, Int.neg_mul]
        have h2 : ((2 : Nat) : Int) * (d : Int) = (d : Int) + (d : Int) := by omega
        rw [h2, Int.mul_add]
        omega
      rw [hnum]
      have hnd_pos : 0 < n * (d : Int) := Int.mul_pos (by omega) (by omega)
      have habs_eq : ((n * (d : Int)).natAbs : Int) = n * (d : Int) := by
        cases hnd : n * (d : Int) with
        | ofNat k => rfl
        | negSucc k => rw [hnd] at hnd_pos; omega
      rw [habs_eq, Int.natCast_mul, Int.natCast_mul]
      have hm := Int.mul_le_mul_of_nonneg_right hle (by omega : (0 : Int) ≤ (d : Int))
      have eL : n * (d : Int) * (δ.den : Int) = n * (δ.den : Int) * (d : Int) := by
        rw [Int.mul_assoc, Int.mul_comm (d : Int) (δ.den : Int), ← Int.mul_assoc]
      have eR : δ.num * ((d : Int) * (((2 : Nat) : Int) * (d : Int))) =
                δ.num * (d : Int) * (d : Int) + δ.num * (d : Int) * (d : Int) := by
        have h2 : ((2 : Nat) : Int) * (d : Int) = (d : Int) + (d : Int) := by omega
        rw [h2, Int.mul_add, Int.mul_add, Int.mul_assoc]
      have hposR : 0 < δ.num * (d : Int) * (d : Int) :=
        Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
      rw [eL, eR]
      omega

/-- Constructive proof that `inf_{y ∈ (0, 1] ∩ ℚ} |y - y/2| = 0`:
    for every rational `δ > 0`, there exists `y ∈ (0, 1] ∩ ℚ` with `|y - tHalf(y)| < δ`. -/
theorem tHalf_infimum_displacement_zero :
    ∀ δ : Q, Q.lt Q.zero δ → ∃ y : UnitIntervalQ, Q.lt (Q.abs (Q.sub y.val (tHalf y).val)) δ := by
  intro δ hδ
  if hle1 : Q.le δ Q.one then
    exact ⟨⟨δ, hδ, hle1⟩, half_step_lt ⟨δ, hδ, hle1⟩ δ hδ (Q.le_refl δ)⟩
  else
    have h1le : Q.le Q.one δ := by
      unfold Q.le at hle1 ⊢; omega
    let y1 : UnitIntervalQ := ⟨Q.one, by decide, Q.le_refl Q.one⟩
    exact ⟨y1, half_step_lt y1 δ hδ h1le⟩

end QuantitativeMetric

-- SECTION 7: EXACT FINITE ORACLE RECEIPT VERIFICATION (SECTION 6)

namespace FiniteOracle

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

def sumRange (m : Nat) (f : Nat → Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | i + 1, acc => go i (acc + f i)
  go m 0

/-- Exact count of evaluation tables `E : Fin n → Fin n → Fin k`. -/
def tableCount (n k : Nat) : Nat := k ^ (n * n)

/-- Exact count of `(E, t)` pairs for size `(n, k)`. -/
def pairCount (n k : Nat) : Nat := tableCount n k * (k ^ k)

/-- Exact count of surjective tables (exists only when `n ≥ 1` and `k = 1`, for `n, k ≤ 3`). -/
def surjCountSmall (n k : Nat) : Nat :=
  if n ≥ 1 && k == 1 then 1 else 0

/-- Exact count of fixed-point-free endomorphisms on `Fin k`: `1` for `k = 0`, `(k - 1)^k` for `k ≥ 1`. -/
def fpfEndoCount : Nat → Nat
  | 0 => 1
  | k + 1 => k ^ (k + 1)

/-- Closed-form candidate for the number of `(E, t)` pairs with represented diagonal `d_t`:
    For a fixed `t` with `f` fixed points, inclusion-exclusion over subsets of rows
    representing `d_t` yields `k^(n²) - (k^n - f)^n`. Summing over `f = 0..k` weighted by
    `choose k f * (k - 1)^(k - f)` gives the exact count. -/
def representedPairCount (n k : Nat) : Nat :=
  if n == 0 || k == 0 then 0
  else
    sumRange (k + 1) fun f =>
      choose k f * ((k - 1) ^ (k - f)) * (k ^ (n * n) - (k ^ n - f) ^ n)

/-- Exact reproduction of all five counts in the December 14, 2026 executed receipt
    for `0 ≤ |A|, |Y| ≤ 3`. -/
theorem receipt_counts_exact_0_to_3 :
    (sumRange 4 fun n => sumRange 4 fun k => tableCount n k) = 20304 ∧
    (sumRange 4 fun n => sumRange 4 fun k => pairCount n k) = 535865 ∧
    (sumRange 4 fun n => sumRange 4 fun k => surjCountSmall n k) = 3 ∧
    (sumRange 4 fun n => sumRange 4 fun k => tableCount n k * fpfEndoCount k) = 158676 ∧
    (sumRange 4 fun n => sumRange 4 fun k => representedPairCount n k) = 56626 := by
  decide

-- --- Direct Brute-Force Enumerator Cross-Check on `0 ≤ n, k ≤ 2` ---

def concatMap {α β : Type} (f : α → List β) : List α → List β
  | [] => []
  | x :: xs => f x ++ concatMap f xs

def listProduct {α : Type} (xs : List α) : Nat → List (List α)
  | 0 => [[]]
  | m + 1 => concatMap (fun rest => xs.map (fun x => x :: rest)) (listProduct xs m)

def getNat (xs : List Nat) (i : Nat) : Nat :=
  match xs[i]? with
  | some v => v
  | none => 0

def bruteForceCounts (n k : Nat) : Nat × Nat × Nat × Nat :=
  let elems := List.range k
  let rows := listProduct elems n
  let tables := listProduct rows n
  let endos := listProduct elems k
  let tCount := tables.length
  let pCount := tCount * endos.length
  let fpfCount :=
    tables.foldl (fun acc _ =>
      acc + (endos.filter fun t =>
        (List.range k).all fun y => getNat t y != y).length) 0
  let reprCount :=
    tables.foldl (fun acc e =>
      acc + (endos.filter fun t =>
        let diag := (List.range n).map fun a => getNat t (getNat (e.getD a []) a)
        e.contains diag).length) 0
  (tCount, pCount, fpfCount, reprCount)

/-- The tuple of four counts agrees with brute-force enumeration
    across all 9 grid cells `(n, k) ∈ {0, 1, 2} × {0, 1, 2}` (all 23 tables, 80 pairs). -/
theorem closed_form_matches_brute_force_0_to_2 :
    (List.range 3).all (fun n =>
      (List.range 3).all (fun k =>
        bruteForceCounts n k ==
          (tableCount n k, pairCount n k, tableCount n k * fpfEndoCount k, representedPairCount n k))) = true := by
  decide

end FiniteOracle

end LAWVERE

namespace ANA000000009.MasterExtension

abbrev G38 := Fin 38

namespace G38
def lt : G38 := ⟨36, by decide⟩
def gt : G38 := ⟨37, by decide⟩

def ofChar? (c : Char) : Option G38 :=
  let n := c.toNat
  if _h0 : 48 ≤ n ∧ n ≤ 57 then some ⟨n - 48, by omega⟩
  else if _hA : 65 ≤ n ∧ n ≤ 90 then some ⟨10 + (n - 65), by omega⟩
  else if c == '<' then some lt
  else if c == '>' then some gt
  else none

def toChar (g : G38) : Char :=
  if g.val < 10 then Char.ofNat (48 + g.val)
  else if g.val < 36 then Char.ofNat (65 + (g.val - 10))
  else if g.val == 36 then '<'
  else '>'

abbrev Inscription := List G38

def encodeString (s : String) : Option Inscription := s.toList.mapM ofChar?
def decodeString (w : Inscription) : String := String.ofList (w.map toChar)
end G38

inductive BoundaryTree where
  | atom (glyphs : List G38)
  | node (children : List BoundaryTree)
  deriving Repr

namespace BoundaryTree
def parseAux : List G38 → List G38 → List (List BoundaryTree) → Option (List BoundaryTree)
  | [], accAtoms, [top] =>
      some (if accAtoms.isEmpty then top else top ++ [.atom accAtoms.reverse])
  | [], _, _ => none
  | g :: gs, accAtoms, stack =>
      if g == G38.lt then
        let stack' := match stack with
          | [] => [[]]
          | cur :: rest =>
              [] :: (if accAtoms.isEmpty then cur else cur ++ [.atom accAtoms.reverse]) :: rest
        parseAux gs [] stack'
      else if g == G38.gt then
        match stack with
        | [] | [_] => none
        | inner :: parent :: rest =>
            let inner' := if accAtoms.isEmpty then inner else inner ++ [.atom accAtoms.reverse]
            parseAux gs [] ((parent ++ [.node inner']) :: rest)
      else
        parseAux gs (g :: accAtoms) stack

def parse (w : G38.Inscription) : Option (List BoundaryTree) := parseAux w [] [[]]
end BoundaryTree

/-- Lawvere / Diagonal obligations extending `TheMaster.lean`'s `MathExpr`:
    - `lvDiagCheck`: LV-01/LV-02 finite evaluation table `E` and twist `t`
    - `lvFiniteLift`: LV-03 finite lift of `(E, t)` with new-column filler
    - `lvMetricBound`: LV-04 discrete metric displacement lower bound `eps`
    - `lvRefusalEscape`: LV-Q05 `Option Bool` refusal-extended diagonal check -/
inductive LawvereExpr where
  | lvDiagCheck (n k : Nat) (table : List (List Nat)) (twist : List Nat)
  | lvFiniteLift (n k : Nat) (table : List (List Nat)) (twist : List Nat) (filler : Nat)
  | lvMetricBound (epsNum epsDen : Nat) (k : Nat) (twist : List Nat)
  | lvRefusalEscape (n : Nat) (table : List (List (Option Bool)))
  deriving DecidableEq, Repr

/-- Untrusted `CandidateTrace` proposed by an LLM or search routine. -/
inductive LawvereTrace where
  | fixedPointClaim (rowIdx : Nat) (fixedVal : Nat)
  | fpfObstructionClaim
  | liftedTableClaim (lifted : List (List Nat))
  | metricBoundClaim (claimedLowerNum claimedLowerDen : Nat)
  | refusalForcedNoneClaim (rowIdx : Nat)
  | forgedBoolDecoderClaim (decNone decFalse decTrue : Bool)
  deriving DecidableEq, Repr

/-- The outcome of checking a proposed trace against a finite expression. -/
inductive LawvereVerdict where
  | fixedPointCertified (rowIdx : Nat) (y : Nat)
  | diagonalObstructionCertified (diagVec : List Nat)
  | liftCertifiedPreservingOld (oldDiag : List Nat) (newDiag : List Nat)
  | metricObstructionCertified (epsNum epsDen : Nat)
  | refusalFixedPointCertified (rowIdx : Nat)
  | refused (reasonCode : String)
  deriving DecidableEq, Repr

def natToG38 (n : Nat) : G38.Inscription :=
  (toString n).toList.filterMap G38.ofChar?

def natListToG38 (xs : List Nat) : G38.Inscription :=
  [G38.lt] ++ (xs.flatMap fun x => [G38.lt] ++ natToG38 x ++ [G38.gt]) ++ [G38.gt]

def natMatToG38 (m : List (List Nat)) : G38.Inscription :=
  [G38.lt] ++ (m.flatMap natListToG38) ++ [G38.gt]

def optBoolToG38 : Option Bool → G38.Inscription
  | none => (G38.encodeString "<B>").getD []       -- Bottom / refusal
  | some false => (G38.encodeString "<0>").getD []
  | some true => (G38.encodeString "<1>").getD []

def optBoolMatToG38 (m : List (List (Option Bool))) : G38.Inscription :=
  [G38.lt] ++ (m.flatMap fun r => [G38.lt] ++ r.flatMap optBoolToG38 ++ [G38.gt]) ++ [G38.gt]

/-- Pure `G38` symbolic wire compiler for Lawvere obligations (zero spaces, zero English). -/
def compileLawvereWire : LawvereExpr → G38.Inscription
  | .lvDiagCheck n k tbl tw =>
      -- <LV1<N><K><TBL><TW>>
      (G38.encodeString "<LV1<").getD [] ++ natToG38 n ++
      (G38.encodeString "><").getD [] ++ natToG38 k ++
      [G38.gt] ++ natMatToG38 tbl ++ natListToG38 tw ++ [G38.gt]
  | .lvFiniteLift n k tbl tw fil =>
      -- <LV3<N><K><TBL><TW><FIL>>
      (G38.encodeString "<LV3<").getD [] ++ natToG38 n ++
      (G38.encodeString "><").getD [] ++ natToG38 k ++
      [G38.gt] ++ natMatToG38 tbl ++ natListToG38 tw ++
      [G38.lt] ++ natToG38 fil ++ [G38.gt, G38.gt]
  | .lvMetricBound en ed k tw =>
      -- <LV4<EN><ED><K><TW>>
      (G38.encodeString "<LV4<").getD [] ++ natToG38 en ++
      (G38.encodeString "><").getD [] ++ natToG38 ed ++
      (G38.encodeString "><").getD [] ++ natToG38 k ++
      [G38.gt] ++ natListToG38 tw ++ [G38.gt]
  | .lvRefusalEscape n tbl =>
      -- <LVR<N><TBL>>
      (G38.encodeString "<LVR<").getD [] ++ natToG38 n ++
      [G38.gt] ++ optBoolMatToG38 tbl ++ [G38.gt]

-- --- Independent Deterministic Verification Kernel (`verifyLawvere`) ---

private def getAt {α : Type} (fallback : α) (index : Nat) (xs : List α) : α :=
  (xs[index]?).getD fallback

def cellAt (tbl : List (List Nat)) (r c : Nat) : Nat :=
  getAt 0 c (getAt [] r tbl)

def twistAt (tw : List Nat) (y : Nat) : Nat :=
  getAt 0 y tw

def diagVecOf (n : Nat) (tbl : List (List Nat)) (tw : List Nat) : List Nat :=
  (List.range n).map fun i => twistAt tw (cellAt tbl i i)

def isWellFormedTable (n k : Nat) (tbl : List (List Nat)) (tw : List Nat) : Bool :=
  tbl.length == n &&
  tw.length == k &&
  tbl.all (fun r => r.length == n && r.all (fun v => v < k)) &&
  tw.all (fun v => v < k)

def isFpfTwist (k : Nat) (tw : List Nat) : Bool :=
  (List.range k).all fun y => twistAt tw y != y

def optNot : Option Bool → Option Bool
  | none => none
  | some b => some (!b)

def optCellAt (tbl : List (List (Option Bool))) (r c : Nat) : Option Bool :=
  getAt none c (getAt [] r tbl)

def verifyLawvere (expr : LawvereExpr) (trace : LawvereTrace) : LawvereVerdict :=
  match expr, trace with
  | .lvDiagCheck n k tbl tw, .fixedPointClaim rowIdx y =>
      if !isWellFormedTable n k tbl tw then .refused "MALFORMED_TABLE"
      else if !(rowIdx < n && y < k) then .refused "INDEX_OUT_OF_RANGE"
      else
        let diag := diagVecOf n tbl tw
        let row := getAt [] rowIdx tbl
        if row == diag && cellAt tbl rowIdx rowIdx == y && twistAt tw y == y then
          .fixedPointCertified rowIdx y
        else
          .refused "FORGED_FIXED_POINT_CLAIM"

  | .lvDiagCheck n k tbl tw, .fpfObstructionClaim =>
      if !isWellFormedTable n k tbl tw then .refused "MALFORMED_TABLE"
      else
        let diag := diagVecOf n tbl tw
        if isFpfTwist k tw && !(tbl.contains diag) then
          .diagonalObstructionCertified diag
        else
          .refused "TWIST_NOT_FPF_OR_DIAG_REPRESENTED"

  | .lvFiniteLift n k tbl tw fil, .liftedTableClaim lifted =>
      if !isWellFormedTable n k tbl tw || !(fil < k) then .refused "MALFORMED_LIFT_INPUT"
      else if !isWellFormedTable (n + 1) k lifted tw then .refused "MALFORMED_LIFTED_TABLE"
      else
        let oldDiag := diagVecOf n tbl tw
        let newDiag := diagVecOf (n + 1) lifted tw
        let preservesOld :=
          (List.range n).all fun r =>
            (List.range n).all fun c => cellAt lifted r c == cellAt tbl r c
        let capturesOldDiag :=
          (List.range n).all fun c => cellAt lifted n c == getAt 0 c oldDiag
        let fillerColumnOK :=
          (List.range (n + 1)).all fun r => cellAt lifted r n == fil
        let stillObstructed := isFpfTwist k tw && !(lifted.contains newDiag)
        if preservesOld && capturesOldDiag && fillerColumnOK && stillObstructed then
          .liftCertifiedPreservingOld oldDiag newDiag
        else
          .refused "INVALID_LV03_LIFT"

  | .lvMetricBound en ed k tw, .metricBoundClaim cn cd =>
      if k == 0 || ed == 0 || cd == 0 || tw.length != k || !(tw.all (fun v => v < k)) then
        .refused "MALFORMED_METRIC_INPUT"
      else
        -- A fixed-point-free endomorphism on this nonempty carrier moves each point distance 1.
        let trueMinNum := if isFpfTwist k tw then 1 else 0
        -- Claimed lower bound `cn/cd` must not exceed true minimum displacement `trueMinNum/1`
        -- and must match declared obligation `en/ed`
        if cn * ed == en * cd && cn ≤ trueMinNum * cd then
          .metricObstructionCertified cn cd
        else
          .refused "METRIC_BOUND_VIOLATED"

  | .lvRefusalEscape n tbl, .refusalForcedNoneClaim rowIdx =>
      if !(rowIdx < n && tbl.length == n && tbl.all (fun r => r.length == n)) then
        .refused "MALFORMED_REFUSAL_TABLE"
      else
        let diag := (List.range n).map fun i => optNot (optCellAt tbl i i)
        let row := getAt [] rowIdx tbl
        if row == diag && optCellAt tbl rowIdx rowIdx == none then
          .refusalFixedPointCertified rowIdx
        else
          .refused "ROW_NOT_REFUSAL_DIAGONAL"

  | .lvRefusalEscape _ _, .forgedBoolDecoderClaim dNone dFalse dTrue =>
      -- Check whether `dec (optNot y) = !(dec y)` holds on all three values of `Option Bool`
      let dec : Option Bool → Bool
        | none => dNone
        | some false => dFalse
        | some true => dTrue
      if dec (optNot none) == !(dec none) &&
         dec (optNot (some false)) == !(dec (some false)) &&
         dec (optNot (some true)) == !(dec (some true)) then
        .refused "IMPOSSIBLE_BRANCH" -- Unreachable by `no_boolean_decoder_commuting_with_optNot`
      else
        .refused "NO_BOOLEAN_DECODER_FOR_REFUSAL_TWIST"

  | _, _ => .refused "TRACE_TYPE_MISMATCH"

theorem fixed_point_verdict_sound {n k row value : Nat}
    {table : List (List Nat)} {twist : List Nat}
    (receipt :
      verifyLawvere (.lvDiagCheck n k table twist) (.fixedPointClaim row value) =
        .fixedPointCertified row value) :
    cellAt table row row = value ∧ twistAt twist value = value := by
  simp only [verifyLawvere] at receipt
  split at receipt
  · contradiction
  split at receipt
  · contradiction
  split at receipt
  · rename_i checked
    simp only [Bool.and_eq_true, beq_iff_eq] at checked
    exact ⟨checked.1.2, checked.2⟩
  · contradiction

theorem diagonal_obstruction_verdict_sound {n k : Nat}
    {table : List (List Nat)} {twist reported : List Nat}
    (receipt :
      verifyLawvere (.lvDiagCheck n k table twist) .fpfObstructionClaim =
        .diagonalObstructionCertified reported) :
    reported = diagVecOf n table twist ∧ isFpfTwist k twist = true ∧ reported ∉ table := by
  simp only [verifyLawvere] at receipt
  split at receipt
  · contradiction
  split at receipt
  · rename_i checked
    cases receipt
    simp only [Bool.and_eq_true, List.contains_eq_mem] at checked
    refine ⟨rfl, checked.1, ?_⟩
    intro h
    simp [h] at checked
  · contradiction

-- Finite fixtures and wire checks

def E2_nat : List (List Nat) := [[0, 0], [1, 1]]
def E3_nat : List (List Nat) := [[0, 0, 0], [1, 1, 0], [1, 0, 0]]
def boolNotTw : List Nat := [1, 0]

def fx_LV2_E2 : LawvereExpr := .lvDiagCheck 2 2 E2_nat boolNotTw
def fx_LV3_lift : LawvereExpr := .lvFiniteLift 2 2 E2_nat boolNotTw 0
def fx_LV4_disc : LawvereExpr := .lvMetricBound 1 1 2 boolNotTw
def fx_LVR_opt : LawvereExpr := .lvRefusalEscape 1 [[none]]

-- Positive controls
theorem ctrl_LV2_obstruction_certified :
    verifyLawvere fx_LV2_E2 .fpfObstructionClaim =
      .diagonalObstructionCertified [1, 0] := by decide

theorem ctrl_LV3_lift_certified :
    verifyLawvere fx_LV3_lift (.liftedTableClaim E3_nat) =
      .liftCertifiedPreservingOld [1, 0] [1, 0, 1] := by decide

theorem ctrl_LV4_discrete_bound_certified :
    verifyLawvere fx_LV4_disc (.metricBoundClaim 1 1) =
      .metricObstructionCertified 1 1 := by decide

theorem ctrl_LVR_refusal_forced_none :
    verifyLawvere fx_LVR_opt (.refusalForcedNoneClaim 0) =
      .refusalFixedPointCertified 0 := by decide

-- Negative controls (forged LLM proposals rejected by the kernel)
theorem neg_forged_fixed_point_rejected :
    verifyLawvere fx_LV2_E2 (.fixedPointClaim 0 0) =
      .refused "FORGED_FIXED_POINT_CLAIM" := by decide

theorem neg_corrupted_lift_rejected :
    verifyLawvere fx_LV3_lift (.liftedTableClaim [[0, 1, 0], [1, 1, 0], [1, 0, 0]]) =
      .refused "INVALID_LV03_LIFT" := by decide

theorem neg_forged_bool_decoder_rejected :
    ∀ d0 d1 d2 : Bool,
      verifyLawvere fx_LVR_opt (.forgedBoolDecoderClaim d0 d1 d2) =
        .refused "NO_BOOLEAN_DECODER_FOR_REFUSAL_TWIST" := by
  intro d0 d1 d2
  cases d0 <;> cases d1 <;> cases d2 <;> decide

-- Every emitted G38 wire parses cleanly into a balanced `BoundaryTree`
def allLawvereFixtures : List LawvereExpr :=
  [fx_LV2_E2, fx_LV3_lift, fx_LV4_disc, fx_LVR_opt]

theorem all_lawvere_wires_parse_cleanly :
    allLawvereFixtures.all (fun e =>
      (BoundaryTree.parse (compileLawvereWire e)).isSome) = true := by
  decide

theorem neg_incorrect_filler_rejected :
    verifyLawvere (.lvFiniteLift 1 2 [[0]] [1, 0] 0) (.liftedTableClaim [[0, 1], [1, 0]]) =
      .refused "INVALID_LV03_LIFT" := by decide

theorem neg_twist_outside_carrier_rejected :
    verifyLawvere (.lvMetricBound 1 1 1 [2]) (.metricBoundClaim 1 1) =
      .refused "MALFORMED_METRIC_INPUT" := by decide

theorem neg_empty_metric_carrier_rejected :
    verifyLawvere (.lvMetricBound 0 1 0 []) (.metricBoundClaim 0 1) =
      .refused "MALFORMED_METRIC_INPUT" := by decide

end ANA000000009.MasterExtension

/-! ## A diagonal obstruction supplies no structural-admission license

A missing row, a projection collision, and a lawful extension are independent
terms. The Option lift in FiniteLiftAndChain proves a particular construction
in the host mathematics. It does not force any admitted repertoire to contain
that construction. The following specialization makes the boundary explicit.
-/
namespace LAWVERE.AdmissionBoundary

universe u v

/-- An admitted evaluator and a separately supplied repertoire of repairs. -/
def Represents {A : Type u} {Y : Type v} (E : A → A → Y) (g : A → Y) : Prop :=
  ∃ a, ∀ x, E a x = g x

theorem diagonal_no_old_row {A : Type u} {Y : Type v} (E : A → A → Y)
    (t : Y → Y) (free : ∀ y, t y ≠ y) :
    ¬ Represents E (fun x => t (E x x)) :=
  Core.diagonal_not_represented E t free

/-- Even a mathematically possible repair is not licensed by nonexistence
of an old repair. A separate license is a genuine premise. -/
theorem old_exhaustion_does_not_imply_arbitrary_license :
    ¬ (∀ (OldRepair Licensed : Prop), ¬ OldRepair → Licensed) := by
  intro h
  exact h False False (fun f => f)

/-- For any repertoire, a claimed old representative of the missing diagonal
is refutable independently of the proposed method or origin. -/
theorem proposed_diagonal_row_rejected {A : Type u} {Y : Type v}
    (E : A → A → Y) (t : Y → Y) (free : ∀ y, t y ≠ y) (a : A) :
    ¬ (∀ x, E a x = t (E x x)) :=
  fun h => free (E a a) (h a).symm

end LAWVERE.AdmissionBoundary

example : ANA000000009.MasterExtension.G38.encodeString "lv1" = none := by decide

#print axioms LAWVERE.Core.lawvere_eval
#print axioms LAWVERE.Categorical.cat_lawvere
#print axioms LAWVERE.ObstructionSeparation.constant_report_induces_projection_obstruction
#print axioms LAWVERE.FiniteLiftAndChain.towerEval_union_still_misses_global_diagonal
#print axioms LAWVERE.QuantitativeMetric.lv04_uniform_lower_bound
#print axioms LAWVERE.QuantitativeMetric.tHalf_infimum_displacement_zero
#print axioms LAWVERE.FiniteOracle.receipt_counts_exact_0_to_3
#print axioms LAWVERE.AdmissionBoundary.diagonal_no_old_row
