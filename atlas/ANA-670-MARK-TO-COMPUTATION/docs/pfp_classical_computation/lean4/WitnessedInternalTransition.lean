import Init

/-!
# WitnessedInternalTransition.lean
AuthorityEffect: None.

Constructive Lean 4.33.0 (`import Init` only, zero `Classical.choice`, zero `sorryAx`)
formalization of one witnessed internal transition on fixed `Terms` starting from `U0`:
1. Standalone reconstructions of `U0` (`U0Ends`, `U0`) and `UnorderedOccurrence` / `U0.Orbit` obstructions.
   `CanonicalU0Bridge.lean` transports these declarations to `Unnamed.Unpointed` and its occurrence quotient.
2. Why `U0` alone and bare `UnorderedOccurrence` cannot host a witnessed equal-to-different
   transition (`u0_equivariant_endomorphism_injective`, `u0_invariant_unary_readout_constant`,
   `native_unordered_occurrence_subsingleton`, `subsingleton_no_witnessed_transition`).
3. The `fugu.md` equal-to-different construction on `UnorderedPair H` (`SwapPairRel` quotient),
   inherited pole-exchange symmetry `exchAct`, unique equivariant non-injective update
   `makeDiffStep`, symmetry-respecting readout `relReadout` (`[DecidableEq H]`), and quotient
   two-state latch `equal -> different -> different`.
4. Checked before/after witnesses (abstract `U0` and concrete `boolU0`) and explicit inventory
   `WitnessedTransitionTerms` connecting every added term to `U0`.
-/

set_option autoImplicit false

namespace ZjhcWitnessedTransition

/-! ## 1. Standalone `U0` and Unordered Occurrence Terms -/

/-- Free involutive single-orbit two-end structure matching `Unnamed.Ends` in
`lean4/Research/UnnamedStructure/C2/UnnamedStructure.lean`. -/
structure U0Ends (H : Type) where
  swap : H → H
  invol : ∀ x, swap (swap x) = x
  free : ∀ x, swap x ≠ x
  oneOrbit : ∃ a, ∀ x, x = a ∨ x = swap a

/-- Standalone two-ended carrier matching the fields of `Unnamed.Unpointed`. -/
structure U0 where
  H : Type
  ends : U0Ends H

/-- Ordered distinct covering pair (`Unnamed.PairLabel`). Note `distinct : a ≠ b`. -/
structure PairLabel (H : Type) where
  a : H
  b : H
  distinct : a ≠ b
  covers : ∀ x : H, x = a ∨ x = b

/-- Unordered identification of distinct pairs (`Unnamed.SamePair`). -/
def SamePair {H : Type} (p q : PairLabel H) : Prop :=
  (p.a = q.a ∧ p.b = q.b) ∨ (p.a = q.b ∧ p.b = q.a)

/-- Reconstructed unordered occurrence quotient (`Unnamed.UnorderedOccurrence`). -/
def UnorderedOccurrence (H : Type) : Type :=
  Quot (@SamePair H)

/-- Reconstructed single-orbit quotient (`Unnamed.Unpointed.Orbit`). -/
def U0.Orbit (u : U0) : Type :=
  Quot (fun x y : u.H => x = y ∨ y = u.ends.swap x)

private theorem bool_not_free (b : Bool) : (!b) ≠ b := by
  cases b <;> decide

private theorem bool_one_orbit : ∀ b : Bool, b = false ∨ b = !false := by
  intro b
  cases b <;> decide

/-- Concrete `Bool` realization of `U0` (`Unnamed.boolModel`). -/
def boolU0 : U0 :=
  ⟨Bool, ⟨Bool.not, Bool.not_not, bool_not_free, ⟨false, bool_one_orbit⟩⟩⟩

/-- Exhaustiveness helper on `U0`: any point `x₀` generates the same single orbit. -/
theorem u0_orbit_from_any (u : U0) (x₀ : u.H) :
    ∀ x : u.H, x = x₀ ∨ x = u.ends.swap x₀ := by
  obtain ⟨a, ha⟩ := u.ends.oneOrbit
  intro x
  cases ha x₀ with
  | inl hx0 =>
    rw [hx0]
    exact ha x
  | inr hx0 =>
    have hsw : u.ends.swap x₀ = a := by
      rw [hx0, u.ends.invol a]
    cases ha x with
    | inl hxa => exact Or.inr (hxa.trans hsw.symm)
    | inr hxs => exact Or.inl (hxs.trans hx0.symm)

/-! ## 2. Obstructions on Bare `U0` and Native `UnorderedOccurrence` -/

/-- No internal pole selection can be invariant under `u.ends.swap`. -/
theorem u0_no_invariant_pole (u : U0) : ¬ ∃ p : u.H, u.ends.swap p = p := by
  rintro ⟨p, hp⟩
  exact u.ends.free p hp

/-- On bare `u.H`, every `swap`-equivariant endomorphism is either `id` or `swap`. -/
theorem u0_equivariant_endomorphism_is_id_or_swap (u : U0) (f : u.H → u.H)
    (heq : ∀ x, f (u.ends.swap x) = u.ends.swap (f x)) :
    (∀ x, f x = x) ∨ (∀ x, f x = u.ends.swap x) := by
  obtain ⟨a, ha⟩ := u.ends.oneOrbit
  cases ha (f a) with
  | inl hfa =>
    left
    intro x
    cases ha x with
    | inl hxa => exact hxa ▸ hfa
    | inr hxs =>
      rw [hxs, heq a, hfa]
  | inr hfa =>
    right
    intro x
    cases ha x with
    | inl hxa => exact hxa ▸ hfa
    | inr hxs =>
      rw [hxs, heq a, hfa, u.ends.invol a]

/-- On bare `u.H` itself, every `swap`-equivariant update is injective (no irreversible step). -/
theorem u0_equivariant_endomorphism_injective (u : U0) (f : u.H → u.H)
    (heq : ∀ x, f (u.ends.swap x) = u.ends.swap (f x)) :
    ∀ x y, f x = f y → x = y := by
  cases u0_equivariant_endomorphism_is_id_or_swap u f heq with
  | inl hid =>
    intro x y hxy
    rw [hid x, hid y] at hxy
    exact hxy
  | inr hsw =>
    intro x y hxy
    rw [hsw x, hsw y] at hxy
    have h := congrArg u.ends.swap hxy
    rw [u.ends.invol x, u.ends.invol y] at h
    exact h

/-- Any unary readout on `u.H` invariant under `u.ends.swap` is constant. -/
theorem u0_invariant_unary_readout_constant {O : Type} (u : U0) (R : u.H → O)
    (hinv : ∀ x, R (u.ends.swap x) = R x) : ∀ x y : u.H, R x = R y := by
  obtain ⟨a, ha⟩ := u.ends.oneOrbit
  intro x y
  have rx : R x = R a := by
    cases ha x with
    | inl hx => rw [hx]
    | inr hx => rw [hx, hinv a]
  have ry : R y = R a := by
    cases ha y with
    | inl hy => rw [hy]
    | inr hy => rw [hy, hinv a]
  exact rx.trans ry.symm

/-- Native `UnorderedOccurrence u.H` contains at most one element (`PairLabel` requires `a ≠ b`,
so no diagonal `[x, x]` configuration exists in `UnorderedOccurrence u.H`). -/
theorem native_unordered_occurrence_subsingleton (u : U0) :
    ∀ o₁ o₂ : UnorderedOccurrence u.H, o₁ = o₂ := by
  obtain ⟨a, ha⟩ := u.ends.oneOrbit
  let canon : PairLabel u.H := ⟨a, u.ends.swap a, (u.ends.free a).symm, ha⟩
  have hcanon : ∀ o : UnorderedOccurrence u.H, o = Quot.mk SamePair canon := by
    intro o
    refine Quot.inductionOn o fun p => ?_
    apply Quot.sound
    change SamePair p canon
    cases ha p.a with
    | inl hpa =>
      cases ha p.b with
      | inl hpb => exact False.elim (p.distinct (hpa.trans hpb.symm))
      | inr hpb => exact Or.inl ⟨hpa, hpb⟩
    | inr hpa =>
      cases ha p.b with
      | inl hpb => exact Or.inr ⟨hpa, hpb⟩
      | inr hpb => exact False.elim (p.distinct (hpa.trans hpb.symm))
  intro o₁ o₂
  exact (hcanon o₁).trans (hcanon o₂).symm

/-- Native `UnorderedOccurrence u.H` is inhabited given `u : U0`. -/
theorem native_unordered_occurrence_inhabited (u : U0) :
    Nonempty (UnorderedOccurrence u.H) := by
  obtain ⟨a, ha⟩ := u.ends.oneOrbit
  exact ⟨Quot.mk SamePair ⟨a, u.ends.swap a, (u.ends.free a).symm, ha⟩⟩

/-- Native `u.Orbit` is likewise a subsingleton. -/
theorem u0_orbit_subsingleton (u : U0) : ∀ o₁ o₂ : u.Orbit, o₁ = o₂ := by
  obtain ⟨a, ha⟩ := u.ends.oneOrbit
  let rel : u.H → u.H → Prop := fun x y => x = y ∨ y = u.ends.swap x
  have hcanon : ∀ o : u.Orbit, o = Quot.mk rel a := by
    intro o
    refine Quot.inductionOn o fun x => ?_
    cases ha x with
    | inl hx => exact congrArg (Quot.mk rel) hx
    | inr hx => exact (Quot.sound (r := rel) (Or.inr hx)).symm
  intro o₁ o₂
  exact (hcanon o₁).trans (hcanon o₂).symm

/-- On any subsingleton configuration type (including `UnorderedOccurrence u.H` and `u.Orbit`),
no transition can change any readout. -/
theorem subsingleton_no_witnessed_transition {C O : Type} (hsub : ∀ x y : C, x = y)
    (T : C → C) (R : C → O) : ∀ c : C, R (T c) = R c :=
  fun c => congrArg R (hsub (T c) c)

/-! ## 3. Equal-to-Different Construction on Fixed Terms (`UnorderedPair H`) -/

/-- Equivalence relation identifying ordered pairs `(x, y)` and `(y, x)`, retaining diagonals. -/
def SwapPairRel {H : Type} (p q : H × H) : Prop :=
  (p.1 = q.1 ∧ p.2 = q.2) ∨ (p.1 = q.2 ∧ p.2 = q.1)

/-- Configuration carrier `[x, y] = [y, x]` of unordered two-copy configurations over `H`. -/
def UnorderedPair (H : Type) : Type :=
  Quot (@SwapPairRel H)

/-- Smart constructor `[x, y]` for an unordered two-copy configuration. -/
def upair {H : Type} (x y : H) : UnorderedPair H :=
  Quot.mk SwapPairRel (x, y)

theorem upair_comm {H : Type} (x y : H) : upair x y = upair y x :=
  Quot.sound (r := SwapPairRel) (Or.inr ⟨rfl, rfl⟩)

private def swapPairPred {H : Type} (x y : H) : UnorderedPair H → Prop :=
  Quot.lift (fun q : H × H => (x = q.1 ∧ y = q.2) ∨ (x = q.2 ∧ y = q.1)) (by
    intro ⟨q1, q2⟩ ⟨r1, r2⟩ h
    apply propext
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only at h1 h2
      subst h1; subst h2
      exact Iff.rfl
    · simp only at h1 h2
      subst h1; subst h2
      exact ⟨fun h => h.symm, fun h => h.symm⟩)

/-- Constructive characterization of equality in `UnorderedPair H` (zero `Classical.choice`). -/
theorem upair_eq_iff {H : Type} (x y z w : H) :
    upair x y = upair z w ↔ (x = z ∧ y = w) ∨ (x = w ∧ y = z) := by
  constructor
  · intro heq
    have hs : swapPairPred x y (upair x y) = swapPairPred x y (upair z w) :=
      congrArg (swapPairPred x y) heq
    have hself : swapPairPred x y (upair x y) := Or.inl ⟨rfl, rfl⟩
    rw [hs] at hself
    exact hself
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact upair_comm x y

/-- Diagonal embedding of the original carrier `H` into `UnorderedPair H`: `x ↦ [x, x]`. -/
def embedDiag {H : Type} (x : H) : UnorderedPair H :=
  upair x x

theorem embedDiag_injective {H : Type} {x y : H} (h : embedDiag x = embedDiag y) : x = y := by
  cases (upair_eq_iff x x y y).mp h with
  | inl hxy => exact hxy.1
  | inr hxy => exact hxy.1

/-- Canonical embedding of native `UnorderedOccurrence H` into `UnorderedPair H`. -/
def embedNativeOcc {H : Type} : UnorderedOccurrence H → UnorderedPair H :=
  Quot.lift (fun l : PairLabel H => upair l.a l.b) (by
    intro p q h
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb]
    · rw [ha, hb]
      exact upair_comm q.b q.a)

/-- The mixed configuration `μ = [x, swap x]` does not depend on which representative `x` is used. -/
theorem mixed_unique (u : U0) (x y : u.H) :
    upair x (u.ends.swap x) = upair y (u.ends.swap y) := by
  obtain ⟨a, ha⟩ := u.ends.oneOrbit
  cases ha x with
  | inl hx =>
    cases ha y with
    | inl hy => rw [hx, hy]
    | inr hy =>
      rw [hx, hy, u.ends.invol a]
      exact upair_comm a (u.ends.swap a)
  | inr hx =>
    cases ha y with
    | inl hy =>
      rw [hx, hy, u.ends.invol a]
      exact upair_comm (u.ends.swap a) a
    | inr hy => rw [hx, hy]

/-- Every native `UnorderedOccurrence u.H` maps to the unique mixed configuration `μ`. -/
theorem embedNativeOcc_eq_mixed (u : U0) (o : UnorderedOccurrence u.H) (x : u.H) :
    embedNativeOcc o = upair x (u.ends.swap x) := by
  refine Quot.inductionOn o fun l => ?_
  change upair l.a l.b = upair x (u.ends.swap x)
  have h1 := u0_orbit_from_any u l.a l.b
  cases h1 with
  | inl hba => exact False.elim (l.distinct hba.symm)
  | inr hba =>
    rw [hba]
    exact mixed_unique u l.a x

/-- Exactly three configurations populate `UnorderedPair u.H`: `[a, a]`, `[swap a, swap a]`,
and the mixed configuration `[a, swap a]`. -/
theorem unorderedPair_three_states (u : U0) (a : u.H) (c : UnorderedPair u.H) :
    c = upair a a ∨
    c = upair (u.ends.swap a) (u.ends.swap a) ∨
    c = upair a (u.ends.swap a) := by
  have cov := u0_orbit_from_any u a
  refine Quot.inductionOn c fun ⟨x, y⟩ => ?_
  cases cov x with
  | inl hx =>
    cases cov y with
    | inl hy => exact Or.inl (by subst hx; subst hy; rfl)
    | inr hy => exact Or.inr (Or.inr (by subst hx; subst hy; rfl))
  | inr hx =>
    cases cov y with
    | inl hy =>
      refine Or.inr (Or.inr ?_)
      change upair x y = upair a (u.ends.swap a)
      rw [hx, hy]
      exact upair_comm (u.ends.swap a) a
    | inr hy => exact Or.inr (Or.inl (by subst hx; subst hy; rfl))

/-- The three states `[a, a]`, `[swap a, swap a]`, and `[a, swap a]` are pairwise distinct. -/
theorem three_states_pairwise_ne (u : U0) (a : u.H) :
    upair a a ≠ upair (u.ends.swap a) (u.ends.swap a) ∧
    upair a a ≠ upair a (u.ends.swap a) ∧
    upair (u.ends.swap a) (u.ends.swap a) ≠ upair a (u.ends.swap a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    cases (upair_eq_iff a a (u.ends.swap a) (u.ends.swap a)).mp h with
    | inl hs => exact (u.ends.free a).symm hs.1
    | inr hs => exact (u.ends.free a).symm hs.1
  · intro h
    cases (upair_eq_iff a a a (u.ends.swap a)).mp h with
    | inl hs => exact (u.ends.free a).symm hs.2
    | inr hs => exact (u.ends.free a).symm hs.1
  · intro h
    cases (upair_eq_iff (u.ends.swap a) (u.ends.swap a) a (u.ends.swap a)).mp h with
    | inl hs => exact u.ends.free a hs.1
    | inr hs => exact u.ends.free a hs.2

/-! ## 4. Inherited Exchange Symmetry and Internal Transition -/

/-- Inherited `U0` exchange action `G([x, y]) = [swap x, swap y]` on `UnorderedPair u.H`. -/
def exchAct (u : U0) : UnorderedPair u.H → UnorderedPair u.H :=
  Quot.lift (fun p : u.H × u.H => upair (u.ends.swap p.1) (u.ends.swap p.2)) (by
    intro ⟨p1, p2⟩ ⟨q1, q2⟩ h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · cases h1; cases h2; rfl
    · cases h1; cases h2; exact upair_comm _ _)

theorem exchAct_invol (u : U0) (c : UnorderedPair u.H) : exchAct u (exchAct u c) = c := by
  refine Quot.inductionOn c fun ⟨x, y⟩ => ?_
  change upair (u.ends.swap (u.ends.swap x)) (u.ends.swap (u.ends.swap y)) = upair x y
  rw [u.ends.invol x, u.ends.invol y]

theorem embedDiag_equivariant (u : U0) (x : u.H) :
    exchAct u (embedDiag x) = embedDiag (u.ends.swap x) :=
  rfl

theorem exchAct_fixes_mixed (u : U0) (x : u.H) :
    exchAct u (upair x (u.ends.swap x)) = upair x (u.ends.swap x) := by
  change upair (u.ends.swap x) (u.ends.swap (u.ends.swap x)) = upair x (u.ends.swap x)
  rw [u.ends.invol x]
  exact upair_comm (u.ends.swap x) x

/-- Internal transition `makeDiffStep` ("make different; if already different, keep different"):
uses only `u.ends.swap`, selecting no pole and requiring no `[DecidableEq]`. -/
def makeDiffStep (u : U0) : UnorderedPair u.H → UnorderedPair u.H :=
  Quot.lift (fun p : u.H × u.H => upair p.1 (u.ends.swap p.1))
    (fun p q _ => mixed_unique u p.1 q.1)

theorem makeDiffStep_eq_mixed (u : U0) (c : UnorderedPair u.H) (x : u.H) :
    makeDiffStep u c = upair x (u.ends.swap x) := by
  refine Quot.inductionOn c fun ⟨y, _⟩ => mixed_unique u y x

theorem makeDiffStep_commutes_exchAct (u : U0) (c : UnorderedPair u.H) :
    makeDiffStep u (exchAct u c) = exchAct u (makeDiffStep u c) := by
  obtain ⟨a, _⟩ := u.ends.oneOrbit
  rw [makeDiffStep_eq_mixed u (exchAct u c) a, makeDiffStep_eq_mixed u c a, exchAct_fixes_mixed u a]

theorem makeDiffStep_idem (u : U0) (c : UnorderedPair u.H) :
    makeDiffStep u (makeDiffStep u c) = makeDiffStep u c := by
  obtain ⟨a, _⟩ := u.ends.oneOrbit
  rw [makeDiffStep_eq_mixed u (makeDiffStep u c) a, makeDiffStep_eq_mixed u c a]

theorem makeDiffStep_constant (u : U0) (c₁ c₂ : UnorderedPair u.H) :
    makeDiffStep u c₁ = makeDiffStep u c₂ := by
  obtain ⟨a, _⟩ := u.ends.oneOrbit
  rw [makeDiffStep_eq_mixed u c₁ a, makeDiffStep_eq_mixed u c₂ a]

theorem makeDiffStep_not_injective (u : U0) :
    ¬ (∀ c₁ c₂ : UnorderedPair u.H, makeDiffStep u c₁ = makeDiffStep u c₂ → c₁ = c₂) := by
  intro hinj
  obtain ⟨a, _⟩ := u.ends.oneOrbit
  have h12 := makeDiffStep_constant u (upair a a) (upair a (u.ends.swap a))
  exact (three_states_pairwise_ne u a).2.1 (hinj _ _ h12)

/-- Complete classification of `exchAct`-equivariant endomorphisms on `UnorderedPair u.H`:
identity, diagonal swap, or `makeDiffStep`. -/
theorem equivariant_endomorphism_classification (u : U0)
    (f : UnorderedPair u.H → UnorderedPair u.H)
    (heq : ∀ c, f (exchAct u c) = exchAct u (f c)) :
    (∀ c, f c = c) ∨ (∀ c, f c = exchAct u c) ∨ (∀ c, f c = makeDiffStep u c) := by
  obtain ⟨a, _⟩ := u.ends.oneOrbit
  let aa : UnorderedPair u.H := upair a a
  let bb : UnorderedPair u.H := upair (u.ends.swap a) (u.ends.swap a)
  let mu : UnorderedPair u.H := upair a (u.ends.swap a)
  have hne := three_states_pairwise_ne u a
  have hmu_fix : exchAct u (f mu) = f mu := by
    rw [← heq mu, exchAct_fixes_mixed u a]
  have hfmu : f mu = mu := by
    cases unorderedPair_three_states u a (f mu) with
    | inl haa =>
      rw [haa] at hmu_fix
      exact False.elim (hne.1 hmu_fix.symm)
    | inr hrest =>
      cases hrest with
      | inl hbb =>
        have hba : exchAct u bb = aa := by
          change upair (u.ends.swap (u.ends.swap a)) (u.ends.swap (u.ends.swap a)) = upair a a
          rw [u.ends.invol a]
        rw [hbb, hba] at hmu_fix
        exact False.elim (hne.1 hmu_fix)
      | inr hmu => exact hmu
  cases unorderedPair_three_states u a (f aa) with
  | inl haa =>
    left
    intro c
    have hbb : f bb = bb := by
      have h1 : f bb = f (exchAct u aa) := rfl
      rw [h1, heq aa, haa]
      rfl
    cases unorderedPair_three_states u a c with
    | inl h => rw [h, haa]
    | inr h =>
      cases h with
      | inl h => rw [h, hbb]
      | inr h => rw [h, hfmu]
  | inr hrest =>
    cases hrest with
    | inl hbb =>
      right; left
      intro c
      have hfbb : f bb = aa := by
        have h1 : f bb = f (exchAct u aa) := rfl
        rw [h1, heq aa, hbb]
        change upair (u.ends.swap (u.ends.swap a)) (u.ends.swap (u.ends.swap a)) = aa
        rw [u.ends.invol a]
      have hxbb : exchAct u bb = aa := by
        change upair (u.ends.swap (u.ends.swap a)) (u.ends.swap (u.ends.swap a)) = aa
        rw [u.ends.invol a]
      cases unorderedPair_three_states u a c with
      | inl h => rw [h, hbb]; rfl
      | inr h =>
        cases h with
        | inl h => rw [h, hfbb, hxbb]
        | inr h => rw [h, hfmu, exchAct_fixes_mixed u a]
    | inr hmu =>
      right; right
      intro c
      have hfbb : f bb = mu := by
        have h1 : f bb = f (exchAct u aa) := rfl
        rw [h1, heq aa, hmu, exchAct_fixes_mixed u a]
      cases unorderedPair_three_states u a c with
      | inl h => exact ((congrArg f h).trans hmu).trans (makeDiffStep_eq_mixed u c a).symm
      | inr h =>
        cases h with
        | inl h => exact ((congrArg f h).trans hfbb).trans (makeDiffStep_eq_mixed u c a).symm
        | inr h => exact ((congrArg f h).trans hfmu).trans (makeDiffStep_eq_mixed u c a).symm

/-- Any non-injective `exchAct`-equivariant update on `UnorderedPair u.H` equals `makeDiffStep u`. -/
theorem unique_equivariant_noninjective_step (u : U0)
    (f : UnorderedPair u.H → UnorderedPair u.H)
    (heq : ∀ c, f (exchAct u c) = exchAct u (f c))
    (hni : ¬ (∀ c₁ c₂ : UnorderedPair u.H, f c₁ = f c₂ → c₁ = c₂)) :
    ∀ c, f c = makeDiffStep u c := by
  cases equivariant_endomorphism_classification u f heq with
  | inl hid =>
    exfalso
    apply hni
    intro c₁ c₂ h
    rw [hid c₁, hid c₂] at h
    exact h
  | inr hrest =>
    cases hrest with
    | inl hsw =>
      exfalso
      apply hni
      intro c₁ c₂ h
      rw [hsw c₁, hsw c₂] at h
      have hi := congrArg (exchAct u) h
      rw [exchAct_invol u c₁, exchAct_invol u c₂] at hi
      exact hi
    | inr hmake => exact hmake

/-! ## 5. Symmetry-Respecting Readouts (Propositional and Data-Level) -/

/-- Propositional equal-pair predicate on `UnorderedPair H` (needs no `DecidableEq`). -/
def IsEqual {H : Type} : UnorderedPair H → Prop :=
  Quot.lift (fun p : H × H => p.1 = p.2) (by
    intro ⟨p1, p2⟩ ⟨q1, q2⟩ h
    apply propext
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · cases h1; cases h2; exact Iff.rfl
    · cases h1; cases h2; exact eq_comm)

/-- Propositional different-pair predicate on `UnorderedPair H` (needs no `DecidableEq`). -/
def IsDifferent {H : Type} : UnorderedPair H → Prop :=
  Quot.lift (fun p : H × H => p.1 ≠ p.2) (by
    intro ⟨p1, p2⟩ ⟨q1, q2⟩ h
    apply propext
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · cases h1; cases h2; exact Iff.rfl
    · cases h1; cases h2; exact ne_comm)

theorem isEqual_exchAct_iff (u : U0) (c : UnorderedPair u.H) :
    IsEqual (exchAct u c) ↔ IsEqual c := by
  refine Quot.inductionOn c fun ⟨x, y⟩ => ?_
  change (u.ends.swap x = u.ends.swap y) ↔ (x = y)
  constructor
  · intro h
    have h2 := congrArg u.ends.swap h
    rw [u.ends.invol x, u.ends.invol y] at h2
    exact h2
  · intro h
    exact congrArg u.ends.swap h

theorem isDifferent_exchAct_iff (u : U0) (c : UnorderedPair u.H) :
    IsDifferent (exchAct u c) ↔ IsDifferent c := by
  refine Quot.inductionOn c fun ⟨x, y⟩ => ?_
  change (u.ends.swap x ≠ u.ends.swap y) ↔ (x ≠ y)
  have heq := isEqual_exchAct_iff u (upair x y)
  exact not_congr heq

theorem isEqual_after_makeDiffStep_false (u : U0) (c : UnorderedPair u.H) :
    ¬ IsEqual (makeDiffStep u c) := by
  obtain ⟨a, _⟩ := u.ends.oneOrbit
  rw [makeDiffStep_eq_mixed u c a]
  exact (u.ends.free a).symm

theorem isDifferent_after_makeDiffStep (u : U0) (c : UnorderedPair u.H) :
    IsDifferent (makeDiffStep u c) := by
  obtain ⟨a, _⟩ := u.ends.oneOrbit
  rw [makeDiffStep_eq_mixed u c a]
  exact (u.ends.free a).symm

/-- Two-value relative readout type (`equal` vs `different`, without `Bool` pole labels). -/
inductive RelState : Type where
  | equal : RelState
  | different : RelState
  deriving DecidableEq

private def pairRelState {H : Type} (dec : DecidableEq H) (p : H × H) : RelState :=
  match dec p.1 p.2 with
  | isTrue _ => RelState.equal
  | isFalse _ => RelState.different

/-- Constructive symmetry-respecting readout on `UnorderedPair H` supplied `[DecidableEq H]`. -/
def relReadout {H : Type} [dec : DecidableEq H] : UnorderedPair H → RelState :=
  Quot.lift (pairRelState dec) (by
    intro ⟨a, b⟩ ⟨c, d⟩ h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only at h1 h2
      subst h1; subst h2; rfl
    · simp only at h1 h2
      subst h1; subst h2
      unfold pairRelState
      cases dec a b with
      | isTrue hab =>
        cases dec b a with
        | isTrue _ => rfl
        | isFalse hne => exact False.elim (hne hab.symm)
      | isFalse hne =>
        cases dec b a with
        | isTrue hba => exact False.elim (hne hba.symm)
        | isFalse _ => rfl)

theorem relReadout_eq_equal_iff {H : Type} [dec : DecidableEq H] (x y : H) :
    relReadout (upair x y) = RelState.equal ↔ x = y := by
  change pairRelState dec (x, y) = RelState.equal ↔ x = y
  unfold pairRelState
  cases dec x y with
  | isTrue h => exact Iff.intro (fun _ => h) (fun _ => rfl)
  | isFalse h => exact Iff.intro (fun he => Bool.noConfusion (congrArg (fun s => match s with | RelState.equal => true | RelState.different => false) he)) (fun he => False.elim (h he))

theorem relReadout_diag {H : Type} [dec : DecidableEq H] (x : H) :
    relReadout (embedDiag x) = RelState.equal :=
  (relReadout_eq_equal_iff x x).mpr rfl

theorem relReadout_exchAct_invariant (u : U0) [DecidableEq u.H] (c : UnorderedPair u.H) :
    relReadout (exchAct u c) = relReadout c := by
  refine Quot.inductionOn c fun ⟨x, y⟩ => ?_
  have hsx := (isEqual_exchAct_iff u (upair x y))
  change relReadout (upair (u.ends.swap x) (u.ends.swap y)) = relReadout (upair x y)
  cases h1 : relReadout (upair (u.ends.swap x) (u.ends.swap y)) with
  | equal =>
    have heq1 : u.ends.swap x = u.ends.swap y := (relReadout_eq_equal_iff _ _).mp h1
    have heq2 : x = y := hsx.mp heq1
    exact ((relReadout_eq_equal_iff x y).mpr heq2).symm
  | different =>
    cases h2 : relReadout (upair x y) with
    | different => rfl
    | equal =>
      have heq2 : x = y := (relReadout_eq_equal_iff x y).mp h2
      have heq1 : u.ends.swap x = u.ends.swap y := hsx.mpr heq2
      have h1eq : relReadout (upair (u.ends.swap x) (u.ends.swap y)) = RelState.equal :=
        (relReadout_eq_equal_iff _ _).mpr heq1
      rw [h1] at h1eq
      cases h1eq

theorem relReadout_after_step (u : U0) [DecidableEq u.H] (c : UnorderedPair u.H) :
    relReadout (makeDiffStep u c) = RelState.different := by
  obtain ⟨a, _⟩ := u.ends.oneOrbit
  rw [makeDiffStep_eq_mixed u c a]
  cases h : relReadout (upair a (u.ends.swap a)) with
  | different => rfl
  | equal =>
    have heq := (relReadout_eq_equal_iff a (u.ends.swap a)).mp h
    exact False.elim ((u.ends.free a).symm heq)

/-- Exact necessity and sufficiency of `[DecidableEq H]` for the data-level `RelState` readout:
an explicit data readout separating diagonal from off-diagonal configurations exists iff `DecidableEq H`
is inhabited. -/
theorem data_readout_iff_decidableEq (H : Type) :
    (∃ R : UnorderedPair H → RelState, ∀ x y : H, R (upair x y) = RelState.equal ↔ x = y) ↔
      Nonempty (DecidableEq H) := by
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨fun x y => ?_⟩
    cases h : R (upair x y) with
    | equal => exact isTrue ((hR x y).mp h)
    | different =>
      exact isFalse (fun he => by
        have heq := (hR x y).mpr he
        rw [h] at heq
        cases heq)
  · rintro ⟨dec⟩
    exact ⟨@relReadout H dec, fun x y => @relReadout_eq_equal_iff H dec x y⟩

/-- Induced one-shot quotient latch on `RelState`: `equal -> different`, `different -> different`. -/
def relLatchStep (_ : RelState) : RelState :=
  RelState.different

theorem relReadout_factors_latch (u : U0) [DecidableEq u.H] (c : UnorderedPair u.H) :
    relReadout (makeDiffStep u c) = relLatchStep (relReadout c) :=
  relReadout_after_step u c

theorem relLatchStep_not_injective :
    relLatchStep RelState.equal = relLatchStep RelState.different ∧
      RelState.equal ≠ RelState.different :=
  ⟨rfl, fun h => by cases h⟩

/-! ## 6. Checked Before / After Witnesses and Additional Terms Inventory -/

/-- Abstract witnessed internal transition theorem over any `u : U0` with `[DecidableEq u.H]`. -/
theorem witnessed_internal_transition_on_u0 (u : U0) [DecidableEq u.H] :
    ∃ before : UnorderedPair u.H,
      relReadout before = RelState.equal ∧
      relReadout (makeDiffStep u before) = RelState.different ∧
      relReadout before ≠ relReadout (makeDiffStep u before) ∧
      relReadout (exchAct u before) = RelState.equal ∧
      makeDiffStep u (exchAct u before) = makeDiffStep u before ∧
      makeDiffStep u (makeDiffStep u before) = makeDiffStep u before := by
  obtain ⟨a, _⟩ := u.ends.oneOrbit
  refine ⟨embedDiag a, relReadout_diag a, relReadout_after_step u _, ?_, ?_, ?_, ?_⟩
  · rw [relReadout_diag a, relReadout_after_step u _]
    intro h; cases h
  · rw [relReadout_exchAct_invariant u, relReadout_diag a]
  · rw [makeDiffStep_commutes_exchAct u, makeDiffStep_constant u _ (embedDiag a)]
    exact exchAct_fixes_mixed u a
  · exact makeDiffStep_idem u _

/-- Concrete witness carrier configurations on `boolU0`. -/
def boolBefore0 : UnorderedPair Bool := embedDiag false
def boolBefore1 : UnorderedPair Bool := embedDiag true
def boolAfter : UnorderedPair Bool := makeDiffStep boolU0 boolBefore0

/-- Concrete kernel-checked before/after witness on `boolU0` showing twin equality states,
swap-invariant readout flip (`equal -> different`), and persistence (`different -> different`). -/
theorem boolU0_checked_before_after_witness :
    letI : DecidableEq boolU0.H := inferInstanceAs (DecidableEq Bool)
    boolBefore0 ≠ boolBefore1 ∧
    exchAct boolU0 boolBefore0 = boolBefore1 ∧
    relReadout boolBefore0 = RelState.equal ∧
    relReadout boolBefore1 = RelState.equal ∧
    makeDiffStep boolU0 boolBefore0 = boolAfter ∧
    makeDiffStep boolU0 boolBefore1 = boolAfter ∧
    makeDiffStep boolU0 boolAfter = boolAfter ∧
    relReadout boolAfter = RelState.different ∧
    relReadout boolBefore0 ≠ relReadout boolAfter := by
  letI : DecidableEq boolU0.H := inferInstanceAs (DecidableEq Bool)
  refine ⟨?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · exact (three_states_pairwise_ne boolU0 false).1
  · exact makeDiffStep_constant boolU0 boolBefore1 boolBefore0
  · exact makeDiffStep_idem boolU0 boolBefore0
  · exact @relReadout_after_step boolU0 inferInstance boolBefore0
  · intro h
    have hb : relReadout boolBefore0 = RelState.equal := rfl
    have ha := @relReadout_after_step boolU0 inferInstance boolBefore0
    change relReadout boolAfter = RelState.different at ha
    rw [hb, ha] at h
    cases h

/-- Explicit bundle of additional terms added on top of bare `U0` to obtain a constructive
witnessed internal transition:
1. Unordered pair configuration space `UnorderedPair u.H` (adds diagonal `[x, x]` copies
   excluded by `PairLabel`'s `a ≠ b` field in `UnorderedOccurrence`).
2. `[DecidableEq u.H]` (exact operational requirement for computable `relReadout : UnorderedPair u.H → RelState`).
3. Directed non-injective update admissibility `makeDiffStep` (static structure does not make an
   update occur by itself).
4. Symmetry-respecting equal-initialized configuration `initialConfig` (`IsEqual initialConfig`,
   without choosing a preferred pole). -/
structure WitnessedTransitionTerms where
  u0 : U0
  decEq : DecidableEq u0.H
  initialConfig : UnorderedPair u0.H
  initial_is_equal : IsEqual initialConfig

theorem witnessedTransitionTerms_soundness (T : WitnessedTransitionTerms) :
    letI := T.decEq
    relReadout T.initialConfig = RelState.equal ∧
    relReadout (makeDiffStep T.u0 T.initialConfig) = RelState.different ∧
    relReadout T.initialConfig ≠ relReadout (makeDiffStep T.u0 T.initialConfig) ∧
    relReadout (exchAct T.u0 T.initialConfig) = RelState.equal ∧
    makeDiffStep T.u0 (makeDiffStep T.u0 T.initialConfig) = makeDiffStep T.u0 T.initialConfig := by
  letI := T.decEq
  have hinit : relReadout T.initialConfig = RelState.equal := by
    refine Quot.inductionOn T.initialConfig (fun ⟨x, y⟩ hxy => ?_) T.initial_is_equal
    exact (relReadout_eq_equal_iff x y).mpr hxy
  refine ⟨hinit, relReadout_after_step T.u0 T.initialConfig, ?_, ?_, makeDiffStep_idem T.u0 T.initialConfig⟩
  · rw [hinit, relReadout_after_step T.u0 T.initialConfig]
    intro h; cases h
  · rw [relReadout_exchAct_invariant T.u0 T.initialConfig, hinit]

/-! ## 7. Axiom Audit Section -/

#print axioms u0_orbit_from_any
#print axioms u0_no_invariant_pole
#print axioms u0_equivariant_endomorphism_is_id_or_swap
#print axioms u0_equivariant_endomorphism_injective
#print axioms u0_invariant_unary_readout_constant
#print axioms native_unordered_occurrence_subsingleton
#print axioms native_unordered_occurrence_inhabited
#print axioms u0_orbit_subsingleton
#print axioms subsingleton_no_witnessed_transition
#print axioms upair_comm
#print axioms upair_eq_iff
#print axioms embedDiag_injective
#print axioms mixed_unique
#print axioms embedNativeOcc_eq_mixed
#print axioms unorderedPair_three_states
#print axioms three_states_pairwise_ne
#print axioms exchAct_invol
#print axioms embedDiag_equivariant
#print axioms exchAct_fixes_mixed
#print axioms makeDiffStep_eq_mixed
#print axioms makeDiffStep_commutes_exchAct
#print axioms makeDiffStep_idem
#print axioms makeDiffStep_constant
#print axioms makeDiffStep_not_injective
#print axioms equivariant_endomorphism_classification
#print axioms unique_equivariant_noninjective_step
#print axioms isEqual_exchAct_iff
#print axioms isDifferent_exchAct_iff
#print axioms isEqual_after_makeDiffStep_false
#print axioms isDifferent_after_makeDiffStep
#print axioms relReadout_eq_equal_iff
#print axioms relReadout_diag
#print axioms relReadout_exchAct_invariant
#print axioms relReadout_after_step
#print axioms data_readout_iff_decidableEq
#print axioms relReadout_factors_latch
#print axioms relLatchStep_not_injective
#print axioms witnessed_internal_transition_on_u0
#print axioms boolU0_checked_before_after_witness
#print axioms witnessedTransitionTerms_soundness

end ZjhcWitnessedTransition
