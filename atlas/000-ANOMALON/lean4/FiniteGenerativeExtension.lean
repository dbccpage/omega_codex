import Mathlib

universe u v

namespace FiniteGenerativeExtension

structure Constructor (U : Type u) where
  arity : Nat
  eval : (Fin arity → U) → U

inductive Derivation
    {U : Type u} {K : Type v}
    (C : K → Constructor U) (enabled : Set K)
    (seeds allowed : Set U) : U → Type (max u v)
  | seed {x : U} :
      x ∈ seeds → x ∈ allowed → Derivation C enabled seeds allowed x
  | build (k : K) (hk : k ∈ enabled)
      (args : Fin (C k).arity → U)
      (hout : (C k).eval args ∈ allowed)
      (premises : ∀ i, Derivation C enabled seeds allowed (args i)) :
      Derivation C enabled seeds allowed ((C k).eval args)

def Generated {U : Type u} {K : Type v}
    (C : K → Constructor U) (enabled : Set K)
    (seeds allowed : Set U) : Set U :=
  {x | Nonempty (Derivation C enabled seeds allowed x)}

def ConstructorClosed {U : Type u} {K : Type v}
    (C : K → Constructor U) (enabled : Set K)
    (allowed invariant : Set U) : Prop :=
  ∀ k, k ∈ enabled → ∀ args : Fin (C k).arity → U,
    (∀ i, args i ∈ invariant) →
    (C k).eval args ∈ allowed →
    (C k).eval args ∈ invariant

structure AdequateInvariant {U : Type u} {K : Type v}
    (C : K → Constructor U) (enabled : Set K)
    (seeds allowed : Set U) (invariant : Set U) : Prop where
  containsSeeds : ∀ x, x ∈ seeds → x ∈ allowed → x ∈ invariant
  contained : invariant ⊆ allowed
  closed : ConstructorClosed C enabled allowed invariant

theorem generated_contains_seeds
    {U : Type u} {K : Type v}
    (C : K → Constructor U) (enabled : Set K)
    (seeds allowed : Set U) {x : U}
    (hseed : x ∈ seeds) (hallowed : x ∈ allowed) :
    x ∈ Generated C enabled seeds allowed := by
  change Nonempty (Derivation C enabled seeds allowed x)
  exact ⟨Derivation.seed hseed hallowed⟩

theorem generated_closed
    {U : Type u} {K : Type v}
    (C : K → Constructor U) (enabled : Set K)
    (seeds allowed : Set U)
    (k : K) (hk : k ∈ enabled)
    (args : Fin (C k).arity → U)
    (hargs : ∀ i, args i ∈ Generated C enabled seeds allowed)
    (hout : (C k).eval args ∈ allowed) :
    (C k).eval args ∈ Generated C enabled seeds allowed := by
  classical
  change Nonempty (Derivation C enabled seeds allowed ((C k).eval args))
  refine ⟨Derivation.build k hk args hout ?_⟩
  intro i
  exact Classical.choice (hargs i)

theorem generated_least
    {U : Type u} {K : Type v}
    (C : K → Constructor U) (enabled : Set K)
    (seeds allowed : Set U) {I : Set U}
    (hseed : ∀ x, x ∈ seeds → x ∈ allowed → x ∈ I)
    (hclosed : ConstructorClosed C enabled allowed I) :
    Generated C enabled seeds allowed ⊆ I := by
  intro x hx
  change Nonempty (Derivation C enabled seeds allowed x) at hx
  rcases hx with ⟨d⟩
  induction d with
  | seed hs ha =>
      exact hseed _ hs ha
  | build k hk args hout premises ih =>
      exact hclosed k hk args (fun i => ih i) hout

theorem generated_subset_allowed
    {U : Type u} {K : Type v}
    (C : K → Constructor U) (enabled : Set K)
    (seeds allowed : Set U) :
    Generated C enabled seeds allowed ⊆ allowed := by
  apply generated_least C enabled seeds allowed
  · intro x _ hallowed
    exact hallowed
  · intro k _ _ _ hout
    exact hout

theorem generated_is_invariant
    {U : Type u} {K : Type v}
    (C : K → Constructor U) (enabled : Set K)
    (seeds allowed : Set U) :
    AdequateInvariant C enabled seeds allowed
      (Generated C enabled seeds allowed) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hs ha
    exact generated_contains_seeds C enabled seeds allowed hs ha
  · exact generated_subset_allowed C enabled seeds allowed
  · intro k hk args hargs hout
    exact generated_closed C enabled seeds allowed k hk args hargs hout

theorem generated_has_finite_derivation
    {U : Type u} {K : Type v}
    (C : K → Constructor U) (enabled : Set K)
    (seeds allowed : Set U) {x : U}
    (hx : x ∈ Generated C enabled seeds allowed) :
    Nonempty (Derivation C enabled seeds allowed x) := by
  simpa [Generated] using hx

theorem not_generated_iff_exists_invariant
    {U : Type u} {K : Type v}
    (C : K → Constructor U) (enabled : Set K)
    (seeds allowed : Set U) (target : U) :
    target ∉ Generated C enabled seeds allowed ↔
      ∃ I : Set U,
        AdequateInvariant C enabled seeds allowed I ∧ target ∉ I := by
  constructor
  · intro hnot
    exact ⟨Generated C enabled seeds allowed,
      generated_is_invariant C enabled seeds allowed, hnot⟩
  · rintro ⟨I, hI, htarget⟩ hgenerated
    apply htarget
    exact generated_least C enabled seeds allowed
      hI.containsSeeds hI.closed hgenerated

def ConstructorViolation
    {U : Type u} {K : Type v}
    (C : K → Constructor U) (enabled : Set K)
    (allowed invariant : Set U) : Prop :=
  ∃ k, k ∈ enabled ∧ ∃ args : Fin (C k).arity → U,
    (∀ i, args i ∈ invariant) ∧
    (C k).eval args ∈ allowed ∧
    (C k).eval args ∉ invariant

theorem constructor_violation_iff_not_closed
    {U : Type u} {K : Type v}
    (C : K → Constructor U) (enabled : Set K)
    (allowed invariant : Set U) :
    ConstructorViolation C enabled allowed invariant ↔
      ¬ ConstructorClosed C enabled allowed invariant := by
  constructor
  · rintro ⟨k, hk, args, hargs, hout, hnot⟩ hclosed
    exact hnot (hclosed k hk args hargs hout)
  · intro hnotClosed
    classical
    by_contra hnoViolation
    apply hnotClosed
    intro k hk args hargs hout
    by_contra hnot
    exact hnoViolation ⟨k, hk, args, hargs, hout, hnot⟩

def SuccessfulExtension
    {U : Type u} {K : Type v}
    (C : K → Constructor U) (base : Set K)
    (seeds allowed : Set U) (target : U) (extra : Set K) : Prop :=
  target ∈ Generated C (base ∪ extra) seeds allowed

theorem extension_criterion
    {U : Type u} {K : Type v}
    (C : K → Constructor U) (base extra : Set K)
    (seeds allowed : Set U) (target : U) :
    SuccessfulExtension C base seeds allowed target extra ↔
      ∀ I : Set U,
        AdequateInvariant C base seeds allowed I →
        target ∉ I →
        ¬ ConstructorClosed C extra allowed I := by
  classical
  constructor
  · intro hgenerated I hI htarget hExtra
    have hUnion : ConstructorClosed C (base ∪ extra) allowed I := by
      intro k hk args hargs hout
      rcases (Set.mem_union _ _ _).mp hk with hbase | hextra
      · exact hI.closed k hbase args hargs hout
      · exact hExtra k hextra args hargs hout
    exact htarget
      (generated_least C (base ∪ extra) seeds allowed
        hI.containsSeeds hUnion hgenerated)
  · intro hbreak
    by_contra hnotGenerated
    let I : Set U := Generated C (base ∪ extra) seeds allowed
    have hI : AdequateInvariant C base seeds allowed I := by
      refine ⟨?_, ?_, ?_⟩
      · intro x hs ha
        exact generated_contains_seeds C (base ∪ extra) seeds allowed hs ha
      · exact generated_subset_allowed C (base ∪ extra) seeds allowed
      · intro k hk args hargs hout
        exact generated_closed C (base ∪ extra) seeds allowed k
          ((Set.mem_union _ _ _).mpr (Or.inl hk)) args hargs hout
    have hExtra : ConstructorClosed C extra allowed I := by
      intro k hk args hargs hout
      exact generated_closed C (base ∪ extra) seeds allowed k
        ((Set.mem_union _ _ _).mpr (Or.inr hk)) args hargs hout
    exact (hbreak I hI hnotGenerated) hExtra

def AddedBy
    {U : Type u} {K : Type v}
    (C : K → Constructor U) (enabled : Set K)
    (allowed I : Set U) : Set U :=
  {x | ∃ k, k ∈ enabled ∧ ∃ args : Fin (C k).arity → U,
    (∀ i, args i ∈ I) ∧
    (C k).eval args ∈ allowed ∧
    (C k).eval args = x}

def Next
    {U : Type u} {K : Type v}
    (C : K → Constructor U) (enabled : Set K)
    (allowed I : Set U) : Set U :=
  I ∪ AddedBy C enabled allowed I

def Stage
    {U : Type u} {K : Type v}
    (C : K → Constructor U) (enabled : Set K)
    (seeds allowed : Set U) : Nat → Set U
  | 0 => {x | x ∈ seeds ∧ x ∈ allowed}
  | n + 1 => Next C enabled allowed (Stage C enabled seeds allowed n)

theorem stage_succ_subset
    {U : Type u} {K : Type v}
    (C : K → Constructor U) (enabled : Set K)
    (seeds allowed : Set U) (n : Nat) :
    Stage C enabled seeds allowed n ⊆
      Stage C enabled seeds allowed (n + 1) := by
  intro x hx
  change x ∈ Next C enabled allowed (Stage C enabled seeds allowed n)
  exact (Set.mem_union _ _ _).mpr (Or.inl hx)

theorem stage_monotone
    {U : Type u} {K : Type v}
    (C : K → Constructor U) (enabled : Set K)
    (seeds allowed : Set U) :
    Monotone (Stage C enabled seeds allowed) := by
  apply monotone_nat_of_le_succ
  intro n
  exact stage_succ_subset C enabled seeds allowed n

theorem stage_subset_generated
    {U : Type u} {K : Type v}
    (C : K → Constructor U) (enabled : Set K)
    (seeds allowed : Set U) (n : Nat) :
    Stage C enabled seeds allowed n ⊆
      Generated C enabled seeds allowed := by
  induction n with
  | zero =>
      intro x hx
      rcases hx with ⟨hs, ha⟩
      exact generated_contains_seeds C enabled seeds allowed hs ha
  | succ n ih =>
      intro x hx
      change x ∈ Next C enabled allowed (Stage C enabled seeds allowed n) at hx
      rcases (Set.mem_union _ _ _).mp hx with hx | hx
      · exact ih hx
      · rcases hx with ⟨k, hk, args, hargs, hout, heq⟩
        subst x
        exact generated_closed C enabled seeds allowed k hk args
          (fun i => ih (hargs i)) hout

theorem stage_fixed_eq_generated
    {U : Type u} {K : Type v}
    (C : K → Constructor U) (enabled : Set K)
    (seeds allowed : Set U) (n : Nat)
    (hfixed : Stage C enabled seeds allowed n =
      Stage C enabled seeds allowed (n + 1)) :
    Stage C enabled seeds allowed n =
      Generated C enabled seeds allowed := by
  apply le_antisymm
  · exact stage_subset_generated C enabled seeds allowed n
  · apply generated_least C enabled seeds allowed
    · intro x hs ha
      have hx0 : x ∈ Stage C enabled seeds allowed 0 := ⟨hs, ha⟩
      exact stage_monotone C enabled seeds allowed (Nat.zero_le n) hx0
    · intro k hk args hargs hout
      have hxnext : (C k).eval args ∈
          Stage C enabled seeds allowed (n + 1) := by
        change (C k).eval args ∈
          Next C enabled allowed (Stage C enabled seeds allowed n)
        exact (Set.mem_union _ _ _).mpr
          (Or.inr ⟨k, hk, args, hargs, hout, rfl⟩)
      rw [← hfixed] at hxnext
      exact hxnext

noncomputable def StageFinset
    {U : Type u} {K : Type v} [Fintype U]
    (C : K → Constructor U) (enabled : Set K)
    (seeds allowed : Set U) (n : Nat) : Finset U := by
  classical
  exact Finset.univ.filter
    (fun x => x ∈ Stage C enabled seeds allowed n)

@[simp] theorem mem_stageFinset
    {U : Type u} {K : Type v} [Fintype U]
    (C : K → Constructor U) (enabled : Set K)
    (seeds allowed : Set U) (n : Nat) (x : U) :
    x ∈ StageFinset C enabled seeds allowed n ↔
      x ∈ Stage C enabled seeds allowed n := by
  classical
  simp [StageFinset]

noncomputable def StageCard
    {U : Type u} {K : Type v} [Fintype U]
    (C : K → Constructor U) (enabled : Set K)
    (seeds allowed : Set U) (n : Nat) : Nat :=
  (StageFinset C enabled seeds allowed n).card

theorem stageCard_le
    {U : Type u} {K : Type v} [Fintype U]
    (C : K → Constructor U) (enabled : Set K)
    (seeds allowed : Set U) (n : Nat) :
    StageCard C enabled seeds allowed n ≤ Fintype.card U := by
  calc
    StageCard C enabled seeds allowed n ≤
        (Finset.univ : Finset U).card :=
      Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card U := by simp

theorem stageCard_strict
    {U : Type u} {K : Type v} [Fintype U]
    (C : K → Constructor U) (enabled : Set K)
    (seeds allowed : Set U) (n : Nat)
    (hneq : Stage C enabled seeds allowed n ≠
      Stage C enabled seeds allowed (n + 1)) :
    StageCard C enabled seeds allowed n <
      StageCard C enabled seeds allowed (n + 1) := by
  classical
  have hsub :
      StageFinset C enabled seeds allowed n ⊆
        StageFinset C enabled seeds allowed (n + 1) := by
    intro x hx
    have hx' : x ∈ Stage C enabled seeds allowed n := by
      simpa only [mem_stageFinset] using hx
    have hx'' : x ∈ Stage C enabled seeds allowed (n + 1) :=
      stage_succ_subset C enabled seeds allowed n hx'
    simpa only [mem_stageFinset] using hx''
  have hfinne :
      StageFinset C enabled seeds allowed n ≠
        StageFinset C enabled seeds allowed (n + 1) := by
    intro heq
    apply hneq
    ext x
    have hx : x ∈ StageFinset C enabled seeds allowed n ↔
        x ∈ StageFinset C enabled seeds allowed (n + 1) := by
      rw [heq]
    simpa only [mem_stageFinset] using hx
  have hcardle :
      StageCard C enabled seeds allowed n ≤
        StageCard C enabled seeds allowed (n + 1) := by
    unfold StageCard
    exact Finset.card_le_card hsub
  have hcardne :
      StageCard C enabled seeds allowed n ≠
        StageCard C enabled seeds allowed (n + 1) := by
    intro heq
    have hfinEq :
        StageFinset C enabled seeds allowed n =
          StageFinset C enabled seeds allowed (n + 1) := by
      apply Finset.eq_of_subset_of_card_le hsub
      unfold StageCard at heq
      omega
    exact hfinne hfinEq
  omega

theorem strictGrowth (f : Nat → Nat) :
    ∀ n, (∀ i, i < n → f i < f (i + 1)) → f 0 + n ≤ f n := by
  intro n
  induction n with
  | zero =>
      intro _
      simp
  | succ n ih =>
      intro h
      have hprev : f 0 + n ≤ f n := ih (by
        intro i hi
        exact h i (Nat.lt_succ_of_lt hi))
      have hlast : f n < f (n + 1) := h n (Nat.lt_succ_self n)
      omega

theorem exists_fixed_stage
    {U : Type u} {K : Type v} [Fintype U] [Fintype K]
    (C : K → Constructor U) (enabled : Set K)
    (seeds allowed : Set U) :
    ∃ n, n ≤ Fintype.card U ∧
      Stage C enabled seeds allowed n =
        Stage C enabled seeds allowed (n + 1) := by
  classical
  by_contra hNo
  have hstrict :
      ∀ i, i < Fintype.card U + 1 →
        StageCard C enabled seeds allowed i <
          StageCard C enabled seeds allowed (i + 1) := by
    intro i hi
    apply stageCard_strict C enabled seeds allowed i
    intro hEq
    exact hNo ⟨i, by omega, hEq⟩
  have hgrowth :=
    strictGrowth (StageCard C enabled seeds allowed) (Fintype.card U + 1) hstrict
  have hbound := stageCard_le C enabled seeds allowed (Fintype.card U + 1)
  omega

theorem finite_computation_stabilizes
    {U : Type u} {K : Type v} [Fintype U] [Fintype K]
    (C : K → Constructor U) (enabled : Set K)
    (seeds allowed : Set U) :
    ∃ n, n ≤ Fintype.card U ∧
      Stage C enabled seeds allowed n = Generated C enabled seeds allowed ∧
      Stage C enabled seeds allowed n =
        Stage C enabled seeds allowed (n + 1) := by
  rcases exists_fixed_stage C enabled seeds allowed with
    ⟨n, hn, hfixed⟩
  exact ⟨n, hn, stage_fixed_eq_generated C enabled seeds allowed n hfixed, hfixed⟩

theorem stage_at_card_eq_generated
    {U : Type u} {K : Type v} [Fintype U] [Fintype K]
    (C : K → Constructor U) (enabled : Set K)
    (seeds allowed : Set U) :
    Stage C enabled seeds allowed (Fintype.card U) =
      Generated C enabled seeds allowed := by
  obtain ⟨n, hn, hfinal, _⟩ :=
    finite_computation_stabilizes C enabled seeds allowed
  apply le_antisymm
  · exact stage_subset_generated C enabled seeds allowed (Fintype.card U)
  · rw [← hfinal]
    exact stage_monotone C enabled seeds allowed hn

theorem generated_mono_extra
    {U : Type u} {K : Type v}
    (C : K → Constructor U) (base : Set K)
    (seeds allowed : Set U) {A B : Set K} (hAB : A ⊆ B) :
    Generated C (base ∪ A) seeds allowed ⊆
      Generated C (base ∪ B) seeds allowed := by
  apply generated_least C (base ∪ A) seeds allowed
  · intro x hs ha
    exact generated_contains_seeds C (base ∪ B) seeds allowed hs ha
  · intro k hk args hargs hout
    have hk' : k ∈ base ∪ B := by
      rcases (Set.mem_union _ _ _).mp hk with hbase | hA
      · exact (Set.mem_union _ _ _).mpr (Or.inl hbase)
      · exact (Set.mem_union _ _ _).mpr (Or.inr (hAB hA))
    exact generated_closed C (base ∪ B) seeds allowed k hk' args hargs hout

theorem finite_optional_acquisition_iff_breaks_all
    {U : Type u} {K : Type v} [Fintype U] [Fintype K]
    (C : K → Constructor U) (base admitted : Set K)
    (seeds allowed : Set U) (target : U) :
    (∃ extra : Set K, extra ⊆ admitted ∧
      SuccessfulExtension C base seeds allowed target extra) ↔
    (∃ extra : Set K, extra ⊆ admitted ∧
      ∀ I : Set U,
        AdequateInvariant C base seeds allowed I →
        target ∉ I →
        ¬ ConstructorClosed C extra allowed I) := by
  constructor
  · rintro ⟨extra, hextra, hsuccess⟩
    exact ⟨extra, hextra,
      (extension_criterion C base extra seeds allowed target).mp hsuccess⟩
  · rintro ⟨extra, hextra, hbreak⟩
    exact ⟨extra, hextra,
      (extension_criterion C base extra seeds allowed target).mpr hbreak⟩

def SuccessfulFamilyCore {K : Type v} (family : Set (Set K)) : Set K :=
  {k | ∀ A, A ∈ family → k ∈ A}

theorem core_is_least_iff
    {K : Type v} (family : Set (Set K)) :
    (∃ A, A ∈ family ∧ ∀ B, B ∈ family → A ⊆ B) ↔
      SuccessfulFamilyCore family ∈ family := by
  constructor
  · rintro ⟨A, hA, hleast⟩
    have heq : SuccessfulFamilyCore family = A := by
      ext k
      constructor
      · intro hk
        exact hk A hA
      · intro hk B hB
        exact hleast B hB hk
    simpa [heq] using hA
  · intro hcore
    exact ⟨SuccessfulFamilyCore family, hcore,
      fun B hB k hk => hk B hB⟩

theorem least_successful_extension_unique
    {K : Type v} {family : Set (Set K)}
    {A B : Set K}
    (hA : A ∈ family) (hAleast : ∀ T, T ∈ family → A ⊆ T)
    (hB : B ∈ family) (hBleast : ∀ T, T ∈ family → B ⊆ T) :
    A = B := by
  apply Set.Subset.antisymm
  · exact hAleast B hB
  · exact hBleast A hA

def SuccessfulCandidates
    {U : Type u} {K : Type v}
    (C : K → Constructor U) (base admitted : Set K)
    (seeds allowed : Set U) (target : U) : Set (Set K) :=
  {extra | extra ⊆ admitted ∧
    SuccessfulExtension C base seeds allowed target extra}

theorem least_optional_extension_iff_core_successful
    {U : Type u} {K : Type v} [Fintype K]
    (C : K → Constructor U) (base admitted : Set K)
    (seeds allowed : Set U) (target : U) :
    (∃ extra : Set K,
      (extra ⊆ admitted ∧
        SuccessfulExtension C base seeds allowed target extra) ∧
      ∀ other : Set K,
        (other ⊆ admitted ∧
          SuccessfulExtension C base seeds allowed target other) →
        extra ⊆ other) ↔
      SuccessfulFamilyCore
        (SuccessfulCandidates C base admitted seeds allowed target) ∈
          SuccessfulCandidates C base admitted seeds allowed target := by
  simpa [SuccessfulCandidates] using
    (core_is_least_iff
      (SuccessfulCandidates C base admitted seeds allowed target))

inductive DemoState
  | seed
  | a
  | b
  | target
  deriving DecidableEq, Repr

instance : Fintype DemoState :=
  ⟨{.seed, .a, .b, .target}, by intro a; cases a <;> decide⟩

inductive DemoOp
  | makeA
  | makeB
  | finishA
  | finishB
  deriving DecidableEq, Repr

instance : Fintype DemoOp :=
  ⟨{.makeA, .makeB, .finishA, .finishB}, by intro a; cases a <;> decide⟩

def demoConstructor : DemoOp → Constructor DemoState
  | .makeA => ⟨0, fun _ => DemoState.a⟩
  | .makeB => ⟨0, fun _ => DemoState.b⟩
  | .finishA =>
      ⟨1, fun args =>
        if args (0 : Fin 1) = DemoState.a then DemoState.target else DemoState.seed⟩
  | .finishB =>
      ⟨1, fun args =>
        if args (0 : Fin 1) = DemoState.b then DemoState.target else DemoState.seed⟩

def demoEmptyArgs : Fin 0 → DemoState := Fin.elim0

def demoAArgs : Fin 1 → DemoState := fun _ => DemoState.a

def demoBArgs : Fin 1 → DemoState := fun _ => DemoState.b

def demoSeeds : Set DemoState := {DemoState.seed}

def demoChoiceA : Set DemoOp := {DemoOp.makeA, DemoOp.finishA}

def demoChoiceB : Set DemoOp := {DemoOp.makeB, DemoOp.finishB}

def demoMakeA : Set DemoOp := {DemoOp.makeA}

def demoSelectedInvariant : Set DemoState := {DemoState.seed}

def demoInvariantANoMake : Set DemoState := {DemoState.seed, DemoState.b}

def demoInvariantANoFinish : Set DemoState := {DemoState.seed, DemoState.a}

def demoInvariantBNoMake : Set DemoState := {DemoState.seed, DemoState.a}

def demoInvariantBNoFinish : Set DemoState := {DemoState.seed, DemoState.b}

def demoProtected : Set DemoState := {DemoState.seed, DemoState.a}

def demo_a_derivation :
    Derivation demoConstructor demoChoiceA demoSeeds Set.univ DemoState.a := by
  have h :
      Derivation demoConstructor demoChoiceA demoSeeds Set.univ
        ((demoConstructor DemoOp.makeA).eval demoEmptyArgs) :=
    Derivation.build DemoOp.makeA (by simp [demoChoiceA]) demoEmptyArgs
      (by simp) (by
        intro i
        exact Fin.elim0 i)
  simpa [demoConstructor, demoEmptyArgs] using h

def demo_target_derivation_A :
    Derivation demoConstructor demoChoiceA demoSeeds Set.univ DemoState.target := by
  have h :
      Derivation demoConstructor demoChoiceA demoSeeds Set.univ
        ((demoConstructor DemoOp.finishA).eval demoAArgs) :=
    Derivation.build (C := demoConstructor) DemoOp.finishA (Or.inr rfl) demoAArgs
      (Set.mem_univ _) (by
        intro i
        exact demo_a_derivation)
  simpa [demoConstructor, demoAArgs] using h

def demo_b_derivation :
    Derivation demoConstructor demoChoiceB demoSeeds Set.univ DemoState.b := by
  have h :
      Derivation demoConstructor demoChoiceB demoSeeds Set.univ
        ((demoConstructor DemoOp.makeB).eval demoEmptyArgs) :=
    Derivation.build DemoOp.makeB (by simp [demoChoiceB]) demoEmptyArgs
      (by simp) (by
        intro i
        exact Fin.elim0 i)
  simpa [demoConstructor, demoEmptyArgs] using h

def demo_target_derivation_B :
    Derivation demoConstructor demoChoiceB demoSeeds Set.univ DemoState.target := by
  have h :
      Derivation demoConstructor demoChoiceB demoSeeds Set.univ
        ((demoConstructor DemoOp.finishB).eval demoBArgs) :=
    Derivation.build (C := demoConstructor) DemoOp.finishB (Or.inr rfl) demoBArgs
      (Set.mem_univ _) (by
        intro i
        exact demo_b_derivation)
  simpa [demoConstructor, demoBArgs] using h

theorem demo_success_A :
    DemoState.target ∈
      Generated demoConstructor demoChoiceA demoSeeds Set.univ :=
  ⟨demo_target_derivation_A⟩

theorem demo_success_B :
    DemoState.target ∈
      Generated demoConstructor demoChoiceB demoSeeds Set.univ :=
  ⟨demo_target_derivation_B⟩

theorem demo_no_target_if_makeA_missing (E : Set DemoOp)
    (hE : E ⊆ demoChoiceA) (hmissing : DemoOp.makeA ∉ E) :
    DemoState.target ∉ Generated demoConstructor E demoSeeds Set.univ := by
  apply (not_generated_iff_exists_invariant
    demoConstructor E demoSeeds Set.univ DemoState.target).2
  refine ⟨demoInvariantANoMake, ?_, ?_⟩
  · constructor
    · intro x hs _
      have hx : x = DemoState.seed := by
        simpa [demoSeeds] using hs
      simpa [demoInvariantANoMake, hx]
    · intro x _
      simp
    · intro k hk args hargs hout
      have hkCases : k = DemoOp.makeA ∨ k = DemoOp.finishA := by
        have hk' : k ∈ demoChoiceA := hE hk
        simpa [demoChoiceA] using hk'
      rcases hkCases with hkA | hkFinish
      · subst k
        exact False.elim (hmissing hk)
      · subst k
        have harg : args (0 : Fin 1) ≠ DemoState.a := by
          intro heq
          have hmem := hargs (0 : Fin 1)
          rw [heq] at hmem
          simp [demoInvariantANoMake] at hmem
        simpa [demoConstructor, harg, demoInvariantANoMake]
  · simp [demoInvariantANoMake]

theorem demo_no_target_if_finishA_missing (E : Set DemoOp)
    (hE : E ⊆ demoChoiceA) (hmissing : DemoOp.finishA ∉ E) :
    DemoState.target ∉ Generated demoConstructor E demoSeeds Set.univ := by
  apply (not_generated_iff_exists_invariant
    demoConstructor E demoSeeds Set.univ DemoState.target).2
  refine ⟨demoInvariantANoFinish, ?_, ?_⟩
  · constructor
    · intro x hs _
      have hx : x = DemoState.seed := by
        simpa [demoSeeds] using hs
      simpa [demoInvariantANoFinish, hx]
    · intro x _
      simp
    · intro k hk args hargs hout
      have hkCases : k = DemoOp.makeA ∨ k = DemoOp.finishA := by
        have hk' : k ∈ demoChoiceA := hE hk
        simpa [demoChoiceA] using hk'
      rcases hkCases with hkA | hkFinish
      · subst k
        simpa [demoConstructor, demoInvariantANoFinish]
      · subst k
        exact False.elim (hmissing hk)
  · simp [demoInvariantANoFinish]

theorem demo_no_target_if_makeB_missing (E : Set DemoOp)
    (hE : E ⊆ demoChoiceB) (hmissing : DemoOp.makeB ∉ E) :
    DemoState.target ∉ Generated demoConstructor E demoSeeds Set.univ := by
  apply (not_generated_iff_exists_invariant
    demoConstructor E demoSeeds Set.univ DemoState.target).2
  refine ⟨demoInvariantBNoMake, ?_, ?_⟩
  · constructor
    · intro x hs _
      have hx : x = DemoState.seed := by
        simpa [demoSeeds] using hs
      simpa [demoInvariantBNoMake, hx]
    · intro x _
      simp
    · intro k hk args hargs hout
      have hkCases : k = DemoOp.makeB ∨ k = DemoOp.finishB := by
        have hk' : k ∈ demoChoiceB := hE hk
        simpa [demoChoiceB] using hk'
      rcases hkCases with hkB | hkFinish
      · subst k
        exact False.elim (hmissing hk)
      · subst k
        have harg : args (0 : Fin 1) ≠ DemoState.b := by
          intro heq
          have hmem := hargs (0 : Fin 1)
          rw [heq] at hmem
          simp [demoInvariantBNoMake] at hmem
        simpa [demoConstructor, harg, demoInvariantBNoMake]
  · simp [demoInvariantBNoMake]

theorem demo_no_target_if_finishB_missing (E : Set DemoOp)
    (hE : E ⊆ demoChoiceB) (hmissing : DemoOp.finishB ∉ E) :
    DemoState.target ∉ Generated demoConstructor E demoSeeds Set.univ := by
  apply (not_generated_iff_exists_invariant
    demoConstructor E demoSeeds Set.univ DemoState.target).2
  refine ⟨demoInvariantBNoFinish, ?_, ?_⟩
  · constructor
    · intro x hs _
      have hx : x = DemoState.seed := by
        simpa [demoSeeds] using hs
      simpa [demoInvariantBNoFinish, hx]
    · intro x _
      simp
    · intro k hk args hargs hout
      have hkCases : k = DemoOp.makeB ∨ k = DemoOp.finishB := by
        have hk' : k ∈ demoChoiceB := hE hk
        simpa [demoChoiceB] using hk'
      rcases hkCases with hkB | hkFinish
      · subst k
        simpa [demoConstructor, demoInvariantBNoFinish]
      · subst k
        exact False.elim (hmissing hk)
  · simp [demoInvariantBNoFinish]

theorem demo_choiceA_minimal :
    DemoState.target ∈ Generated demoConstructor demoChoiceA demoSeeds Set.univ ∧
    ∀ E : Set DemoOp,
      E ⊆ demoChoiceA →
      DemoState.target ∈ Generated demoConstructor E demoSeeds Set.univ →
      demoChoiceA ⊆ E := by
  constructor
  · exact demo_success_A
  · intro E hE hsuccess
    have hmake : DemoOp.makeA ∈ E := by
      by_contra hmissing
      exact (demo_no_target_if_makeA_missing E hE hmissing) hsuccess
    have hfinish : DemoOp.finishA ∈ E := by
      by_contra hmissing
      exact (demo_no_target_if_finishA_missing E hE hmissing) hsuccess
    intro k hk
    have hkCases : k = DemoOp.makeA ∨ k = DemoOp.finishA := by
      simpa [demoChoiceA] using hk
    rcases hkCases with hkA | hkFinish
    · subst k
      exact hmake
    · subst k
      exact hfinish

theorem demo_choiceB_minimal :
    DemoState.target ∈ Generated demoConstructor demoChoiceB demoSeeds Set.univ ∧
    ∀ E : Set DemoOp,
      E ⊆ demoChoiceB →
      DemoState.target ∈ Generated demoConstructor E demoSeeds Set.univ →
      demoChoiceB ⊆ E := by
  constructor
  · exact demo_success_B
  · intro E hE hsuccess
    have hmake : DemoOp.makeB ∈ E := by
      by_contra hmissing
      exact (demo_no_target_if_makeB_missing E hE hmissing) hsuccess
    have hfinish : DemoOp.finishB ∈ E := by
      by_contra hmissing
      exact (demo_no_target_if_finishB_missing E hE hmissing) hsuccess
    intro k hk
    have hkCases : k = DemoOp.makeB ∨ k = DemoOp.finishB := by
      simpa [demoChoiceB] using hk
    rcases hkCases with hkB | hkFinish
    · subst k
      exact hmake
    · subst k
      exact hfinish

theorem demo_choices_incomparable :
    ¬ demoChoiceA ⊆ demoChoiceB ∧
    ¬ demoChoiceB ⊆ demoChoiceA := by
  constructor
  · intro h
    have hmake : DemoOp.makeA ∈ demoChoiceB :=
      h (by simp [demoChoiceA])
    simp [demoChoiceB] at hmake
  · intro h
    have hmake : DemoOp.makeB ∈ demoChoiceA :=
      h (by simp [demoChoiceB])
    simp [demoChoiceA] at hmake

theorem demo_no_least_successful_extension :
    ¬ ∃ E : Set DemoOp,
      DemoState.target ∈ Generated demoConstructor E demoSeeds Set.univ ∧
      ∀ F : Set DemoOp,
        DemoState.target ∈ Generated demoConstructor F demoSeeds Set.univ →
        E ⊆ F := by
  rintro ⟨E, hsuccess, hleast⟩
  have hEA : E ⊆ demoChoiceA := hleast demoChoiceA demo_success_A
  have hEB : E ⊆ demoChoiceB := hleast demoChoiceB demo_success_B
  have hAE : demoChoiceA ⊆ E :=
    (demo_choiceA_minimal).2 E hEA hsuccess
  have hAB : demoChoiceA ⊆ demoChoiceB := hAE.trans hEB
  exact demo_choices_incomparable.1 hAB

theorem demo_selected_original_invariant :
    AdequateInvariant demoConstructor (∅ : Set DemoOp)
      demoSeeds Set.univ demoSelectedInvariant := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hs _
    have hx : x = DemoState.seed := by
      simpa [demoSeeds] using hs
    simpa [demoSelectedInvariant, hx]
  · intro x _
    simp
  · intro k hk args hargs hout
    simp at hk

theorem demo_selected_invariant_violation :
    ConstructorViolation demoConstructor demoMakeA Set.univ
      demoSelectedInvariant := by
  refine ⟨DemoOp.makeA, ?_, demoEmptyArgs, ?_, ?_, ?_⟩
  · simp [demoMakeA]
  · intro i
    exact Fin.elim0 i
  · simp [demoConstructor, demoEmptyArgs]
  · simp [demoConstructor, demoEmptyArgs, demoSelectedInvariant]

theorem demo_no_target_from_makeA :
    DemoState.target ∉ Generated demoConstructor demoMakeA demoSeeds Set.univ := by
  apply demo_no_target_if_finishA_missing demoMakeA
  · intro k hk
    have hk' : k = DemoOp.makeA := by
      simpa [demoMakeA] using hk
    subst k
    simp [demoChoiceA]
  · simp [demoMakeA]

theorem demo_breaking_one_invariant_does_not_suffice :
    AdequateInvariant demoConstructor (∅ : Set DemoOp)
      demoSeeds Set.univ demoSelectedInvariant ∧
    ConstructorViolation demoConstructor demoMakeA Set.univ
      demoSelectedInvariant ∧
    DemoState.target ∉ Generated demoConstructor demoMakeA demoSeeds Set.univ := by
  exact ⟨demo_selected_original_invariant,
    demo_selected_invariant_violation, demo_no_target_from_makeA⟩

theorem demo_unprotected_generation_not_protected_generation :
    DemoState.target ∈ Generated demoConstructor demoChoiceA demoSeeds Set.univ ∧
    DemoState.target ∉ Generated demoConstructor demoChoiceA demoSeeds demoProtected := by
  constructor
  · exact demo_success_A
  · intro htarget
    have hsubset :
        Generated demoConstructor demoChoiceA demoSeeds demoProtected ⊆
          demoProtected :=
      generated_subset_allowed demoConstructor demoChoiceA demoSeeds demoProtected
    have hmem : DemoState.target ∈ demoProtected := hsubset htarget
    simpa [demoProtected] using hmem

theorem demo_target_not_a_primitive :
    DemoState.target ∉ demoSeeds := by
  simp [demoSeeds]

#print axioms generated_least
#print axioms not_generated_iff_exists_invariant
#print axioms constructor_violation_iff_not_closed
#print axioms extension_criterion
#print axioms finite_computation_stabilizes
#print axioms finite_optional_acquisition_iff_breaks_all
#print axioms least_optional_extension_iff_core_successful
#print axioms demo_choiceA_minimal
#print axioms demo_choiceB_minimal
#print axioms demo_no_least_successful_extension
#print axioms demo_breaking_one_invariant_does_not_suffice
#print axioms demo_unprotected_generation_not_protected_generation

end FiniteGenerativeExtension