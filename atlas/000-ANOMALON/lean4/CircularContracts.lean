/-
Contracts that assume each other (target 035). Core Lean only.

A trace is `w : Nat → σ`. A property is a set of traces, given by its membership predicate.
`ι` is the type of components. No order on it is used, and it is finite only where a theorem says so.

Boundary. The premise "the promises of the others imply `A i`" can be read on traces (`Premise`) or
on prefixes (`PrefixPremise`). For two components both give the rule. From three components on the
rule fails for `Premise` even when every promise is a nonempty safety property
(`premise_rule_breaks_three`), so `circular_rule` uses `PrefixPremise`, and section 6 gives the exact
class for each reading.
-/

namespace CircularContracts

universe u v w

/-! ## 1. Definitions -/

/-- A set of traces, as a membership predicate. -/
abbrev Property (σ : Type u) := (Nat → σ) → Prop

/-- `v` and `w` have the same letters below `n`. -/
def Agree {σ : Type u} (n : Nat) (v w : Nat → σ) : Prop := ∀ m, m < n → v m = w m

/-- `P` holds up to `n` on `w`: some trace in `P` agrees with `w` below `n`. -/
def UpTo {σ : Type u} (P : Property σ) (n : Nat) (w : Nat → σ) : Prop :=
  ∃ v, P v ∧ Agree n v w

/-- The component condition: on each trace of `M`, if `A` holds up to `n`, then `G` holds up to
`n + 1`. -/
def Honest {σ : Type u} (A G M : Property σ) : Prop :=
  ∀ w, M w → ∀ n, UpTo A n w → UpTo G (n + 1) w

/-- The premise read on whole traces: a trace in every other promise is in the assumption. -/
def Premise {σ : Type u} {ι : Type v} (A G : ι → Property σ) : Prop :=
  ∀ i w, (∀ j, j ≠ i → G j w) → A i w

/-- The premise read on prefixes: if every other promise holds up to `n`, so does the assumption. -/
def PrefixPremise {σ : Type u} {ι : Type v} (A G : ι → Property σ) : Prop :=
  ∀ i n w, (∀ j, j ≠ i → UpTo (G j) n w) → UpTo (A i) n w

/-- Every trace in all components satisfies every promise. -/
def Conclusion {σ : Type u} {ι : Type v} (G M : ι → Property σ) : Prop :=
  ∀ w, (∀ i, M i w) → ∀ i, G i w

/-- A trace is in `P` as soon as each of its prefixes extends to a trace in `P`. -/
def IsSafety {σ : Type u} (P : Property σ) : Prop :=
  ∀ w, (∀ n, UpTo P n w) → P w

/-- The class for the rule: safety properties that contain a trace. -/
def RuleClass {σ : Type u} (P : Property σ) : Prop :=
  (∃ w, P w) ∧ IsSafety P

/-- All traces each prefix of which extends to a trace in `P`. -/
def Closure {σ : Type u} (P : Property σ) : Property σ := fun w => ∀ n, UpTo P n w

/-- The promises are safe together: a trace that meets each promise up to every time meets all of
them. The single promises need not be safety properties. -/
def JointlySafe {σ : Type u} {ι : Type v} (G : ι → Property σ) : Prop :=
  ∀ w, (∀ i n, UpTo (G i) n w) → ∀ i, G i w

/-- At most one promise is empty, in positive form. -/
def AtMostOneEmpty {σ : Type u} {ι : Type v} (G : ι → Property σ) : Prop :=
  ∀ i, (∃ w, G i w) ∨ ∀ j, j ≠ i → ∃ w, G j w

/-- The same with a double negation: two empty promises belong to one component. -/
theorem atMostOneEmpty_iff {σ : Type u} {ι : Type v} {G : ι → Property σ} :
    AtMostOneEmpty G ↔ ∀ i j, (¬ ∃ w, G i w) → (¬ ∃ w, G j w) → i = j := by
  constructor
  · intro h i j hi hj
    apply Classical.byContradiction
    intro hij
    exact (h i).elim hi fun h => hj (h j fun e => hij e.symm)
  · intro h i
    by_cases hi : ∃ w, G i w
    · exact Or.inl hi
    · refine Or.inr fun j hji => Classical.byContradiction fun hj => hji (h j i hj hi)

/-- The traces in all promises but that of `i`: the least assumption the premise allows. -/
def Others {σ : Type u} {ι : Type v} (G : ι → Property σ) (i : ι) : Property σ :=
  fun w => ∀ j, j ≠ i → G j w

/-! ## 2. Prefix lemmas -/

section Prefix
variable {σ : Type u} {P Q : Property σ} {w x : Nat → σ} {n m : Nat}

theorem Agree.refl (n : Nat) (w : Nat → σ) : Agree n w w := fun _ _ => rfl

theorem Agree.symm (h : Agree n w x) : Agree n x w := fun k hk => (h k hk).symm

theorem Agree.trans {y : Nat → σ} (h : Agree n w x) (h' : Agree n x y) : Agree n w y :=
  fun k hk => (h k hk).trans (h' k hk)

theorem Agree.le (hmn : m ≤ n) (h : Agree n w x) : Agree m w x :=
  fun k hk => h k (Nat.lt_of_lt_of_le hk hmn)

theorem upTo_le (hmn : m ≤ n) : UpTo P n w → UpTo P m w :=
  fun ⟨v, hv, h⟩ => ⟨v, hv, h.le hmn⟩

theorem upTo_mono : UpTo P (n + 1) w → UpTo P n w := upTo_le (Nat.le_succ n)

/-- Up to time `0` nothing is asked but that the property contain a trace. -/
theorem upTo_zero_iff : UpTo P 0 w ↔ ∃ v, P v :=
  ⟨fun ⟨v, hv, _⟩ => ⟨v, hv⟩, fun ⟨v, hv⟩ => ⟨v, hv, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩

theorem upTo_of_mem (h : P w) (n : Nat) : UpTo P n w := ⟨w, h, Agree.refl n w⟩

theorem upTo_imp (h : ∀ v, P v → Q v) : UpTo P n w → UpTo Q n w :=
  fun ⟨v, hv, ha⟩ => ⟨v, h v hv, ha⟩

theorem upTo_congr (h : Agree n w x) : UpTo P n w → UpTo P n x :=
  fun ⟨v, hv, ha⟩ => ⟨v, hv, ha.trans h⟩

theorem upTo_nonempty : UpTo P n w → ∃ v, P v := fun ⟨v, hv, _⟩ => ⟨v, hv⟩

theorem closure_of_mem (h : P w) : Closure P w := upTo_of_mem h

/-- A property and its closure hold up to the same times. -/
theorem upTo_closure_iff : UpTo (Closure P) n w ↔ UpTo P n w :=
  ⟨fun ⟨_, hv, ha⟩ => upTo_congr ha (hv n), upTo_imp fun _ => closure_of_mem⟩

theorem closure_isSafety (P : Property σ) : IsSafety (Closure P) :=
  fun _ h n => upTo_closure_iff.1 (h n)

theorem isSafety_iff_closure : IsSafety P ↔ ∀ w, Closure P w ↔ P w :=
  ⟨fun h w => ⟨h w, closure_of_mem⟩, fun h w hw => (h w).1 hw⟩

/-- The component condition sees only closures. -/
theorem honest_closure_iff {A G M : Property σ} :
    Honest (Closure A) (Closure G) (Closure M) ↔ Honest A G M := by
  constructor
  · intro h w hw n hA
    exact upTo_closure_iff.1 (h w (closure_of_mem hw) n (upTo_closure_iff.2 hA))
  · intro h w hw n hA
    obtain ⟨v, hv, ha⟩ := hw (n + 1)
    have hA' : UpTo A n v :=
      upTo_congr (ha.le (Nat.le_succ n)).symm (upTo_closure_iff.1 hA)
    exact upTo_closure_iff.2 (upTo_congr ha (h v hv n hA'))

/-- With at most one letter every property is a safety property, so a property outside the safety
class needs two letters. -/
theorem isSafety_of_subsingleton [Subsingleton σ] (P : Property σ) : IsSafety P := by
  intro w h
  obtain ⟨v, hv, _⟩ := h 0
  have : v = w := funext fun n => Subsingleton.elim _ _
  exact this ▸ hv

end Prefix

/-! ## 3. The circular rule -/

section Rule
variable {σ : Type u} {ι : Type v}

/-- The induction behind the rule. No order on the components is used, and nothing is assumed about
step `n + 1`. -/
theorem all_promises_upTo {A G M : ι → Property σ} (hne : ∀ i, ∃ v, G i v)
    (hP : PrefixPremise A G) (hM : ∀ i, Honest (A i) (G i) (M i))
    {w : Nat → σ} (hw : ∀ i, M i w) : ∀ n i, UpTo (G i) n w := by
  intro n
  induction n with
  | zero => exact fun i => upTo_zero_iff.2 (hne i)
  | succ n ih => exact fun i => hM i w (hw i) n (hP i n w fun j _ => ih j)

/-- **Circular rule.** Promises in `RuleClass`, honest components and the premise on prefixes give
the conclusion, for any number of components and any pattern of mutual dependence. -/
theorem circular_rule {A G M : ι → Property σ} (hG : ∀ i, RuleClass (G i))
    (hP : PrefixPremise A G) (hM : ∀ i, Honest (A i) (G i) (M i)) : Conclusion G M :=
  fun w hw i => (hG i).2 w fun n =>
    all_promises_upTo (fun i => (hG i).1) hP hM hw n i

/-- Other promises that agree separately with a prefix agree with it together. -/
def PrefixCompatible (G : ι → Property σ) : Prop :=
  ∀ i n w, (∀ j, j ≠ i → UpTo (G j) n w) → UpTo (Others G i) n w

theorem prefixPremise_of_compatible {A G : ι → Property σ} (hC : PrefixCompatible G)
    (hP : Premise A G) : PrefixPremise A G :=
  fun i n w h => upTo_imp (hP i) (hC i n w h)

/-- `PrefixCompatible` is exactly what turns the premise on traces into the premise on prefixes. -/
theorem prefixCompatible_iff {G : ι → Property σ} :
    PrefixCompatible G ↔ ∀ A : ι → Property σ, Premise A G → PrefixPremise A G :=
  ⟨fun hC _ => prefixPremise_of_compatible hC, fun h => h (Others G) fun _ _ hw => hw⟩

/-- With two components the two premises give the same rule. -/
theorem prefixCompatible_two (G : Fin 2 → Property σ) : PrefixCompatible G := by
  intro i n w hU
  have hj : (⟨1 - i.val, by omega⟩ : Fin 2) ≠ i := fun h => by
    have := congrArg Fin.val h
    simp only at this
    omega
  refine upTo_imp (fun v hv k hk => ?_) (hU _ hj)
  have : (⟨1 - i.val, by omega⟩ : Fin 2) = k := by
    apply Fin.ext
    have : k.val ≠ i.val := fun h => hk (Fin.ext h)
    simp only
    omega
  exact this ▸ hv

/-- The circular rule for two components, from the premise on traces. -/
theorem circular_rule_two {A G M : Fin 2 → Property σ} (hG : ∀ i, RuleClass (G i))
    (hP : Premise A G) (hM : ∀ i, Honest (A i) (G i) (M i)) : Conclusion G M :=
  circular_rule hG (prefixPremise_of_compatible (prefixCompatible_two G) hP) hM

end Rule

/-! ## 4. The rule with the premise on traces fails from three components on -/

section Three
variable {σ : Type u} {ι : Type v}

/-- The property with the one trace that repeats `a`. -/
def Only (a : σ) : Property σ := fun w => ∀ n, w n = a

theorem only_ruleClass (a : σ) : RuleClass (Only a) := by
  refine ⟨⟨fun _ => a, fun _ => rfl⟩, fun w h n => ?_⟩
  obtain ⟨v, hv, ha⟩ := h (n + 1)
  exact (ha n (Nat.lt_succ_self n)).symm.trans (hv n)

theorem not_only_both {a b : σ} (hab : a ≠ b) {w : Nat → σ} (h : Only a w) (h' : Only b w) :
    False := hab ((h 0).symm.trans (h' 0))

/-- Component `k` promises `b` for ever, all others promise `a` for ever. -/
def split [DecidableEq ι] (a b : σ) (k : ι) : ι → Property σ := fun l => Only (if l = k then b else a)

/-- With three components the least assumptions that the premise on traces allows are honest for the
trace `b^ω`: a component other than `k` assumes both `a^ω` and `b^ω`, so nothing. -/
theorem split_honest [DecidableEq ι] {a b : σ} (hab : a ≠ b) {i j k : ι} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) (l : ι) :
    Honest (Others (split a b k) l) (split a b k l) (Only b) := by
  intro w hw n ⟨v, hv, _⟩
  by_cases hl : l = k
  · refine upTo_of_mem ?_ _
    simp only [split, hl, ite_true]
    exact hw
  · exfalso
    have hb : Only b v := by
      have := hv k fun h => hl h.symm
      simpa only [split, ite_true] using this
    have ha : ∀ x, x ≠ l → x ≠ k → Only a v := fun x hx hxk => by
      have := hv x hx
      simpa only [split, hxk, ite_false] using this
    by_cases h : i = l
    · exact not_only_both hab (ha j (fun e => hij (h.trans e.symm)) hjk) hb
    · exact not_only_both hab (ha i h hik) hb

/-- For any set of components with three different members and any alphabet with two letters: all
promises are nonempty safety properties, all components are honest and have a common trace, the
premise on traces holds, and the conclusion fails. So `Premise` does not support the rule beyond two
components, although no promise is outside `RuleClass`. -/
theorem premise_rule_breaks_three {a b : σ} (hab : a ≠ b) {i j k : ι} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) :
    ∃ A G M : ι → Property σ, (∀ l, RuleClass (G l)) ∧ Premise A G ∧
      (∀ l, Honest (A l) (G l) (M l)) ∧ (∃ w, ∀ l, M l w) ∧ ¬ Conclusion G M := by
  classical
  refine ⟨Others (split a b k), split a b k, fun _ => Only b, fun _ => only_ruleClass _,
    fun _ _ h => h, split_honest hab hij hik hjk, ⟨fun _ => b, fun _ _ => rfl⟩, fun h => ?_⟩
  have := h (fun _ => b) (fun _ _ => rfl) i
  simp only [split, hik, ite_false] at this
  exact not_only_both hab this fun _ => rfl

end Three

/-! ## 5. Exact conditions -/

section Exact
variable {σ : Type u} {ι : Type v}

/-- No trace can keep every contract for ever and yet break some promise at a finite time. -/
def NoEscape (A G : ι → Property σ) : Prop :=
  ∀ w, (∀ i n, UpTo (A i) n w → UpTo (G i) (n + 1) w) → ∀ i n, UpTo (G i) n w

/-- **Exact condition for given assumptions and promises**, over all honest components. -/
theorem sound_for_iff {A G : ι → Property σ} :
    (∀ M : ι → Property σ, (∀ i, Honest (A i) (G i) (M i)) → Conclusion G M) ↔
      JointlySafe G ∧ NoEscape A G := by
  constructor
  · intro h
    have key : ∀ w, (∀ i n, UpTo (A i) n w → UpTo (G i) (n + 1) w) → ∀ i, G i w := by
      intro w hw
      refine h (fun _ v => v = w) (fun i v hv n hA => ?_) w (fun _ => rfl)
      subst hv
      exact hw i n hA
    exact ⟨fun w hw => key w fun i n _ => hw i (n + 1),
      fun w hw i n => upTo_of_mem (key w hw i) n⟩
  · rintro ⟨hJ, hE⟩ M hM w hw
    exact hJ w (hE w fun i n hA => hM i w (hw i) n hA)

/-- Under the premise on prefixes, nonempty promises are sound exactly when they are jointly
safe. -/
theorem sound_for_iff_jointlySafe {A G : ι → Property σ} (hne : ∀ i, ∃ w, G i w)
    (hP : PrefixPremise A G) :
    (∀ M : ι → Property σ, (∀ i, Honest (A i) (G i) (M i)) → Conclusion G M) ↔
      JointlySafe G := by
  refine sound_for_iff.trans ⟨And.left, fun h => ⟨h, fun w hw i n => ?_⟩⟩
  exact all_promises_upTo (M := fun _ v => v = w) hne hP
    (fun i v hv n hA => by subst hv; exact hw i n hA) (fun _ => rfl) n i

/-- Where a loop can break: at the first failure either a promise was empty, or all promises still
held up to `n` while some assumption had already failed. -/
theorem escape_starts_at_gap {A G : ι → Property σ} {w : Nat → σ}
    (hw : ∀ i n, UpTo (A i) n w → UpTo (G i) (n + 1) w) (hf : ∃ i n, ¬ UpTo (G i) n w) :
    (∃ i, ¬ ∃ v, G i v) ∨
      ∃ i n, (∀ j, UpTo (G j) n w) ∧ ¬ UpTo (A i) n w ∧ ¬ UpTo (G i) (n + 1) w := by
  obtain ⟨i, n, hn⟩ := hf
  induction n generalizing i with
  | zero => exact Or.inl ⟨i, fun h => hn (upTo_zero_iff.2 h)⟩
  | succ n ih =>
    by_cases h : ∀ j, UpTo (G j) n w
    · exact Or.inr ⟨i, n, h, fun hA => hn (hw i n hA), hn⟩
    · obtain ⟨j, hj⟩ := Classical.not_forall.1 h
      exact ih j hj

/-- The rule is sound for the promises `G`, with the premise read on prefixes. -/
def RuleSoundPrefix (G : ι → Property σ) : Prop :=
  ∀ A M : ι → Property σ, PrefixPremise A G → (∀ i, Honest (A i) (G i) (M i)) → Conclusion G M

/-- The rule is sound for the promises `G`, with the premise read on traces. -/
def RuleSound (G : ι → Property σ) : Prop :=
  ∀ A M : ι → Property σ, Premise A G → (∀ i, Honest (A i) (G i) (M i)) → Conclusion G M

theorem ruleSoundPrefix_of {G : ι → Property σ} (hJ : JointlySafe G) (hE : AtMostOneEmpty G) :
    RuleSoundPrefix G := by
  intro A M hP hM w hw
  have hne : ∀ i, ∃ v, G i v := by
    intro i
    rcases hE i with h | h
    · exact h
    · exact upTo_nonempty (hM i w (hw i) 0 (hP i 0 w fun j hj => upTo_zero_iff.2 (h j hj)))
  exact hJ w fun i n => all_promises_upTo hne hP hM hw n i

/-- Both readings need joint safety. -/
theorem jointlySafe_of_univ_assumptions {G : ι → Property σ}
    (h : ∀ M : ι → Property σ, (∀ i, Honest (fun _ => True) (G i) (M i)) → Conclusion G M) :
    JointlySafe G := fun w hw =>
  h (fun _ v => v = w) (fun i v hv n _ => by subst hv; exact hw i (n + 1)) w fun _ => rfl

/-- Both readings fail as soon as two promises are empty and a trace exists. -/
theorem atMostOneEmpty_of_empty_assumptions [Nonempty σ] {G : ι → Property σ}
    (h : ∀ M : ι → Property σ, (∀ i, ∃ j, j ≠ i ∧ ¬ ∃ w, G j w) →
      (∀ i, Honest (fun _ => False) (G i) (M i)) → Conclusion G M) : AtMostOneEmpty G := by
  intro i
  apply Classical.byContradiction
  intro hn
  have hi : ¬ ∃ w, G i w := fun h' => hn (Or.inl h')
  obtain ⟨j, hj⟩ := Classical.not_forall.1 fun h' => hn (Or.inr h')
  obtain ⟨hji, hj⟩ := Classical.not_imp.1 hj
  obtain ⟨a⟩ := ‹Nonempty σ›
  refine hi ⟨fun _ => a, h (fun _ _ => True) (fun k => ?_) (fun _ _ _ _ hA => ?_) _
    (fun _ => trivial) i⟩
  · by_cases hk : k = i
    · exact ⟨j, hk ▸ hji, hj⟩
    · exact ⟨i, fun h => hk h.symm, hi⟩
  · exact absurd (upTo_nonempty hA) fun ⟨_, hv⟩ => hv

/-- **Exact class of tuples.** With the premise on prefixes, the rule is sound for `G` exactly when
`G` is jointly safe and at most one promise is empty. Any number of components. -/
theorem ruleSoundPrefix_iff [Nonempty σ] {G : ι → Property σ} :
    RuleSoundPrefix G ↔ JointlySafe G ∧ AtMostOneEmpty G := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ruleSoundPrefix_of h.1 h.2⟩
  · exact jointlySafe_of_univ_assumptions fun M hM =>
      h (fun _ _ => True) M (fun i n w _ => upTo_of_mem trivial n) hM
  · exact atMostOneEmpty_of_empty_assumptions fun M hG hM =>
      h (fun _ _ => False) M
        (fun i n w hw => let ⟨j, hj, he⟩ := hG i; absurd (upTo_nonempty (hw j hj)) he) hM

/-- Exact condition for a tuple with the premise read on traces. The second part speaks about the
least assumptions the premise allows. -/
theorem ruleSound_iff {G : ι → Property σ} :
    RuleSound G ↔ JointlySafe G ∧ NoEscape (Others G) G := by
  refine Iff.trans ⟨fun h M hM => h (Others G) M (fun _ _ hw => hw) hM, fun h A M hP hM => ?_⟩
    sound_for_iff
  exact h M fun i w hw n hO => hM i w hw n (upTo_imp (hP i) hO)

/-- Soundness on traces gives soundness on prefixes. -/
theorem ruleSoundPrefix_of_ruleSound [Nonempty σ] {G : ι → Property σ} (h : RuleSound G) :
    RuleSoundPrefix G := by
  refine ruleSoundPrefix_iff.2 ⟨(ruleSound_iff.1 h).1, ?_⟩
  exact atMostOneEmpty_of_empty_assumptions fun M hG hM =>
    h (fun _ _ => False) M (fun i w hw => let ⟨j, hj, he⟩ := hG i; he ⟨w, hw j hj⟩) hM

/-- The converse fails as soon as there are three components and two letters. -/
theorem ruleSoundPrefix_not_ruleSound [DecidableEq ι] {a b : σ} (hab : a ≠ b) {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    RuleSoundPrefix (split a b k) ∧ ¬ RuleSound (split a b k) := by
  refine ⟨fun A M hP hM => circular_rule (fun _ => only_ruleClass _) hP hM, fun h => ?_⟩
  have := h _ _ (fun _ _ hw => hw) (split_honest hab hij hik hjk) (fun _ => b) (fun _ _ => rfl) i
  simp only [split, hik, ite_false] at this
  exact not_only_both hab this fun _ => rfl

/-- For compatible promises, in particular for two components, both readings have the same exact
condition. -/
theorem ruleSound_iff_of_compatible [Nonempty σ] {G : ι → Property σ} (hC : PrefixCompatible G) :
    RuleSound G ↔ JointlySafe G ∧ AtMostOneEmpty G :=
  ⟨fun h => ruleSoundPrefix_iff.1 (ruleSoundPrefix_of_ruleSound h),
    fun h A M hP hM => ruleSoundPrefix_of h.1 h.2 A M (prefixPremise_of_compatible hC hP) hM⟩

theorem ruleSound_two_iff [Nonempty σ] {G : Fin 2 → Property σ} :
    RuleSound G ↔ JointlySafe G ∧ AtMostOneEmpty G :=
  ruleSound_iff_of_compatible (prefixCompatible_two G)

/-- Compatibility is not needed for a single tuple: here the contracts block each other at the first
step, no trace is left, and the rule is sound for that reason alone. -/
def blockedPromises (i : Fin 3) : Property Bool :=
  if i = 0 then (fun w => Only false w ∨ Only true w) else Only (decide (i = 2))

theorem compatible_not_needed :
    RuleSound blockedPromises ∧ ¬ PrefixCompatible blockedPromises := by
  have h1 : blockedPromises 1 = Only false := rfl
  have h2 : blockedPromises 2 = Only true := rfl
  have h0 : blockedPromises 0 = fun w => Only false w ∨ Only true w := rfl
  have three : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by omega
  constructor
  · refine ruleSound_iff.2 ?_
    have block : ∀ w, (∀ i n, UpTo (Others blockedPromises i) n w →
        UpTo (blockedPromises i) (n + 1) w) → False := by
      intro w hw
      have a1 : UpTo (Others blockedPromises 1) 0 w := by
        refine upTo_zero_iff.2 ⟨fun _ => true, fun j hj => ?_⟩
        rcases three j with h | h | h
        · subst h; exact Or.inr fun _ => rfl
        · exact absurd h hj
        · subst h; exact fun _ => rfl
      have a2 : UpTo (Others blockedPromises 2) 0 w := by
        refine upTo_zero_iff.2 ⟨fun _ => false, fun j hj => ?_⟩
        rcases three j with h | h | h
        · subst h; exact Or.inl fun _ => rfl
        · subst h; exact fun _ => rfl
        · exact absurd h hj
      obtain ⟨v, hv, ha⟩ := hw 1 0 a1
      obtain ⟨v', hv', ha'⟩ := hw 2 0 a2
      have e : v 0 = v' 0 := (ha 0 Nat.zero_lt_one).trans (ha' 0 Nat.zero_lt_one).symm
      exact Bool.false_ne_true ((hv 0).symm.trans (e.trans (hv' 0)))
    exact ⟨fun w hw => (block w fun i n _ => hw i (n + 1)).elim, fun w hw => (block w hw).elim⟩
  · intro hC
    obtain ⟨v, hv, _⟩ := hC 0 0 (fun _ => true) fun j hj => by
      rcases three j with h | h | h
      · exact absurd h hj
      · subst h; exact upTo_zero_iff.2 ⟨fun _ => false, fun _ => rfl⟩
      · subst h; exact upTo_zero_iff.2 ⟨fun _ => true, fun _ => rfl⟩
    exact not_only_both Bool.false_ne_true (hv 1 (by omega)) (hv 2 (by omega))

end Exact

/-! ## 6. The class is as large as possible -/

section Maximal
variable {σ : Type u} {ι : Type v}

/-- **Maximality.** For `P` outside `RuleClass` and at least two components, let every promise be
`P`. Then assumptions and honest components exist that meet both readings of the premise and violate
the conclusion. -/
theorem ruleClass_maximal [Nonempty σ] {i j : ι} (hij : j ≠ i) {P : Property σ}
    (hP : ¬ RuleClass P) :
    ∃ A M : ι → Property σ, Premise A (fun _ => P) ∧ PrefixPremise A (fun _ => P) ∧
      (∀ k, Honest (A k) P (M k)) ∧ ¬ Conclusion (fun _ => P) M := by
  have other : ∀ k : ι, ∃ l, l ≠ k := fun k => by
    by_cases h : k = i
    · exact ⟨j, h ▸ hij⟩
    · exact ⟨i, fun h' => h h'.symm⟩
  by_cases hne : ∃ w, P w
  · obtain ⟨w, hw⟩ := Classical.not_forall.1 fun h => hP ⟨hne, h⟩
    obtain ⟨hw, hn⟩ := Classical.not_imp.1 hw
    refine ⟨fun _ => P, fun _ v => v = w, fun k v h => let ⟨l, hl⟩ := other k; h l hl,
      fun k n v h => let ⟨l, hl⟩ := other k; h l hl, fun _ v hv n _ => ?_,
      fun h => hn (h w (fun _ => rfl) i)⟩
    subst hv
    exact hw (n + 1)
  · obtain ⟨a⟩ := ‹Nonempty σ›
    refine ⟨fun _ => P, fun _ _ => True, fun k v h => let ⟨l, hl⟩ := other k; h l hl,
      fun k n v h => let ⟨l, hl⟩ := other k; h l hl,
      fun _ _ _ _ h => absurd (upTo_nonempty h) hne,
      fun h => hne ⟨fun _ => a, h _ (fun _ => trivial) i⟩⟩

/-- **The largest class, premise on prefixes.** With two or more components, the rule is sound for
all tuples drawn from a class exactly when the class lies in `RuleClass`. -/
theorem prefix_class_sound_iff [Nonempty σ] {i j : ι} (hij : j ≠ i) {C : Property σ → Prop} :
    (∀ G : ι → Property σ, (∀ k, C (G k)) → RuleSoundPrefix G) ↔ ∀ P, C P → RuleClass P := by
  refine ⟨fun h P hP => ?_, fun h G hG A M hP hM => circular_rule (fun k => h _ (hG k)) hP hM⟩
  apply Classical.byContradiction
  intro hn
  obtain ⟨A, M, _, hA, hM, hc⟩ := ruleClass_maximal hij hn
  exact hc (h (fun _ => P) (fun _ => hP) A M hA hM)

/-- A property that is not a safety property breaks the rule in any position, even when it is the
only component and even when every other promise is the property of all traces. -/
theorem nonsafety_breaks_anywhere (i : ι) {P : Property σ} (hP : ¬ IsSafety P) :
    ∃ G A M : ι → Property σ, G i = P ∧ (∀ j, j ≠ i → ∀ w, G j w) ∧ Premise A G ∧
      PrefixPremise A G ∧ (∀ k, Honest (A k) (G k) (M k)) ∧ ¬ Conclusion G M := by
  obtain ⟨w, hw⟩ := Classical.not_forall.1 hP
  obtain ⟨hw, hn⟩ := Classical.not_imp.1 hw
  refine ⟨fun k v => k = i → P v, fun _ _ => True, fun _ v => v = w, ?_, ?_, fun _ _ _ => trivial,
    fun _ n v _ => upTo_of_mem trivial n, ?_, fun h => hn (h w (fun _ => rfl) i rfl)⟩
  · funext v
    exact propext ⟨fun h => h rfl, fun h _ => h⟩
  · exact fun j hj v h => absurd h hj
  · intro k v hv n _
    subst hv
    exact upTo_imp (fun _ h _ => h) (hw (n + 1))

/-- With one letter or none, and with no trace at all, nothing outside the class can be used:
`Nonempty σ` in `ruleClass_maximal` is needed. -/
theorem empty_alphabet_always_sound (hσ : ¬ Nonempty σ) (G M : ι → Property σ) :
    Conclusion G M ∧ ∀ P : Property σ, ¬ RuleClass P :=
  ⟨fun w _ => absurd ⟨w 0⟩ hσ, fun _ ⟨⟨w, _⟩, _⟩ => hσ ⟨w 0⟩⟩

end Maximal

/-! ### The largest classes when the premise is read on traces -/

section TraceClass
variable {σ : Type u}

/-- Properties that agree separately with a prefix agree with it together. -/
def Compatible {m : Nat} (F : Fin m → Property σ) : Prop :=
  ∀ n w, (∀ j, UpTo (F j) n w) → UpTo (fun v => ∀ j, F j v) n w

theorem exists_skip {m : Nat} (i j : Fin (m + 1)) (h : j ≠ i) :
    ∃ l : Fin m, (if l.val < i.val then l.castSucc else l.succ) = j := by
  have hv : j.val ≠ i.val := fun e => h (Fin.ext e)
  by_cases hlt : j.val < i.val
  · refine ⟨⟨j.val, by omega⟩, ?_⟩
    simp only [hlt, ite_true]
    rfl
  · refine ⟨⟨j.val - 1, by omega⟩, ?_⟩
    have : ¬ j.val - 1 < i.val := by omega
    simp only [this, ite_false]
    apply Fin.ext
    simp only [Fin.succ]
    omega

theorem skip_ne {m : Nat} (i : Fin (m + 1)) (l : Fin m) :
    (if l.val < i.val then l.castSucc else l.succ) ≠ i := by
  intro h
  have := congrArg Fin.val h
  by_cases hl : l.val < i.val
  · simp only [hl, ite_true, Fin.val_castSucc] at this
    omega
  · simp only [hl, ite_false, Fin.val_succ] at this
    omega

/-- **Exact condition on a class, premise on traces**, for `m + 2` components: members are nonempty
safety properties, and any `m + 1` of them that agree separately with a prefix agree with it
together. -/
theorem trace_class_sound_iff [Nonempty σ] {m : Nat} {C : Property σ → Prop} :
    (∀ G : Fin (m + 2) → Property σ, (∀ k, C (G k)) → RuleSound G) ↔
      (∀ P, C P → RuleClass P) ∧
        ∀ F : Fin (m + 1) → Property σ, (∀ k, C (F k)) → Compatible F := by
  constructor
  · intro h
    have hcls : ∀ P, C P → RuleClass P := by
      intro P hP
      apply Classical.byContradiction
      intro hn
      obtain ⟨A, M, hA, _, hM, hc⟩ :=
        ruleClass_maximal (ι := Fin (m + 2)) (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
          (fun h => by simp at h) hn
      exact hc (h (fun _ => P) (fun _ => hP) A M hA hM)
    refine ⟨hcls, fun F hF n w hw => ?_⟩
    -- the first `r` properties agree with the prefix together, by induction on `r`
    have step : ∀ r, r ≤ m + 1 → UpTo (fun v => ∀ j : Fin (m + 1), j.val < r → F j v) n w := by
      intro r
      induction r with
      | zero => exact fun _ => ⟨w, fun j hj => absurd hj (Nat.not_lt_zero _), Agree.refl n w⟩
      | succ s ih =>
        intro hs
        obtain ⟨v, hv, hvw⟩ := ih (by omega)
        apply Classical.byContradiction
        intro hno
        let js : Fin (m + 1) := ⟨s, by omega⟩
        let G : Fin (m + 2) → Property σ := fun k =>
          if hk : k.val < s then F ⟨k.val, by omega⟩ else F js
        have hGlt : ∀ (k : Fin (m + 2)) (hk : k.val < s), G k = F ⟨k.val, by omega⟩ :=
          fun k hk => dite_eq_left hk
        have hGge : ∀ k : Fin (m + 2), ¬ k.val < s → G k = F js := fun k hk => dite_eq_right hk
        have hGC : ∀ k, C (G k) := by
          intro k
          by_cases hk : k.val < s
          · rw [hGlt k hk]; exact hF _
          · rw [hGge k hk]; exact hF _
        have hv' : ∀ i, G i v := by
          refine (ruleSound_iff.1 (h G hGC)).1 v ((ruleSound_iff.1 (h G hGC)).2 v ?_)
          intro i t hO
          by_cases hi : i.val < s
          · rw [hGlt i hi]
            exact upTo_of_mem (hv _ hi) _
          · by_cases ht : t < n
            · rw [hGge i hi]
              exact upTo_le ht (upTo_congr hvw.symm (hw js))
            · exfalso
              obtain ⟨x, hx, hxv⟩ := hO
              refine hno ⟨x, fun j hj => ?_, (hxv.le (Nat.not_lt.1 ht)).trans hvw⟩
              by_cases hjs : j.val < s
              · have := hx ⟨j.val, by omega⟩ fun e => by
                  have := congrArg Fin.val e
                  simp only at this
                  omega
                rw [hGlt _ hjs] at this
                exact this
              · have hje : j = js := Fin.ext (by simp only [js]; omega)
                subst hje
                -- one of the last two places differs from `i`
                by_cases hi' : i.val = s
                · have := hx ⟨s + 1, by omega⟩ fun e => by
                    have := congrArg Fin.val e
                    simp only at this
                    omega
                  rw [hGge _ (by simp only; omega)] at this
                  exact this
                · have := hx ⟨s, by omega⟩ fun e => by
                    have := congrArg Fin.val e
                    simp only at this
                    omega
                  rw [hGge _ (by simp only; omega)] at this
                  exact this
        refine hno ⟨v, fun j hj => ?_, hvw⟩
        by_cases hjs : j.val < s
        · exact hv j hjs
        · have hje : j = js := Fin.ext (by simp only [js]; omega)
          subst hje
          have := hv' ⟨s, by omega⟩
          rw [hGge _ (by simp only; omega)] at this
          exact this
    exact upTo_imp (fun v hv j => hv j j.isLt) (step (m + 1) (Nat.le_refl _))
  · rintro ⟨hcls, hcomp⟩ G hG A M hP hM
    refine circular_rule (fun k => hcls _ (hG k)) (prefixPremise_of_compatible ?_ hP) hM
    intro i n w hw
    refine upTo_imp (fun v hv j hj => ?_)
      (hcomp (fun l => G (if l.val < i.val then l.castSucc else l.succ)) (fun _ => hG _) n w
        fun l => hw _ (skip_ne i l))
    obtain ⟨l, hl⟩ := exists_skip i j hj
    exact hl ▸ hv l

/-- From three components on there is no largest class: two classes can each be sound while their
union is not. -/
theorem no_largest_trace_class {a b : σ} (hab : a ≠ b) (m : Nat) :
    ∃ C D : Property σ → Prop,
      (∀ G : Fin (m + 3) → Property σ, (∀ k, C (G k)) → RuleSound G) ∧
      (∀ G : Fin (m + 3) → Property σ, (∀ k, D (G k)) → RuleSound G) ∧
      ¬ ∀ G : Fin (m + 3) → Property σ, (∀ k, C (G k) ∨ D (G k)) → RuleSound G := by
  have : Nonempty σ := ⟨a⟩
  have one : ∀ c, ∀ G : Fin (m + 3) → Property σ, (∀ k, G k = Only c) → RuleSound G := by
    intro c
    refine (trace_class_sound_iff (m := m + 1) (C := fun P => P = Only c)).2
      ⟨fun P hP => hP ▸ only_ruleClass c, fun F hF n w hw => ?_⟩
    refine upTo_imp (fun v hv j => ?_) (hw ⟨0, by omega⟩)
    rw [hF] at hv ⊢
    exact hv
  refine ⟨fun P => P = Only a, fun P => P = Only b, one a, one b, fun h => ?_⟩
  have h0 : (⟨0, by omega⟩ : Fin (m + 3)) ≠ ⟨1, by omega⟩ := fun e =>
    absurd (congrArg Fin.val e) (by decide : (0 : Nat) ≠ 1)
  have h1 : (⟨0, by omega⟩ : Fin (m + 3)) ≠ ⟨2, by omega⟩ := fun e =>
    absurd (congrArg Fin.val e) (by decide : (0 : Nat) ≠ 2)
  have h2 : (⟨1, by omega⟩ : Fin (m + 3)) ≠ ⟨2, by omega⟩ := fun e =>
    absurd (congrArg Fin.val e) (by decide : (1 : Nat) ≠ 2)
  refine (ruleSoundPrefix_not_ruleSound hab h0 h1 h2).2 (h _ fun k => ?_)
  unfold split
  by_cases hk : k = ⟨2, by omega⟩
  · simp only [hk, ite_true]; exact Or.inr trivial
  · simp only [hk, ite_false]; exact Or.inl trivial

end TraceClass

/-! ## 7. Converse: sound together does not mean sound alone -/

section Converse
variable {σ : Type u} {ι : Type v}

theorem isSafety_univ : IsSafety (fun _ : Nat → σ => True) := fun _ _ => trivial

/-- Used alone, a promise is sound exactly when it is a safety property. -/
theorem ruleSoundPrefix_alone_iff {P : Property σ} :
    RuleSoundPrefix (fun _ : Fin 1 => P) ↔ IsSafety P := by
  have none : ∀ i j : Fin 1, ¬ j ≠ i := by omega
  constructor
  · exact fun h w hw => jointlySafe_of_univ_assumptions (G := fun _ : Fin 1 => P)
      (fun M hM => h (fun _ _ => True) M (fun _ n _ _ => upTo_of_mem trivial n) hM) w
      (fun _ => hw) 0
  · exact fun hP A M hA hM w hw i => hP w fun n =>
      upTo_mono (hM i w (hw i) n (hA i n w fun j hj => absurd hj (none i j)))

theorem ruleSound_alone_iff {P : Property σ} : RuleSound (fun _ : Fin 1 => P) ↔ IsSafety P := by
  have none : ∀ i j : Fin 1, ¬ j ≠ i := by omega
  refine ⟨fun h w hw => (ruleSound_iff.1 h).1 w (fun _ => hw) 0, fun hP A M hA hM => ?_⟩
  exact ruleSoundPrefix_alone_iff.2 hP A M
    (fun i n w _ => upTo_of_mem (hA i w fun j hj => absurd hj (none i j)) n) hM

/-- `true` occurs at some time. -/
def Eventually : Property Bool := fun w => ∃ n, w n = true

theorem eventually_upTo (n : Nat) (w : Nat → Bool) : UpTo Eventually n w :=
  ⟨fun m => if m < n then w m else true, ⟨n, by simp⟩, fun m hm => by simp [hm]⟩

theorem eventually_not_safety : ¬ IsSafety Eventually := fun h =>
  let ⟨_, hn⟩ := h (fun _ => false) fun n => eventually_upTo n _
  Bool.false_ne_true hn

/-- Promises "`true` occurs" and "always `true`". -/
def mixedPromises (i : Fin 2) : Property Bool := if i = 0 then Eventually else Only true

/-- **The converse fails.** The two promises are sound together, under both readings. The first is
sound neither alone nor next to a promise that asks nothing. -/
theorem ruleSound_each_false :
    RuleSound mixedPromises ∧ RuleSoundPrefix mixedPromises ∧
      ¬ RuleSound (fun _ : Fin 1 => mixedPromises 0) ∧
      ¬ RuleSoundPrefix (fun _ : Fin 1 => mixedPromises 0) ∧
      ¬ RuleSound (fun i : Fin 2 => if i = 0 then mixedPromises 0 else fun _ => True) ∧
      ¬ RuleSoundPrefix (fun i : Fin 2 => if i = 0 then mixedPromises 0 else fun _ => True) := by
  have hs : RuleSound mixedPromises := by
    refine ruleSound_two_iff.2 ⟨fun w hw => ?_, fun i => Or.inl ⟨fun _ => true, ?_⟩⟩
    · have h1 : Only true w := (only_ruleClass true).2 w (hw 1)
      intro i
      by_cases hi : i = 0
      · subst hi; exact ⟨0, h1 0⟩
      · have : i = 1 := by omega
        subst this; exact h1
    · by_cases hi : i = 0
      · subst hi; exact ⟨0, rfl⟩
      · have : i = 1 := by omega
        subst this; exact fun _ => rfl
  have hj : ¬ JointlySafe (fun i : Fin 2 => if i = 0 then mixedPromises 0 else fun _ => True) := by
    intro h
    refine eventually_not_safety fun w hw => h w (fun i n => ?_) 0
    by_cases hi : i = 0
    · subst hi; exact hw n
    · simp only [hi, ite_false]; exact upTo_of_mem trivial n
  exact ⟨hs, ruleSoundPrefix_of_ruleSound hs,
    fun h => eventually_not_safety (ruleSound_alone_iff.1 h),
    fun h => eventually_not_safety (ruleSoundPrefix_alone_iff.1 h),
    fun h => hj (ruleSound_iff.1 h).1, fun h => hj (ruleSoundPrefix_iff.1 h).1⟩

/-- Sound alone does not mean sound together either: two empty promises. -/
theorem each_sound_not_together :
    RuleSound (fun _ : Fin 1 => (fun _ : Nat → Bool => False)) ∧
      ¬ RuleSoundPrefix (fun _ : Fin 2 => (fun _ : Nat → Bool => False)) := by
  refine ⟨ruleSound_alone_iff.2 fun w h => upTo_nonempty (h 0) |>.elim fun _ hv => hv, fun h => ?_⟩
  rcases (ruleSoundPrefix_iff.1 h).2 0 with ⟨_, hw⟩ | hw
  · exact hw
  · exact (hw 1 (by omega)).elim fun _ hv => hv

/-- What does carry over: if each promise is sound alone and at most one is empty, the rule with the
premise on prefixes is sound for all together. -/
theorem ruleSoundPrefix_of_each {G : ι → Property σ}
    (h : ∀ i, RuleSound (fun _ : Fin 1 => G i)) (hE : AtMostOneEmpty G) : RuleSoundPrefix G :=
  ruleSoundPrefix_of (fun w hw i => ruleSound_alone_iff.1 (h i) w (hw i)) hE

end Converse

/-! ## 8. Countermodels -/

section Countermodels

/-- Component `i` waits for the other: if the other signal ever rises, its own rises too. -/
def Waits (i : Fin 2) : Property (Fin 2 → Bool) := fun w =>
  (∃ n, w n (if i = 0 then 1 else 0) = true) → ∃ n, w n i = true

/-- Signal `i` rises at some time. -/
def Rises (i : Fin 2) : Property (Fin 2 → Bool) := fun w => ∃ n, w n i = true

/-- **A promise about eventual behaviour breaks.** Each component assumes that the other signal
rises and promises that its own does. Each is honest, and even keeps the full implication from its
assumption to its promise on every one of its traces. Both readings of the premise hold. In the
trace where nothing ever rises both components are satisfied and both promises are broken. -/
theorem eventual_promise_breaks :
    let A : Fin 2 → Property (Fin 2 → Bool) := fun i => Rises (if i = 0 then 1 else 0)
    Premise A Rises ∧ PrefixPremise A Rises ∧ (∀ i, Honest (A i) (Rises i) (Waits i)) ∧
      (∀ i w, Waits i w → A i w → Rises i w) ∧
      ∃ w, (∀ i, Waits i w) ∧ ∀ i, ¬ Rises i w := by
  have rises : ∀ i n w, UpTo (Rises i) n w := fun i n w =>
    ⟨fun m => if m < n then w m else fun _ => true, ⟨n, by simp⟩, fun m hm => by simp [hm]⟩
  refine ⟨fun i w h => h _ ?_, fun i n w _ => rises _ n w, fun i w _ n _ => rises i (n + 1) w,
    fun i w h => h, fun _ _ => false, fun i ⟨n, hn⟩ => absurd hn Bool.false_ne_true,
    fun i ⟨n, hn⟩ => Bool.false_ne_true hn⟩
  by_cases hi : i = 0
  · simp [hi]
  · simp only [hi, ite_false]; exact fun h => hi h.symm

/-- The component condition without the delay. -/
def HonestNow {σ : Type u} (A G M : Property σ) : Prop :=
  ∀ w, M w → ∀ n, UpTo A n w → UpTo G n w

/-- **Without the delay the rule fails**, for promises in `RuleClass` and both readings of the
premise: each component promises exactly what it assumes, so the component of all traces is honest. -/
theorem no_delay_breaks :
    ∃ A G M : Fin 2 → Property Bool, (∀ i, RuleClass (G i)) ∧ Premise A G ∧ PrefixPremise A G ∧
      (∀ i, HonestNow (A i) (G i) (M i)) ∧ ¬ Conclusion G M := by
  have other : ∀ i : Fin 2, ∃ j, j ≠ i := fun i =>
    if h : i = 0 then ⟨1, by omega⟩ else ⟨0, fun e => h e.symm⟩
  exact ⟨fun _ => Only true, fun _ => Only true, fun _ _ => True, fun _ => only_ruleClass true,
    fun i w h => let ⟨j, hj⟩ := other i; h j hj, fun i n w h => let ⟨j, hj⟩ := other i; h j hj,
    fun _ _ _ _ h => h,
    fun h => Bool.false_ne_true (h (fun _ => false) (fun _ => trivial) 0 0)⟩

end Countermodels

/-! ## 9. Degenerate cases -/

section Degenerate
variable {σ : Type u} {ι : Type v}

/-- No components: the conclusion holds for want of a promise. -/
theorem conclusion_k_zero (G M : Fin 0 → Property σ) : Conclusion G M :=
  fun _ _ i => i.elim0

/-- An empty assumption asks nothing of a component: every set of traces is honest. -/
theorem honest_A_empty (G M : Property σ) : Honest (fun _ => False) G M :=
  fun _ _ _ ⟨_, hv, _⟩ => hv.elim

/-- So in a sound use of the rule an empty assumption forces the conclusion for all traces: if every
assumption is empty, soundness means that every promise is the property of all traces. -/
theorem sound_with_empty_assumptions_iff {G : ι → Property σ} :
    (∀ M : ι → Property σ, (∀ i, Honest (fun _ => False) (G i) (M i)) → Conclusion G M) ↔
      ∀ i w, G i w :=
  ⟨fun h i w => h (fun _ _ => True) (fun i => honest_A_empty (G i) _) w (fun _ => trivial) i,
    fun h _ _ w _ i => h i w⟩

/-- A promise of all traces is kept by every component. -/
theorem honest_G_univ (A M : Property σ) : Honest A (fun _ => True) M :=
  fun _ _ n _ => upTo_of_mem trivial (n + 1)

/-- An empty component is honest, and no trace is left. -/
theorem honest_M_empty (A G : Property σ) : Honest A G (fun _ => False) := fun _ h => h.elim

theorem conclusion_M_empty {G M : ι → Property σ} {i : ι} (hi : ∀ w, ¬ M i w) : Conclusion G M :=
  fun w hw => absurd (hw i) (hi w)

/-- One letter: there is one trace, so nonempty promises hold without any premise. -/
theorem conclusion_unit_alphabet [Subsingleton σ] {G M : ι → Property σ}
    (hne : ∀ i, ∃ w, G i w) : Conclusion G M := by
  intro w _ i
  obtain ⟨v, hv⟩ := hne i
  have : v = w := funext fun n => Subsingleton.elim _ _
  exact this ▸ hv

/-- With one letter the rule is sound exactly when at most one promise is empty. -/
theorem ruleSoundPrefix_unit_alphabet_iff [Nonempty σ] [Subsingleton σ] {G : ι → Property σ} :
    RuleSoundPrefix G ↔ AtMostOneEmpty G :=
  ruleSoundPrefix_iff.trans
    ⟨And.right, fun h => ⟨fun w hw i => isSafety_of_subsingleton (G i) w (hw i), h⟩⟩

end Degenerate

/-! ## 10. Completeness for given components -/

section Complete
variable {σ : Type u} {ι : Type v}

/-- Contracts that prove the goal `Φ` for the components `M` by the circular rule: promises to which
the rule applies, the premise, honesty, and promises that together imply the goal. -/
def ProvableByRule (M : ι → Property σ) (Φ : Property σ) : Prop :=
  ∃ A G : ι → Property σ, (∀ i, IsSafety (G i)) ∧ AtMostOneEmpty G ∧ PrefixPremise A G ∧
    (∀ i, Honest (A i) (G i) (M i)) ∧ ∀ w, (∀ i, G i w) → Φ w

/-- What the rule proves is true. -/
theorem provable_sound {M : ι → Property σ} {Φ : Property σ} (h : ProvableByRule M Φ) :
    ∀ w, (∀ i, M i w) → Φ w :=
  let ⟨A, _, hS, hE, hP, hM, hΦ⟩ := h
  fun w hw => hΦ w (ruleSoundPrefix_of (fun w hw i => hS i w (hw i)) hE A M hP hM w hw)

/-- What the rule proves for components it proves for their closures. -/
theorem provable_closure_sound {M : ι → Property σ} {Φ : Property σ} (h : ProvableByRule M Φ) :
    ∀ w, (∀ i, Closure (M i) w) → Φ w := by
  obtain ⟨A, G, hS, hE, hP, hM, hΦ⟩ := h
  refine provable_sound ⟨A, G, hS, hE, hP, fun i w hw n hA => ?_, hΦ⟩
  exact upTo_closure_iff.1
    (honest_closure_iff.2 (hM i) w hw n (upTo_closure_iff.2 hA))

/-- If no component is empty, their closures are contracts with nothing assumed. -/
theorem rule_complete_of {M : ι → Property σ} {Φ : Property σ} (hne : ∀ i, ∃ w, M i w)
    (h : ∀ w, (∀ i, Closure (M i) w) → Φ w) :
    ∃ G : ι → Property σ, (∀ i, RuleClass (G i)) ∧ Premise (fun _ _ => True) G ∧
      PrefixPremise (fun _ _ => True) G ∧ (∀ i, Honest (fun _ => True) (G i) (M i)) ∧
      ∀ w, (∀ i, G i w) → Φ w :=
  ⟨fun i => Closure (M i),
    fun i => ⟨let ⟨w, hw⟩ := hne i; ⟨w, closure_of_mem hw⟩, closure_isSafety _⟩,
    fun _ _ _ => trivial, fun _ n _ _ => upTo_of_mem trivial n,
    fun _ _ hw n _ => upTo_of_mem (closure_of_mem hw) (n + 1), h⟩

/-- The promises used when component `i` is empty: `i` promises the empty property, the others all
traces. -/
def EmptyAt (i : ι) : ι → Property σ := fun j _ => j ≠ i

theorem emptyAt_contracts [Nonempty σ] {M : ι → Property σ} {i : ι} (hi : ¬ ∃ w, M i w) :
    (∀ j, IsSafety (EmptyAt (σ := σ) i j)) ∧ AtMostOneEmpty (EmptyAt (σ := σ) i) ∧
      (∀ j, Honest (fun _ => True) (EmptyAt i j) (M j)) ∧ ∀ w : Nat → σ, ¬ ∀ j, EmptyAt i j w := by
  obtain ⟨a⟩ := ‹Nonempty σ›
  refine ⟨fun j w hw => (upTo_nonempty (hw 0)).elim fun _ h => h, fun j => ?_,
    fun j w hw n _ => upTo_of_mem (fun e : j = i => hi ⟨w, e ▸ hw⟩) _, fun w hw => hw i rfl⟩
  by_cases hj : j = i
  · exact Or.inr fun k hk => ⟨fun _ => a, fun e => hk (e.trans hj.symm)⟩
  · exact Or.inl ⟨fun _ => a, hj⟩

/-- Contracts with nothing assumed exist as soon as the closures meet inside the goal. -/
theorem exists_plain_contracts [Nonempty σ] {M : ι → Property σ} {Φ : Property σ}
    (h : ∀ w, (∀ i, Closure (M i) w) → Φ w) :
    ∃ G : ι → Property σ, (∀ i, IsSafety (G i)) ∧ AtMostOneEmpty G ∧
      (∀ i, Honest (fun _ => True) (G i) (M i)) ∧ ∀ w, (∀ i, G i w) → Φ w := by
  by_cases hne : ∀ i, ∃ w, M i w
  · obtain ⟨G, hG, _, _, hM, hΦ⟩ := rule_complete_of hne h
    exact ⟨G, fun i => (hG i).2, fun i => Or.inl (hG i).1, hM, hΦ⟩
  · obtain ⟨i, hi⟩ := Classical.not_forall.1 hne
    obtain ⟨hS, hE, hM, hno⟩ := emptyAt_contracts hi
    exact ⟨EmptyAt i, hS, hE, hM, fun w hw => absurd hw (hno w)⟩

/-- Assumptions never add proving power here: whatever the rule proves, it proves with every
assumption equal to the property of all traces. -/
theorem assumptions_add_nothing [Nonempty σ] {M : ι → Property σ} {Φ : Property σ} :
    ProvableByRule M Φ ↔
      ∃ G : ι → Property σ, (∀ i, IsSafety (G i)) ∧ AtMostOneEmpty G ∧
        (∀ i, Honest (fun _ => True) (G i) (M i)) ∧ ∀ w, (∀ i, G i w) → Φ w :=
  ⟨fun h => exists_plain_contracts (provable_closure_sound h), fun ⟨G, hS, hE, hM, hΦ⟩ =>
    ⟨fun _ _ => True, G, hS, hE, fun _ n _ _ => upTo_of_mem trivial n, hM, hΦ⟩⟩

/-- **Completeness, exactly.** Contracts that prove `Φ` by the rule exist if and only if the
closures of the components, not only the components, meet inside `Φ`. -/
theorem rule_complete_iff [Nonempty σ] {M : ι → Property σ} {Φ : Property σ} :
    ProvableByRule M Φ ↔ ∀ w, (∀ i, Closure (M i) w) → Φ w :=
  ⟨provable_closure_sound, fun h => assumptions_add_nothing.2 (exists_plain_contracts h)⟩

/-- For components that are safety properties the rule is complete, for every goal. -/
theorem rule_complete_of_safety [Nonempty σ] {M : ι → Property σ} {Φ : Property σ}
    (hS : ∀ i, IsSafety (M i)) : ProvableByRule M Φ ↔ ∀ w, (∀ i, M i w) → Φ w :=
  ⟨provable_sound, fun h => rule_complete_iff.2 fun w hw => h w fun i => hS i w (hw i)⟩

/-- **The rule is not complete in general.** Two nonempty components whose common traces all lie in
a nonempty safety goal, and no contracts that prove it. -/
theorem rule_complete_false :
    ∃ (M : Fin 2 → Property Bool) (Φ : Property Bool), (∀ i, ∃ w, M i w) ∧ RuleClass Φ ∧
      (∀ w, (∀ i, M i w) → Φ w) ∧ ¬ ProvableByRule M Φ := by
  refine ⟨fun i => if i = 0 then Eventually else Only false, Only true, fun i => ?_,
    only_ruleClass true, fun w hw => ?_, fun h => ?_⟩
  · by_cases hi : i = 0
    · subst hi; exact ⟨fun _ => true, 0, rfl⟩
    · simp only [hi, ite_false]; exact ⟨fun _ => false, fun _ => rfl⟩
  · obtain ⟨n, hn⟩ : Eventually w := hw 0
    exact absurd ((hw 1 n).symm.trans hn) Bool.false_ne_true
  · refine Bool.false_ne_true (provable_closure_sound h (fun _ => false) (fun i n => ?_) 0)
    by_cases hi : i = 0
    · subst hi; exact eventually_upTo n _
    · simp only [hi, ite_false]; exact upTo_of_mem (fun _ => rfl) n

end Complete

/-! ## 11. A choice of letters over a finite alphabet -/

section Compact

/-- A type with a list of all its elements. -/
def Listed (α : Type u) : Prop := ∃ l : List α, ∀ a, a ∈ l

/-- If each letter of a finite list fails from some time on, all fail from a common time on. -/
theorem common_bound {α : Type u} (Q : α → Nat → Prop) (hQ : ∀ a N N', N ≤ N' → Q a N' → Q a N) :
    ∀ l : List α, (∀ a, a ∈ l → ∃ N, ¬ Q a N) → ∃ N, ∀ a, a ∈ l → ¬ Q a N
  | [], _ => ⟨0, fun _ h => by cases h⟩
  | b :: l, h => by
    obtain ⟨N, hN⟩ := h b (by simp)
    obtain ⟨N', hN'⟩ := common_bound Q hQ l fun a ha => h a (by simp [ha])
    refine ⟨max N N', fun a ha hq => ?_⟩
    rcases List.mem_cons.1 ha with e | ha
    · subst e; exact hN (hQ _ _ _ (Nat.le_max_left _ _) hq)
    · exact hN' a ha (hQ _ _ _ (Nat.le_max_right _ _) hq)

/-- Over a finite alphabet, nonempty safety properties that shrink with `N` have a common trace. -/
theorem exists_common_trace {σ : Type u} (hσ : Listed σ) (Q : Nat → Property σ)
    (hne : ∀ N, ∃ w, Q N w) (hmono : ∀ N w, Q (N + 1) w → Q N w) (hS : ∀ N, IsSafety (Q N)) :
    ∃ w, ∀ N, Q N w := by
  obtain ⟨l, hl⟩ := hσ
  have hle : ∀ N N', N ≤ N' → ∀ w, Q N' w → Q N w := by
    intro N N' h
    induction h with
    | refl => exact fun _ h => h
    | step _ ih => exact fun w h => ih w (hmono _ w h)
  -- a word is good when every `Q N` has a trace that extends it
  let Good : List σ → Prop := fun p => ∀ N, ∃ w, Q N w ∧ ∀ m, m < p.length → p[m]? = some (w m)
  have step : ∀ p, Good p → ∃ a, Good (p ++ [a]) := by
    intro p hp
    apply Classical.byContradiction
    intro hno
    obtain ⟨N, hN⟩ := common_bound
      (fun a N => ∃ w, Q N w ∧ ∀ m, m < (p ++ [a]).length → (p ++ [a])[m]? = some (w m))
      (fun a N N' h ⟨w, hw, he⟩ => ⟨w, hle N N' h w hw, he⟩) l
      (fun a _ => Classical.not_forall.1 fun h => hno ⟨a, h⟩)
    obtain ⟨w, hw, he⟩ := hp N
    refine hN (w p.length) (hl _) ⟨w, hw, fun m hm => ?_⟩
    by_cases h : m < p.length
    · rw [List.getElem?_append_left h]; exact he m h
    · have : m = p.length := by simp at hm; omega
      subst this
      simp
  let next : { p // Good p } → { p // Good p } := fun p =>
    ⟨p.1 ++ [Classical.choose (step p.1 p.2)], Classical.choose_spec (step p.1 p.2)⟩
  let pre : Nat → { p // Good p } := fun n =>
    Nat.rec ⟨[], fun N => (hne N).imp fun w hw => ⟨hw, fun m h => absurd h (Nat.not_lt_zero _)⟩⟩
      (fun _ => next) n
  have hpre : ∀ n, (pre (n + 1)).1 = (pre n).1 ++ [Classical.choose (step (pre n).1 (pre n).2)] :=
    fun _ => rfl
  have hlen : ∀ n, (pre n).1.length = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [hpre, List.length_append, ih]; rfl
  let w : Nat → σ := fun n => Classical.choose (step (pre n).1 (pre n).2)
  have hw : ∀ n m, m < n → (pre n).1[m]? = some (w m) := by
    intro n
    induction n with
    | zero => exact fun m h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro m h
      rw [hpre]
      by_cases hm : m < n
      · rw [List.getElem?_append_left (by rw [hlen]; exact hm)]
        exact ih m hm
      · have hmn : m = n := by omega
        subst hmn
        rw [List.getElem?_append_right (by rw [hlen]; exact Nat.le_refl _)]
        simp [w, hlen]
  refine ⟨w, fun N => hS N w fun n => ?_⟩
  obtain ⟨v, hv, he⟩ := (pre n).2 N
  exact ⟨v, hv, fun m hm =>
    Option.some.inj ((he m (by rw [hlen]; exact hm)).symm.trans (hw n m hm))⟩

/-- A product of finite types over a finite type is finite. -/
theorem listed_pi {Var : Type u} {Val : Var → Type v} (hV : Listed Var) (hVal : ∀ x, Listed (Val x)) :
    Listed (∀ x, Val x) := by
  classical
  obtain ⟨vars, hvars⟩ := hV
  by_cases hne : Nonempty (∀ x, Val x)
  · obtain ⟨f0⟩ := hne
    have key : ∀ xs : List Var, ∃ L : List (∀ x, Val x), ∀ f : ∀ x, Val x,
        ∃ g, g ∈ L ∧ ∀ x, x ∈ xs → g x = f x := by
      intro xs
      induction xs with
      | nil => exact ⟨[f0], fun f => ⟨f0, by simp, fun x h => by cases h⟩⟩
      | cons y xs ih =>
        obtain ⟨L, hL⟩ := ih
        obtain ⟨vs, hvs⟩ := hVal y
        refine ⟨L.flatMap fun g => vs.map fun a => fun x =>
          if h : x = y then h ▸ a else g x, fun f => ?_⟩
        obtain ⟨g, hg, he⟩ := hL f
        refine ⟨_, List.mem_flatMap.2 ⟨g, hg, List.mem_map.2 ⟨f y, hvs _, rfl⟩⟩, fun x hx => ?_⟩
        by_cases h : x = y
        · subst h; simp
        · simp only [h, dite_false]
          exact he x ((List.mem_cons.1 hx).resolve_left h)
    obtain ⟨L, hL⟩ := key vars
    refine ⟨L, fun f => ?_⟩
    obtain ⟨g, hg, he⟩ := hL f
    have : g = f := funext fun x => he x (hvars x)
    exact this ▸ hg
  · exact ⟨[], fun f => absurd ⟨f⟩ hne⟩

end Compact

/-! ## 12. Contracts over shared variables only -/

section Shared
variable {Var : Type u} {Val : Var → Type v} {ι : Type w}

/-- `w` and `x` give the variables in `S` the same values at every time. -/
def AgreeOn (S : Var → Prop) (w x : Nat → ∀ a, Val a) : Prop := ∀ n a, S a → w n a = x n a

/-- `P` mentions only the variables in `S`. -/
def DependsOnly (P : Property (∀ a, Val a)) (S : Var → Prop) : Prop :=
  ∀ w x, AgreeOn S w x → P w → P x

/-- The variables of component `i` that another component also has. -/
def SharedVar (V : ι → Var → Prop) (i : ι) (a : Var) : Prop := V i a ∧ ∃ j, j ≠ i ∧ V j a

/-- What a component shows on the variables in `S`. -/
def Shadow (S : Var → Prop) (P : Property (∀ a, Val a)) : Property (∀ a, Val a) :=
  fun w => ∃ v, P v ∧ AgreeOn S v w

/-- Contracts over shared variables that prove `Φ` by the rule. -/
def SharedProvable (V : ι → Var → Prop) (M : ι → Property (∀ a, Val a))
    (Φ : Property (∀ a, Val a)) : Prop :=
  ∃ A G : ι → Property (∀ a, Val a),
    (∀ i, DependsOnly (A i) (SharedVar V i)) ∧ (∀ i, DependsOnly (G i) (SharedVar V i)) ∧
    (∀ i, IsSafety (G i)) ∧ AtMostOneEmpty G ∧ PrefixPremise A G ∧
    (∀ i, Honest (A i) (G i) (M i)) ∧ ∀ w, (∀ i, G i w) → Φ w

theorem AgreeOn.symm {S : Var → Prop} {w x : Nat → ∀ a, Val a} (h : AgreeOn S w x) :
    AgreeOn S x w := fun n a ha => (h n a ha).symm

theorem AgreeOn.trans {S : Var → Prop} {w x y : Nat → ∀ a, Val a} (h : AgreeOn S w x)
    (h' : AgreeOn S x y) : AgreeOn S w y := fun n a ha => (h n a ha).trans (h' n a ha)

theorem shadow_dependsOnly (S : Var → Prop) (P : Property (∀ a, Val a)) :
    DependsOnly (Shadow S P) S := fun _ _ h ⟨v, hv, hvw⟩ => ⟨v, hv, hvw.trans h⟩

theorem mem_shadow {S : Var → Prop} {P : Property (∀ a, Val a)} {w} (h : P w) : Shadow S P w :=
  ⟨w, h, fun _ _ _ => rfl⟩

/-- Holding up to `n` also depends only on the variables a property mentions. -/
theorem dependsOnly_upTo {S : Var → Prop} {P : Property (∀ a, Val a)} (hP : DependsOnly P S)
    (n : Nat) : DependsOnly (UpTo P n) S := by
  intro w x h ⟨v, hv, ha⟩
  refine ⟨fun m => if m < n then x m else v m, hP v _ (fun m a hS => ?_) hv,
    fun m hm => by simp [hm]⟩
  by_cases hm : m < n
  · simp only [hm, ite_true]; rw [ha m hm]; exact h m a hS
  · simp only [hm, ite_false]

theorem dependsOnly_closure {S : Var → Prop} {P : Property (∀ a, Val a)} (hP : DependsOnly P S) :
    DependsOnly (Closure P) S := fun w x h hw n => dependsOnly_upTo hP n w x h (hw n)

/-- **Completeness over shared variables, exactly.** For any variables, any values and any
components: contracts over shared variables that prove `Φ` exist if and only if the closures of
what the components show on their shared variables meet inside `Φ`. -/
theorem shared_complete_iff [Nonempty (∀ a, Val a)] {V : ι → Var → Prop}
    {M : ι → Property (∀ a, Val a)} {Φ : Property (∀ a, Val a)} :
    SharedProvable V M Φ ↔ ∀ w, (∀ i, Closure (Shadow (SharedVar V i) (M i)) w) → Φ w := by
  constructor
  · rintro ⟨A, G, hA, hG, hS, hE, hP, hM, hΦ⟩
    refine provable_closure_sound ⟨A, G, hS, hE, hP, fun i w hw n hAn => ?_, hΦ⟩
    obtain ⟨v, hv, hvw⟩ := hw
    exact dependsOnly_upTo (hG i) (n + 1) v w hvw
      (hM i v hv n (dependsOnly_upTo (hA i) n w v hvw.symm hAn))
  · intro h
    by_cases hne : ∀ i, ∃ w, M i w
    · refine ⟨fun _ _ => True, fun i => Closure (Shadow (SharedVar V i) (M i)),
        fun _ _ _ _ _ => trivial, fun i => dependsOnly_closure (shadow_dependsOnly _ _),
        fun i => closure_isSafety _, fun i => Or.inl ?_, fun _ n w _ => upTo_of_mem trivial n,
        fun i w hw n _ => upTo_of_mem (closure_of_mem (mem_shadow hw)) _, h⟩
      obtain ⟨w, hw⟩ := hne i
      exact ⟨w, closure_of_mem (mem_shadow hw)⟩
    · obtain ⟨i, hi⟩ := Classical.not_forall.1 hne
      obtain ⟨hS, hE, hM, hno⟩ := emptyAt_contracts hi
      exact ⟨fun _ _ => True, EmptyAt i, fun _ _ _ _ _ => trivial, fun _ _ _ _ h => h, hS, hE,
        fun _ n w _ => upTo_of_mem trivial n, hM, fun w hw => absurd hw (hno w)⟩

/-- For finitely many letters, what a safety property shows on some variables is again a safety
property. -/
theorem shadow_isSafety (hσ : Listed (∀ a, Val a)) {S : Var → Prop} {P : Property (∀ a, Val a)}
    (hP : IsSafety P) : IsSafety (Shadow S P) := by
  intro w hw
  have hc := exists_common_trace hσ
    (fun N v => P v ∧ ∀ n, n < N → ∀ a, S a → v n a = w n a) (fun N => ?_)
    (fun N _ h => ⟨h.1, fun n hn => h.2 n (Nat.lt_succ_of_lt hn)⟩) (fun N v hv => ⟨?_, ?_⟩)
  · obtain ⟨v, hv⟩ := hc
    exact ⟨v, (hv 0).1, fun n a ha => (hv (n + 1)).2 n (Nat.lt_succ_self n) a ha⟩
  · obtain ⟨x, ⟨v, hv, hvx⟩, hxw⟩ := hw N
    exact ⟨v, hv, fun n hn a ha => (hvx n a ha).trans (congrFun (hxw n hn) a)⟩
  · exact hP v fun n => upTo_imp (fun _ h => h.1) (hv n)
  · intro n hn a ha
    obtain ⟨x, hx, hxv⟩ := hv (n + 1)
    exact (congrFun (hxv n (Nat.lt_succ_self n)) a).symm.trans (hx.2 n hn a ha)

/-- Traces that each fit one component on its shared variables glue to one trace of all. -/
theorem shadows_glue {V : ι → Var → Prop} {M : ι → Property (∀ a, Val a)}
    (hM : ∀ i, DependsOnly (M i) (V i)) {w : Nat → ∀ a, Val a}
    (hw : ∀ i, Shadow (SharedVar V i) (M i) w) :
    ∃ x, (∀ i, M i x) ∧ AgreeOn (fun a => ∃ i, SharedVar V i a) x w := by
  classical
  let v : ι → Nat → ∀ a, Val a := fun i => Classical.choose (hw i)
  have hv : ∀ i, M i (v i) := fun i => (Classical.choose_spec (hw i)).1
  have hvw : ∀ i, AgreeOn (SharedVar V i) (v i) w := fun i => (Classical.choose_spec (hw i)).2
  let x : Nat → ∀ a, Val a := fun n a =>
    if h : ∃ i, V i a ∧ ¬ SharedVar V i a then v (Classical.choose h) n a else w n a
  refine ⟨x, fun i => hM i (v i) x (fun n a ha => ?_) (hv i), fun n a ⟨i, hi⟩ => ?_⟩
  · by_cases h : ∃ i, V i a ∧ ¬ SharedVar V i a
    · have hs := Classical.choose_spec h
      have : Classical.choose h = i := by
        apply Classical.byContradiction
        exact fun hne => hs.2 ⟨hs.1, i, fun e => hne e.symm, ha⟩
      simp only [x, h, dite_true, this]
    · have hs : SharedVar V i a := by
        apply Classical.byContradiction
        exact fun hn => h ⟨i, ha, hn⟩
      simp only [x, h, dite_false]
      exact hvw i n a hs
  · have h : ¬ ∃ i, V i a ∧ ¬ SharedVar V i a := by
      rintro ⟨j, hj, hn⟩
      by_cases hij : i = j
      · exact hn (hij ▸ hi)
      · exact hn ⟨hj, i, hij, hi.1⟩
    simp only [x, h, dite_false]

/-- **Completeness over shared variables.** Finitely many variables with finitely many values,
components that are safety properties of their own variables, and a goal about shared variables:
contracts over shared variables prove every true goal. -/
theorem shared_complete [Nonempty (∀ a, Val a)] (hV : Listed Var) (hVal : ∀ a, Listed (Val a))
    {V : ι → Var → Prop} {M : ι → Property (∀ a, Val a)} {Φ : Property (∀ a, Val a)}
    (hM : ∀ i, DependsOnly (M i) (V i)) (hS : ∀ i, IsSafety (M i))
    (hΦ : DependsOnly Φ (fun a => ∃ i, SharedVar V i a)) :
    SharedProvable V M Φ ↔ ∀ w, (∀ i, M i w) → Φ w := by
  refine ⟨fun h w hw => shared_complete_iff.1 h w fun i => closure_of_mem (mem_shadow (hw i)),
    fun h => shared_complete_iff.2 fun w hw => ?_⟩
  obtain ⟨x, hx, hxw⟩ := shadows_glue hM fun i =>
    shadow_isSafety (listed_pi hV hVal) (hS i) w (hw i)
  exact hΦ x w hxw (h x hx)

/-- For a goal that also mentions other variables: contracts prove it exactly when the goal still
holds after every change of the variables that are not shared. -/
theorem shared_complete_any_goal [Nonempty (∀ a, Val a)] (hV : Listed Var)
    (hVal : ∀ a, Listed (Val a)) {V : ι → Var → Prop} {M : ι → Property (∀ a, Val a)}
    {Φ : Property (∀ a, Val a)} (hM : ∀ i, DependsOnly (M i) (V i)) (hS : ∀ i, IsSafety (M i)) :
    SharedProvable V M Φ ↔
      ∀ w x, (∀ i, M i w) → AgreeOn (fun a => ∃ i, SharedVar V i a) w x → Φ x := by
  refine shared_complete_iff.trans ⟨fun h w x hw hwx => h x fun i => ?_, fun h w hw => ?_⟩
  · exact closure_of_mem ⟨w, hw i, fun n a ha => hwx n a ⟨i, ha⟩⟩
  · obtain ⟨x, hx, hxw⟩ := shadows_glue hM fun i =>
      shadow_isSafety (listed_pi hV hVal) (hS i) w (hw i)
    exact h x w hx hxw

/-- The terms of `shared_complete` can hold together, with something shared and a goal that needs
both components: component `0` has variables `0, 1` and sets `1` from `0`; component `1` has `1, 2`
and keeps `1` up only while `2` was never down. The goal speaks about the shared variable `1`. -/
theorem shared_complete_instance :
    let V : Fin 2 → Fin 3 → Prop := fun i a => a.val = i.val ∨ a.val = i.val + 1
    let M : Fin 2 → Property (Fin 3 → Bool) := fun i w =>
      if i = 0 then ∀ n, w n 0 = true ∧ w n 1 = w n 0 else ∀ n, w n 1 = w n 2
    let Φ : Property (Fin 3 → Bool) := fun w => ∀ n, w n 1 = true
    (∃ w, ∀ i, M i w) ∧ (∃ w, ¬ Φ w) ∧ SharedProvable V M Φ := by
  intro V M Φ
  have listed : ∀ n, Listed (Fin n) := fun n => ⟨List.finRange n, List.mem_finRange⟩
  refine ⟨⟨fun _ _ => true, fun i => ?_⟩, ⟨fun _ _ => false, fun h => Bool.false_ne_true (h 0)⟩,
    (shared_complete (V := V) (M := M) (Φ := Φ) (listed 3)
      (fun _ => ⟨[false, true], fun a => by cases a <;> simp⟩)
      (fun i w x h hw => ?_) (fun i w hw => ?_) (fun w x h hw n => ?_)).2 fun w hw n => ?_⟩
  · by_cases hi : i = 0 <;> simp [M, hi]
  · by_cases hi : i = 0
    · subst hi
      have hw' : ∀ n, w n 0 = true ∧ w n 1 = w n 0 := hw
      show ∀ n, x n 0 = true ∧ x n 1 = x n 0
      intro n
      rw [← h n 0 (Or.inl rfl), ← h n 1 (Or.inr rfl)]
      exact hw' n
    · have h1 : i = 1 := by omega
      subst h1
      have hw' : ∀ n, w n 1 = w n 2 := hw
      show ∀ n, x n 1 = x n 2
      intro n
      rw [← h n 1 (Or.inl rfl), ← h n 2 (Or.inr rfl)]
      exact hw' n
  · by_cases hi : i = 0
    · subst hi
      show ∀ n, w n 0 = true ∧ w n 1 = w n 0
      intro n
      obtain ⟨v, hv, ha⟩ := hw (n + 1)
      have hv' : ∀ n, v n 0 = true ∧ v n 1 = v n 0 := hv
      rw [← ha n (Nat.lt_succ_self n)]
      exact hv' n
    · have h1 : i = 1 := by omega
      subst h1
      show ∀ n, w n 1 = w n 2
      intro n
      obtain ⟨v, hv, ha⟩ := hw (n + 1)
      have hv' : ∀ n, v n 1 = v n 2 := hv
      rw [← ha n (Nat.lt_succ_self n)]
      exact hv' n
  · exact (h n 1 ⟨0, Or.inr rfl, 1, by omega, Or.inl rfl⟩).symm.trans (hw n)
  · have h0 : ∀ n, w n 0 = true ∧ w n 1 = w n 0 := hw 0
    exact (h0 n).2.trans (h0 n).1

/-- **Failure for a goal about a private variable.** Two components with one Boolean variable each
and nothing shared. The first keeps its variable `true`; no contract over shared variables proves
it, although contracts over all variables do. -/
theorem shared_complete_false :
    ∃ (V : Fin 2 → Fin 2 → Prop) (M : Fin 2 → Property (Fin 2 → Bool))
      (Φ : Property (Fin 2 → Bool)), (∀ i, DependsOnly (M i) (V i)) ∧ (∀ i, RuleClass (M i)) ∧
      DependsOnly Φ (V 0) ∧ (∀ w, (∀ i, M i w) → Φ w) ∧ ProvableByRule M Φ ∧
      ¬ SharedProvable V M Φ := by
  have hsafe : IsSafety (fun w : Nat → Fin 2 → Bool => ∀ n, w n 0 = true) := fun w hw n =>
    let ⟨v, hv, ha⟩ := hw (n + 1)
    (congrFun (ha n (Nat.lt_succ_self n)) 0).symm.trans (hv n)
  have hM : ∀ i : Fin 2, RuleClass (fun w : Nat → Fin 2 → Bool => i = 0 → ∀ n, w n 0 = true) := by
    refine fun i => ⟨⟨fun _ _ => true, fun _ _ => rfl⟩, fun w hw hi => hsafe w fun n => ?_⟩
    exact upTo_imp (fun _ h => h hi) (hw n)
  have hall : ∀ w : Nat → Fin 2 → Bool, (∀ i : Fin 2, i = 0 → ∀ n, w n 0 = true) →
      ∀ n, w n 0 = true := fun w h => h 0 rfl
  refine ⟨fun i a => a = i, fun i w => i = 0 → ∀ n, w n 0 = true, fun w => ∀ n, w n 0 = true,
    fun i w x h hw hi n => (h n 0 hi.symm).symm.trans (hw hi n), hM,
    fun w x h hw n => (h n 0 rfl).symm.trans (hw n), hall,
    (rule_complete_of_safety fun i => (hM i).2).2 hall, fun h => ?_⟩
  refine Bool.false_ne_true (shared_complete_iff.1 h (fun _ _ => false) (fun i => ?_) 0)
  refine closure_of_mem ⟨fun _ _ => true, fun _ _ => rfl, fun n a ⟨h1, j, hj, h2⟩ => ?_⟩
  exact absurd (h2.symm.trans h1) hj

/-- The component that picks a number in its private variable `0` and raises the shared variable `1`
no later than that many steps on. -/
def Promptly : Property (Fin 2 → Nat) := fun w => ∃ m, m ≤ w 0 0 ∧ w m 1 = 1

/-- **Failure for an infinite value set.** Two variables with values in `Nat`, two components that
are nonempty safety properties, and a goal about nothing. The goal follows from the components and is
provable by the rule, but not with contracts over the shared variable. So the finite value sets in
`shared_complete` are needed. -/
theorem shared_complete_false_infinite :
    ∃ (V : Fin 2 → Fin 2 → Prop) (M : Fin 2 → Property (Fin 2 → Nat))
      (Φ : Property (Fin 2 → Nat)), (∀ i, DependsOnly (M i) (V i)) ∧ (∀ i, RuleClass (M i)) ∧
      DependsOnly Φ (fun a => ∃ i, SharedVar V i a) ∧ (∀ w, (∀ i, M i w) → Φ w) ∧
      ProvableByRule M Φ ∧ ¬ SharedProvable V M Φ := by
  let V : Fin 2 → Fin 2 → Prop := fun i a => i = 0 ∨ a = 1
  let Quiet : Property (Fin 2 → Nat) := fun w => ∀ n, w n 1 = 0
  let M : Fin 2 → Property (Fin 2 → Nat) := fun i => if i = 0 then Promptly else Quiet
  have hP : IsSafety Promptly := by
    intro w hw
    obtain ⟨v, ⟨m, hm, h1⟩, ha⟩ := hw (w 0 0 + 1)
    rw [ha 0 (Nat.succ_pos _)] at hm
    exact ⟨m, hm, (congrFun (ha m (Nat.lt_succ_of_le hm)) 1).symm.trans h1⟩
  have hQ : IsSafety Quiet := fun w hw n =>
    let ⟨v, hv, ha⟩ := hw (n + 1)
    (congrFun (ha n (Nat.lt_succ_self n)) 1).symm.trans (hv n)
  have hM : ∀ i, RuleClass (M i) := by
    intro i
    by_cases hi : i = 0
    · subst hi; exact ⟨⟨fun _ _ => 1, 0, Nat.zero_le _, rfl⟩, hP⟩
    · simp only [M, hi, ite_false]; exact ⟨⟨fun _ _ => 0, fun _ => rfl⟩, hQ⟩
  have hfalse : ∀ w, (∀ i, M i w) → False := by
    intro w hw
    obtain ⟨m, _, h1⟩ : Promptly w := hw 0
    have h0 : Quiet w := hw 1
    exact absurd ((h0 m).symm.trans h1) (by omega)
  refine ⟨V, M, fun _ => False, fun i w x h hw => ?_, hM, fun _ _ _ h => h, hfalse,
    (rule_complete_of_safety fun i => (hM i).2).2 hfalse, fun h => ?_⟩
  · by_cases hi : i = 0
    · subst hi
      have : w = x := funext fun n => funext fun a => h n a (Or.inl rfl)
      exact this ▸ hw
    · simp only [M, hi, ite_false] at hw ⊢
      exact fun n => (h n 1 (Or.inr rfl)).symm.trans (hw n)
  · refine shared_complete_iff.1 h (fun _ _ => 0) fun i n => ?_
    by_cases hi : i = 0
    · subst hi
      refine ⟨fun m _ => if m = n then 1 else 0, ⟨fun m a => if a = 0 then n else
        if m = n then 1 else 0, ⟨n, by simp, by simp⟩, fun m a ha => ?_⟩, fun m hm => ?_⟩
      · obtain ⟨_, j, hj, h1⟩ := ha
        have ha1 : a = 1 := h1.resolve_left hj
        subst ha1
        simp
      · have : m ≠ n := Nat.ne_of_lt hm
        simp [this]
    · refine upTo_of_mem (mem_shadow ?_) n
      simp only [M, hi, ite_false]
      exact fun _ => rfl

end Shared

/-! ## 13. An order on events in place of the delay -/

section Order
variable {σ : Type u} {ι : Type v}

/-- An event is a component and a time. `r d e` says that the promise at `e` may use what is assumed
at `d`. Here `A i j` is what component `i` assumes about the promise of `j`. -/
def HonestAt (r : ι × Nat → ι × Nat → Prop) (A : ι → ι → Property σ) (G M : ι → Property σ) : Prop :=
  ∀ i w, M i w → ∀ n, (∀ j m, r (j, m) (i, n) → UpTo (A i j) m w) → UpTo (G i) n w

/-- The rule for the relation `r`: all promises are safety properties, each assumption follows from
the promise it is about, and components are honest along `r`. -/
def OrderRuleSound (σ : Type u) (r : ι × Nat → ι × Nat → Prop) : Prop :=
  ∀ (A : ι → ι → Property σ) (G M : ι → Property σ), (∀ i, IsSafety (G i)) →
    (∀ i j w, G j w → A i j w) → HonestAt r A G M → Conclusion G M

/-- Every nonempty set of events that is closed under later times has an event with no
predecessor in the set. -/
def Grounded (r : ι × Nat → ι × Nat → Prop) : Prop :=
  ∀ B : ι → Nat → Prop, (∀ i n, B i n → B i (n + 1)) → (∃ i n, B i n) →
    ∃ i n, B i n ∧ ∀ j m, r (j, m) (i, n) → ¬ B j m

/-- **Rule for a well founded relation.** Any relation that is well founded will do: it need not be
transitive, and the set of components may be infinite. -/
theorem circular_rule_wf {r : ι × Nat → ι × Nat → Prop} (hr : WellFounded r) :
    OrderRuleSound σ r := by
  intro A G M hS hP hM w hw i
  have key : ∀ e : ι × Nat, UpTo (G e.1) e.2 w := fun e =>
    hr.induction (C := fun e => UpTo (G e.1) e.2 w) e fun e ih =>
      hM e.1 w (hw e.1) e.2 fun j m h => upTo_imp (hP e.1 j) (ih (j, m) h)
  exact hS i w fun n => key (i, n)

/-- The delay of one step is the well founded relation "at an earlier time". -/
theorem delay_wellFounded : WellFounded (fun d e : ι × Nat => d.2 < e.2) :=
  InvImage.wf Prod.snd Nat.lt_wfRel.wf

theorem delay_sound : OrderRuleSound σ (fun d e : ι × Nat => d.2 < e.2) :=
  circular_rule_wf delay_wellFounded

/-- Along the delay, with one assumption per component, `HonestAt` is the component condition
together with a promise that is not empty where the component is not. -/
theorem honestAt_delay_iff {A G M : ι → Property σ} :
    HonestAt (fun d e : ι × Nat => d.2 < e.2) (fun i _ => A i) G M ↔
      (∀ i, Honest (A i) (G i) (M i)) ∧ ∀ i w, M i w → ∃ v, G i v := by
  constructor
  · intro h
    refine ⟨fun i w hw n hA => h i w hw (n + 1) fun _ m hm => ?_, fun i w hw => ?_⟩
    · exact upTo_le (Nat.le_of_lt_succ hm) hA
    · exact upTo_nonempty (h i w hw 0 fun _ m hm => absurd hm (Nat.not_lt_zero m))
  · rintro ⟨h, hne⟩ i w hw n hA
    cases n with
    | zero => exact upTo_zero_iff.2 (hne i w hw)
    | succ n => exact h i w hw n (hA i n (Nat.lt_succ_self n))

theorem orderRuleSound_of_grounded {r : ι × Nat → ι × Nat → Prop} (hr : Grounded r) :
    OrderRuleSound σ r := by
  intro A G M hS hP hM w hw
  have key : ∀ i n, UpTo (G i) n w := by
    apply Classical.byContradiction
    intro hno
    have hex : ∃ i n, ¬ UpTo (G i) n w := by
      obtain ⟨i, hi⟩ := Classical.not_forall.1 hno
      exact ⟨i, Classical.not_forall.1 hi⟩
    obtain ⟨i, n, hn, hpre⟩ := hr (fun i n => ¬ UpTo (G i) n w) (fun _ _ h h' => h (upTo_mono h')) hex
    exact hn (hM i w (hw i) n fun j m h =>
      upTo_imp (hP i j) (Classical.not_not.1 (hpre j m h)))
  exact fun i => hS i w (key i)

/-- **What the order must satisfy, exactly.** With two letters, the rule for `r` is sound if and only
if `r` is grounded. -/
theorem orderRuleSound_iff {a b : σ} (hab : a ≠ b) {r : ι × Nat → ι × Nat → Prop} :
    OrderRuleSound σ r ↔ Grounded r := by
  classical
  refine ⟨fun h B hB hne => ?_, orderRuleSound_of_grounded⟩
  apply Classical.byContradiction
  intro hno
  have hpre : ∀ i n, B i n → ∃ j m, r (j, m) (i, n) ∧ B j m := by
    intro i n hn
    apply Classical.byContradiction
    exact fun h' => hno ⟨i, n, hn, fun j m hr hb => h' ⟨j, m, hr, hb⟩⟩
  have hle : ∀ i m n, m ≤ n → B i m → B i n := by
    intro i m n h
    induction h with
    | refl => exact id
    | step _ ih => exact fun hb => hB _ _ (ih hb)
  -- promise `i` holds on `a^ω` up to `n` exactly when `B i n` fails
  let G : ι → Property σ := fun i v => ¬ B i 0 ∧ ∀ m, B i (m + 1) → v m = b
  have hG : ∀ i n, UpTo (G i) n (fun _ => a) ↔ ¬ B i n := by
    intro i n
    constructor
    · rintro ⟨v, ⟨h0, hv⟩, ha⟩ hb
      cases n with
      | zero => exact h0 hb
      | succ n => exact hab ((ha n (Nat.lt_succ_self n)).symm.trans (hv n hb))
    · intro hb
      refine ⟨fun m => if B i (m + 1) then b else a,
        ⟨fun h0 => hb (hle i 0 n (Nat.zero_le _) h0), fun m hm => by simp [hm]⟩, fun m hm => ?_⟩
      have : ¬ B i (m + 1) := fun h' => hb (hle i _ n hm h')
      simp [this]
  have hS : ∀ i, IsSafety (G i) := by
    intro i w hw
    refine ⟨let ⟨_, hv, _⟩ := hw 0; hv.1, fun m hm => ?_⟩
    obtain ⟨v, hv, ha⟩ := hw (m + 1)
    exact (ha m (Nat.lt_succ_self m)).symm.trans (hv.2 m hm)
  obtain ⟨i, n, hn⟩ := hne
  refine (hG i n).1 (upTo_of_mem (h (fun _ j => G j) G (fun _ v => v = fun _ => a) hS
    (fun _ _ _ h => h) (fun i v hv n hA => ?_) (fun _ => a) (fun _ => rfl) i) n) hn
  subst hv
  refine (hG i n).2 fun hb => ?_
  obtain ⟨j, m, hr, hbj⟩ := hpre i n hb
  exact (hG j m).1 (hA j m hr) hbj

theorem grounded_of_wellFounded {r : ι × Nat → ι × Nat → Prop} (hr : WellFounded r) :
    Grounded r := by
  intro B _ ⟨i, n, hn⟩
  apply Classical.byContradiction
  intro hno
  refine hr.induction (C := fun e => ¬ B e.1 e.2) (i, n) (fun e ih hb => ?_) hn
  exact hno ⟨e.1, e.2, hb, fun j m h => ih (j, m) h⟩

/-- **Well foundedness is needed** whenever a later promise may use at least what an earlier promise
of the same component may use. -/
theorem circular_rule_wf_needed {a b : σ} (hab : a ≠ b) {r : ι × Nat → ι × Nat → Prop}
    (hmono : ∀ d i n, r d (i, n) → r d (i, n + 1)) : OrderRuleSound σ r ↔ WellFounded r := by
  refine ⟨fun h => ?_, circular_rule_wf⟩
  have hg := (orderRuleSound_iff hab).1 h
  have hle : ∀ d i m n, m ≤ n → r d (i, m) → r d (i, n) := by
    intro d i m n h
    induction h with
    | refl => exact id
    | step _ ih => exact fun hb => hmono _ _ _ (ih hb)
  apply Classical.byContradiction
  intro hno
  have hex : ∃ e : ι × Nat, ¬ Acc r e := by
    apply Classical.byContradiction
    exact fun h' => hno ⟨fun e => Classical.byContradiction fun he => h' ⟨e, he⟩⟩
  obtain ⟨⟨i, n⟩, hn⟩ := hex
  obtain ⟨i, n, ⟨m, hmn, hm⟩, hpre⟩ := hg (fun i n => ∃ m, m ≤ n ∧ ¬ Acc r (i, m))
    (fun i n ⟨m, hm, h⟩ => ⟨m, Nat.le_succ_of_le hm, h⟩) ⟨i, n, n, Nat.le_refl n, hn⟩
  refine hm ⟨_, fun d hd => ?_⟩
  apply Classical.byContradiction
  exact fun hd' => hpre d.1 d.2 (hle d i m n hmn hd) ⟨d.2, Nat.le_refl _, hd'⟩

/-- Without that condition well foundedness is more than is needed: a promise at time `0` that waits
for itself does no harm, since the promise at time `1` waits for nothing. -/
theorem wellFounded_not_needed :
    ∃ r : Fin 1 × Nat → Fin 1 × Nat → Prop, ¬ WellFounded r ∧ OrderRuleSound σ r := by
  refine ⟨fun d e => d = e ∧ e.2 = 0, fun h => ?_, orderRuleSound_of_grounded ?_⟩
  · exact h.induction (C := fun e => e ≠ ((0 : Fin 1), 0)) (0, 0)
      (fun e ih he => ih e ⟨rfl, by rw [he]⟩ he) rfl
  · intro B hB ⟨i, n, hn⟩
    exact ⟨i, n + 1, hB i n hn, fun j m h => absurd h.2 (Nat.succ_ne_zero n)⟩

/-- No delay between two components is not grounded, and the rule fails for it. -/
theorem same_time_not_sound {a b : σ} (hab : a ≠ b) :
    ¬ OrderRuleSound σ (fun d e : Fin 2 × Nat => d.1 ≠ e.1 ∧ d.2 ≤ e.2) := by
  intro h
  obtain ⟨i, n, _, hpre⟩ := (orderRuleSound_iff hab).1 h (fun _ _ => True) (fun _ _ _ => trivial)
    ⟨0, 0, trivial⟩
  by_cases hi : i = 0
  · exact hpre 1 n ⟨fun e => by simp only at e; omega, Nat.le_refl n⟩ trivial
  · exact hpre 0 n ⟨fun e => hi e.symm, Nat.le_refl n⟩ trivial

/-- A delay on one side of a loop of two components is enough: component `0` may use the promise of
component `1` at the same time, and component `1` that of component `0` only at earlier times. -/
theorem one_delay_in_loop_enough :
    OrderRuleSound σ (fun d e : Fin 2 × Nat =>
      (d.1 = 1 ∧ e.1 = 0 ∧ d.2 ≤ e.2) ∨ (d.1 = 0 ∧ e.1 = 1 ∧ d.2 < e.2)) := by
  refine circular_rule_wf (Subrelation.wf (r := InvImage (· < ·)
    fun e : Fin 2 × Nat => 2 * e.2 + if e.1 = 0 then 1 else 0) (fun {d e} h => ?_)
    (InvImage.wf _ Nat.lt_wfRel.wf))
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · simp only [InvImage, h1, h2]; simp; omega
  · simp only [InvImage, h1, h2]; simp; omega

end Order

/-! ## 14. Promises that hold with a loss -/

section Loss
variable {σ : Type u} {ι : Type v}

/-- The cost of turning `v` into `w` below `n`, where changing one letter `a` to `b` costs
`c a b`. -/
def loss (c : σ → σ → Rat) (v w : Nat → σ) : Nat → Rat
  | 0 => 0
  | n + 1 => loss c v w n + c (v n) (w n)

/-- `P` holds up to `n` on `w` with loss at most `q`. -/
def UpToLoss (c : σ → σ → Rat) (P : Property σ) (n : Nat) (q : Rat) (w : Nat → σ) : Prop :=
  ∃ v, P v ∧ loss c v w n ≤ q

/-- The component condition with a loss of `d` at each step: an assumption that holds up to `n` with
loss `q` gives a promise that holds up to `n + 1` with loss `q + d`. -/
def HonestLoss (c : σ → σ → Rat) (d : Rat) (A G M : Property σ) : Prop :=
  ∀ w, M w → ∀ n q, 0 ≤ q → UpToLoss c A n q w → UpToLoss c G (n + 1) (q + d) w

/-- The premise on prefixes with a loss: when all other promises hold with loss `q`, so does the
assumption. -/
def PremiseLoss (c : σ → σ → Rat) (A G : ι → Property σ) : Prop :=
  ∀ i n q w, 0 ≤ q → (∀ j, j ≠ i → UpToLoss c (G j) n q w) → UpToLoss c (A i) n q w

/-- `x + y + x + ...`, with `n` terms. -/
def turns (x y : Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => x + turns y x n

theorem loss_nonneg {c : σ → σ → Rat} (hc : ∀ a b, 0 ≤ c a b) (v w : Nat → σ) (n : Nat) :
    0 ≤ loss c v w n := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih => have := hc (v n) (w n); simp only [loss]; grind

/-- With loss `0` and a cost that vanishes only on equal letters, this is `UpTo`. -/
theorem upToLoss_zero_iff {c : σ → σ → Rat} (hc : ∀ a b, 0 ≤ c a b) (h0 : ∀ a b, c a b = 0 ↔ a = b)
    {P : Property σ} {n : Nat} {w : Nat → σ} : UpToLoss c P n 0 w ↔ UpTo P n w := by
  have key : ∀ v, loss c v w n ≤ 0 ↔ Agree n v w := by
    intro v
    induction n with
    | zero => exact ⟨fun _ m hm => absurd hm (Nat.not_lt_zero m), fun _ => Rat.le_refl⟩
    | succ n ih =>
      have h1 := loss_nonneg hc v w n
      have h2 := hc (v n) (w n)
      constructor
      · intro h m hm
        simp only [loss] at h
        rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | hm
        · exact ih.1 (by grind) m hm
        · subst hm; exact (h0 _ _).1 (by grind)
      · intro h
        have h3 := ih.2 (h.le (Nat.le_succ n))
        have h4 := (h0 _ _).2 (h n (Nat.lt_succ_self n))
        simp only [loss]
        grind
  exact ⟨fun ⟨v, hv, h⟩ => ⟨v, hv, (key v).1 h⟩, fun ⟨v, hv, h⟩ => ⟨v, hv, (key v).2 h⟩⟩

theorem turns_compare {x y : Rat} (hyx : y ≤ x) (n : Nat) :
    turns y x n ≤ turns x y n ∧ turns x y n ≤ turns y x n + (x - y) := by
  induction n with
  | zero => simp only [turns]; grind
  | succ n ih => simp only [turns]; grind

theorem turns_nonneg {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) (n : Nat) : 0 ≤ turns x y n := by
  induction n generalizing x y with
  | zero => exact Rat.le_refl
  | succ n ih => have := ih hy hx; simp only [turns]; grind

/-- The closed form: over two steps the loss is `x + y`. -/
theorem turns_closed (x y : Rat) (n : Nat) :
    turns x y (2 * n) = n * (x + y) ∧ turns x y (2 * n + 1) = n * (x + y) + x := by
  induction n generalizing x y with
  | zero => simp only [turns]; grind
  | succ n ih =>
    have e : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
    have h := ih x y
    have h1 : turns x y (2 * (n + 1)) = (n + 1 : Nat) * (x + y) := by
      rw [e]
      simp only [turns] at h ⊢
      grind
    refine ⟨h1, ?_⟩
    have h2 := (ih y x)
    have : turns y x (2 * (n + 1)) = (n + 1 : Nat) * (y + x) := by
      rw [e]
      simp only [turns] at h2 ⊢
      grind
    simp only [turns, this]
    grind

theorem turns_same (d : Rat) (n : Nat) : turns d d n = n * d := by
  induction n with
  | zero => simp only [turns]; grind
  | succ n ih => simp only [turns, ih]; grind

/-- **Loss of the combination.** Let component `p` lose at most `d₁` per step and every other
component at most `d₂ ≤ d₁`. After `n` steps promise `p` holds with loss `d₁ + d₂ + d₁ + ...` and
every other promise with loss `d₂ + d₁ + d₂ + ...`, `n` terms each. The rate is the mean of the two
largest losses, not the largest. -/
theorem loss_bound {c : σ → σ → Rat} {δ : ι → Rat} {A G M : ι → Property σ} {p : ι} {d₁ d₂ : Rat}
    (hp : δ p ≤ d₁) (hδ : ∀ j, j ≠ p → δ j ≤ d₂) (h₂ : 0 ≤ d₂) (h₁₂ : d₂ ≤ d₁)
    (hne : ∀ i, ∃ v, G i v) (hP : PremiseLoss c A G)
    (hM : ∀ i, HonestLoss c (δ i) (A i) (G i) (M i)) {w : Nat → σ} (hw : ∀ i, M i w) (n : Nat) :
    UpToLoss c (G p) n (turns d₁ d₂ n) w ∧
      ∀ j, j ≠ p → UpToLoss c (G j) n (turns d₂ d₁ n) w := by
  have weaken : ∀ {P : Property σ} {n : Nat} {q q' : Rat}, q ≤ q' → UpToLoss c P n q w →
      UpToLoss c P n q' w := fun h ⟨v, hv, hl⟩ => ⟨v, hv, Rat.le_trans hl h⟩
  induction n with
  | zero =>
    have h0 : ∀ i, UpToLoss c (G i) 0 0 w := fun i => (hne i).imp fun v hv => ⟨hv, Rat.le_refl⟩
    exact ⟨h0 p, fun j _ => h0 j⟩
  | succ n ih =>
    have h₁ : 0 ≤ d₁ := Rat.le_trans h₂ h₁₂
    have hc := turns_compare h₁₂ n
    constructor
    · refine weaken ?_ (hM p w (hw p) n _ (turns_nonneg h₂ h₁ n)
        (hP p n _ w (turns_nonneg h₂ h₁ n) ih.2))
      simp only [turns]
      grind
    · intro j hj
      refine weaken ?_ (hM j w (hw j) n _ (turns_nonneg h₁ h₂ n)
        (hP j n _ w (turns_nonneg h₁ h₂ n) fun k _ => ?_))
      · have := hδ j hj
        simp only [turns]
        grind
      · by_cases hk : k = p
        · exact hk ▸ ih.1
        · exact weaken hc.1 (ih.2 k hk)

/-- One loss `d` for all components: after `n` steps every promise holds with loss `n * d`. -/
theorem loss_bound_uniform {c : σ → σ → Rat} {d : Rat} {A G M : ι → Property σ} (hd : 0 ≤ d)
    (hne : ∀ i, ∃ v, G i v) (hP : PremiseLoss c A G) (hM : ∀ i, HonestLoss c d (A i) (G i) (M i))
    {w : Nat → σ} (hw : ∀ i, M i w) (n : Nat) (i : ι) : UpToLoss c (G i) n (n * d) w := by
  have := (loss_bound (p := i) (δ := fun _ => d) (d₁ := d) (d₂ := d) Rat.le_refl
    (fun _ _ => Rat.le_refl) hd Rat.le_refl hne hP hM hw n).1
  rwa [turns_same] at this

/-- With no loss at all, every promise holds up to every time. -/
theorem upTo_of_zero_loss {c : σ → σ → Rat} (hc : ∀ a b, 0 ≤ c a b) (h0 : ∀ a b, c a b = 0 ↔ a = b)
    {A G M : ι → Property σ} (hne : ∀ i, ∃ v, G i v) (hP : PremiseLoss c A G)
    (hM : ∀ i, HonestLoss c 0 (A i) (G i) (M i)) {w : Nat → σ} (hw : ∀ i, M i w) (n : Nat) (i : ι) :
    UpTo (G i) n w := by
  have := loss_bound_uniform Rat.le_refl hne hP hM hw n i
  rw [Rat.mul_zero] at this
  exact (upToLoss_zero_iff hc h0).1 this

/-- The distance of two rationals. -/
def gap (x y : Rat) : Rat := if x ≤ y then y - x else x - y

/-- **The bound is attained**, for any components among which two differ, any `d₁ ≥ d₂ ≥ 0`, and at
every time at once. -/
theorem loss_bound_attained {p q : ι} (hqp : q ≠ p) {d₁ d₂ : Rat} (h₂ : 0 ≤ d₂) (h₁₂ : d₂ ≤ d₁) :
    ∃ (c : Rat × Rat → Rat × Rat → Rat) (δ : ι → Rat) (A G M : ι → Property (Rat × Rat))
      (w : Nat → Rat × Rat),
      (∀ a b, 0 ≤ c a b) ∧ (∀ a b, c a b = 0 ↔ a = b) ∧ δ p = d₁ ∧ δ q = d₂ ∧
      (∀ j, j ≠ p → δ j ≤ d₂) ∧ (∀ i, RuleClass (G i)) ∧ PremiseLoss c A G ∧
      (∀ i, HonestLoss c (δ i) (A i) (G i) (M i)) ∧ (∀ i, M i w) ∧
      ∀ n s, (UpToLoss c (G p) n s w ↔ turns d₁ d₂ n ≤ s) ∧
        (UpToLoss c (G q) n s w ↔ turns d₂ d₁ n ≤ s) := by
  classical
  have h₁ : 0 ≤ d₁ := Rat.le_trans h₂ h₁₂
  let c : Rat × Rat → Rat × Rat → Rat := fun a b => gap a.1 b.1 + gap a.2 b.2
  let w : Nat → Rat × Rat := fun n => if n % 2 = 0 then (d₁, d₂) else (d₂, d₁)
  let P₁ : Property (Rat × Rat) := fun v => ∀ n, (v n).1 = 0
  let P₂ : Property (Rat × Rat) := fun v => ∀ n, (v n).2 = 0
  let G : ι → Property (Rat × Rat) := fun i => if i = p then P₁ else if i = q then P₂ else fun _ => True
  have hGp : G p = P₁ := by simp [G]
  have hGq : G q = P₂ := by simp [G, hqp]
  have gap_nonneg : ∀ x y, 0 ≤ gap x y := by intro x y; unfold gap; grind
  have hc : ∀ a b, 0 ≤ c a b := by
    intro a b
    have := gap_nonneg a.1 b.1
    have := gap_nonneg a.2 b.2
    simp only [c]
    grind
  have turns_right : ∀ n x y, turns x y (n + 1) = turns x y n + if n % 2 = 0 then x else y := by
    intro n
    induction n with
    | zero => intro x y; simp only [turns]; grind
    | succ n ih =>
      intro x y
      have h := ih y x
      have e : turns x y (n + 1 + 1) = x + turns y x (n + 1) := rfl
      have e' : turns x y (n + 1) = x + turns y x n := rfl
      rw [e, h, e']
      by_cases hn : n % 2 = 0
      · have : ¬ (n + 1) % 2 = 0 := by omega
        simp only [hn, this, ite_true, ite_false]
        grind
      · have : (n + 1) % 2 = 0 := by omega
        simp only [hn, this, ite_true, ite_false]
        grind
  have low₁ : ∀ v, P₁ v → ∀ n, turns d₁ d₂ n ≤ loss c v w n := by
    intro v hv n
    induction n with
    | zero => exact Rat.le_refl
    | succ n ih =>
      have h1 := hv n
      have h2 := gap_nonneg (v n).2 (w n).2
      rw [turns_right]
      simp only [loss, c, h1]
      have h3 : (if n % 2 = 0 then d₁ else d₂) ≤ gap 0 (w n).1 := by
        simp only [w, gap]
        by_cases hn : n % 2 = 0
        · simp only [hn, ite_true]; grind
        · simp only [hn, ite_false]; grind
      grind
  have low₂ : ∀ v, P₂ v → ∀ n, turns d₂ d₁ n ≤ loss c v w n := by
    intro v hv n
    induction n with
    | zero => exact Rat.le_refl
    | succ n ih =>
      have h1 := hv n
      have h2 := gap_nonneg (v n).1 (w n).1
      rw [turns_right]
      simp only [loss, c, h1]
      have h3 : (if n % 2 = 0 then d₂ else d₁) ≤ gap 0 (w n).2 := by
        simp only [w, gap]
        by_cases hn : n % 2 = 0
        · simp only [hn, ite_true]; grind
        · simp only [hn, ite_false]; grind
      grind
  have cost₁ : ∀ n, c (0, (w n).2) (w n) = if n % 2 = 0 then d₁ else d₂ := by
    intro n
    by_cases hn : n % 2 = 0
    · simp only [c, w, gap, hn, ite_true]; grind
    · simp only [c, w, gap, hn, ite_false]; grind
  have cost₂ : ∀ n, c ((w n).1, 0) (w n) = if n % 2 = 0 then d₂ else d₁ := by
    intro n
    by_cases hn : n % 2 = 0
    · simp only [c, w, gap, hn, ite_true]; grind
    · simp only [c, w, gap, hn, ite_false]; grind
  have up₁ : ∀ n, loss c (fun m => (0, (w m).2)) w n = turns d₁ d₂ n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [turns_right, ← ih, ← cost₁]; rfl
  have up₂ : ∀ n, loss c (fun m => ((w m).1, 0)) w n = turns d₂ d₁ n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [turns_right, ← ih, ← cost₂]; rfl
  have ex₁ : ∀ n s, UpToLoss c P₁ n s w ↔ turns d₁ d₂ n ≤ s := fun n s =>
    ⟨fun ⟨v, hv, h⟩ => Rat.le_trans (low₁ v hv n) h, fun h => ⟨_, fun _ => rfl, (up₁ n) ▸ h⟩⟩
  have ex₂ : ∀ n s, UpToLoss c P₂ n s w ↔ turns d₂ d₁ n ≤ s := fun n s =>
    ⟨fun ⟨v, hv, h⟩ => Rat.le_trans (low₂ v hv n) h, fun h => ⟨_, fun _ => rfl, (up₂ n) ▸ h⟩⟩
  have refl_loss : ∀ v n, loss c v v n = 0 := by
    intro v n
    induction n with
    | zero => rfl
    | succ n ih =>
      have : c (v n) (v n) = 0 := by simp only [c, gap]; grind
      simp only [loss, ih, this]
      grind
  refine ⟨c, fun i => if i = p then d₁ else if i = q then d₂ else 0,
    fun i => if i = p then G q else G p, G, fun _ v => v = w, w, hc, fun a b => ?_, by simp,
    by simp [hqp], fun j hj => ?_, fun i => ?_, fun i n s v _ h => ?_, fun i v hv n s hs h => ?_,
    fun _ => rfl, fun n s => ⟨hGp ▸ ex₁ n s, hGq ▸ ex₂ n s⟩⟩
  · constructor
    · intro h
      have h1 := gap_nonneg a.1 b.1
      have h2 := gap_nonneg a.2 b.2
      simp only [c] at h
      have e1 : gap a.1 b.1 = 0 := by grind
      have e2 : gap a.2 b.2 = 0 := by grind
      unfold gap at e1 e2
      exact Prod.ext (by grind) (by grind)
    · intro h; subst h; simp only [c, gap]; grind
  · simp only [hj, ite_false]
    by_cases hj' : j = q
    · simp only [hj', ite_true]; exact Rat.le_refl
    · simp only [hj', ite_false]; exact h₂
  · by_cases hi : i = p
    · rw [hi, hGp]
      exact ⟨⟨fun _ => (0, 0), fun _ => rfl⟩, fun v hv n =>
        let ⟨x, hx, ha⟩ := hv (n + 1)
        (congrArg Prod.fst (ha n (Nat.lt_succ_self n))).symm.trans (hx n)⟩
    · by_cases hi' : i = q
      · rw [hi', hGq]
        exact ⟨⟨fun _ => (0, 0), fun _ => rfl⟩, fun v hv n =>
          let ⟨x, hx, ha⟩ := hv (n + 1)
          (congrArg Prod.snd (ha n (Nat.lt_succ_self n))).symm.trans (hx n)⟩
      · have : G i = fun _ => True := by simp [G, hi, hi']
        rw [this]
        exact ⟨⟨w, trivial⟩, fun _ _ => trivial⟩
  · by_cases hi : i = p
    · simp only [hi, ite_true]; exact h q (hi ▸ hqp)
    · simp only [hi, ite_false]; exact h p fun e => hi e.symm
  · subst hv
    by_cases hi : i = p
    · simp only [hi, ite_true] at h ⊢
      rw [hGq] at h
      rw [hGp]
      have := (ex₂ n s).1 h
      refine (ex₁ (n + 1) _).2 ?_
      simp only [turns]
      grind
    · simp only [hi, ite_false] at h ⊢
      rw [hGp] at h
      by_cases hi' : i = q
      · simp only [hi', ite_true]
        rw [hGq]
        have := (ex₁ n s).1 h
        refine (ex₂ (n + 1) _).2 ?_
        simp only [turns]
        grind
      · have : G i = fun _ => True := by simp [G, hi, hi']
        rw [this]
        refine ⟨w, trivial, ?_⟩
        rw [refl_loss]
        simp only [hi', ite_false]
        grind

end Loss

/-! ## 16. Finite automata that read prefixes -/

section Automata

/-- A finite alphabet with a list of its letters. -/
class Letters (σ : Type u) where
  list : List σ
  complete : ∀ a, a ∈ list

instance : Letters Bool := ⟨[false, true], fun a => by cases a <;> simp⟩

instance {α : Type u} {β : Type v} [Letters α] [Letters β] : Letters (α × β) :=
  ⟨(Letters.list : List α).flatMap fun a => (Letters.list : List β).map fun b => (a, b),
    fun ⟨a, b⟩ => List.mem_flatMap.2 ⟨a, Letters.complete a, List.mem_map.2
      ⟨b, Letters.complete b, rfl⟩⟩⟩

/-- A deterministic finite automaton that reads the letters of a trace one by one. -/
structure PrefixDFA (σ : Type u) where
  State : Type
  dec : DecidableEq State
  states : List State
  complete : ∀ q, q ∈ states
  init : State
  step : State → σ → State
  ok : State → Bool

attribute [instance] PrefixDFA.dec

namespace PrefixDFA
variable {σ : Type u}

/-- The state after `n` letters of `w`, from the state `q`. -/
def runFrom (D : PrefixDFA σ) (q : D.State) (w : Nat → σ) : Nat → D.State
  | 0 => q
  | n + 1 => D.step (D.runFrom q w n) (w n)

/-- The state after `n` letters of `w`. -/
def run (D : PrefixDFA σ) (w : Nat → σ) (n : Nat) : D.State := D.runFrom D.init w n

/-- The state after a finite word, from the state `q`. -/
def runWord (D : PrefixDFA σ) (q : D.State) (u : List σ) : D.State := u.foldl D.step q

/-- Traces all of whose prefixes are accepted, from the state `q`. -/
def From (D : PrefixDFA σ) (q : D.State) : Property σ := fun w => ∀ n, D.ok (D.runFrom q w n) = true

/-- The property of an automaton: every prefix is accepted. -/
def toProperty (D : PrefixDFA σ) : Property σ := D.From D.init

/-- `w` starts with the word `u`. -/
def _root_.CircularContracts.StartsWith (w : Nat → σ) (u : List σ) : Prop :=
  ∀ m, m < u.length → u[m]? = some (w m)

theorem runFrom_congr (D : PrefixDFA σ) (q : D.State) {v w : Nat → σ} {n : Nat}
    (h : Agree n v w) : D.runFrom q v n = D.runFrom q w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [runFrom]
    rw [ih (h.le (Nat.le_succ n)), h n (Nat.lt_succ_self n)]

theorem runFrom_add (D : PrefixDFA σ) (q : D.State) (w : Nat → σ) (n k : Nat) :
    D.runFrom q w (n + k) = D.runFrom (D.runFrom q w n) (fun m => w (n + m)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show D.runFrom q w (n + k + 1) = _
    simp only [runFrom, ih]

theorem runWord_eq (D : PrefixDFA σ) (q : D.State) (u : List σ) {w : Nat → σ}
    (h : StartsWith w u) : D.runWord q u = D.runFrom q w u.length := by
  induction u generalizing q w with
  | nil => rfl
  | cons a u ih =>
    have h0 : a = w 0 := by simpa using h 0 (by simp)
    have h1 : StartsWith (fun m => w (1 + m)) u := by
      intro m hm
      have := h (m + 1) (by simpa using hm)
      simpa [Nat.add_comm] using this
    have : D.runWord q (a :: u) = D.runWord (D.step q a) u := rfl
    rw [this, ih _ h1, List.length_cons, Nat.add_comm u.length 1, D.runFrom_add q w 1]
    simp only [runFrom, h0]

/-- Every automaton defines a safety property. -/
theorem toProperty_isSafety (D : PrefixDFA σ) : IsSafety D.toProperty := by
  intro w h n
  obtain ⟨v, hv, ha⟩ := h n
  rw [← D.runFrom_congr D.init ha]
  exact hv n

end PrefixDFA

/-! ### Shrinking a finite list to a fixed set -/

/-- Start with `L` and keep, at each stage, the elements that pass the test for the present list. -/
def stage {α : Type} (keep : List α → α → Bool) (L : List α) : Nat → List α
  | 0 => L
  | n + 1 => (stage keep L n).filter (keep (stage keep L n))

/-- The same, but stop as soon as nothing is removed. -/
def settle {α : Type} (keep : List α → α → Bool) : Nat → List α → List α
  | 0, S => S
  | n + 1, S =>
    let S' := S.filter (keep S)
    if S'.length = S.length then S else settle keep n S'

section Stage
variable {α : Type} {keep : List α → α → Bool} {L : List α}

theorem stage_const {n : Nat} (h : stage keep L (n + 1) = stage keep L n) (k : Nat) :
    stage keep L (n + k) = stage keep L n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have : stage keep L (n + (k + 1)) = (stage keep L (n + k)).filter (keep (stage keep L (n + k))) :=
      rfl
    rw [this, ih]
    exact h

theorem settle_stage (n m : Nat) :
    settle keep n (stage keep L m) = stage keep L (m + n) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    simp only [settle]
    by_cases h : ((stage keep L m).filter (keep (stage keep L m))).length = (stage keep L m).length
    · simp only [h, ite_true]
      exact (stage_const (List.filter_eq_self.2 (List.length_filter_eq_length_iff.1 h)) _).symm
    · simp only [h, ite_false]
      have := ih (m + 1)
      rw [show m + 1 + n = m + (n + 1) by omega] at this
      exact this

theorem settle_eq (keep : List α → α → Bool) (L : List α) :
    settle keep L.length L = stage keep L L.length := by
  have := settle_stage (keep := keep) (L := L) L.length 0
  rwa [Nat.zero_add] at this

/-- After as many stages as `L` has elements nothing changes any more. -/
theorem stage_stable : stage keep L (L.length + 1) = stage keep L L.length := by
  have key : ∀ n, (∃ m, m < n ∧ stage keep L (m + 1) = stage keep L m) ∨
      (stage keep L n).length + n ≤ L.length := by
    intro n
    induction n with
    | zero => exact Or.inr (Nat.le_refl _)
    | succ n ih =>
      rcases ih with ⟨m, hm, h⟩ | h
      · exact Or.inl ⟨m, Nat.lt_succ_of_lt hm, h⟩
      · by_cases hs : stage keep L (n + 1) = stage keep L n
        · exact Or.inl ⟨n, Nat.lt_succ_self n, hs⟩
        · have h1 : (stage keep L (n + 1)).length ≤ (stage keep L n).length := List.length_filter_le _ _
          have h2 : (stage keep L (n + 1)).length ≠ (stage keep L n).length := fun e =>
            hs (List.filter_eq_self.2 (List.length_filter_eq_length_iff.1 e))
          exact Or.inr (by omega)
  rcases key (L.length + 1) with ⟨m, hm, h⟩ | h
  · have h1 := stage_const h (L.length - m)
    have h2 := stage_const h (L.length + 1 - m)
    have e1 : m + (L.length - m) = L.length := by omega
    have e2 : m + (L.length + 1 - m) = L.length + 1 := by omega
    rw [e1] at h1
    rw [e2] at h2
    exact h2.trans h1.symm
  · omega

theorem stage_fixed {a : α} (h : a ∈ stage keep L L.length) :
    keep (stage keep L L.length) a = true := by
  have h' : a ∈ stage keep L (L.length + 1) := stage_stable ▸ h
  exact (List.mem_filter.1 h').2

/-- A set that passes the test for every list that contains it survives all stages. -/
theorem stage_contains {X : α → Prop} (hL : ∀ a, X a → a ∈ L)
    (hX : ∀ S : List α, (∀ a, X a → a ∈ S) → ∀ a, X a → keep S a = true) (n : Nat) :
    ∀ a, X a → a ∈ stage keep L n := by
  induction n with
  | zero => exact hL
  | succ n ih => exact fun a ha => List.mem_filter.2 ⟨ih a ha, hX _ ih a ha⟩

end Stage

/-! ### States from which a trace can go on for ever -/

namespace PrefixDFA
variable {σ : Type u} [Letters σ]

/-- The test for `live`: the state is accepted and some letter leads back into the list. -/
def keepLive (D : PrefixDFA σ) (S : List D.State) (q : D.State) : Bool :=
  D.ok q && (Letters.list : List σ).any fun a => decide (D.step q a ∈ S)

/-- The states from which some trace is accepted. -/
def live (D : PrefixDFA σ) : List D.State := settle D.keepLive D.states.length D.states

theorem live_eq (D : PrefixDFA σ) : D.live = stage D.keepLive D.states D.states.length :=
  settle_eq _ _

theorem live_fixed {D : PrefixDFA σ} {q : D.State} (h : q ∈ D.live) :
    D.keepLive D.live q = true := by
  rw [live_eq] at h ⊢
  exact stage_fixed h

/-- A letter that leads from a live state to a live state. -/
def next (D : PrefixDFA σ) (L : List D.State) (q : D.State) : Option σ :=
  (Letters.list : List σ).find? fun a => decide (D.step q a ∈ L)

/-- The state after `n` steps along `next`; `d` is used when there is no such letter. -/
def orbit (D : PrefixDFA σ) (L : List D.State) (d : σ) (q : D.State) : Nat → D.State
  | 0 => q
  | n + 1 =>
    let p := D.orbit L d q n
    D.step p ((D.next L p).getD d)

theorem live_step {D : PrefixDFA σ} {q : D.State} (h : q ∈ D.live) (d : σ) :
    D.ok q = true ∧ D.step q ((D.next D.live q).getD d) ∈ D.live := by
  have hk : D.keepLive D.live q = true := live_fixed h
  simp only [keepLive, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hk
  obtain ⟨hok, a, ha, hs⟩ := hk
  refine ⟨hok, ?_⟩
  cases hn : D.next D.live q with
  | none =>
    have := List.find?_eq_none.1 hn a ha
    exact absurd hs (by simpa using this)
  | some b => simpa using List.find?_some hn

theorem orbit_live {D : PrefixDFA σ} {q : D.State} (h : q ∈ D.live) (d : σ) (n : Nat) :
    D.orbit D.live d q n ∈ D.live := by
  induction n with
  | zero => exact h
  | succ n ih => exact (live_step ih d).2

/-- A trace that takes the letters along the orbit is accepted. -/
theorem from_of_orbit {D : PrefixDFA σ} {q : D.State} (h : q ∈ D.live) (d : σ) {w : Nat → σ}
    (hw : ∀ n, w n = (D.next D.live (D.orbit D.live d q n)).getD d) : D.From q w := by
  have hr : ∀ n, D.runFrom q w n = D.orbit D.live d q n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [runFrom, orbit, ih, hw]
  exact fun n => hr n ▸ (live_step (orbit_live h d n) d).1

theorem live_of_from {D : PrefixDFA σ} {q : D.State} {w : Nat → σ} (h : D.From q w) :
    q ∈ D.live := by
  rw [live_eq]
  refine stage_contains (X := fun q => ∃ w, D.From q w) (fun q _ => D.complete q) ?_ _ q ⟨w, h⟩
  rintro S hS q ⟨w, hw⟩
  simp only [keepLive, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq]
  refine ⟨hw 0, w 0, Letters.complete _, hS _ ⟨fun m => w (1 + m), fun n => ?_⟩⟩
  have := hw (1 + n)
  rwa [D.runFrom_add] at this

/-- **Live states, exactly.** -/
theorem mem_live_iff {D : PrefixDFA σ} {q : D.State} : q ∈ D.live ↔ ∃ w, D.From q w := by
  refine ⟨fun h => ?_, fun ⟨_, h⟩ => live_of_from h⟩
  have hk : D.keepLive D.live q = true := live_fixed h
  simp only [keepLive, Bool.and_eq_true, List.any_eq_true] at hk
  obtain ⟨_, d, _, _⟩ := hk
  exact ⟨_, from_of_orbit h d fun _ => rfl⟩

/-! ### The automaton of extendable prefixes -/

/-- Follow `D` while the state is live; `none` once it is not. A prefix is accepted exactly when it
extends to a trace of `D`. -/
def cut (D : PrefixDFA σ) : PrefixDFA σ :=
  let L := D.live
  { State := Option D.State
    dec := inferInstance
    states := none :: D.states.map some
    complete := fun q => by cases q <;> simp [D.complete]
    init := if D.init ∈ L then some D.init else none
    step := fun s a => s.bind fun q => if D.step q a ∈ L then some (D.step q a) else none
    ok := Option.isSome }

theorem cut_run_iff (D : PrefixDFA σ) (w : Nat → σ) (n : Nat) (q : D.State) :
    D.cut.run w n = some q ↔ q = D.run w n ∧ ∀ m, m ≤ n → D.run w m ∈ D.live := by
  induction n generalizing q with
  | zero =>
    show (if D.init ∈ D.live then some D.init else none) = some q ↔ _
    by_cases h : D.init ∈ D.live
    · simp only [h, ite_true, Option.some.injEq]
      exact ⟨fun e => ⟨e.symm, fun m hm => by rw [Nat.le_zero.1 hm]; exact h⟩, fun e => e.1.symm⟩
    · simp only [h, ite_false]
      exact ⟨fun e => (Option.some_ne_none q e.symm).elim, fun e => absurd (e.2 0 (Nat.le_refl 0)) h⟩
  | succ n ih =>
    have e : D.cut.run w (n + 1) = (D.cut.run w n).bind fun q =>
      if D.step q (w n) ∈ D.live then some (D.step q (w n)) else none := rfl
    have e' : D.run w (n + 1) = D.step (D.run w n) (w n) := rfl
    rw [e]
    constructor
    · intro h
      obtain ⟨p, hp, hq⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨hp, hm⟩ := (ih p).1 hp
      subst hp
      by_cases hl : D.step (D.run w n) (w n) ∈ D.live
      · simp only [hl, ite_true, Option.some.injEq] at hq
        refine ⟨hq.symm.trans e'.symm, fun m hmn => ?_⟩
        rcases Nat.lt_or_eq_of_le hmn with h | h
        · exact hm m (Nat.le_of_lt_succ h)
        · rw [h, e']; exact hl
      · simp only [hl, ite_false] at hq
        exact (Option.some_ne_none q hq.symm).elim
    · rintro ⟨hq, hm⟩
      refine Option.bind_eq_some_iff.2 ⟨D.run w n, (ih _).2 ⟨rfl, fun m h => hm m (Nat.le_succ_of_le h)⟩, ?_⟩
      have := hm (n + 1) (Nat.le_refl _)
      rw [e'] at this hq
      simp only [this, ite_true, hq]

/-- **Prefixes, exactly.** `D` holds up to `n` on `w` when the cut automaton accepts `n` letters. -/
theorem cut_ok_iff (D : PrefixDFA σ) (w : Nat → σ) (n : Nat) :
    D.cut.ok (D.cut.run w n) = true ↔ UpTo D.toProperty n w := by
  have h1 : D.cut.ok (D.cut.run w n) = true ↔ ∃ q, D.cut.run w n = some q := Option.isSome_iff_exists
  rw [h1]
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨hq, hm⟩ := (D.cut_run_iff w n q).1 hq
    obtain ⟨x, hx⟩ := mem_live_iff.1 (hm n (Nat.le_refl n))
    let v : Nat → σ := fun m => if m < n then w m else x (m - n)
    have hv : ∀ k, k ≤ n → Agree k v w := fun k hk m hmk => by
      simp only [v, Nat.lt_of_lt_of_le hmk hk, ite_true]
    refine ⟨v, fun m => ?_, hv n (Nat.le_refl n)⟩
    by_cases h : m ≤ n
    · rw [D.runFrom_congr D.init (hv m h)]
      exact (live_step (hm m h) (w 0)).1
    · have e : m = n + (m - n) := by omega
      rw [e, D.runFrom_add, D.runFrom_congr D.init (hv n (Nat.le_refl n))]
      have : (fun k => v (n + k)) = x := funext fun k => by
        have : ¬ n + k < n := by omega
        simp only [v, this, ite_false, Nat.add_sub_cancel_left]
      rw [this]
      exact hx (m - n)
  · rintro ⟨v, hv, ha⟩
    refine ⟨D.run w n, (D.cut_run_iff w n _).2 ⟨rfl, fun m hm => ?_⟩⟩
    refine mem_live_iff.2 ⟨fun k => v (m + k), fun k => ?_⟩
    have : D.run w m = D.runFrom D.init v m := (D.runFrom_congr D.init (ha.le hm)).symm
    rw [this, ← D.runFrom_add]
    exact hv (m + k)

/-! ### Products and delay -/

/-- Both automata side by side. -/
def inter (D E : PrefixDFA σ) : PrefixDFA σ where
  State := D.State × E.State
  dec := inferInstance
  states := D.states.flatMap fun p => E.states.map fun q => (p, q)
  complete := fun ⟨p, q⟩ => List.mem_flatMap.2 ⟨p, D.complete p, List.mem_map.2 ⟨q, E.complete q, rfl⟩⟩
  init := (D.init, E.init)
  step := fun s a => (D.step s.1 a, E.step s.2 a)
  ok := fun s => D.ok s.1 && E.ok s.2

omit [Letters σ] in
theorem inter_run (D E : PrefixDFA σ) (w : Nat → σ) (n : Nat) :
    (D.inter E).run w n = (D.run w n, E.run w n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : (D.inter E).run w (n + 1) = (D.inter E).step ((D.inter E).run w n) (w n) := rfl
    rw [this, ih]
    rfl

/-- The automaton that accepts everything. -/
def all (σ : Type u) : PrefixDFA σ where
  State := Unit
  dec := inferInstance
  states := [()]
  complete := fun _ => by simp
  init := ()
  step := fun _ _ => ()
  ok := fun _ => true

/-- All automata of a list side by side. -/
def interAll : List (PrefixDFA σ) → PrefixDFA σ
  | [] => all σ
  | D :: Ds => D.inter (interAll Ds)

omit [Letters σ] in
theorem interAll_ok (Ds : List (PrefixDFA σ)) (w : Nat → σ) (n : Nat) :
    (interAll Ds).ok ((interAll Ds).run w n) = true ↔ ∀ D, D ∈ Ds → D.ok (D.run w n) = true := by
  induction Ds with
  | nil => exact ⟨fun _ _ h => (List.not_mem_nil h).elim, fun _ => rfl⟩
  | cons D Ds ih =>
    have : (interAll (D :: Ds)).ok ((interAll (D :: Ds)).run w n) =
        (D.ok (D.run w n) && (interAll Ds).ok ((interAll Ds).run w n)) := by
      show (D.inter (interAll Ds)).ok ((D.inter (interAll Ds)).run w n) = _
      rw [inter_run]
      rfl
    rw [this, Bool.and_eq_true, ih]
    simp

omit [Letters σ] in
theorem interAll_toProperty (Ds : List (PrefixDFA σ)) (w : Nat → σ) :
    (interAll Ds).toProperty w ↔ ∀ D, D ∈ Ds → D.toProperty w :=
  ⟨fun h D hD n => (interAll_ok Ds w n).1 (h n) D hD,
    fun h n => (interAll_ok Ds w n).2 fun D hD => h D hD n⟩

/-- The verdict of `D` one letter late; nothing is accepted before the first letter. -/
def late (D : PrefixDFA σ) : PrefixDFA σ where
  State := D.State × Bool
  dec := inferInstance
  states := D.states.flatMap fun p => [(p, false), (p, true)]
  complete := fun ⟨p, b⟩ => List.mem_flatMap.2 ⟨p, D.complete p, by cases b <;> simp⟩
  init := (D.init, false)
  step := fun s a => (D.step s.1 a, D.ok s.1)
  ok := fun s => s.2

omit [Letters σ] in
theorem late_run (D : PrefixDFA σ) (w : Nat → σ) (n : Nat) :
    (D.late.run w n).1 = D.run w n ∧
      (D.late.ok (D.late.run w (n + 1)) = D.ok (D.run w n)) := by
  have h : ∀ n, (D.late.run w n).1 = D.run w n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show D.step (D.late.run w n).1 (w n) = _
      rw [ih]
      rfl
  refine ⟨h n, ?_⟩
  show D.ok (D.late.run w n).1 = _
  rw [h]

/-! ### Search for a word that reaches a state -/

/-- The test for "no target can be reached". -/
def keepSafe (D : PrefixDFA σ) (target : D.State → Bool) (S : List D.State) (q : D.State) : Bool :=
  !target q && (Letters.list : List σ).all fun a => decide (D.step q a ∈ S)

/-- A word that leads to a target from a state that is gone at stage `n`. -/
def explain (D : PrefixDFA σ) (target : D.State → Bool) : Nat → D.State → List σ
  | 0, _ => []
  | n + 1, q =>
    let S := stage (D.keepSafe target) D.states n
    if q ∈ S then
      if target q then []
      else match (Letters.list : List σ).find? fun a => !decide (D.step q a ∈ S) with
        | some a => a :: D.explain target n (D.step q a)
        | none => []
    else D.explain target n q

/-- A word that leads to a target, if there is one. -/
def findWord (D : PrefixDFA σ) (target : D.State → Bool) : Option (List σ) :=
  let N := D.states.length
  if D.init ∈ settle (D.keepSafe target) N D.states then none
  else
    let n := ((List.range N).find? fun n =>
      !decide (D.init ∈ stage (D.keepSafe target) D.states n)).getD N
    some (D.explain target n D.init)

theorem explain_spec (D : PrefixDFA σ) (target : D.State → Bool) (n : Nat) :
    ∀ q, q ∉ stage (D.keepSafe target) D.states n →
      target (D.runWord q (D.explain target n q)) = true := by
  induction n with
  | zero => exact fun q h => absurd (D.complete q) h
  | succ n ih =>
    intro q hq
    simp only [explain]
    by_cases hS : q ∈ stage (D.keepSafe target) D.states n
    · simp only [hS, ite_true]
      by_cases ht : target q = true
      · simp only [ht, ite_true]; exact ht
      · simp only [ht]
        have hk : ¬ D.keepSafe target (stage (D.keepSafe target) D.states n) q = true := fun h =>
          hq (List.mem_filter.2 ⟨hS, h⟩)
        cases hf : (Letters.list : List σ).find? fun a =>
            !decide (D.step q a ∈ stage (D.keepSafe target) D.states n) with
        | none =>
          refine absurd ?_ hk
          simp only [keepSafe, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
          refine ⟨by simpa using ht, fun a ha => ?_⟩
          simpa using List.find?_eq_none.1 hf a ha
        | some a =>
          have ha := List.find?_some hf
          exact ih _ (by simpa using ha)
    · simp only [hS, ite_false]
      exact ih q hS

theorem findWord_some {D : PrefixDFA σ} {target : D.State → Bool} {u : List σ}
    (h : D.findWord target = some u) : target (D.runWord D.init u) = true := by
  simp only [findWord, settle_eq] at h
  by_cases hS : D.init ∈ stage (D.keepSafe target) D.states D.states.length
  · simp [hS] at h
  · simp only [hS, ite_false, Option.some.injEq] at h
    rw [← h]
    refine D.explain_spec target _ _ ?_
    cases hf : (List.range D.states.length).find? fun n =>
        !decide (D.init ∈ stage (D.keepSafe target) D.states n) with
    | none => exact hS
    | some n => simpa using List.find?_some hf

theorem findWord_none {D : PrefixDFA σ} {target : D.State → Bool}
    (h : D.findWord target = none) (w : Nat → σ) (n : Nat) : target (D.run w n) = false := by
  simp only [findWord, settle_eq] at h
  by_cases hS : D.init ∈ stage (D.keepSafe target) D.states D.states.length
  · have key : ∀ n, D.run w n ∈ stage (D.keepSafe target) D.states D.states.length := by
      intro n
      induction n with
      | zero => exact hS
      | succ n ih =>
        have := stage_fixed ih
        simp only [keepSafe, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
        exact this.2 (w n) (Letters.complete _)
    have := stage_fixed (key n)
    simp only [keepSafe, Bool.and_eq_true] at this
    simpa using this.1
  · simp [hS] at h

/-- Compare two automata state by state: a word after which `X` accepts and `Y` does not. -/
def compare (X Y : PrefixDFA σ) : Option (List σ) :=
  (X.inter Y).findWord fun s => X.ok s.1 && !Y.ok s.2

theorem compare_none {X Y : PrefixDFA σ} (h : X.compare Y = none) (w : Nat → σ) (n : Nat)
    (hX : X.ok (X.run w n) = true) : Y.ok (Y.run w n) = true := by
  have := findWord_none h w n
  rw [inter_run] at this
  simpa [hX] using this

theorem compare_some {X Y : PrefixDFA σ} {u : List σ} (h : X.compare Y = some u) {w : Nat → σ}
    (hw : StartsWith w u) :
    X.ok (X.run w u.length) = true ∧ ¬ Y.ok (Y.run w u.length) = true := by
  have := findWord_some h
  rw [runWord_eq _ _ u hw] at this
  change (X.ok ((X.inter Y).run w u.length).1 && !Y.ok ((X.inter Y).run w u.length).2) = true at this
  rw [inter_run] at this
  simpa using this

end PrefixDFA

/-! ### Traces that end in a loop -/

/-- A finite word followed by a nonempty word repeated for ever. -/
structure Lasso (σ : Type u) where
  stem : List σ
  loop : List σ
  loop_ne : loop ≠ []

namespace Lasso
variable {σ : Type u}

/-- The trace of a lasso. -/
def trace (l : Lasso σ) (n : Nat) : σ :=
  if h : n < l.stem.length then l.stem[n]
  else l.loop[(n - l.stem.length) % l.loop.length]'
    (Nat.mod_lt _ (List.length_pos_iff.2 l.loop_ne))

/-- The trace of a lasso is periodic after its stem. -/
theorem trace_periodic (l : Lasso σ) (n : Nat) (h : l.stem.length ≤ n) :
    l.trace (n + l.loop.length) = l.trace n := by
  have h1 : ¬ n + l.loop.length < l.stem.length := by omega
  have h2 : ¬ n < l.stem.length := by omega
  have h3 : n + l.loop.length - l.stem.length = n - l.stem.length + l.loop.length := by omega
  simp only [trace, h1, h2, dite_false, h3, Nat.add_mod_right]

/-- Put a word in front. -/
def after (u : List σ) (l : Lasso σ) : Lasso σ := ⟨u ++ l.stem, l.loop, l.loop_ne⟩

theorem after_startsWith (u : List σ) (l : Lasso σ) : StartsWith (after u l).trace u := by
  intro m hm
  have h : m < (after u l).stem.length := by simp only [after, List.length_append]; omega
  simp only [trace, h, dite_true]
  simp only [after]
  rw [List.getElem_append_left hm]
  exact List.getElem?_eq_getElem hm

theorem after_trace (u : List σ) (l : Lasso σ) (m : Nat) :
    (after u l).trace (u.length + m) = l.trace m := by
  by_cases h : m < l.stem.length
  · have h' : u.length + m < (after u l).stem.length := by
      simp only [after, List.length_append]; omega
    simp only [trace, h, h', dite_true]
    simp only [after]
    rw [List.getElem_append_right (by omega)]
    simp
  · have h' : ¬ u.length + m < (after u l).stem.length := by
      simp only [after, List.length_append]; omega
    simp only [trace, h, h', dite_false]
    simp only [after, List.length_append]
    have : u.length + m - (u.length + l.stem.length) = m - l.stem.length := by omega
    simp only [this]

end Lasso

namespace PrefixDFA
variable {σ : Type u} [Letters σ]

/-- Two times at most `N` with the same state on the orbit. -/
def findLoop (D : PrefixDFA σ) (orb : Nat → D.State) (N : Nat) : Option (Nat × Nat) :=
  (List.range (N + 1)).findSome? fun t =>
    ((List.range t).find? fun s => decide (orb s = orb t)).map fun s => (s, t)

omit [Letters σ] in
theorem findLoop_some {D : PrefixDFA σ} {orb : Nat → D.State} {N s t : Nat}
    (h : D.findLoop orb N = some (s, t)) : s < t ∧ orb s = orb t := by
  obtain ⟨t', _, ht⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨s', hs, he⟩ := Option.map_eq_some_iff.1 ht
  have h1 := List.mem_range.1 (List.mem_of_find?_eq_some hs)
  have h2 := List.find?_some hs
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨h1, by simpa using h2⟩

omit [Letters σ] in
theorem findLoop_exists (D : PrefixDFA σ) (orb : Nat → D.State) :
    ∃ s t, D.findLoop orb D.states.length = some (s, t) := by
  cases h : D.findLoop orb D.states.length with
  | some p => exact ⟨p.1, p.2, rfl⟩
  | none =>
    exfalso
    have hne : ∀ s t, s < t → t < D.states.length + 1 → orb s ≠ orb t := by
      intro s t hst ht he
      have h1 := List.findSome?_eq_none_iff.1 h t (List.mem_range.2 ht)
      have h2 := List.find?_eq_none.1 (Option.map_eq_none_iff.1 h1) s (List.mem_range.2 hst)
      exact h2 (by simpa using he)
    have hnd : ((List.range (D.states.length + 1)).map orb).Nodup := by
      refine List.pairwise_map.2 (List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range)
      exact fun _ hb hab => hne _ _ hab (List.mem_range.1 hb)
    have := hnd.length_le_of_subset (l₂ := D.states) fun q _ => D.complete q
    simp only [List.length_map, List.length_range] at this
    omega

/-- A lasso accepted from a live state. -/
def lassoFrom (D : PrefixDFA σ) (q : D.State) : Option (Lasso σ) :=
  let L := D.live
  match D.next L q with
  | none => none
  | some d =>
    let orb := D.orbit L d q
    let letter := fun n => (D.next L (orb n)).getD d
    match D.findLoop orb D.states.length with
    | none => none
    | some (s, t) =>
      if h : s < t then
        some ⟨(List.range s).map letter, (List.range (t - s)).map fun n => letter (s + n), by
          intro e
          have := congrArg List.length e
          simp only [List.length_map, List.length_range, List.length_nil] at this
          omega⟩
      else none

theorem lassoFrom_spec {D : PrefixDFA σ} {q : D.State} (hq : q ∈ D.live) :
    ∃ l, D.lassoFrom q = some l ∧ D.From q l.trace := by
  have hk : D.keepLive D.live q = true := live_fixed hq
  simp only [keepLive, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hk
  obtain ⟨_, a, ha, hs⟩ := hk
  cases hn : D.next D.live q with
  | none => exact absurd hs (by simpa using List.find?_eq_none.1 hn a ha)
  | some d =>
    obtain ⟨s, t, hst⟩ := D.findLoop_exists (D.orbit D.live d q)
    obtain ⟨hlt, he⟩ := findLoop_some hst
    refine ⟨_, by simp only [lassoFrom, hn, hst, hlt, dite_true]; rfl, from_of_orbit hq d fun n => ?_⟩
    have shift : ∀ k, D.orbit D.live d q (t + k) = D.orbit D.live d q (s + k) := by
      intro k
      induction k with
      | zero => exact he.symm
      | succ k ih =>
        show D.orbit D.live d q (t + k + 1) = D.orbit D.live d q (s + k + 1)
        simp only [orbit, ih]
    have wrap : ∀ k, D.orbit D.live d q (s + k) = D.orbit D.live d q (s + k % (t - s)) := by
      intro k
      induction k using Nat.strongRecOn with
      | _ k ih =>
        by_cases hk : k < t - s
        · rw [Nat.mod_eq_of_lt hk]
        · have e1 : s + k = t + (k - (t - s)) := by omega
          rw [e1, shift, ih _ (by omega), Nat.mod_eq_sub_mod (by omega : k ≥ t - s)]
    by_cases hns : n < s
    · simp [Lasso.trace, hns]
    · have e : n = s + (n - s) := by omega
      simp only [Lasso.trace, List.length_map, List.length_range, hns, dite_false, List.getElem_map,
        List.getElem_range]
      rw [← wrap, ← e]

end PrefixDFA

/-! ### Deciding the premises -/

section Decide
variable {σ : Type u} [Letters σ] {k : Nat}

open PrefixDFA

/-- A lasso of `D` that starts with `u`, when `u` extends to a trace of `D`. -/
def extend (D : PrefixDFA σ) (u : List σ) : Option (Lasso σ) :=
  (D.lassoFrom (D.runWord D.init u)).map (Lasso.after u)

theorem extend_spec {D : PrefixDFA σ} {u : List σ}
    (h : ∀ w, StartsWith w u → UpTo D.toProperty u.length w) (hne : ∃ w : Nat → σ, StartsWith w u) :
    ∃ l, extend D u = some l ∧ StartsWith l.trace u ∧ D.toProperty l.trace := by
  obtain ⟨w, hw⟩ := hne
  obtain ⟨v, hv, ha⟩ := h w hw
  have hvu : StartsWith v u := fun m hm => (hw m hm).trans (congrArg some (ha m hm).symm)
  have hrun : ∀ x, StartsWith x u → D.runFrom D.init x u.length = D.runWord D.init u := fun x hx =>
    (D.runWord_eq D.init u hx).symm
  have hlive : D.runWord D.init u ∈ D.live := by
    refine mem_live_iff.2 ⟨fun m => v (u.length + m), fun n => ?_⟩
    rw [← hrun v hvu, ← D.runFrom_add]
    exact hv _
  obtain ⟨l, hl, hacc⟩ := lassoFrom_spec hlive
  refine ⟨l.after u, by simp [extend, hl], Lasso.after_startsWith u l, fun n => ?_⟩
  by_cases hn : n ≤ u.length
  · have : Agree n (l.after u).trace v := fun m hm => by
      have h1 := Lasso.after_startsWith u l m (by omega)
      exact Option.some.inj (h1.symm.trans (hvu m (by omega)))
    rw [D.runFrom_congr D.init this]
    exact hv n
  · have e : n = u.length + (n - u.length) := by omega
    rw [e, D.runFrom_add, hrun _ (Lasso.after_startsWith u l)]
    have : (fun m => (l.after u).trace (u.length + m)) = l.trace := funext (Lasso.after_trace u l)
    rw [this]
    exact hacc _

/-- The automata of the components other than `i`. -/
def others (G : Fin k → PrefixDFA σ) (i : Fin k) : List (PrefixDFA σ) :=
  ((List.finRange k).filter fun j => decide (j ≠ i)).map G

omit [Letters σ] in
theorem mem_others {G : Fin k → PrefixDFA σ} {i : Fin k} {P : PrefixDFA σ → Prop} :
    (∀ D, D ∈ others G i → P D) ↔ ∀ j, j ≠ i → P (G j) := by
  simp only [others, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  exact ⟨fun h j hj => h _ ⟨j, hj, rfl⟩, fun h D ⟨j, hj, e⟩ => e ▸ h j hj⟩

/-- **Decide the premise on traces.** `none` when it holds; otherwise a component and a lasso that
is in all other promises and not in the assumption. -/
def decidePremise (A G : Fin k → PrefixDFA σ) : Option (Fin k × Lasso σ) :=
  (List.finRange k).findSome? fun i =>
    let D := interAll (others G i)
    (D.cut.compare (A i).cut).bind fun u => (extend D u).map fun l => (i, l)

omit [Letters σ] in
theorem others_toProperty {G : Fin k → PrefixDFA σ} {i : Fin k} {w : Nat → σ} :
    (interAll (others G i)).toProperty w ↔ ∀ j, j ≠ i → (G j).toProperty w :=
  (interAll_toProperty _ w).trans (mem_others (P := fun D => D.toProperty w))

omit [Letters σ] in
theorem startsWith_getD (u : List σ) (a : σ) : StartsWith (fun m => u.getD m a) u := by
  intro m hm
  show u[m]? = some (u.getD m a)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]
  rfl

/-- A word after which a cut automaton accepts begins some trace. -/
theorem startsWith_of_compare {D Y : PrefixDFA σ} {u : List σ} (h : D.cut.compare Y = some u) :
    ∃ w : Nat → σ, StartsWith w u := by
  cases u with
  | nil =>
    have := findWord_some h
    have h1 : D.cut.ok D.cut.init = true := by
      have h' : (D.cut.ok D.cut.init && !Y.ok Y.init) = true := this
      simp only [Bool.and_eq_true] at h'
      exact h'.1
    by_cases hi : D.init ∈ D.live
    · obtain ⟨w, _⟩ := mem_live_iff.1 hi
      exact ⟨w, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
    · have : D.cut.init = none := by
        show (if D.init ∈ D.live then some D.init else none) = none
        simp [hi]
      rw [this] at h1
      exact absurd h1 Bool.false_ne_true
  | cons a u => exact ⟨_, startsWith_getD (a :: u) a⟩

theorem decidePremise_some {A G : Fin k → PrefixDFA σ} {i : Fin k} {l : Lasso σ}
    (h : decidePremise A G = some (i, l)) :
    (∀ j, j ≠ i → (G j).toProperty l.trace) ∧ ¬ (A i).toProperty l.trace := by
  obtain ⟨i', _, h'⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨u, hu, h'⟩ := Option.bind_eq_some_iff.1 h'
  obtain ⟨l', hl, he⟩ := Option.map_eq_some_iff.1 h'
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨l'', hl', hs, hacc⟩ := extend_spec (D := interAll (others G i')) (u := u)
    (fun w hw => (cut_ok_iff _ w _).1 (compare_some hu hw).1) (startsWith_of_compare hu)
  have : l'' = l' := Option.some.inj (hl'.symm.trans hl)
  subst this
  refine ⟨others_toProperty.1 hacc, fun hA => (compare_some hu hs).2 ?_⟩
  exact (cut_ok_iff _ _ _).2 (upTo_of_mem hA _)

theorem decidePremise_none_iff {A G : Fin k → PrefixDFA σ} :
    decidePremise A G = none ↔ Premise (fun i => (A i).toProperty) (fun i => (G i).toProperty) := by
  constructor
  · intro h i w hw
    have h' := List.findSome?_eq_none_iff.1 h i (List.mem_finRange i)
    have hc : (interAll (others G i)).cut.compare (A i).cut = none := by
      cases hu : (interAll (others G i)).cut.compare (A i).cut with
      | none => rfl
      | some u =>
        obtain ⟨l, hl, _⟩ := extend_spec (D := interAll (others G i)) (u := u)
          (fun w hw => (cut_ok_iff _ w _).1 (compare_some hu hw).1) (startsWith_of_compare hu)
        simp only [hu, Option.bind_some, hl, Option.map_some] at h'
        exact (Option.some_ne_none _ h').elim
    refine (A i).toProperty_isSafety w fun n => (cut_ok_iff _ w n).1 (compare_none hc w n ?_)
    exact (cut_ok_iff _ w n).2 (upTo_of_mem (others_toProperty.2 hw) n)
  · intro h
    cases hd : decidePremise A G with
    | none => rfl
    | some p => exact absurd (h p.1 _ (decidePremise_some hd).1) (decidePremise_some hd).2

/-- **`decidePremise` is correct on both sides**, and the returned trace is periodic after its
stem. -/
theorem decidePremise_spec (A G : Fin k → PrefixDFA σ) :
    (decidePremise A G = none ↔
      Premise (fun i => (A i).toProperty) (fun i => (G i).toProperty)) ∧
    ∀ i l, decidePremise A G = some (i, l) →
      (∀ j, j ≠ i → (G j).toProperty l.trace) ∧ ¬ (A i).toProperty l.trace ∧
        ∀ n, l.stem.length ≤ n → l.trace (n + l.loop.length) = l.trace n :=
  ⟨decidePremise_none_iff, fun _ l h =>
    ⟨(decidePremise_some h).1, (decidePremise_some h).2, l.trace_periodic⟩⟩

/-- **Decide the premise on prefixes.** On failure: a component and a word that extends to a trace of
each other promise but not to a trace of the assumption. -/
def decidePrefixPremise (A G : Fin k → PrefixDFA σ) : Option (Fin k × List σ) :=
  (List.finRange k).findSome? fun i =>
    ((interAll ((others G i).map cut)).compare (A i).cut).map fun u => (i, u)

theorem others_cut_ok {G : Fin k → PrefixDFA σ} {i : Fin k} {w : Nat → σ} {n : Nat} :
    (interAll ((others G i).map cut)).ok ((interAll ((others G i).map cut)).run w n) = true ↔
      ∀ j, j ≠ i → UpTo (G j).toProperty n w := by
  rw [interAll_ok]
  refine Iff.trans ⟨fun h D hD => ?_, fun h D hD => ?_⟩
    (mem_others (P := fun D => UpTo D.toProperty n w))
  · exact (cut_ok_iff D w n).1 (h _ (List.mem_map.2 ⟨D, hD, rfl⟩))
  · obtain ⟨E, hE, rfl⟩ := List.mem_map.1 hD
    exact (cut_ok_iff E w n).2 (h E hE)

theorem decidePrefixPremise_spec [Nonempty σ] (A G : Fin k → PrefixDFA σ) :
    (decidePrefixPremise A G = none ↔
      PrefixPremise (fun i => (A i).toProperty) (fun i => (G i).toProperty)) ∧
    ∀ i u, decidePrefixPremise A G = some (i, u) → ∀ w, StartsWith w u →
      (∀ j, j ≠ i → UpTo (G j).toProperty u.length w) ∧ ¬ UpTo (A i).toProperty u.length w := by
  have hsome : ∀ i u, decidePrefixPremise A G = some (i, u) → ∀ w, StartsWith w u →
      (∀ j, j ≠ i → UpTo (G j).toProperty u.length w) ∧ ¬ UpTo (A i).toProperty u.length w := by
    intro i u h w hw
    obtain ⟨i', _, h'⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨u', hu, he⟩ := Option.map_eq_some_iff.1 h'
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have := compare_some hu hw
    exact ⟨others_cut_ok.1 this.1, fun hA => this.2 ((cut_ok_iff _ _ _).2 hA)⟩
  refine ⟨⟨fun h i n w hw => ?_, fun h => ?_⟩, hsome⟩
  · have h' := List.findSome?_eq_none_iff.1 h i (List.mem_finRange i)
    exact (cut_ok_iff _ w n).1 (compare_none (Option.map_eq_none_iff.1 h') w n (others_cut_ok.2 hw))
  · cases hd : decidePrefixPremise A G with
    | none => rfl
    | some p =>
      obtain ⟨a⟩ := ‹Nonempty σ›
      have := hsome p.1 p.2 hd _ (startsWith_getD p.2 a)
      exact absurd (h p.1 _ _ this.1) this.2

/-- **Decide honesty** of a component given by an automaton. On failure: a lasso of the component
and a time `n` up to which the assumption holds, while the promise fails up to `n + 1`. -/
def decideHonest (A G M : PrefixDFA σ) : Option (Nat × Lasso σ) :=
  ((M.cut.inter A.cut.late).compare G.cut).bind fun u =>
    (extend M u).map fun l => (u.length - 1, l)

theorem honest_ok_iff {A M : PrefixDFA σ} {w : Nat → σ} {n : Nat} :
    (M.cut.inter A.cut.late).ok ((M.cut.inter A.cut.late).run w n) = true ↔
      ∃ m, n = m + 1 ∧ UpTo M.toProperty (m + 1) w ∧ UpTo A.toProperty m w := by
  rw [inter_run]
  show (M.cut.ok (M.cut.run w n) && A.cut.late.ok (A.cut.late.run w n)) = true ↔ _
  rw [Bool.and_eq_true, cut_ok_iff]
  cases n with
  | zero => exact ⟨fun h => absurd h.2 Bool.false_ne_true, fun ⟨m, h, _⟩ => by omega⟩
  | succ n =>
    rw [(late_run A.cut w n).2, cut_ok_iff]
    refine ⟨fun h => ⟨n, rfl, h⟩, fun ⟨m, h, h'⟩ => ?_⟩
    have : m = n := by omega
    exact this ▸ h'

theorem decideHonest_spec (A G M : PrefixDFA σ) :
    (decideHonest A G M = none ↔ Honest A.toProperty G.toProperty M.toProperty) ∧
    ∀ n l, decideHonest A G M = some (n, l) → M.toProperty l.trace ∧
      UpTo A.toProperty n l.trace ∧ ¬ UpTo G.toProperty (n + 1) l.trace := by
  have hne : ∀ u, (M.cut.inter A.cut.late).compare G.cut = some u →
      ∃ l, extend M u = some l ∧ M.toProperty l.trace ∧
        UpTo A.toProperty (u.length - 1) l.trace ∧
        ¬ UpTo G.toProperty (u.length - 1 + 1) l.trace := by
    intro u hu
    have hu0 : ∃ w : Nat → σ, StartsWith w u := by
      cases u with
      | nil =>
        have h0 := findWord_some hu
        have h1 : ((M.cut.ok M.cut.init && false) && !G.cut.ok G.cut.init) = true := h0
        simp at h1
      | cons a u => exact ⟨_, startsWith_getD (a :: u) a⟩
    have hall : ∀ w, StartsWith w u → ∃ m, u.length = m + 1 ∧ UpTo M.toProperty (m + 1) w ∧
        UpTo A.toProperty m w := fun w hw => honest_ok_iff.1 (compare_some hu hw).1
    obtain ⟨l, hl, hs, hacc⟩ := extend_spec (D := M) (u := u)
      (fun w hw => let ⟨m, e, h, _⟩ := hall w hw; e ▸ h) hu0
    obtain ⟨m, e, _, hA⟩ := hall _ hs
    have e' : u.length - 1 = m := by omega
    refine ⟨l, hl, hacc, e' ▸ hA, fun hG => (compare_some hu hs).2 ((cut_ok_iff _ _ _).2 ?_)⟩
    rw [e', ← e] at hG
    exact hG
  have hsome : ∀ n l, decideHonest A G M = some (n, l) → M.toProperty l.trace ∧
      UpTo A.toProperty n l.trace ∧ ¬ UpTo G.toProperty (n + 1) l.trace := by
    intro n l h
    obtain ⟨u, hu, h'⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨l', hl, he⟩ := Option.map_eq_some_iff.1 h'
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨l'', hl', h⟩ := hne u hu
    have : l'' = l' := Option.some.inj (hl'.symm.trans hl)
    exact this ▸ h
  refine ⟨⟨fun h w hw n hA => ?_, fun h => ?_⟩, hsome⟩
  · have hc : (M.cut.inter A.cut.late).compare G.cut = none := by
      cases hu : (M.cut.inter A.cut.late).compare G.cut with
      | none => rfl
      | some u =>
        obtain ⟨l, hl, _⟩ := hne u hu
        simp only [decideHonest, hu, Option.bind_some, hl, Option.map_some] at h
        exact (Option.some_ne_none _ h).elim
    exact (cut_ok_iff _ w _).1 (compare_none hc w (n + 1)
      (honest_ok_iff.2 ⟨n, rfl, upTo_of_mem hw _, hA⟩))
  · cases hd : decideHonest A G M with
    | none => rfl
    | some p =>
      have := hsome p.1 p.2 hd
      exact absurd (h _ this.1 _ this.2.1) this.2.2

/-- All premises of `circular_rule` at once. -/
def checkRule (A G M : Fin k → PrefixDFA σ) : Bool :=
  (List.finRange k).all (fun i => decide ((G i).init ∈ (G i).live)) &&
    (decidePrefixPremise A G).isNone &&
    (List.finRange k).all fun i => (decideHonest (A i) (G i) (M i)).isNone

theorem checkRule_iff [Nonempty σ] (A G M : Fin k → PrefixDFA σ) :
    checkRule A G M = true ↔ (∀ i, RuleClass (G i).toProperty) ∧
      PrefixPremise (fun i => (A i).toProperty) (fun i => (G i).toProperty) ∧
      ∀ i, Honest (A i).toProperty (G i).toProperty (M i).toProperty := by
  simp only [checkRule, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq, Option.isNone_iff_eq_none, (decidePrefixPremise_spec A G).1,
    (decideHonest_spec _ _ _).1, mem_live_iff]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨fun i => ⟨h1 i, toProperty_isSafety _⟩, h2, h3⟩,
    fun ⟨h1, h2, h3⟩ => ⟨⟨fun i => (h1 i).1, h2⟩, h3⟩⟩

/-- A run of `checkRule` that returns `true` gives the conclusion for all traces. -/
theorem conclusion_of_checkRule [Nonempty σ] {A G M : Fin k → PrefixDFA σ}
    (h : checkRule A G M = true) :
    Conclusion (fun i => (G i).toProperty) (fun i => (M i).toProperty) :=
  let ⟨h1, h2, h3⟩ := (checkRule_iff A G M).1 h
  circular_rule h1 h2 h3

end Decide

/-! ### Runs checked by the kernel -/

section Examples

/-- "The letter always satisfies `p`", with two states. -/
def always {σ : Type u} (p : σ → Bool) : PrefixDFA σ where
  State := Bool
  dec := inferInstance
  states := [true, false]
  complete := fun q => by cases q <;> simp
  init := true
  step := fun q a => q && p a
  ok := fun q => q

/-- A component that raises its own signal only if the other signal was up one step before. The
state is the last value of the other signal; before the first letter it counts as down. -/
def follow (mine other : Bool × Bool → Bool) : PrefixDFA (Bool × Bool) where
  State := Option Bool
  dec := inferInstance
  states := [none, some false, some true]
  complete := fun q => by rcases q with _ | _ | _ <;> simp
  init := some false
  step := fun q a => q.bind fun b => if mine a && !b then none else some (other a)
  ok := Option.isSome

/-- Two components in a loop: each promises to keep its signal down and assumes the same of the
other. -/
def lowG (i : Fin 2) : PrefixDFA (Bool × Bool) := always fun a => if i = 0 then !a.1 else !a.2

def lowA (i : Fin 2) : PrefixDFA (Bool × Bool) := always fun a => if i = 0 then !a.2 else !a.1

def lowM (i : Fin 2) : PrefixDFA (Bool × Bool) :=
  if i = 0 then follow Prod.fst Prod.snd else follow Prod.snd Prod.fst

theorem low_loop_checks : checkRule lowA lowG lowM = true := by decide +kernel

/-- Both signals stay down for ever, by the circular rule. -/
theorem low_loop_conclusion :
    Conclusion (fun i => (lowG i).toProperty) (fun i => (lowM i).toProperty) :=
  conclusion_of_checkRule low_loop_checks

/-- The three promises `0^ω`, `0^ω`, `1^ω`, with the least assumptions the premise on traces allows:
the premise on traces holds, the premise on prefixes fails already at the empty word. -/
def splitG (i : Fin 3) : PrefixDFA Bool := always fun a => a == decide (i = 2)

def splitA (i : Fin 3) : PrefixDFA Bool :=
  if i = 2 then always fun a => !a else always fun _ => false

theorem split_premise : (decidePremise splitA splitG).isNone = true := by decide +kernel

theorem split_prefix_premise : decidePrefixPremise splitA splitG = some (0, []) := by decide +kernel

/-- `1 0 1 0 ...`: the first component of the state says that no letter was wrong so far. -/
def alternate : PrefixDFA Bool where
  State := Bool × Bool
  dec := inferInstance
  states := [(true, true), (true, false), (false, true), (false, false)]
  complete := by rintro ⟨_ | _, _ | _⟩ <;> simp
  init := (true, true)
  step := fun s a => (s.1 && (a == s.2), !s.2)
  ok := fun s => s.1

/-- The other component promises `1 0 1 0 ...`, this one assumes `1 1 1 1 ...`: the premise fails for
component `0`, and the lasso with stem `1 0` and loop `1 0` is returned. -/
theorem alternate_premise_fails :
    (decidePremise (fun i : Fin 2 => if i = 0 then always id else always fun _ => true)
      (fun _ => alternate)).map (fun p => (p.1, p.2.stem, p.2.loop)) =
      some (0, [true, false], [true, false]) := by decide +kernel

/-- The component `1 0 1 0 ...` is not honest for the assumption `1 0 1 0 ...` and the promise
`1 1 1 1 ...`: the assumption holds up to `1`, the promise fails up to `2`. -/
theorem alternate_not_honest :
    (decideHonest alternate (always id) alternate).map (fun p => (p.1, p.2.stem, p.2.loop)) =
      some (1, [true, false], [true, false]) := by decide +kernel

end Examples

end Automata

end CircularContracts

open CircularContracts

#print axioms circular_rule
#print axioms circular_rule_two
#print axioms premise_rule_breaks_three
#print axioms sound_for_iff
#print axioms sound_for_iff_jointlySafe
#print axioms ruleSoundPrefix_iff
#print axioms ruleSound_iff
#print axioms ruleSound_two_iff
#print axioms ruleClass_maximal
#print axioms prefix_class_sound_iff
#print axioms nonsafety_breaks_anywhere
#print axioms trace_class_sound_iff
#print axioms no_largest_trace_class
#print axioms ruleSound_each_false
#print axioms ruleSoundPrefix_of_each
#print axioms eventual_promise_breaks
#print axioms no_delay_breaks
#print axioms conclusion_k_zero
#print axioms honest_A_empty
#print axioms honest_G_univ
#print axioms conclusion_M_empty
#print axioms conclusion_unit_alphabet
#print axioms rule_complete_iff
#print axioms rule_complete_false
#print axioms assumptions_add_nothing
#print axioms shared_complete_iff
#print axioms shared_complete
#print axioms shared_complete_any_goal
#print axioms shared_complete_false
#print axioms shared_complete_false_infinite
#print axioms circular_rule_wf
#print axioms orderRuleSound_iff
#print axioms circular_rule_wf_needed
#print axioms loss_bound
#print axioms loss_bound_attained
#print axioms decidePremise_spec
#print axioms decidePrefixPremise_spec
#print axioms decideHonest_spec
#print axioms checkRule_iff
#print axioms conclusion_of_checkRule
