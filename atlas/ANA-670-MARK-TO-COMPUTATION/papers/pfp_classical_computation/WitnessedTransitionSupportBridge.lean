import Init
import ClassicalComputationDefinitive
import WitnessedInternalTransition

/-!
# WitnessedTransitionSupportBridge.lean
AuthorityEffect: None.

Composes `ZjhcWitnessedTransition` with the existing downstream support theorem
`ZjhcClassicalComputation.pushforward_comm_monoid_support_iff_zero_sum_free`
without modifying `ClassicalComputationDefinitive.lean`.
-/

set_option autoImplicit false

namespace ZjhcWitnessedTransitionBridge

open ZjhcClassicalComputation
open ZjhcWitnessedTransition

/-- Symmetry-orbit carrier of the two equal-configured initial twins `[false, false]` and `[true, true]`. -/
def equalFiberBool : List (UnorderedPair Bool) :=
  [boolBefore0, boolBefore1]

/-- Typed specialization of `makeDiffStep boolU0` onto `UnorderedPair Bool`. -/
def boolStep : UnorderedPair Bool → UnorderedPair Bool :=
  makeDiffStep boolU0

/-- Under a zero-sum-free weight monoid (`natAddMonoid`), pushing uniform swap-invariant weights
along `relReadout` commutes with Boolean support across both pre-step (`equal`) and post-step
(`different`) configurations. -/
theorem equalFiber_nat_pushforward_preserves_before_after_witness :
    ∃ supp : Nat → Bool,
      (∀ m, supp m = false ↔ m = 0) ∧
      (supp (pushforward natAddMonoid equalFiberBool relReadout (fun _ => 1) RelState.equal) =
        pushforward boolOrMonoid equalFiberBool relReadout (fun _ => supp 1) RelState.equal) ∧
      (supp (pushforward natAddMonoid
          (equalFiberBool.map boolStep) relReadout (fun _ => 1) RelState.different) =
        pushforward boolOrMonoid
          (equalFiberBool.map boolStep) relReadout (fun _ => supp 1) RelState.different) ∧
      pushforward natAddMonoid equalFiberBool relReadout (fun _ => 1) RelState.equal = 2 ∧
      pushforward natAddMonoid equalFiberBool relReadout (fun _ => 1) RelState.different = 0 ∧
      pushforward natAddMonoid (equalFiberBool.map boolStep) relReadout (fun _ => 1) RelState.equal = 0 ∧
      pushforward natAddMonoid (equalFiberBool.map boolStep) relReadout (fun _ => 1) RelState.different = 2 := by
  obtain ⟨supp, hfalse, hpf⟩ :=
    (pushforward_comm_monoid_support_iff_zero_sum_free natAddMonoid).mpr nat_add_zero_sum_free
  refine ⟨supp, hfalse, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · exact hpf equalFiberBool relReadout (fun _ => 1) RelState.equal
  · exact hpf (equalFiberBool.map boolStep) relReadout (fun _ => 1) RelState.different

private def pairAntiWeight (p : Bool × Bool) : Int :=
  match p.1, p.2 with
  | false, false => 1
  | true, true => -1
  | _, _ => 0

/-- Antisymmetric nonzero weight (`+1` on `[false, false]`, `-1` on `[true, true]`, `0` on mixed). -/
def antiWeight : UnorderedPair Bool → Int :=
  Quot.lift pairAntiWeight (by
    intro ⟨a, b⟩ ⟨c, d⟩ h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only at h1 h2; subst h1; subst h2; rfl
    · simp only at h1 h2; subst h1; subst h2
      cases a <;> cases b <;> rfl)

/-- Under a cancellative monoid (`intAddMonoid`), nonzero antisymmetric weights over the two
exchange twins cancel to `0` under `relReadout` pushforward, erasing pre-step support. -/
theorem equalFiber_int_antisymmetric_cancels_prestate :
    (∀ c ∈ equalFiberBool, antiWeight c ≠ 0) ∧
    pushforward intAddMonoid equalFiberBool relReadout antiWeight RelState.equal = 0 := by
  constructor
  · intro c hc
    simp only [equalFiberBool, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> decide
  · rfl

#print axioms equalFiber_nat_pushforward_preserves_before_after_witness
#print axioms equalFiber_int_antisymmetric_cancels_prestate

/-! ## 2. Gauge-Quotient Check on `1212 → 2121` (`applySwap`, `invCount`, `WordRevSwap`) -/

/-- Exchange of the two alphabet symbols `1 ↔ 2`. -/
def symSwap : Sym → Sym
  | Sym.one => Sym.two
  | Sym.two => Sym.one

/-- Pointwise symbol exchange `σ(w)` on words over `{1, 2}`. -/
def wordSymSwap (w : List Sym) : List Sym :=
  w.map symSwap

/-- Spatially reversed symbol exchange `τ(w) = rev(σ(w))`, which preserves the fixed rule `12 → 21`. -/
def wordRevSwap (w : List Sym) : List Sym :=
  (wordSymSwap w).reverse

private def countOnes : List Sym → Nat
  | [] => 0
  | Sym.one :: rest => countOnes rest + 1
  | Sym.two :: rest => countOnes rest

private theorem wordSymSwap_append (u v : List Sym) :
    wordSymSwap (u ++ v) = wordSymSwap u ++ wordSymSwap v :=
  List.map_append

private theorem wordRevSwap_cons (x : Sym) (xs : List Sym) :
    wordRevSwap (x :: xs) = wordRevSwap xs ++ [symSwap x] := by
  unfold wordRevSwap wordSymSwap
  simp [List.reverse_cons]

private theorem countTwos_append_singleton (w : List Sym) (x : Sym) :
    countTwos (w ++ [x]) = countTwos w + (match x with | Sym.one => 0 | Sym.two => 1) := by
  induction w with
  | nil => cases x <;> rfl
  | cons y ys ih => cases y <;> cases x <;> simp [countTwos, ih] <;> omega

private theorem countOnes_append_singleton (w : List Sym) (x : Sym) :
    countOnes (w ++ [x]) = countOnes w + (match x with | Sym.one => 1 | Sym.two => 0) := by
  induction w with
  | nil => cases x <;> rfl
  | cons y ys ih => cases y <;> cases x <;> simp [countOnes, ih] <;> omega

theorem countOnes_wordRevSwap (w : List Sym) :
    countOnes (wordRevSwap w) = countTwos w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rw [wordRevSwap_cons, countOnes_append_singleton, ih]
    cases x <;> simp [symSwap, countTwos]

private theorem invCount_append_singleton (w : List Sym) (x : Sym) :
    invCount (w ++ [x]) = invCount w + (match x with | Sym.one => 0 | Sym.two => countOnes w) := by
  induction w with
  | nil => cases x <;> rfl
  | cons y ys ih =>
    cases y with
    | one =>
      simp only [List.cons_append, invCount, countOnes]
      rw [countTwos_append_singleton, ih]
      cases x <;> simp <;> omega
    | two =>
      simp only [List.cons_append, invCount, countOnes]
      rw [ih]

/-- Bare symbol exchange sends `1212` to `2121`. -/
theorem wordSymSwap_1212_eq_2121 :
    wordSymSwap [Sym.one, Sym.two, Sym.one, Sym.two] = [Sym.two, Sym.one, Sym.two, Sym.one] :=
  rfl

/-- Any observable on bare words invariant under bare symbol exchange `σ` gives the same reading on
`1212` and `2121`. -/
theorem wordSymSwap_invariant_cannot_separate_1212_2121 {O : Type} (R : List Sym → O)
    (hinv : ∀ w, R (wordSymSwap w) = R w) :
    R [Sym.one, Sym.two, Sym.one, Sym.two] = R [Sym.two, Sym.one, Sym.two, Sym.one] :=
  (hinv [Sym.one, Sym.two, Sym.one, Sym.two]).symm

/-- Reversed symbol exchange `τ(w) = rev(σ(w))` leaves `invCount` strictly invariant for all words. -/
theorem invCount_wordRevSwap (w : List Sym) :
    invCount (wordRevSwap w) = invCount w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rw [wordRevSwap_cons, invCount_append_singleton, ih, countOnes_wordRevSwap]
    cases x <;> simp [symSwap, invCount] <;> omega

/-- Concrete `1212 → 2121` diamond witness showing `τ = rev ∘ σ` fixes endpoints, exchanges
intermediate paths (`2112 ↔ 1221`), preserves `applySwap` moves (`0 ↔ 2`), and lets the
`τ`-invariant internal observable `invCount` distinguish source (`3`) from result (`1`). -/
theorem diamond_1212_revSwap_witness :
    wordRevSwap [Sym.one, Sym.two, Sym.one, Sym.two] = [Sym.one, Sym.two, Sym.one, Sym.two] ∧
    wordRevSwap [Sym.two, Sym.one, Sym.two, Sym.one] = [Sym.two, Sym.one, Sym.two, Sym.one] ∧
    wordRevSwap [Sym.two, Sym.one, Sym.one, Sym.two] = [Sym.one, Sym.two, Sym.two, Sym.one] ∧
    applySwap [Sym.one, Sym.two, Sym.one, Sym.two] 0 = some [Sym.two, Sym.one, Sym.one, Sym.two] ∧
    applySwap (wordRevSwap [Sym.one, Sym.two, Sym.one, Sym.two]) 2 =
      some (wordRevSwap [Sym.two, Sym.one, Sym.one, Sym.two]) ∧
    invCount [Sym.one, Sym.two, Sym.one, Sym.two] = 3 ∧
    invCount [Sym.two, Sym.one, Sym.two, Sym.one] = 1 ∧
    invCount [Sym.one, Sym.two, Sym.one, Sym.two] ≠ invCount [Sym.two, Sym.one, Sym.two, Sym.one] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩

#print axioms countOnes_wordRevSwap
#print axioms wordSymSwap_1212_eq_2121
#print axioms wordSymSwap_invariant_cannot_separate_1212_2121
#print axioms invCount_wordRevSwap
#print axioms diamond_1212_revSwap_witness

end ZjhcWitnessedTransitionBridge
