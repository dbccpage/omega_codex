import FiniteToContinuum.DyadicDualThreads
import Aleph.«0.0.0.0.1.Relation»

/-!
# Aleph.«1.2.0.0.17.DyadicThreadTopologyPrices»

Absorbed from `fm/lean/AnomalonCosmos/loose_files/DyadicThreadTopologyPrices.lean`.
Declarations keep their source statements and namespaces.
Terms are the hypotheses of each declaration.
The reading address `1.2.0.0.17.DyadicThreadTopologyPrices` is a filing address.
-/


/-!
# DyadicThreadTopologyPrices: Dyadic thread subgroup selection and discrete retopologization prices (DER-14703)

Layer: formal abelian-group and modular-character separations on the dyadic dual tower (`R5`).
Nothing here constructs the topological circle `U(1)` over `ℝ` or claims physical phase continuum
dynamics.

Context (`R5`, Stage 7 Problem 4, retiring both `dyadic_integer_thread_selection_terms` and
`integer_thread_discrete_topology_terms` on `OWE-47` as `NEEDED DER-14703`):
1. **Part (a1) — Subgroup selection (`dyadic_integer_thread_selection_terms`):**
   - Compatible character threads `Thread` (`DER-177`) form an abelian group under levelwise
     modular operations `zeroThread`, `addThread`, and `negThread` (`addThread_assoc`,
     `addThread_comm`, `zeroThread_add`, `add_negThread`).
   - `intThread : Int → Thread` is an injective group homomorphism (`intThread_zero`,
     `intThread_add`, `intThread_neg`, `intThread_injective`), so `IsIntegerThread` is a subgroup
     closed under `0`, `+`, and `-`.
   - Yet `¬ IsIntegerThread thirdThread` (`not_isIntegerThread_thirdThread`), while on every
     finite prefix `0 .. N` an integer thread agrees identically with `thirdThread`
     (`thirdThread_prefix_indistinguishable`), pricing `(a1)` integer-thread selection as
     `NEEDED DER-14703`.
2. **Part (a2) — Discrete retopologization (`integer_thread_discrete_topology_terms`):**
   - On modular additive characters `ModChar M := { χ : Int → Fin M // 0 < M ∧ hom }`, define
     2-adic continuity `TwoAdicContinuous χ` (vanishing on some neighbourhood `2^n Z` of `0` in the
     inherited 2-adic topology on `Z`) versus `DiscreteContinuous χ` (vanishing on `{0}`, satisfied
     by every `χ : ModChar M`).
   - Every dyadic character `χ : ModChar (2 ^ k)` IS `TwoAdicContinuous`
     (`dyadicModChar_twoAdicContinuous`, with explicit generator `dyadicGenerator k`), whereas
     every `TwoAdicContinuous` character in `ModChar 3` is identically `0`
     (`twoAdicContinuous_mod3_trivial`).
   - Meanwhile `mod3Generator : ModChar 3` (`m ↦ m mod 3`) is a nontrivial discrete character
     (`(mod3Generator.val 1).val = 1 ≠ 0`) that fails `TwoAdicContinuous`
     (`not_twoAdicContinuous_mod3Generator`), showing that `(a1)` selection with its inherited
     2-adic topology still excludes all non-dyadic characters, so `(a2)` discrete retopologization
     is separately priced as `NEEDED DER-14703`.

Terms used: `S0_lean_core_host`, `dyadic_integer_thread_selection_terms` (`OWE-47`),
`integer_thread_discrete_topology_terms` (`OWE-47`).
-/

set_option autoImplicit false

namespace WitnessedDifference.DyadicThreadTopologyPrices

open FiniteToContinuum.DyadicDualThreads

/-! ## 1. Part (a1): `Thread` abelian group, `intThread` embedding, and `thirdThread` witness -/

/-- Extensionality of compatible dyadic threads. -/
theorem Thread.ext {T S : Thread} (h : ∀ n : Nat, T.t n = S.t n) : T = S := by
  cases T
  cases S
  simp only [Thread.mk.injEq]
  funext n
  exact h n

/-- Zero thread `t n = 0`. -/
def zeroThread : Thread where
  t _ := 0
  lt n := Nat.two_pow_pos n
  compat _ := Nat.zero_mod _

/-- Levelwise sum `(T.t n + S.t n) % 2^n` of two threads. -/
def addThread (T S : Thread) : Thread where
  t n := (T.t n + S.t n) % 2 ^ n
  lt n := Nat.mod_lt _ (Nat.two_pow_pos n)
  compat n := by
    have hdvd : 2 ^ n ∣ 2 ^ (n + 1) := ⟨2, by rw [Nat.pow_succ]⟩
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, T.compat n, S.compat n]

/-- Levelwise negation `(2^n - T.t n) % 2^n` of a thread. -/
def negThread (T : Thread) : Thread where
  t n := (2 ^ n - T.t n) % 2 ^ n
  lt n := Nat.mod_lt _ (Nat.two_pow_pos n)
  compat n := by
    have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := two_pow_succ n
    have hlt1 : T.t (n + 1) < 2 * 2 ^ n := by rw [← h2]; exact T.lt (n + 1)
    have hlt0 : T.t n < 2 ^ n := T.lt n
    have hfib := fiber (2 ^ n) (T.t (n + 1)) hlt1
    rw [T.compat n] at hfib
    rw [h2]
    generalize 2 ^ n = P at hfib hlt0 ⊢
    rcases hfib with heq | heq
    · rw [heq]
      by_cases hz : T.t n = 0
      · simp [hz]
      · have hsub_lt : 2 * P - T.t n < 2 * P := by omega
        rw [Nat.mod_eq_of_lt hsub_lt]
        have hsplit : 2 * P - T.t n = (P - T.t n) + P := by omega
        rw [hsplit, Nat.add_mod_right]
    · rw [heq]
      have hsub : 2 * P - (T.t n + P) = P - T.t n := by omega
      have hlt2P : P - T.t n < 2 * P := by omega
      rw [hsub, Nat.mod_eq_of_lt hlt2P]

theorem addThread_assoc (A B C : Thread) :
    addThread (addThread A B) C = addThread A (addThread B C) := by
  apply Thread.ext
  intro n
  dsimp only [addThread]
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem addThread_comm (A B : Thread) : addThread A B = addThread B A := by
  apply Thread.ext
  intro n
  dsimp only [addThread]
  rw [Nat.add_comm]

theorem zeroThread_add (T : Thread) : addThread zeroThread T = T := by
  apply Thread.ext
  intro n
  dsimp only [addThread, zeroThread]
  rw [Nat.zero_add]
  exact Nat.mod_eq_of_lt (T.lt n)

theorem add_zeroThread (T : Thread) : addThread T zeroThread = T := by
  rw [addThread_comm]
  exact zeroThread_add T

theorem add_negThread (T : Thread) : addThread T (negThread T) = zeroThread := by
  apply Thread.ext
  intro n
  dsimp only [addThread, negThread, zeroThread]
  rw [Nat.add_mod_mod]
  have hlt := T.lt n
  have hsum : T.t n + (2 ^ n - T.t n) = 2 ^ n := by omega
  rw [hsum, Nat.mod_self]

theorem negThread_add (T : Thread) : addThread (negThread T) T = zeroThread := by
  rw [addThread_comm]
  exact add_negThread T

private theorem intThread_val_int (m : Int) (n : Nat) :
    (((intThread m).t n : Nat) : Int) = m % ((2 : Int) ^ n) :=
  Int.toNat_of_nonneg (integer_thread_bounds m n).1

theorem intThread_zero : intThread 0 = zeroThread := by
  apply Thread.ext
  intro n
  apply Int.ofNat.inj
  simp only [Int.ofNat_eq_natCast]
  rw [intThread_val_int, Int.zero_emod]
  rfl

theorem intThread_add (a b : Int) :
    intThread (a + b) = addThread (intThread a) (intThread b) := by
  apply Thread.ext
  intro n
  apply Int.ofNat.inj
  simp only [Int.ofNat_eq_natCast]
  rw [intThread_val_int]
  dsimp only [addThread]
  simp only [Int.natCast_emod, Int.natCast_add, Int.natCast_pow]
  rw [intThread_val_int, intThread_val_int]
  exact Int.add_emod a b ((2 : Int) ^ n)

theorem intThread_neg (a : Int) :
    intThread (-a) = negThread (intThread a) := by
  have hsum : addThread (intThread a) (intThread (-a)) = zeroThread := by
    rw [← intThread_add]
    have hz : a + -a = 0 := by omega
    rw [hz, intThread_zero]
  calc intThread (-a)
      = addThread zeroThread (intThread (-a)) := (zeroThread_add _).symm
    _ = addThread (addThread (negThread (intThread a)) (intThread a)) (intThread (-a)) := by
        rw [negThread_add]
    _ = addThread (negThread (intThread a)) (addThread (intThread a) (intThread (-a))) :=
        addThread_assoc _ _ _
    _ = addThread (negThread (intThread a)) zeroThread := by rw [hsum]
    _ = negThread (intThread a) := add_zeroThread _

/-- `intThread : Int → Thread` is injective: two integers sharing all dyadic residues are equal. -/
theorem intThread_injective {a b : Int} (h : intThread a = intThread b) : a = b := by
  have hdvd : ∀ n : Nat, ((2 : Int) ^ n) ∣ (a - b) := by
    intro n
    have hn : (intThread a).t n = (intThread b).t n := congrArg (fun T => T.t n) h
    have hint : a % ((2 : Int) ^ n) = b % ((2 : Int) ^ n) := by
      rw [← intThread_val_int a n, ← intThread_val_int b n, hn]
    apply Int.dvd_of_emod_eq_zero
    rw [Int.sub_emod, hint, Int.sub_self, Int.zero_emod]
  have hz := eq_zero_of_all_pow_dvd (a - b) hdvd
  omega

/-- Predicate selecting the integer-thread subgroup inside `Thread`. -/
def IsIntegerThread (T : Thread) : Prop :=
  ∃ m : Int, T = intThread m

theorem isIntegerThread_zero : IsIntegerThread zeroThread :=
  ⟨0, intThread_zero.symm⟩

theorem isIntegerThread_add {T S : Thread}
    (hT : IsIntegerThread T) (hS : IsIntegerThread S) :
    IsIntegerThread (addThread T S) := by
  obtain ⟨a, rfl⟩ := hT
  obtain ⟨b, rfl⟩ := hS
  exact ⟨a + b, (intThread_add a b).symm⟩

theorem isIntegerThread_neg {T : Thread}
    (hT : IsIntegerThread T) :
    IsIntegerThread (negThread T) := by
  obtain ⟨a, rfl⟩ := hT
  exact ⟨-a, (intThread_neg a).symm⟩

/-- `thirdThread` lies outside the integer-thread subgroup `IsIntegerThread`. -/
theorem not_isIntegerThread_thirdThread : ¬ IsIntegerThread thirdThread := by
  rintro ⟨m, hm⟩
  exact third_thread_not_integer m (congrArg Thread.t hm.symm)

/-- Every finite prefix `0 .. N` of `thirdThread` agrees identically with an `IsIntegerThread`,
so finite tower prefixes do not separate `IsIntegerThread` from `Thread` (`(a1)` price). -/
theorem thirdThread_prefix_indistinguishable (N : Nat) :
    ∃ T : Thread, IsIntegerThread T ∧ ∀ j : Nat, j ≤ N → T.t j = thirdThread.t j := by
  refine ⟨intThread (third N : Int), ⟨(third N : Int), rfl⟩, fun j hj => ?_⟩
  apply Int.ofNat.inj
  simp only [Int.ofNat_eq_natCast]
  rw [intThread_val_int]
  exact third_prefix_is_natural N j hj

/-- Agreement through level `n`, including both endpoints. -/
def PrefixCriterion (n : Nat) (a b : Thread) : Prop :=
  ∀ j, j ≤ n → a.t j = b.t j

theorem prefixCriterion_refines_succ (b : Thread) (n : Nat) :
    Aleph.Relation.CriterionRefines (fun i a => PrefixCriterion i a b) (n + 1) n :=
  fun _ h j hj => h j (Nat.le_succ_of_le hj)

/-- Agreement through every finite prefix is equality of compatible threads. -/
theorem infPrefixCriterion_iff_eq (a b : Thread) :
    Aleph.Relation.infCriterion (fun n t => PrefixCriterion n t b) a ↔ a = b :=
  ⟨fun h => Thread.ext (fun j => h j j (Nat.le_refl j)),
    fun h _ j _ => congrArg (fun t : Thread => t.t j) h⟩

/-- Each finite prefix of the third thread is matched by an integer thread.
The full conjunction is unattainable on integer threads, as is every common lower bound. -/
theorem dyadic_nonattainment :
    let P := fun n t => PrefixCriterion n t thirdThread
    (∀ n, Aleph.Relation.Attainable IsIntegerThread (P n)) ∧
    ¬ Aleph.Relation.Attainable IsIntegerThread (Aleph.Relation.infCriterion P) ∧
    ¬ ∃ Q, Aleph.Relation.Attainable IsIntegerThread Q ∧
        ∀ n, Aleph.Relation.CriterionRefines id Q (P n) := by
  have hinf : ¬ Aleph.Relation.Attainable IsIntegerThread
      (Aleph.Relation.infCriterion (fun n t => PrefixCriterion n t thirdThread)) := by
    rintro ⟨t, ht, hprefix⟩
    exact not_isIntegerThread_thirdThread ((infPrefixCriterion_iff_eq t thirdThread).mp hprefix ▸ ht)
  exact ⟨thirdThread_prefix_indistinguishable, hinf,
    Aleph.Relation.no_attainable_common_lower_bound hinf⟩

#print axioms prefixCriterion_refines_succ
#print axioms infPrefixCriterion_iff_eq
#print axioms dyadic_nonattainment

/-! ## 2. Part (a2): 2-adically continuous vs discrete modular characters of `Int` -/

/-- Additive homomorphisms `Int → Z/M` (`0 < M`). -/
def ModChar (M : Nat) : Type :=
  { χ : Int → Fin M //
    0 < M ∧ ∀ a b : Int, (χ (a + b)).val = ((χ a).val + (χ b).val) % M }

/-- Continuity for the inherited 2-adic subgroup topology on `Int`: vanishing on `2^n Z` for some
dyadic neighbourhood level `n`. -/
def TwoAdicContinuous {M : Nat} (χ : ModChar M) : Prop :=
  ∃ n : Nat, ∀ m : Int, (χ.val (((2 : Int) ^ n) * m)).val = 0

/-- Continuity for the discrete topology on `Int`: vanishing on some open neighbourhood `U` of `0`
(witnessed by `{0}` for every `ModChar M`). -/
def DiscreteContinuous {M : Nat} (χ : ModChar M) : Prop :=
  ∃ U : Int → Prop, U 0 ∧ ∀ m : Int, U m → (χ.val m).val = 0

theorem modChar_zero {M : Nat} (χ : ModChar M) : (χ.val 0).val = 0 := by
  have hadd := χ.property.2 0 0
  simp only [Int.add_zero] at hadd
  have hlt : (χ.val 0).val < M := (χ.val 0).isLt
  by_cases hsum : (χ.val 0).val + (χ.val 0).val < M
  · rw [Nat.mod_eq_of_lt hsum] at hadd
    omega
  · have hge : M ≤ (χ.val 0).val + (χ.val 0).val := by omega
    have hlt2 : (χ.val 0).val + (χ.val 0).val - M < M := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2] at hadd
    omega

/-- Every modular character `χ : ModChar M` is continuous for the discrete topology on `Int`. -/
theorem discreteContinuous_all {M : Nat} (χ : ModChar M) : DiscreteContinuous χ :=
  ⟨fun m => m = 0, rfl, fun m hm => by subst hm; exact modChar_zero χ⟩

theorem modChar_nat_mul {M : Nat} (χ : ModChar M) :
    ∀ (r : Nat) (m : Int), (χ.val ((r : Int) * m)).val = (r * (χ.val m).val) % M
  | 0, m => by
      simp only [Int.ofNat_zero, Int.zero_mul, Nat.zero_mul, Nat.zero_mod]
      exact modChar_zero χ
  | r + 1, m => by
      have hexp : ((r + 1 : Nat) : Int) * m = m + (r : Int) * m := by
        have hc : ((r + 1 : Nat) : Int) = 1 + (r : Int) := by omega
        rw [hc, Int.add_mul, Int.one_mul]
      rw [hexp, χ.property.2 m ((r : Int) * m), modChar_nat_mul χ r m,
        Nat.add_mod_mod, Nat.succ_mul, Nat.add_comm]

/-- Standard generator character `m ↦ (m mod M)` for any `M > 0`. -/
def stdModGenerator (M : Nat) (hM : 0 < M) : ModChar M :=
  ⟨fun m =>
    have hpos : (0 : Int) < (M : Int) := by omega
    have hlt : m % (M : Int) < (M : Int) := Int.emod_lt_of_pos m hpos
    have hge : 0 ≤ m % (M : Int) := Int.emod_nonneg m (by omega)
    ⟨(m % (M : Int)).toNat, by omega⟩,
   ⟨hM, fun a b => by
     apply Int.ofNat.inj
     simp only [Int.ofNat_eq_natCast, Int.natCast_emod, Int.natCast_add]
     have ha : 0 ≤ a % (M : Int) := Int.emod_nonneg a (by omega)
     have hb : 0 ≤ b % (M : Int) := Int.emod_nonneg b (by omega)
     have hab : 0 ≤ (a + b) % (M : Int) := Int.emod_nonneg (a + b) (by omega)
     rw [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb, Int.toNat_of_nonneg hab,
       ← Int.add_emod]⟩⟩

/-- Canonical generator of `ModChar (2 ^ k)`. -/
def dyadicGenerator (k : Nat) : ModChar (2 ^ k) :=
  stdModGenerator (2 ^ k) (Nat.two_pow_pos k)

/-- Every dyadic character `χ : ModChar (2 ^ k)` is `TwoAdicContinuous` (vanishing on `2^k Z`). -/
theorem dyadicModChar_twoAdicContinuous {k : Nat} (χ : ModChar (2 ^ k)) :
    TwoAdicContinuous χ := by
  refine ⟨k, fun m => ?_⟩
  have hpow : ((2 : Int) ^ k) = ((2 ^ k : Nat) : Int) := by simp
  rw [hpow, modChar_nat_mul χ (2 ^ k) m, Nat.mul_mod_right]

private theorem two_pow_mod3_alt :
    ∀ n : Nat, 2 ^ n % 3 = 1 ∨ 2 ^ n % 3 = 2
  | 0 => Or.inl rfl
  | n + 1 => by
      rcases two_pow_mod3_alt n with h1 | h2
      · right
        rw [Nat.pow_succ, Nat.mul_mod, h1]
      · left
        rw [Nat.pow_succ, Nat.mul_mod, h2]

private theorem four_pow_mod3_one (n : Nat) : (2 ^ n * 2 ^ n) % 3 = 1 := by
  rw [Nat.mul_mod]
  rcases two_pow_mod3_alt n with h1 | h2
  · rw [h1]
  · rw [h2]

/-- Every `TwoAdicContinuous` character in `ModChar 3` is identically `0` (`Hom_2adic(Z, Z/3) = {0}`). -/
theorem twoAdicContinuous_mod3_trivial (χ : ModChar 3)
    (hcont : TwoAdicContinuous χ) :
    ∀ m : Int, (χ.val m).val = 0 := by
  obtain ⟨n, hn⟩ := hcont
  intro m
  have h0 := hn (((2 : Int) ^ n) * m)
  have hmul : ((2 : Int) ^ n) * (((2 : Int) ^ n) * m) = (((2 ^ n * 2 ^ n) : Nat) : Int) * m := by
    simp [Int.mul_assoc]
  rw [hmul, modChar_nat_mul χ (2 ^ n * 2 ^ n) m] at h0
  rw [Nat.mul_mod, four_pow_mod3_one n, Nat.one_mul, Nat.mod_mod] at h0
  have hlt : (χ.val m).val < 3 := (χ.val m).isLt
  rw [Nat.mod_eq_of_lt hlt] at h0
  exact h0

/-- Nontrivial order-3 character `m ↦ m mod 3` on `Int`. -/
def mod3Generator : ModChar 3 :=
  stdModGenerator 3 (by decide)

theorem mod3Generator_one : (mod3Generator.val 1).val = 1 := rfl

/-- `mod3Generator` is `DiscreteContinuous` yet NOT `TwoAdicContinuous`, pricing `(a2)` discrete
retopologization separately from `(a1)` integer-thread selection. -/
theorem not_twoAdicContinuous_mod3Generator :
    DiscreteContinuous mod3Generator ∧
    (mod3Generator.val 1).val = 1 ∧
    ¬ TwoAdicContinuous mod3Generator := by
  refine ⟨discreteContinuous_all mod3Generator, mod3Generator_one, fun hcont => ?_⟩
  have h0 := twoAdicContinuous_mod3_trivial mod3Generator hcont 1
  rw [mod3Generator_one] at h0
  omega

/-- Combined `OWE-47` summary pricing both `(a1)` `dyadic_integer_thread_selection_terms` and
`(a2)` `integer_thread_discrete_topology_terms` as `NEEDED DER-14703`. -/
theorem owe47_two_terms_prices_summary :
    (¬ IsIntegerThread thirdThread ∧
      ∀ N : Nat, ∃ T : Thread, IsIntegerThread T ∧ ∀ j : Nat, j ≤ N → T.t j = thirdThread.t j) ∧
    ((∀ k : Nat, ∀ χ : ModChar (2 ^ k), TwoAdicContinuous χ) ∧
      (∀ χ : ModChar 3, TwoAdicContinuous χ → ∀ m : Int, (χ.val m).val = 0) ∧
      DiscreteContinuous mod3Generator ∧
      (mod3Generator.val 1).val = 1 ∧
      ¬ TwoAdicContinuous mod3Generator) :=
  ⟨⟨not_isIntegerThread_thirdThread, thirdThread_prefix_indistinguishable⟩,
   ⟨fun _ χ => dyadicModChar_twoAdicContinuous χ,
    twoAdicContinuous_mod3_trivial,
    discreteContinuous_all mod3Generator,
    mod3Generator_one,
    (not_twoAdicContinuous_mod3Generator).2.2⟩⟩

#print axioms Thread.ext
#print axioms addThread_assoc
#print axioms addThread_comm
#print axioms zeroThread_add
#print axioms add_zeroThread
#print axioms add_negThread
#print axioms negThread_add
#print axioms intThread_zero
#print axioms intThread_add
#print axioms intThread_neg
#print axioms intThread_injective
#print axioms isIntegerThread_zero
#print axioms isIntegerThread_add
#print axioms isIntegerThread_neg
#print axioms not_isIntegerThread_thirdThread
#print axioms thirdThread_prefix_indistinguishable
#print axioms modChar_zero
#print axioms discreteContinuous_all
#print axioms modChar_nat_mul
#print axioms dyadicModChar_twoAdicContinuous
#print axioms twoAdicContinuous_mod3_trivial
#print axioms mod3Generator_one
#print axioms not_twoAdicContinuous_mod3Generator
#print axioms owe47_two_terms_prices_summary

end WitnessedDifference.DyadicThreadTopologyPrices
