import Reasoning.ReportClosure
import Aleph.«1.2.0.0.41.ReportDescent»
import Aleph.«1.2.0.0.46.SummarySufficiency»
import Aleph.«1.1.0.0.28.FiniteHermitianization»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/ResidueRefinement.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# ResidueRefinement: Test 1c (`H_refinement` Reasoning leg + exploratory `H_participation`, `DER-15020..15022`)

Layer: formal finite combinatorial refinement bounds, constructive optimal binary coding on
labelled tables, fixed-population sample coverage bounds vs row-preserving drift stalls, and
purely operational finite continuation recovery over Lean 4.33.0 core (`S0_lean_core_host`,
dependencies strictly within `{propext, Quot.sound}`). Zero Mathlib, zero `Classical.choice`,
zero interpretive or phenomenal claims (`OWE-11004` stays open).

Strictly separates three refinement regimes that must not be conflated:
1. **Regime A (`DER-15020`) — Fixed records, appended channels:**
   - `Fam f n r := Fin f → Fin n → Fin r`, `appendReport`, `residueCount` (ordered conflicting
     pairs `(x, y)` with `Same F x y ∧ a x ≠ a y`), and constructive `classCount` via least-index
     fibre representatives (no quotient choice).
   - Exact zero-residue equivalence `residueCount F a = 0 ↔ Recoverable F a`, covering explicit
     boundary cases `n = 0, 1`, `f = 0`, `r = 0, 1`.
   - Monotonicity `R' ≤ R` for every append, strict progress `R' + 2 ≤ R` and `c + 1 ≤ c' ≤ n` per
     `SeparatingStep`, constructive continuation termination in `≤ n - classCount F_0` steps, and
     exact sharpness at `n - 1` for every `n ≥ 2` (`R_t = (n - t)(n - t - 1)`).
   - Transcript lower bound `B(D) = min {b : D ≤ 2^b}` (`minBits`) via `ReportDescent.fin_injective_le`,
     and constructive decreasing-multiplicity `alternatingBit` schedule achieving simultaneously
     `2 * R' ≤ R` and `2 * D' ≤ D + 1`, hence `2^t * R_t ≤ R_0` (`R_t / n^2 ≤ 2^{-t} ≤ 1/t`) and
     exact optimal termination `R_{B(D)} = 0`. Verified on the `(4,4,4,4,1,1,1,1)` countercheck
     (`R_0 = 332`, naive heavy/light `204 > 166`, alternating `132 ≤ 166`, `B(8) = 3` -> `R_3 = 0`).
   - Explicitly labelled as **labelled-table coding**, distinct from unseen-label learning.
2. **Regime B vs Regime C (`DER-15021`) — Fixed-population sample coverage vs drift record growth:**
   - Regime B (`Option Int` sampled decoder under `FibreConstant q a`): soundness of every `some`
     answer, monotone shrinking of unvisited records, exact worst-case distinct draw count
     `n - w_min + 1`, division-free core induction `(v - u)^N (v + N u) ≤ v^(N + 1)`, three
     separated probabilistic miss bounds over `Q` (named-fibre `(1 - p_i)^N ≤ 1 / (1 + N p_min)`,
     expected missing mass `∑ p_i (1 - p_i)^N ≤ 1 / (1 + N p_min)`, and all-fibre union bound
     `min(1, c / (1 + N p_min))` with `c = 2, N = 1` countercheck refuting the unscaled bound),
     and without-replacement binomial domination `C(n - w, N) * n^N ≤ C(n, N) * (n - w)^N`.
   - Regime C (row-preserving record growth under fixed channels): exact one-record residue law
     `R_{N+1} = R_N + 2 * conflictsWithLast`, duplicate-channel stall `R_t = 2`, drift return
     family `R_N = N(N - 1)` (`R_N / N^2 ≥ 1/2` for all `N ≥ 2`, refuting every `C / N^k` decay
     bound), and fixed-capacity modulo collision `(0, 2^b)` for `n > 2^b`.
3. **Exploratory `H_participation` (`DER-15022`) — Finite continuation recovery (`OWE-11004` open):**
   - Purely finite operational model of transmitted reports and allowed continuation predicates
     `Fin n → Fin k → Bool`: constructive `continuation_descends_iff_fibre_constant`, pigeonhole
     minimum supplementary-channel cardinality `j ≤ m`, and explicit `n = 2` (`m_min = 2`) and
     `n = 3` (`m_min = 3`) separation witnesses. Zero phenomenal/mind readings.

Terms used: `S0_lean_core_host`.
-/

set_option autoImplicit false

namespace WitnessedDifference.ResidueRefinement

open OmegaCodex.Reasoning.ReportClosure (Same Recoverable closure_iff residue_iff)
open OmegaCodex.Reasoning.ReportDescent (FibreConstant Descends fin_injective_le)
open WitnessedDifference.FiniteHermitianization (Q RawRat)

/-! ## 0. Core list, permutation, and arithmetic helpers (zero Mathlib, zero `Classical.choice`) -/

private theorem perm_sum_map {α : Type} (f : α → Nat) {l1 l2 : List α} (h : List.Perm l1 l2) :
    (l1.map f).sum = (l2.map f).sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap x y l => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem sum_map_le_sum_map {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a (List.Mem.head rest)
    have hr := ih (fun x hx => h x (List.Mem.tail a hx))
    omega

private theorem sum_map_eq_sum_map {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x = g x) : (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h a (List.Mem.head rest), ih (fun x hx => h x (List.Mem.tail a hx))]

private theorem sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem sum_map_const {α : Type} (l : List α) (c : Nat) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem sum_map_mul_left {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

private theorem sum_map_eq_zero_iff {α : Type} (l : List α) (f : α → Nat) :
    (l.map f).sum = 0 ↔ ∀ x ∈ l, f x = 0 := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    constructor
    · intro h x hx
      have ha : f a = 0 := by omega
      have hr : (rest.map f).sum = 0 := by omega
      cases hx with
      | head => exact ha
      | tail _ hmem => exact ih.mp hr x hmem
    · intro h
      have ha := h a (List.Mem.head rest)
      have hr := ih.mpr (fun x hx => h x (List.Mem.tail a hx))
      omega

private theorem sum_map_strict_drop_one {α : Type} (l : List α) (f g : α → Nat)
    (hle : ∀ x ∈ l, f x ≤ g x)
    (a : α) (ha : a ∈ l) (hda : f a + 1 ≤ g a) :
    (l.map f).sum + 1 ≤ (l.map g).sum := by
  induction l with
  | nil => cases ha
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons]
    cases ha with
    | head =>
      have hys := sum_map_le_sum_map ys f g (fun z hz => hle z (List.Mem.tail a hz))
      omega
    | tail _ hay =>
      have hy := hle y (List.Mem.head ys)
      have hrest := ih (fun z hz => hle z (List.Mem.tail y hz)) hay
      omega

private theorem sum_map_strict_drop_two {α : Type} (l : List α) (f g : α → Nat)
    (hle : ∀ x ∈ l, f x ≤ g x)
    (a b : α) (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b)
    (hda : f a + 1 ≤ g a) (hdb : f b + 1 ≤ g b)
    (hnodup : l.Nodup) :
    (l.map f).sum + 2 ≤ (l.map g).sum := by
  induction l with
  | nil => cases ha
  | cons x rest ih =>
    rw [List.nodup_cons] at hnodup
    obtain ⟨_, hrest_nd⟩ := hnodup
    simp only [List.map_cons, List.sum_cons]
    have hle_rest : ∀ z ∈ rest, f z ≤ g z := fun z hz => hle z (List.Mem.tail x hz)
    cases ha with
    | head =>
      cases hb with
      | head => exact absurd rfl hab
      | tail _ hbr =>
        have hdrop1 := sum_map_strict_drop_one rest f g hle_rest b hbr hdb
        omega
    | tail _ har =>
      cases hb with
      | head =>
        have hdrop1 := sum_map_strict_drop_one rest f g hle_rest a har hda
        omega
      | tail _ hbr =>
        have hx := hle x (List.Mem.head rest)
        have hrest := ih hle_rest har hbr hrest_nd
        omega

private theorem filter_length_le_of_imp {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    simp only [List.filter_cons]
    have hrest := ih (fun x hx hp => h x (List.Mem.tail a hx) hp)
    cases hp : p a with
    | false =>
      cases hq : q a <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.length_cons] <;> omega
    | true =>
      have hq := h a (List.Mem.head rest) hp
      rw [hq]
      simp only [ite_true, List.length_cons]
      omega

private theorem filter_length_lt_of_imp {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true)
    (w : α) (hw : w ∈ l) (hpw : p w = false) (hqw : q w = true) :
    (l.filter p).length + 1 ≤ (l.filter q).length := by
  induction l with
  | nil => cases hw
  | cons a rest ih =>
    simp only [List.filter_cons]
    have hrest_le := filter_length_le_of_imp rest p q (fun x hx hp => h x (List.Mem.tail a hx) hp)
    cases hw with
    | head =>
      rw [hpw, hqw]
      simp only [Bool.false_eq_true, ite_false, ite_true, List.length_cons]
      omega
    | tail _ hwr =>
      have hrest := ih (fun x hx hp => h x (List.Mem.tail a hx) hp) hwr
      cases hp : p a with
      | false =>
        cases hq : q a <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.length_cons] <;> omega
      | true =>
        have hq := h a (List.Mem.head rest) hp
        rw [hq]
        simp only [ite_true, List.length_cons]
        omega

private theorem filter_length_add_not {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, List.length_cons] <;> omega

private theorem filter_eq_of_pred_eq {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = q x) : l.filter p = l.filter q := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.filter_cons, h a (List.Mem.head rest),
      ih (fun x hx => h x (List.Mem.tail a hx))]

private theorem filter_length_eq_zero_iff {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length = 0 ↔ ∀ x ∈ l, p x = false := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filter_cons]
    cases hp : p a with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      constructor
      · intro h x hx
        cases hx with
        | head => exact hp
        | tail _ hr => exact ih.mp h x hr
      · intro h
        exact ih.mpr (fun x hx => h x (List.Mem.tail a hx))
    | true =>
      simp only [ite_true, List.length_cons]
      constructor
      · intro h; omega
      · intro h
        have ha := h a (List.Mem.head rest)
        rw [hp] at ha; cases ha

private theorem foldl_max_ge_init (l : List Nat) (init : Nat) :
    init ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => exact Nat.le_refl init
  | cons a rest ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left init a) (ih (max init a))

private theorem foldl_max_ge_mem (l : List Nat) (init : Nat) {v : Nat} (hv : v ∈ l) :
    v ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => cases hv
  | cons b rest ih =>
    simp only [List.foldl_cons]
    cases hv with
    | head => exact Nat.le_trans (Nat.le_max_right init v) (foldl_max_ge_init rest (max init v))
    | tail _ hvr => exact ih (max init b) hvr

private theorem foldl_max_le (l : List Nat) (init bound : Nat)
    (hi : init ≤ bound) (hl : ∀ v ∈ l, v ≤ bound) :
    l.foldl max init ≤ bound := by
  induction l generalizing init with
  | nil => exact hi
  | cons a rest ih =>
    simp only [List.foldl_cons]
    apply ih
    · have ha := hl a (List.Mem.head rest)
      omega
    · intro v hv
      exact hl v (List.Mem.tail a hv)

private theorem nodup_get_inj {α : Type} {l : List α} (hnd : l.Nodup)
    {i j : Fin l.length} (heq : l.get i = l.get j) : i = j := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨k + 1, hk⟩ =>
      have hm : rest.get ⟨k, Nat.lt_of_succ_lt_succ hk⟩ ∈ rest := List.get_mem rest _
      change x = rest.get ⟨k, Nat.lt_of_succ_lt_succ hk⟩ at heq
      exact absurd (heq ▸ hm) hnd.1
    | ⟨k + 1, hk⟩, ⟨0, _⟩ =>
      have hm : rest.get ⟨k, Nat.lt_of_succ_lt_succ hk⟩ ∈ rest := List.get_mem rest _
      change rest.get ⟨k, Nat.lt_of_succ_lt_succ hk⟩ = x at heq
      exact absurd (heq.symm ▸ hm) hnd.1
    | ⟨k1 + 1, hk1⟩, ⟨k2 + 1, hk2⟩ =>
      have hsub := ih hnd.2 (i := ⟨k1, Nat.lt_of_succ_lt_succ hk1⟩)
        (j := ⟨k2, Nat.lt_of_succ_lt_succ hk2⟩) heq
      exact Fin.ext (congrArg (·.val + 1) hsub)

private def eraseFirst {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | x :: xs => if x = a then xs else x :: eraseFirst a xs

private theorem perm_cons_eraseFirst {α : Type} [DecidableEq α] {a : α} {l : List α} (h : a ∈ l) :
    List.Perm (a :: eraseFirst a l) l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    unfold eraseFirst
    by_cases hxa : x = a
    · subst hxa; rw [if_pos rfl]
    · rw [if_neg hxa]
      cases h with
      | head => exact absurd rfl hxa
      | tail _ hxs => exact (List.Perm.swap x a _).trans (List.Perm.cons x (ih hxs))

/-- Constructive permutation extensionality for `Nodup` lists with `[DecidableEq α]`
(avoids `List.perm_ext_iff_of_nodup`, which introduces `Classical.choice`). -/
private theorem perm_of_nodup_mem_iff {α : Type} [DecidableEq α] {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hiff : ∀ x : α, x ∈ l1 ↔ x ∈ l2) :
    List.Perm l1 l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => exact List.Perm.nil
    | cons y _ => exact absurd ((hiff y).mpr (List.Mem.head _)) (by simp)
  | cons a rest ih =>
    rw [List.nodup_cons] at h1
    have ha2 : a ∈ l2 := (hiff a).mp (List.Mem.head rest)
    have hperm2 : List.Perm (a :: eraseFirst a l2) l2 := perm_cons_eraseFirst ha2
    have hnd2' : (a :: eraseFirst a l2).Nodup := hperm2.nodup_iff.mpr h2
    rw [List.nodup_cons] at hnd2'
    have hiff_sub : ∀ x : α, x ∈ rest ↔ x ∈ eraseFirst a l2 := by
      intro x
      have hmem2 : x ∈ l2 ↔ x = a ∨ x ∈ eraseFirst a l2 := by
        rw [← hperm2.mem_iff, List.mem_cons]
      constructor
      · intro hx
        have hne : x ≠ a := fun e => h1.1 (e ▸ hx)
        rcases hmem2.mp ((hiff x).mp (List.Mem.tail a hx)) with rfl | hxer
        · exact absurd rfl hne
        · exact hxer
      · intro hxer
        have hne : x ≠ a := fun e => hnd2'.1 (e ▸ hxer)
        rcases List.mem_cons.mp ((hiff x).mpr (hmem2.mpr (Or.inr hxer))) with rfl | hxr
        · exact absurd rfl hne
        · exact hxr
    exact (List.Perm.cons a (ih h1.2 hnd2'.2 hiff_sub)).trans hperm2

/-- Constructive length bound for a `Nodup` subset (`[DecidableEq α]`, zero `Classical.choice`). -/
private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] {l1 l2 : List α}
    (h1 : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) : l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => exact Nat.zero_le _
  | cons a rest ih =>
    rw [List.nodup_cons] at h1
    have ha2 : a ∈ l2 := hsub a (List.Mem.head rest)
    have hperm2 : List.Perm (a :: eraseFirst a l2) l2 := perm_cons_eraseFirst ha2
    have hsub_rest : ∀ x ∈ rest, x ∈ eraseFirst a l2 := by
      intro x hx
      have hne : x ≠ a := fun e => h1.1 (e ▸ hx)
      rcases List.mem_cons.mp (hperm2.mem_iff.mpr (hsub x (List.Mem.tail a hx))) with rfl | hxer
      · exact absurd rfl hne
      · exact hxer
    have hle := ih h1.2 hsub_rest
    have hlen : l2.length = (eraseFirst a l2).length + 1 := by
      rw [← hperm2.length_eq, List.length_cons]
    simp only [List.length_cons]
    omega

private theorem nodup_flatMap_of_disjoint {α β : Type} (l : List α) (f : α → List β)
    (hf_nd : ∀ a ∈ l, (f a).Nodup)
    (hpw : l.Pairwise (fun a b => ∀ z, z ∈ f a → z ∉ f b)) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    rw [List.pairwise_cons] at hpw
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf_nd a (List.Mem.head rest),
      ih (fun x hx => hf_nd x (List.Mem.tail a hx)) hpw.2,
      fun z hza u hu heq => ?_⟩
    subst heq
    rw [List.mem_flatMap] at hu
    obtain ⟨b, hb, hzb⟩ := hu
    exact hpw.1 b hb z hza hzb

private theorem find?_some_spec {α : Type} (l : List α) (p : α → Bool) (y : α)
    (h : l.find? p = some y) : y ∈ l ∧ p y = true := by
  induction l with
  | nil => simp [List.find?] at h
  | cons a rest ih =>
    simp only [List.find?_cons] at h
    cases hpa : p a with
    | true =>
      rw [hpa] at h
      injection h with hay
      subst hay
      exact ⟨List.Mem.head rest, hpa⟩
    | false =>
      rw [hpa] at h
      obtain ⟨hm, hp⟩ := ih h
      exact ⟨List.Mem.tail a hm, hp⟩

private theorem find?_none_spec {α : Type} (l : List α) (p : α → Bool)
    (h : l.find? p = none) : ∀ y ∈ l, p y = false := by
  induction l with
  | nil => intro _ hm; cases hm
  | cons a rest ih =>
    simp only [List.find?_cons] at h
    cases hpa : p a with
    | true => rw [hpa] at h; cases h
    | false =>
      rw [hpa] at h
      intro y hy
      cases hy with
      | head => exact hpa
      | tail _ hyr => exact ih h y hyr

private theorem nat_le_two_pow (d : Nat) : d ≤ 2 ^ d := by
  induction d with
  | zero => decide
  | succ k ih =>
    have hpos : 1 ≤ 2 ^ k := Nat.two_pow_pos k
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [Nat.pow_succ]; omega
    omega

/-! ## 1. `DER-15020`: Fixed records, appended channels, residue monotonicity, and `alternatingBit` -/

/-- Family of `f` reports on `n` records taking values in `Fin r`. -/
abbrev Fam (f n r : Nat) : Type := Fin f → Fin n → Fin r

instance {f n r : Nat} (F : Fam f n r) (x y : Fin n) : Decidable (Same F x y) := by
  unfold Same; exact inferInstance

/-- Append one channel `q : Fin n → Fin r` to a family `F : Fam f n r`. -/
def appendReport {f n r : Nat} (F : Fam f n r) (q : Fin n → Fin r) : Fam (f + 1) n r :=
  fun j => if h : j.val < f then F ⟨j.val, h⟩ else q

theorem same_appendReport_iff {f n r : Nat} (F : Fam f n r) (q : Fin n → Fin r) (x y : Fin n) :
    Same (appendReport F q) x y ↔ Same F x y ∧ q x = q y := by
  constructor
  · intro h
    refine ⟨fun j => ?_, ?_⟩
    · have hj := h ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
      unfold appendReport at hj
      rw [dif_pos j.isLt] at hj
      exact hj
    · have hf := h ⟨f, Nat.lt_succ_self f⟩
      unfold appendReport at hf
      rw [dif_neg (Nat.lt_irrefl f)] at hf
      exact hf
  · rintro ⟨hF, hq⟩ j
    unfold appendReport
    by_cases hj : j.val < f
    · rw [dif_pos hj]; exact hF ⟨j.val, hj⟩
    · rw [dif_neg hj]; exact hq

/-- Decidable `Bool` indicator for `Same F x y`. -/
def sameBool {f n r : Nat} (F : Fam f n r) (x y : Fin n) : Bool :=
  decide (Same F x y)

theorem sameBool_eq_true_iff {f n r : Nat} (F : Fam f n r) (x y : Fin n) :
    sameBool F x y = true ↔ Same F x y := by
  unfold sameBool
  exact decide_eq_true_iff

theorem same_refl {f n r : Nat} (F : Fam f n r) (x : Fin n) : Same F x x :=
  fun _ => rfl

theorem same_symm {f n r : Nat} {F : Fam f n r} {x y : Fin n} (h : Same F x y) : Same F y x :=
  fun j => (h j).symm

theorem same_trans {f n r : Nat} {F : Fam f n r} {x y z : Fin n}
    (h1 : Same F x y) (h2 : Same F y z) : Same F x z :=
  fun j => (h1 j).trans (h2 j)

/-- Ordered conflicting residue pairs `(x, y)` with `Same F x y ∧ a x ≠ a y`. -/
def residueCount {f n r : Nat} (F : Fam f n r) (a : Fin n → Int) : Nat :=
  ((List.finRange n).map fun x =>
    ((List.finRange n).filter fun y => sameBool F x y && decide (a x ≠ a y)).length).sum

/-- Fibre of record `x` under `F`. -/
def fibreOf {f n r : Nat} (F : Fam f n r) (x : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun y => sameBool F x y

theorem mem_fibreOf_iff {f n r : Nat} (F : Fam f n r) (x y : Fin n) :
    y ∈ fibreOf F x ↔ Same F x y := by
  unfold fibreOf
  rw [List.mem_filter]
  simp only [List.mem_finRange, true_and, sameBool_eq_true_iff]

theorem fibreOf_eq_of_same {f n r : Nat} (F : Fam f n r) {x y : Fin n} (h : Same F x y) :
    fibreOf F x = fibreOf F y := by
  unfold fibreOf
  apply filter_eq_of_pred_eq
  intro z _
  unfold sameBool
  by_cases hz : Same F x z
  · have hzy : Same F y z := same_trans (same_symm h) hz
    rw [decide_eq_true hz, decide_eq_true hzy]
  · have hzy : ¬ Same F y z := fun hyz => hz (same_trans h hyz)
    rw [decide_eq_false hz, decide_eq_false hzy]

/-- Constructive least-index representative predicate for joint signatures of `F`. -/
def isClassRep {f n r : Nat} (F : Fam f n r) (x : Fin n) : Bool :=
  (List.finRange n).all fun y => !(sameBool F x y) || decide (x.val ≤ y.val)

theorem isClassRep_eq_true_iff {f n r : Nat} (F : Fam f n r) (x : Fin n) :
    isClassRep F x = true ↔ ∀ y : Fin n, Same F x y → x.val ≤ y.val := by
  unfold isClassRep
  rw [List.all_eq_true]
  constructor
  · intro h y hxy
    have hy := h y (List.mem_finRange y)
    simp only [Bool.or_eq_true, Bool.not_eq_true', sameBool, decide_eq_false_iff_not,
      decide_eq_true_eq] at hy
    rcases hy with hne | hle
    · exact absurd hxy hne
    · exact hle
  · intro h y _
    simp only [Bool.or_eq_true, Bool.not_eq_true', sameBool, decide_eq_false_iff_not,
      decide_eq_true_eq]
    by_cases hxy : Same F x y
    · exact Or.inr (h y hxy)
    · exact Or.inl hxy

/-- List of least-index representatives of all inhabited joint signatures of `F`. -/
def classReps {f n r : Nat} (F : Fam f n r) : List (Fin n) :=
  (List.finRange n).filter (isClassRep F)

/-- Constructive count of inhabited joint signatures of `F` (zero quotient choice). -/
def classCount {f n r : Nat} (F : Fam f n r) : Nat :=
  (classReps F).length

/-- Separating step: `q` splits at least one conflicting `F`-pair `(x, y)`. -/
def SeparatingStep {f n r : Nat} (F : Fam f n r) (a : Fin n → Int) (q : Fin n → Fin r) : Prop :=
  ∃ x y : Fin n, Same F x y ∧ a x ≠ a y ∧ q x ≠ q y

/-- Exact zero-residue equivalence (`DER-15020` part 1): `residueCount F a = 0 ↔ Recoverable F a`. -/
theorem residueCount_eq_zero_iff_recoverable {f n r : Nat} (F : Fam f n r) (a : Fin n → Int) :
    residueCount F a = 0 ↔ Recoverable F a := by
  rw [closure_iff]
  unfold residueCount
  rw [sum_map_eq_zero_iff]
  constructor
  · intro h x y hxy
    have hx := h x (List.mem_finRange x)
    rw [filter_length_eq_zero_iff] at hx
    have hy := hx y (List.mem_finRange y)
    rw [(sameBool_eq_true_iff F x y).mpr hxy, Bool.true_and, decide_eq_false_iff_not] at hy
    by_cases heq : a x = a y
    · exact heq
    · exact absurd heq hy
  · intro h x _
    rw [filter_length_eq_zero_iff]
    intro y _
    by_cases hxy : Same F x y
    · rw [(sameBool_eq_true_iff F x y).mpr hxy, Bool.true_and, decide_eq_false_iff_not]
      intro hne
      exact hne (h x y hxy)
    · have hf : sameBool F x y = false := decide_eq_false hxy
      rw [hf, Bool.false_and]

/-- Explicit boundary cases: `n = 0`, `n = 1`, `f = 0` (`n ≥ 1`), `r = 0` (`f ≥ 1`), and `r = 1`. -/
theorem boundary_cases_residue_and_class :
    (∀ (f r : Nat) (F : Fam f 0 r) (a : Fin 0 → Int),
      residueCount F a = 0 ∧ classCount F = 0 ∧ Recoverable F a) ∧
    (∀ (f r : Nat) (F : Fam f 1 r) (a : Fin 1 → Int),
      residueCount F a = 0 ∧ classCount F = 1 ∧ Recoverable F a) ∧
    (∀ (n r : Nat), 0 < n → ∀ (F : Fam 0 n r), classCount F = 1) ∧
    (∀ (f n : Nat), Fam (f + 1) n 0 → n = 0) ∧
    (∀ (f n : Nat) (F : Fam f n 1) (a : Fin n → Int) (q : Fin n → Fin 1),
      residueCount (appendReport F q) a = residueCount F a ∧ ¬ SeparatingStep F a q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro f r F a
    refine ⟨rfl, rfl, (residueCount_eq_zero_iff_recoverable F a).mp rfl⟩
  · intro f r F a
    have hrec : Recoverable F a := by
      rw [closure_iff]
      intro x y _
      have hxy : x = y := Subsingleton.elim x y
      rw [hxy]
    have hres : residueCount F a = 0 := (residueCount_eq_zero_iff_recoverable F a).mpr hrec
    have hcls : classCount F = 1 := by
      unfold classCount classReps
      have hfr : List.finRange 1 = [⟨0, by decide⟩] := rfl
      rw [hfr, List.filter_cons, List.filter_nil]
      have hrep : isClassRep F ⟨0, by decide⟩ = true :=
        (isClassRep_eq_true_iff F ⟨0, by decide⟩).mpr fun y _ => Nat.zero_le y.val
      rw [hrep]
      rfl
    exact ⟨hres, hcls, hrec⟩
  · intro n r hn F
    unfold classCount classReps
    have hpred : ∀ x ∈ List.finRange n, isClassRep F x = decide (x.val = 0) := by
      intro x _
      by_cases hx : x.val = 0
      · rw [decide_eq_true hx]
        exact (isClassRep_eq_true_iff F x).mpr fun y _ => by omega
      · rw [decide_eq_false hx]
        cases hrep : isClassRep F x with
        | false => rfl
        | true =>
          have hle := (isClassRep_eq_true_iff F x).mp hrep ⟨0, hn⟩ (fun j => Fin.elim0 j)
          dsimp only at hle
          omega
    rw [filter_eq_of_pred_eq _ _ _ hpred]
    have hsub : ∀ (m : Nat) (hm : 0 < m),
        ((List.finRange m).filter fun x => decide (x.val = 0)).length = 1 := by
      intro m hm
      cases m with
      | zero => omega
      | succ k =>
        rw [List.finRange_succ, List.filter_cons]
        simp only [Fin.val_zero, decide_true, ite_true, List.length_cons]
        have hzero : (((List.finRange k).map Fin.succ).filter fun x => decide (x.val = 0)).length = 0 := by
          rw [filter_length_eq_zero_iff]
          intro x hx
          rcases List.mem_map.mp hx with ⟨y, _, rfl⟩
          simp
        rw [hzero]
    exact hsub n hn
  · intro f n F
    cases n with
    | zero => rfl
    | succ k => exact Fin.elim0 (F ⟨0, Nat.zero_lt_succ f⟩ ⟨0, Nat.zero_lt_succ k⟩)
  · intro f n F a q
    constructor
    · unfold residueCount
      apply sum_map_eq_sum_map
      intro x _
      congr 1
      apply filter_eq_of_pred_eq
      intro y _
      have hsame : sameBool (appendReport F q) x y = sameBool F x y := by
        unfold sameBool
        have hiff : Same (appendReport F q) x y ↔ Same F x y := by
          rw [same_appendReport_iff]
          exact ⟨fun h => h.1, fun h => ⟨h, Subsingleton.elim _ _⟩⟩
        by_cases hs : Same F x y
        · rw [decide_eq_true (hiff.mpr hs), decide_eq_true hs]
        · rw [decide_eq_false (fun h => hs (hiff.mp h)), decide_eq_false hs]
      rw [hsame]
    · rintro ⟨x, y, _, _, hq⟩
      exact hq (Subsingleton.elim (q x) (q y))

/-- Monotonicity: appending any channel `q` never increases `residueCount`. -/
theorem residueCount_append_le {f n r : Nat} (F : Fam f n r) (a : Fin n → Int) (q : Fin n → Fin r) :
    residueCount (appendReport F q) a ≤ residueCount F a := by
  unfold residueCount
  apply sum_map_le_sum_map
  intro x _
  apply filter_length_le_of_imp
  intro y _ h
  simp only [Bool.and_eq_true, sameBool_eq_true_iff, decide_eq_true_eq] at h ⊢
  exact ⟨(same_appendReport_iff F q x y).mp h.1 |>.1, h.2⟩

theorem classCount_le_n {f n r : Nat} (F : Fam f n r) : classCount F ≤ n := by
  unfold classCount classReps
  calc ((List.finRange n).filter (isClassRep F)).length
      ≤ (List.finRange n).length := List.length_filter_le _ _
    _ = n := List.length_finRange

theorem classCount_append_ge {f n r : Nat} (F : Fam f n r) (q : Fin n → Fin r) :
    classCount F ≤ classCount (appendReport F q) := by
  unfold classCount classReps
  apply filter_length_le_of_imp
  intro x _ hx
  rw [isClassRep_eq_true_iff] at hx ⊢
  intro y hxy
  exact hx y ((same_appendReport_iff F q x y).mp hxy).1

/-- Direct recursive search from `0` up to `n` for the least `i < n` satisfying `p`. -/
def findLeastFrom {n : Nat} (p : Fin n → Bool) (fallback : Fin n) : Nat → Fin n
  | 0 => fallback
  | fuel + 1 =>
    let i := n - (fuel + 1)
    if h : i < n then
      if p ⟨i, h⟩ then ⟨i, h⟩ else findLeastFrom p fallback fuel
    else fallback

private theorem findLeastFrom_spec {n : Nat} (p : Fin n → Bool) (fallback : Fin n)
    (hfb : p fallback = true) :
    ∀ fuel : Nat, fuel ≤ n →
      (∀ z : Fin n, z.val < n - fuel → p z = false) →
      p (findLeastFrom p fallback fuel) = true ∧
      ∀ z : Fin n, p z = true → (findLeastFrom p fallback fuel).val ≤ z.val := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ hnone
    have hcontra := hnone fallback (by have := fallback.isLt; omega)
    rw [hfb] at hcontra; cases hcontra
  | succ k ih =>
    intro hle hbefore
    unfold findLeastFrom
    have hi : n - (k + 1) < n := by omega
    rw [dif_pos hi]
    cases hpi : p ⟨n - (k + 1), hi⟩ with
    | true =>
      simp only [ite_true]
      refine ⟨hpi, fun z hpz => ?_⟩
      by_cases hlt : z.val < n - (k + 1)
      · have hf := hbefore z hlt
        rw [hpz] at hf; cases hf
      · change n - (k + 1) ≤ z.val; omega
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      apply ih (by omega)
      intro z hz
      by_cases hlt : z.val < n - (k + 1)
      · exact hbefore z hlt
      · have heq : z = ⟨n - (k + 1), hi⟩ := Fin.ext (show z.val = n - (k + 1) by omega)
        rw [heq]; exact hpi

def leastInPred {n : Nat} (p : Fin n → Bool) (fallback : Fin n) : Fin n :=
  findLeastFrom p fallback n

theorem leastInPred_spec {n : Nat} (p : Fin n → Bool) (fallback : Fin n) (hfb : p fallback = true) :
    p (leastInPred p fallback) = true ∧
    ∀ z : Fin n, p z = true → (leastInPred p fallback).val ≤ z.val :=
  findLeastFrom_spec p fallback hfb n (Nat.le_refl n) (fun z hz => by omega)

/-- Separating-step progress (`DER-15020` part 2): every `SeparatingStep` drops ordered residue by
at least `2` AND strictly increases `classCount` by at least `1` (bounded by `n`). -/
theorem separatingStep_progress {f n r : Nat} (F : Fam f n r) (a : Fin n → Int)
    (q : Fin n → Fin r) (hsep : SeparatingStep F a q) :
    residueCount (appendReport F q) a + 2 ≤ residueCount F a ∧
    classCount F + 1 ≤ classCount (appendReport F q) ∧
    classCount (appendReport F q) ≤ n := by
  obtain ⟨x, y, hxy, hne, hqne⟩ := hsep
  have hxy_ne : x ≠ y := fun h => hne (congrArg a h)
  refine ⟨?_, ?_, classCount_le_n (appendReport F q)⟩
  · -- Residue drops by >= 2 because both (x, y) and (y, x) vanish.
    unfold residueCount
    apply sum_map_strict_drop_two (List.finRange n) _ _ _ x y
      (List.mem_finRange x) (List.mem_finRange y) hxy_ne _ _ (List.nodup_finRange n)
    · intro u _
      apply filter_length_le_of_imp
      intro v _ hv
      simp only [Bool.and_eq_true, sameBool_eq_true_iff, decide_eq_true_eq] at hv ⊢
      exact ⟨((same_appendReport_iff F q u v).mp hv.1).1, hv.2⟩
    · refine filter_length_lt_of_imp (List.finRange n) _ _ ?_ y (List.mem_finRange y) ?_ ?_
      · intro v _ hv
        simp only [Bool.and_eq_true, sameBool_eq_true_iff, decide_eq_true_eq] at hv ⊢
        exact ⟨((same_appendReport_iff F q x v).mp hv.1).1, hv.2⟩
      · have hnot : ¬ Same (appendReport F q) x y := fun hs =>
          hqne ((same_appendReport_iff F q x y).mp hs).2
        have hf : sameBool (appendReport F q) x y = false := decide_eq_false hnot
        rw [hf, Bool.false_and]
      · simp only [Bool.and_eq_true, sameBool_eq_true_iff, decide_eq_true_eq]
        exact ⟨hxy, hne⟩
    · refine filter_length_lt_of_imp (List.finRange n) _ _ ?_ x (List.mem_finRange x) ?_ ?_
      · intro v _ hv
        simp only [Bool.and_eq_true, sameBool_eq_true_iff, decide_eq_true_eq] at hv ⊢
        exact ⟨((same_appendReport_iff F q y v).mp hv.1).1, hv.2⟩
      · have hnot : ¬ Same (appendReport F q) y x := fun hs =>
          hqne ((same_appendReport_iff F q y x).mp hs).2.symm
        have hf : sameBool (appendReport F q) y x = false := decide_eq_false hnot
        rw [hf, Bool.false_and]
      · simp only [Bool.and_eq_true, sameBool_eq_true_iff, decide_eq_true_eq]
        exact ⟨same_symm hxy, fun e => hne e.symm⟩
  · -- Class count increases by >= 1 via the least representative of the split subfibre.
    let m : Fin n := leastInPred (fun z => sameBool F x z) x
    have hm_spec := leastInPred_spec (fun z => sameBool F x z) x
      (sameBool_eq_true_iff F x x |>.mpr (same_refl F x))
    have hxm : Same F x m := (sameBool_eq_true_iff F x m).mp hm_spec.1
    have hsplit : ∃ w : Fin n, Same F x w ∧ q w ≠ q m := by
      by_cases hqm : q x = q m
      · exact ⟨y, hxy, fun h => hqne (hqm.trans h.symm)⟩
      · exact ⟨x, same_refl F x, hqm⟩
    obtain ⟨w, hxw, hqwm⟩ := hsplit
    let wMin : Fin n := leastInPred (fun z => sameBool (appendReport F q) w z) w
    have hw_spec := leastInPred_spec (fun z => sameBool (appendReport F q) w z) w
      (sameBool_eq_true_iff (appendReport F q) w w |>.mpr (same_refl _ w))
    have hwwMin : Same (appendReport F q) w wMin :=
      (sameBool_eq_true_iff (appendReport F q) w wMin).mp hw_spec.1
    have hwwMin_F : Same F w wMin := ((same_appendReport_iff F q w wMin).mp hwwMin).1
    have hwwMin_q : q w = q wMin := ((same_appendReport_iff F q w wMin).mp hwwMin).2
    have hrep_new : isClassRep (appendReport F q) wMin = true := by
      rw [isClassRep_eq_true_iff]
      intro z hz
      exact hw_spec.2 z ((sameBool_eq_true_iff _ w z).mpr (same_trans hwwMin hz))
    have hrep_old_false : isClassRep F wMin = false := by
      cases h : isClassRep F wMin with
      | false => rfl
      | true =>
        have hle1 : wMin.val ≤ m.val :=
          (isClassRep_eq_true_iff F wMin).mp h m (same_trans (same_symm (same_trans hxw hwwMin_F)) hxm)
        have hle2 : m.val ≤ wMin.val :=
          hm_spec.2 wMin ((sameBool_eq_true_iff F x wMin).mpr (same_trans hxw hwwMin_F))
        have heq : wMin = m := Fin.ext (by omega)
        rw [heq] at hwwMin_q
        exact absurd hwwMin_q hqwm
    unfold classCount classReps
    apply filter_length_lt_of_imp (List.finRange n) (isClassRep F) (isClassRep (appendReport F q))
      _ wMin (List.mem_finRange wMin) hrep_old_false hrep_new
    intro u _ hu
    rw [isClassRep_eq_true_iff] at hu ⊢
    intro v huv
    exact hu v ((same_appendReport_iff F q u v).mp huv).1

/-- Constructive separating indicator channel when `2 ≤ r` and `residueCount F a > 0`:
returns `1` on the first conflicting record `x` and `0` elsewhere. -/
def firstConflictPair {f n r : Nat} (F : Fam f n r) (a : Fin n → Int) : Option (Fin n × Fin n) :=
  let pairs := (List.finRange n).flatMap fun x =>
    ((List.finRange n).filter fun y => sameBool F x y && decide (a x ≠ a y)).map fun y => (x, y)
  pairs.head?

theorem firstConflictPair_some_of_pos {f n r : Nat} (F : Fam f n r) (a : Fin n → Int)
    (hpos : 0 < residueCount F a) :
    ∃ x y : Fin n, firstConflictPair F a = some (x, y) ∧ Same F x y ∧ a x ≠ a y := by
  have hne : residueCount F a ≠ 0 := by omega
  have hnotrec : ¬ Recoverable F a := fun h =>
    hne ((residueCount_eq_zero_iff_recoverable F a).mpr h)
  obtain ⟨x0, y0, hsame0, hne0⟩ := (residue_iff F a).mp hnotrec
  unfold firstConflictPair
  let pairs := (List.finRange n).flatMap fun x =>
    ((List.finRange n).filter fun y => sameBool F x y && decide (a x ≠ a y)).map fun y => (x, y)
  have hmem0 : (x0, y0) ∈ pairs := by
    dsimp only [pairs]
    rw [List.mem_flatMap]
    refine ⟨x0, List.mem_finRange x0, List.mem_map.mpr ⟨y0, ?_, rfl⟩⟩
    rw [List.mem_filter]
    exact ⟨List.mem_finRange y0, by simp [sameBool_eq_true_iff, hsame0, hne0]⟩
  cases hp : pairs with
  | nil => rw [hp] at hmem0; cases hmem0
  | cons p ps =>
    have hmem : p ∈ pairs := by rw [hp]; exact List.Mem.head ps
    dsimp only [pairs] at hmem
    rw [List.mem_flatMap] at hmem
    obtain ⟨x, _, hmy⟩ := hmem
    rcases List.mem_map.mp hmy with ⟨y, hyf, rfl⟩
    rw [List.mem_filter] at hyf
    have hcond := hyf.2
    simp only [Bool.and_eq_true, sameBool_eq_true_iff, decide_eq_true_eq] at hcond
    refine ⟨x, y, ?_, hcond.1, hcond.2⟩
    show pairs.head? = some (x, y)
    rw [hp]; rfl

def firstConflictIndicator {f n r : Nat} (hr : 2 ≤ r) (F : Fam f n r) (a : Fin n → Int) :
    Fin n → Fin r :=
  match firstConflictPair F a with
  | some (x, _) => fun z => if z = x then ⟨1, hr⟩ else ⟨0, by omega⟩
  | none => fun _ => ⟨0, by omega⟩

theorem firstConflictIndicator_separating {f n r : Nat} (hr : 2 ≤ r) (F : Fam f n r)
    (a : Fin n → Int) (hpos : 0 < residueCount F a) :
    SeparatingStep F a (firstConflictIndicator hr F a) := by
  obtain ⟨x, y, hsome, hsame, hne⟩ := firstConflictPair_some_of_pos F a hpos
  refine ⟨x, y, hsame, hne, ?_⟩
  unfold firstConflictIndicator
  rw [hsome]
  have hxy : y ≠ x := fun h => hne (congrArg a h.symm)
  simp only [ite_true, if_neg hxy]
  intro heq
  have hv := congrArg Fin.val heq
  simp at hv

/-- Continuation policy runner: runs any policy supplying a `SeparatingStep` while `R > 0` for `t`
steps, returning the refined family. -/
def runPolicy {n r : Nat} (choose : ∀ {f : Nat}, Fam f n r → Fin n → Fin r) :
    {f : Nat} → Fam f n r → (t : Nat) → Fam (f + t) n r
  | _, F, 0 => F
  | _, F, t + 1 =>
    let F' := runPolicy choose F t
    appendReport F' (choose F')

/-- Continuation policy termination bound (`DER-15020` part 3): ANY policy supplying a
`SeparatingStep` whenever `residueCount > 0` reaches `residueCount = 0` (`Recoverable`) in at most
`n - classCount F_0` steps! -/
theorem continuation_policy_terminates_le_n_sub_classCount {n r : Nat}
    (choose : ∀ {f : Nat}, Fam f n r → Fin n → Fin r) (a : Fin n → Int)
    (hpol : ∀ {f : Nat} (F : Fam f n r), 0 < residueCount F a → SeparatingStep F a (choose F)) :
    ∀ (k : Nat) {f : Nat} (F : Fam f n r), n - classCount F ≤ k →
      residueCount (runPolicy choose F k) a = 0 ∧ Recoverable (runPolicy choose F k) a := by
  intro k
  induction k with
  | zero =>
    intro f F hle
    have hres : residueCount F a = 0 := by
      by_cases h0 : residueCount F a = 0
      · exact h0
      · have hprog := separatingStep_progress F a (choose F) (hpol F (by omega))
        omega
    exact ⟨hres, (residueCount_eq_zero_iff_recoverable F a).mp hres⟩
  | succ k ih =>
    intro f F hle
    by_cases h0 : residueCount F a = 0
    · have hzero_all : ∀ t : Nat, residueCount (runPolicy choose F t) a = 0 := by
        intro t
        induction t with
        | zero => exact h0
        | succ m ihm =>
          have hle_m := residueCount_append_le (runPolicy choose F m) a (choose (runPolicy choose F m))
          change residueCount (appendReport (runPolicy choose F m) (choose (runPolicy choose F m))) a = 0
          omega
      have hz := hzero_all (k + 1)
      exact ⟨hz, (residueCount_eq_zero_iff_recoverable _ a).mp hz⟩
    · have hgrow : ∀ m : Nat,
          residueCount (runPolicy choose F m) a = 0 ∨
          classCount F + m ≤ classCount (runPolicy choose F m) := by
        intro m
        induction m with
        | zero => exact Or.inr (Nat.le_refl _)
        | succ m' ihm' =>
          rcases ihm' with hz | hc
          · left
            have hm := residueCount_append_le (runPolicy choose F m') a (choose (runPolicy choose F m'))
            change residueCount (appendReport (runPolicy choose F m') (choose (runPolicy choose F m'))) a = 0
            omega
          · by_cases hm0 : residueCount (runPolicy choose F m') a = 0
            · left
              have hm := residueCount_append_le (runPolicy choose F m') a (choose (runPolicy choose F m'))
              change residueCount (appendReport (runPolicy choose F m') (choose (runPolicy choose F m'))) a = 0
              omega
            · right
              have hp := separatingStep_progress (runPolicy choose F m') a
                (choose (runPolicy choose F m')) (hpol _ (by omega))
              change classCount F + (m' + 1) ≤
                classCount (appendReport (runPolicy choose F m') (choose (runPolicy choose F m')))
              omega
      rcases hgrow (k + 1) with hz | hc
      · exact ⟨hz, (residueCount_eq_zero_iff_recoverable _ a).mp hz⟩
      · -- At step `k + 1`, `classCount = n`, so `residueCount` must be `0`!
        have hcn : classCount (runPolicy choose F (k + 1)) ≤ n := classCount_le_n _
        by_cases hz : residueCount (runPolicy choose F (k + 1)) a = 0
        · exact ⟨hz, (residueCount_eq_zero_iff_recoverable _ a).mp hz⟩
        · have hp := separatingStep_progress (runPolicy choose F (k + 1)) a
            (choose (runPolicy choose F (k + 1))) (hpol _ (by omega))
          exfalso; omega

/-- Sharpness at `n - 1` (`DER-15020` part 3): singleton indicators on injective `a(i) = i` have
exact residue `(n - t)(n - t - 1)` for every `t ≤ n`. -/
def singletonPrefix (n t : Nat) : Fam t n 2 :=
  fun j x => if x.val = j.val then ⟨1, by decide⟩ else ⟨0, by decide⟩

def idReadout (n : Nat) : Fin n → Int := fun i => (i.val : Int)

theorem singletonPrefix_same_iff (n t : Nat) (x y : Fin n) :
    Same (singletonPrefix n t) x y ↔ (x = y ∨ (t ≤ x.val ∧ t ≤ y.val)) := by
  constructor
  · intro h
    by_cases hx : x.val < t
    · left
      have hj := h ⟨x.val, hx⟩
      unfold singletonPrefix at hj
      simp only [ite_true] at hj
      by_cases hyx : y.val = x.val
      · exact Fin.ext hyx.symm
      · rw [if_neg hyx] at hj
        have hv := congrArg Fin.val hj
        simp at hv
    · by_cases hy : y.val < t
      · left
        have hj := h ⟨y.val, hy⟩
        unfold singletonPrefix at hj
        simp only [ite_true] at hj
        by_cases hxy : x.val = y.val
        · exact Fin.ext hxy
        · rw [if_neg hxy] at hj
          have hv := congrArg Fin.val hj
          simp at hv
      · exact Or.inr ⟨Nat.le_of_not_lt hx, Nat.le_of_not_lt hy⟩
  · rintro (rfl | ⟨hx, hy⟩) j
    · rfl
    · unfold singletonPrefix
      have hj := j.isLt
      rw [if_neg (by omega), if_neg (by omega)]

private theorem finRange_ge_count (n t : Nat) (ht : t ≤ n) :
    ((List.finRange n).filter fun y => decide (t ≤ y.val)).length = n - t := by
  -- Establish `((List.finRange n).filter (fun y => decide (y.val < t))).length = t` first.
  have hlt : ∀ (m k : Nat), k ≤ m →
      ((List.finRange m).filter fun y => decide (y.val < k)).length = k := by
    intro m
    induction m with
    | zero =>
      intro k hk
      cases k with
      | zero => rfl
      | succ _ => omega
    | succ m ih =>
      intro k hk
      cases k with
      | zero =>
        rw [filter_length_eq_zero_iff]
        intro x _; simp
      | succ k' =>
        rw [List.finRange_succ, List.filter_cons]
        simp only [Fin.val_zero, Nat.zero_lt_succ, decide_true, ite_true, List.length_cons]
        have hmap : (((List.finRange m).map Fin.succ).filter fun y => decide (y.val < k' + 1)).length =
            ((List.finRange m).filter fun y => decide (y.val < k')).length := by
          rw [List.filter_map, List.length_map]
          apply congrArg List.length
          apply filter_eq_of_pred_eq
          intro y _
          simp only [Function.comp_def, Fin.val_succ]
          by_cases h : y.val < k'
          · rw [decide_eq_true (by omega), decide_eq_true h]
          · rw [decide_eq_false (by omega), decide_eq_false h]
        rw [hmap, ih k' (by omega)]
  have htot := filter_length_add_not (List.finRange n) (fun y => decide (y.val < t))
  rw [List.length_finRange, hlt n t ht] at htot
  have hflip : ((List.finRange n).filter fun y => !decide (y.val < t)) =
      ((List.finRange n).filter fun y => decide (t ≤ y.val)) := by
    apply filter_eq_of_pred_eq
    intro y _
    by_cases h : y.val < t
    · rw [decide_eq_true h, Bool.not_true, decide_eq_false (by omega)]
    · rw [decide_eq_false h, Bool.not_false, decide_eq_true (by omega)]
  rw [hflip] at htot
  omega

theorem singletonPrefix_residueCount (n t : Nat) (ht : t ≤ n) :
    residueCount (singletonPrefix n t) (idReadout n) = (n - t) * (n - t - 1) := by
  unfold residueCount
  have hrow : ∀ x ∈ List.finRange n,
      ((List.finRange n).filter fun y =>
        sameBool (singletonPrefix n t) x y && decide (idReadout n x ≠ idReadout n y)).length =
      if t ≤ x.val then n - t - 1 else 0 := by
    intro x _
    by_cases hx : t ≤ x.val
    · rw [if_pos hx]
      have hpred : ∀ y ∈ List.finRange n,
          (sameBool (singletonPrefix n t) x y && decide (idReadout n x ≠ idReadout n y)) =
          (decide (t ≤ y.val) && decide (y ≠ x)) := by
        intro y _
        unfold sameBool idReadout
        by_cases hyx : y = x
        · subst hyx; simp
        · have hxy_ne : x ≠ y := fun h => hyx h.symm
          have hne_int : (x.val : Int) ≠ (y.val : Int) := fun h => hxy_ne (Fin.ext (by omega))
          rw [decide_eq_true hne_int, decide_eq_true hyx, Bool.and_true, Bool.and_true]
          by_cases hy : t ≤ y.val
          · rw [decide_eq_true hy,
              decide_eq_true ((singletonPrefix_same_iff n t x y).mpr (Or.inr ⟨hx, hy⟩))]
          · have hnot : ¬ Same (singletonPrefix n t) x y := by
              rw [singletonPrefix_same_iff]
              rintro (h | ⟨_, h2⟩)
              · exact hxy_ne h
              · exact hy h2
            rw [decide_eq_false hy, decide_eq_false hnot]
      rw [filter_eq_of_pred_eq _ _ _ hpred]
      have hge := finRange_ge_count n t ht
      have hsplit : ((List.finRange n).filter fun y => decide (t ≤ y.val) && decide (y ≠ x)).length + 1 =
          ((List.finRange n).filter fun y => decide (t ≤ y.val)).length := by
        have hlt := filter_length_lt_of_imp (List.finRange n)
          (fun y => decide (t ≤ y.val) && decide (y ≠ x))
          (fun y => decide (t ≤ y.val))
          (fun y _ h => (Bool.and_eq_true _ _ |>.mp h).1)
          x (List.mem_finRange x) (by simp) (decide_eq_true hx)
        -- And equality holds since `x` is the unique element dropped.
        have hle2 : ∀ (l : List (Fin n)), l.Nodup →
            ((l.filter fun y => decide (t ≤ y.val)).length) ≤
            ((l.filter fun y => decide (t ≤ y.val) && decide (y ≠ x)).length) + 1 := by
          intro l hnd
          induction l with
          | nil => simp
          | cons a rest ih =>
            rw [List.nodup_cons] at hnd
            simp only [List.filter_cons]
            by_cases hax : a = x
            · subst hax
              have hrest_eq : (rest.filter fun y => decide (t ≤ y.val) && decide (y ≠ a)) =
                  (rest.filter fun y => decide (t ≤ y.val)) := by
                apply filter_eq_of_pred_eq
                intro y hy
                have hne : y ≠ a := fun e => hnd.1 (e ▸ hy)
                simp [hne]
              rw [hrest_eq]
              have hfalse : decide (a ≠ a) = false := decide_eq_false (fun e => e rfl)
              rw [hfalse, Bool.and_false]
              cases decide (t ≤ a.val) <;>
                simp only [Bool.false_eq_true, ite_false, ite_true, List.length_cons] <;> omega
            · have hrest := ih hnd.2
              have htrue : decide (a ≠ x) = true := decide_eq_true hax
              rw [htrue, Bool.and_true]
              cases decide (t ≤ a.val) <;>
                simp only [Bool.false_eq_true, ite_false, ite_true, List.length_cons] <;> omega
        have hup := hle2 (List.finRange n) (List.nodup_finRange n)
        omega
      omega
    · rw [if_neg hx, filter_length_eq_zero_iff]
      intro y _
      unfold sameBool idReadout
      by_cases hyx : x = y
      · subst hyx; simp
      · have hnot : ¬ Same (singletonPrefix n t) x y := by
          rw [singletonPrefix_same_iff]
          rintro (h | ⟨h1, _⟩)
          · exact hyx h
          · exact hx h1
        rw [decide_eq_false hnot, Bool.false_and]
  rw [sum_map_eq_sum_map _ _ _ hrow]
  have hsum_ite : ∀ (l : List (Fin n)) (c : Nat),
      (l.map fun x => if t ≤ x.val then c else 0).sum =
        (l.filter fun x => decide (t ≤ x.val)).length * c := by
    intro l c
    induction l with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      by_cases h : t ≤ a.val
      · rw [if_pos h, decide_eq_true h]
        simp only [ite_true, List.length_cons, ih, Nat.add_mul, Nat.one_mul]; omega
      · rw [if_neg h, decide_eq_false h]
        simp only [Bool.false_eq_true, ite_false, ih]; omega
  rw [hsum_ite, finRange_ge_count n t ht]

theorem singletonPrefix_sharp_n_sub_one (n : Nat) (hn : 2 ≤ n) :
    (∀ t : Nat, t < n - 1 → 0 < residueCount (singletonPrefix n t) (idReadout n) ∧
      ¬ Recoverable (singletonPrefix n t) (idReadout n)) ∧
    residueCount (singletonPrefix n (n - 1)) (idReadout n) = 0 ∧
    Recoverable (singletonPrefix n (n - 1)) (idReadout n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    rw [singletonPrefix_residueCount n t (by omega)]
    have hpos : 0 < (n - t) * (n - t - 1) := Nat.mul_pos (by omega) (by omega)
    refine ⟨hpos, fun hrec => ?_⟩
    have hz := (residueCount_eq_zero_iff_recoverable _ _).mpr hrec
    rw [singletonPrefix_residueCount n t (by omega)] at hz
    omega
  · rw [singletonPrefix_residueCount n (n - 1) (by omega)]
    have h1 : n - (n - 1) - 1 = 0 := by omega
    rw [h1, Nat.mul_zero]
  · rw [← residueCount_eq_zero_iff_recoverable, singletonPrefix_residueCount n (n - 1) (by omega)]
    have h1 : n - (n - 1) - 1 = 0 := by omega
    rw [h1, Nat.mul_zero]

/-! ### 1b. Transcript lower bound `B(D)` and decreasing-multiplicity `alternatingBit` schedule -/

/-- Distinct readout values appearing in record list `xs`, preserving first appearance (`Nodup`). -/
def distinctValsIn {n : Nat} (xs : List (Fin n)) (a : Fin n → Int) : List Int :=
  xs.foldl (fun acc x => if a x ∈ acc then acc else acc ++ [a x]) []

private theorem distinctValsIn_aux_spec {n : Nat} (a : Fin n → Int) (xs : List (Fin n)) :
    ∀ acc : List Int, acc.Nodup →
      let res := xs.foldl (fun acc x => if a x ∈ acc then acc else acc ++ [a x]) acc
      res.Nodup ∧ (∀ v : Int, v ∈ res ↔ v ∈ acc ∨ ∃ x ∈ xs, a x = v) := by
  induction xs with
  | nil =>
    intro acc hnd
    exact ⟨hnd, fun v => ⟨fun h => Or.inl h, fun h => h.elim id (fun ⟨_, hx, _⟩ => by cases hx)⟩⟩
  | cons y rest ih =>
    intro acc hnd
    simp only [List.foldl_cons]
    by_cases hmem : a y ∈ acc
    · rw [if_pos hmem]
      obtain ⟨hnd', hiff⟩ := ih acc hnd
      refine ⟨hnd', fun v => ?_⟩
      rw [hiff]
      constructor
      · rintro (ha | ⟨x, hx, rfl⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨x, List.Mem.tail y hx, rfl⟩
      · rintro (ha | ⟨x, hx, rfl⟩)
        · exact Or.inl ha
        · cases hx with
          | head => exact Or.inl hmem
          | tail _ hxr => exact Or.inr ⟨x, hxr, rfl⟩
    · rw [if_neg hmem]
      have hnd_next : (acc ++ [a y]).Nodup := by
        rw [List.nodup_append]
        refine ⟨hnd, by simp, fun u hu v hv => ?_⟩
        rw [List.mem_singleton] at hv
        subst hv
        intro heq; subst heq; exact hmem hu
      obtain ⟨hnd', hiff⟩ := ih (acc ++ [a y]) hnd_next
      refine ⟨hnd', fun v => ?_⟩
      rw [hiff]
      constructor
      · rintro (ha | ⟨x, hx, rfl⟩)
        · rcases List.mem_append.mp ha with h1 | h2
          · exact Or.inl h1
          · rw [List.mem_singleton] at h2; exact Or.inr ⟨y, List.Mem.head rest, h2.symm⟩
        · exact Or.inr ⟨x, List.Mem.tail y hx, rfl⟩
      · rintro (ha | ⟨x, hx, rfl⟩)
        · exact Or.inl (List.mem_append_left _ ha)
        · cases hx with
          | head => exact Or.inl (List.mem_append_right _ (List.mem_singleton_self _))
          | tail _ hxr => exact Or.inr ⟨x, hxr, rfl⟩

theorem distinctValsIn_nodup {n : Nat} (xs : List (Fin n)) (a : Fin n → Int) :
    (distinctValsIn xs a).Nodup :=
  (distinctValsIn_aux_spec a xs [] List.nodup_nil).1

theorem mem_distinctValsIn_iff {n : Nat} (xs : List (Fin n)) (a : Fin n → Int) (v : Int) :
    v ∈ distinctValsIn xs a ↔ ∃ x ∈ xs, a x = v := by
  unfold distinctValsIn
  have h := (distinctValsIn_aux_spec a xs [] List.nodup_nil).2 v
  simpa using h

/-- Maximum number of distinct readout values occurring inside any single `F`-fibre (`0` at `n = 0`). -/
def maxFibreValues {f n r : Nat} (F : Fam f n r) (a : Fin n → Int) : Nat :=
  ((List.finRange n).map fun x => (distinctValsIn (fibreOf F x) a).length).foldl max 0

/-- Bounded natural binary transcript lower bound `B(d) = min {b ∈ 0..d : d ≤ 2^b}`. -/
def minBits (d : Nat) : Nat :=
  ((List.range (d + 1)).find? fun b => decide (d ≤ 2 ^ b)).getD d

private theorem find_range'_spec (p : Nat → Bool) :
    ∀ (len start b0 : Nat),
      (∀ c, c < start → p c = false) →
      start ≤ b0 → b0 < start + len → p b0 = true →
      (List.range' start len).find? p ≠ none ∧
      ∀ b, (List.range' start len).find? p = some b → p b = true ∧ ∀ c < b, p c = false := by
  intro len
  induction len with
  | zero => intro start b0 _ h1 h2 _; exfalso; omega
  | succ k ih =>
    intro start b0 hprev h1 h2 hpb
    simp only [List.range'_succ, List.find?_cons]
    cases hps : p start with
    | true =>
      refine ⟨(fun h => by cases h), fun b hb => ?_⟩
      injection hb with hbe
      subst hbe
      exact ⟨hps, hprev⟩
    | false =>
      by_cases hbs : b0 = start
      · subst hbs; rw [hpb] at hps; cases hps
      · exact ih (start + 1) b0
          (fun c hc => by
            by_cases hcs : c < start
            · exact hprev c hcs
            · have heq : c = start := by omega
              rw [heq]; exact hps)
          (by omega) (by omega) hpb

theorem le_two_pow_minBits (d : Nat) : d ≤ 2 ^ minBits d := by
  unfold minBits
  have hrange : List.range (d + 1) = List.range' 0 (d + 1) := List.range_eq_range'
  rw [hrange]
  have hspec := find_range'_spec (fun b => decide (d ≤ 2 ^ b)) (d + 1) 0 d
    (fun _ hc => False.elim (by omega)) (Nat.zero_le d) (by omega)
    (decide_eq_true (nat_le_two_pow d))
  cases hf : (List.range' 0 (d + 1)).find? (fun b => decide (d ≤ 2 ^ b)) with
  | none => exact absurd hf hspec.1
  | some b =>
    rw [Option.getD_some]
    exact of_decide_eq_true (hspec.2 b hf).1

theorem minBits_le_of_le_two_pow (d b : Nat) (h : d ≤ 2 ^ b) : minBits d ≤ b := by
  unfold minBits
  have hrange : List.range (d + 1) = List.range' 0 (d + 1) := List.range_eq_range'
  rw [hrange]
  have hspec := find_range'_spec (fun k => decide (d ≤ 2 ^ k)) (d + 1) 0 d
    (fun _ hc => False.elim (by omega)) (Nat.zero_le d) (by omega)
    (decide_eq_true (nat_le_two_pow d))
  cases hf : (List.range' 0 (d + 1)).find? (fun k => decide (d ≤ 2 ^ k)) with
  | none => exact absurd hf hspec.1
  | some b0 =>
    rw [Option.getD_some]
    by_cases hle : b0 ≤ b
    · exact hle
    · have hfalse := (hspec.2 b0 hf).2 b (by omega)
      rw [decide_eq_true h] at hfalse
      cases hfalse

theorem minBits_small_values :
    minBits 0 = 0 ∧ minBits 1 = 0 ∧ minBits 2 = 1 ∧ minBits 4 = 2 ∧ minBits 8 = 3 := by
  decide

/-- Encode a binary vector `Fin b → Fin 2` injectively into `Fin (2 ^ b)`. -/
def bitsToFin : (b : Nat) → (Fin b → Fin 2) → Fin (2 ^ b)
  | 0, _ => ⟨0, by decide⟩
  | b + 1, v =>
    let tail := bitsToFin b (fun j => v ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
    let bit := (v ⟨0, Nat.zero_lt_succ b⟩).val
    ⟨bit + 2 * tail.val, by
      have hbit := (v ⟨0, Nat.zero_lt_succ b⟩).isLt
      have htail := tail.isLt
      rw [Nat.pow_succ]
      omega⟩

theorem bitsToFin_injective (b : Nat) (v1 v2 : Fin b → Fin 2)
    (h : bitsToFin b v1 = bitsToFin b v2) : v1 = v2 := by
  induction b with
  | zero => funext j; exact Fin.elim0 j
  | succ k ih =>
    have hv := congrArg Fin.val h
    simp only [bitsToFin] at hv
    have hb1 := (v1 ⟨0, Nat.zero_lt_succ k⟩).isLt
    have hb2 := (v2 ⟨0, Nat.zero_lt_succ k⟩).isLt
    have hhead : (v1 ⟨0, Nat.zero_lt_succ k⟩).val = (v2 ⟨0, Nat.zero_lt_succ k⟩).val := by omega
    have htail_val :
        (bitsToFin k (fun j => v1 ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)).val =
        (bitsToFin k (fun j => v2 ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)).val := by omega
    have htail := ih _ _ (Fin.ext htail_val)
    funext ⟨idx, hidx⟩
    cases idx with
    | zero => exact Fin.ext hhead
    | succ m => exact congrFun htail ⟨m, Nat.lt_of_succ_lt_succ hidx⟩

/-- Constructive witness lookup for a value `v ∈ distinctValsIn xs a`: picks the first record in `xs`
with readout `v`. -/
private def findRecordWithVal {n : Nat} (xs : List (Fin n)) (a : Fin n → Int) (v : Int)
    (fallback : Fin n) : Fin n :=
  (xs.find? fun y => decide (a y = v)).getD fallback

private theorem findRecordWithVal_spec {n : Nat} (xs : List (Fin n)) (a : Fin n → Int) (v : Int)
    (fallback : Fin n) (hex : ∃ y ∈ xs, a y = v) :
    findRecordWithVal xs a v fallback ∈ xs ∧ a (findRecordWithVal xs a v fallback) = v := by
  induction xs with
  | nil => rcases hex with ⟨_, h, _⟩; cases h
  | cons y rest ih =>
    unfold findRecordWithVal
    simp only [List.find?_cons]
    by_cases hy : a y = v
    · rw [decide_eq_true hy, Option.getD_some]
      exact ⟨List.Mem.head rest, hy⟩
    · rw [decide_eq_false hy]
      have hex' : ∃ z ∈ rest, a z = v := by
        rcases hex with ⟨z, hz, haz⟩
        cases hz with
        | head => exact absurd haz hy
        | tail _ hzr => exact ⟨z, hzr, haz⟩
      obtain ⟨hm, ha⟩ := ih hex'
      exact ⟨List.Mem.tail y hm, ha⟩

/-- Transcript lower bound (`DER-15020` part 4): any `b` binary channels appended to `F` that make
`a` recoverable must satisfy `maxFibreValues F a ≤ 2 ^ b`, hence `minBits (maxFibreValues F a) ≤ b`. -/
theorem transcript_lower_bound {f n r b : Nat} (F : Fam f n r) (a : Fin n → Int)
    (G : Fam b n 2)
    (hrec : ∀ x y : Fin n, Same F x y → (∀ j : Fin b, G j x = G j y) → a x = a y) :
    maxFibreValues F a ≤ 2 ^ b ∧ minBits (maxFibreValues F a) ≤ b := by
  have hle : maxFibreValues F a ≤ 2 ^ b := by
    unfold maxFibreValues
    apply foldl_max_le
    · exact Nat.zero_le _
    · intro d hd
      rcases List.mem_map.mp hd with ⟨x0, _, rfl⟩
      let vals := distinctValsIn (fibreOf F x0) a
      have hnd : vals.Nodup := distinctValsIn_nodup (fibreOf F x0) a
      let enc : Fin vals.length → Fin (2 ^ b) := fun k =>
        let v := vals.get k
        let recK := findRecordWithVal (fibreOf F x0) a v x0
        bitsToFin b (fun j => G j recK)
      apply fin_injective_le vals.length (2 ^ b) enc
      intro k1 k2 heq
      have hG := bitsToFin_injective b _ _ heq
      have hv1 : vals.get k1 ∈ vals := List.get_mem vals k1
      have hv2 : vals.get k2 ∈ vals := List.get_mem vals k2
      have h1 := findRecordWithVal_spec (fibreOf F x0) a (vals.get k1) x0
        ((mem_distinctValsIn_iff (fibreOf F x0) a (vals.get k1)).mp hv1)
      have h2 := findRecordWithVal_spec (fibreOf F x0) a (vals.get k2) x0
        ((mem_distinctValsIn_iff (fibreOf F x0) a (vals.get k2)).mp hv2)
      have hsame12 : Same F (findRecordWithVal (fibreOf F x0) a (vals.get k1) x0)
          (findRecordWithVal (fibreOf F x0) a (vals.get k2) x0) :=
        same_trans (same_symm ((mem_fibreOf_iff F x0 _).mp h1.1))
          ((mem_fibreOf_iff F x0 _).mp h2.1)
      have haeq := hrec _ _ hsame12 (fun j => congrFun hG j)
      rw [h1.2, h2.2] at haeq
      exact nodup_get_inj hnd haeq
  exact ⟨hle, minBits_le_of_le_two_pow _ _ hle⟩

/-- Decreasing insertion sort of `vals : List Int` by weight `w : Int → Nat`. -/
def insertByDesc (w : Int → Nat) (v : Int) : List Int → List Int
  | [] => [v]
  | u :: rest => if w u < w v then v :: u :: rest else u :: insertByDesc w v rest

def sortByDesc (w : Int → Nat) : List Int → List Int
  | [] => []
  | v :: rest => insertByDesc w v (sortByDesc w rest)

/-- Non-increasing predicate on a `List Nat`. -/
def SortedDesc : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => b ≤ a ∧ SortedDesc (b :: rest)

private theorem insertByDesc_perm (w : Int → Nat) (v : Int) (l : List Int) :
    List.Perm (insertByDesc w v l) (v :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons u rest ih =>
    unfold insertByDesc
    by_cases h : w u < w v
    · rw [if_pos h]
    · rw [if_neg h]
      exact (List.Perm.cons u ih).trans (List.Perm.swap v u rest)

private theorem sortByDesc_perm (w : Int → Nat) (l : List Int) :
    List.Perm (sortByDesc w l) l := by
  induction l with
  | nil => exact List.Perm.nil
  | cons v rest ih =>
    unfold sortByDesc
    exact (insertByDesc_perm w v (sortByDesc w rest)).trans (List.Perm.cons v ih)

private theorem insertByDesc_sorted (w : Int → Nat) (v : Int) (l : List Int)
    (hs : SortedDesc (l.map w)) : SortedDesc ((insertByDesc w v l).map w) := by
  induction l with
  | nil => trivial
  | cons u rest ih =>
    unfold insertByDesc
    by_cases h : w u < w v
    · rw [if_pos h]
      exact ⟨Nat.le_of_lt h, hs⟩
    · rw [if_neg h]
      cases rest with
      | nil => exact ⟨by omega, trivial⟩
      | cons z zs =>
        have hzu : w z ≤ w u := hs.1
        have hzs : SortedDesc ((z :: zs).map w) := hs.2
        have ih' := ih hzs
        simp only [insertByDesc] at ih' ⊢
        by_cases hzv : w z < w v
        · rw [if_pos hzv] at ih' ⊢
          exact ⟨by omega, ih'⟩
        · rw [if_neg hzv] at ih' ⊢
          exact ⟨hzu, ih'⟩

private theorem sortByDesc_sorted (w : Int → Nat) (l : List Int) :
    SortedDesc ((sortByDesc w l).map w) := by
  induction l with
  | nil => trivial
  | cons v rest ih => exact insertByDesc_sorted w v (sortByDesc w rest) ih

/-- Even-indexed (0, 2, 4, ...) and odd-indexed (1, 3, 5, ...) subsequences of a list
(structurally recursive pair so zero well-founded-recursion helper uses `Classical.choice`). -/
def splitParity {α : Type} : List α → List α × List α
  | [] => ([], [])
  | x :: rest =>
    let p := splitParity rest
    (x :: p.2, p.1)

def evenSub {α : Type} (l : List α) : List α := (splitParity l).1
def oddSub {α : Type} (l : List α) : List α := (splitParity l).2

private theorem evenSub_nil {α : Type} : evenSub ([] : List α) = [] := rfl
private theorem oddSub_nil {α : Type} : oddSub ([] : List α) = [] := rfl
private theorem evenSub_singleton {α : Type} (x : α) : evenSub [x] = [x] := rfl
private theorem oddSub_singleton {α : Type} (x : α) : oddSub [x] = [] := rfl
private theorem evenSub_cons_cons {α : Type} (x y : α) (rest : List α) :
    evenSub (x :: y :: rest) = x :: evenSub rest := rfl
private theorem oddSub_cons_cons {α : Type} (x y : α) (rest : List α) :
    oddSub (x :: y :: rest) = y :: oddSub rest := rfl

/-- Pure structural 2-step induction on `List α` (via `Nat.rec`, zero `Classical.choice`). -/
private theorem list_two_step_ind {α : Type} (P : List α → Prop)
    (h0 : P []) (h1 : ∀ x, P [x]) (h2 : ∀ x y rest, P rest → P (x :: y :: rest)) :
    ∀ l : List α, P l := by
  have haux : ∀ (k : Nat) (l : List α), l.length ≤ k → P l := by
    intro k
    induction k with
    | zero =>
      intro l hl
      cases l with
      | nil => exact h0
      | cons _ _ => simp at hl
    | succ m ih =>
      intro l hl
      cases l with
      | nil => exact h0
      | cons x rest =>
        cases rest with
        | nil => exact h1 x
        | cons y rest' =>
          exact h2 x y rest' (ih rest' (by simp only [List.length_cons] at hl; omega))
  intro l
  exact haux l.length l (Nat.le_refl _)

private theorem evenSub_map {α β : Type} (f : α → β) (l : List α) :
    evenSub (l.map f) = (evenSub l).map f := by
  refine list_two_step_ind (fun l => evenSub (l.map f) = (evenSub l).map f) rfl (fun _ => rfl) ?_ l
  intro x y rest ih
  simp only [List.map_cons, evenSub_cons_cons, ih]

private theorem oddSub_map {α β : Type} (f : α → β) (l : List α) :
    oddSub (l.map f) = (oddSub l).map f := by
  refine list_two_step_ind (fun l => oddSub (l.map f) = (oddSub l).map f) rfl (fun _ => rfl) ?_ l
  intro x y rest ih
  simp only [List.map_cons, oddSub_cons_cons, ih]

private theorem evenSub_oddSub_lengths {α : Type} (l : List α) :
    2 * (evenSub l).length ≤ l.length + 1 ∧
    2 * (oddSub l).length ≤ l.length := by
  refine list_two_step_ind
    (fun l => 2 * (evenSub l).length ≤ l.length + 1 ∧ 2 * (oddSub l).length ≤ l.length)
    (by simp [evenSub_nil, oddSub_nil]) (fun _ => by simp [evenSub_singleton, oddSub_singleton]) ?_ l
  intro x y rest ih
  simp only [evenSub_cons_cons, oddSub_cons_cons, List.length_cons]
  exact ⟨by omega, by omega⟩

private theorem evenSub_oddSub_perm {α : Type} (l : List α) :
    List.Perm (evenSub l ++ oddSub l) l := by
  refine list_two_step_ind (fun l => List.Perm (evenSub l ++ oddSub l) l)
    List.Perm.nil (fun x => List.Perm.refl [x]) ?_ l
  intro x y rest ih
  simp only [evenSub_cons_cons, oddSub_cons_cons, List.cons_append]
  have hmid : List.Perm (evenSub rest ++ y :: oddSub rest) (y :: (evenSub rest ++ oddSub rest)) :=
    List.perm_middle
  exact List.Perm.cons x (hmid.trans (List.Perm.cons y ih))

/-- Key alternating-sum bound on any non-increasing list of natural numbers `ws`:
`Q ≤ P` and `P - Q ≤ headD ws 0`. -/
private theorem alternating_sum_bounds (ws : List Nat) (hs : SortedDesc ws) :
    (oddSub ws).sum ≤ (evenSub ws).sum ∧
    (evenSub ws).sum - (oddSub ws).sum ≤ ws.headD 0 := by
  refine list_two_step_ind
    (fun ws => SortedDesc ws → (oddSub ws).sum ≤ (evenSub ws).sum ∧
      (evenSub ws).sum - (oddSub ws).sum ≤ ws.headD 0)
    (fun _ => by simp [evenSub_nil, oddSub_nil])
    (fun a _ => by simp [evenSub_singleton, oddSub_singleton])
    ?_ ws hs
  intro a b rest ih hs'
  have hab : b ≤ a := hs'.1
  have hrest := ih (by
    cases rest with
    | nil => trivial
    | cons c cs => exact hs'.2.2)
  have hhead_le : rest.headD 0 ≤ b := by
    cases rest with
    | nil => exact Nat.zero_le b
    | cons c cs => exact hs'.2.1
  simp only [evenSub_cons_cons, oddSub_cons_cons, List.sum_cons, List.headD_cons]
  exact ⟨by omega, by omega⟩

private theorem headD_sq_le_sum_sq (ws : List Nat) :
    ws.headD 0 * ws.headD 0 ≤ (ws.map fun w => w * w).sum := by
  cases ws with
  | nil => simp
  | cons a rest =>
    simp only [List.headD_cons, List.map_cons, List.sum_cons]
    omega

/-- Exact `Nat` identity `2 (P^2 + Q^2) = (P + Q)^2 + (P - Q)^2` when `Q ≤ P`. -/
private theorem nat_parallelogram_sq (P Q : Nat) (hQP : Q ≤ P) :
    2 * (P * P + Q * Q) = (P + Q) * (P + Q) + (P - Q) * (P - Q) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hQP
  have hsub : Q + d - Q = d := by omega
  rw [hsub]
  simp only [Nat.add_mul, Nat.mul_add]
  have hc : Q * d = d * Q := Nat.mul_comm Q d
  omega

/-- Index of first occurrence of `v` in `l`. -/
def indexIn (v : Int) : List Int → Nat
  | [] => 0
  | u :: rest => if u = v then 0 else indexIn v rest + 1

private theorem indexIn_even_iff_mem_evenSub {l : List Int} (hnd : l.Nodup) {v : Int} (hv : v ∈ l) :
    (indexIn v l % 2 = 0 ↔ v ∈ evenSub l) ∧
    (indexIn v l % 2 = 1 ↔ v ∈ oddSub l) := by
  refine list_two_step_ind
    (fun l => l.Nodup → v ∈ l → (indexIn v l % 2 = 0 ↔ v ∈ evenSub l) ∧
      (indexIn v l % 2 = 1 ↔ v ∈ oddSub l))
    (fun _ hv' => by cases hv')
    (fun x _ hv' => by
      rw [List.mem_singleton] at hv'; subst hv'
      simp [indexIn, evenSub_singleton, oddSub_singleton])
    ?_ l hnd hv
  intro x y rest ih hnd' hv'
  rw [List.nodup_cons] at hnd'
  obtain ⟨hx_not, hy_nd⟩ := hnd'
  rw [List.nodup_cons] at hy_nd
  obtain ⟨hy_not, hrest_nd⟩ := hy_nd
  by_cases hvx : x = v
  · subst hvx
    have hnot_odd : x ∉ oddSub (x :: y :: rest) := by
      intro hm
      simp only [oddSub_cons_cons, List.mem_cons] at hm
      rcases hm with rfl | hr
      · exact hx_not (List.Mem.head rest)
      · have : x ∈ evenSub rest ++ oddSub rest := List.mem_append_right _ hr
        exact hx_not (List.Mem.tail y ((evenSub_oddSub_perm rest).mem_iff.mp this))
    simp [indexIn, evenSub_cons_cons, hnot_odd]
  · by_cases hvy : y = v
    · subst hvy
      have hnot_even : y ∉ evenSub (x :: y :: rest) := by
        intro hm
        simp only [evenSub_cons_cons, List.mem_cons] at hm
        rcases hm with rfl | hr
        · exact hvx rfl
        · have : y ∈ evenSub rest ++ oddSub rest := List.mem_append_left _ hr
          exact hy_not ((evenSub_oddSub_perm rest).mem_iff.mp this)
      simp [indexIn, if_neg hvx, oddSub_cons_cons, hnot_even]
    · have hvr : v ∈ rest := by
        rcases List.mem_cons.mp hv' with rfl | h1
        · exact absurd rfl hvx
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact absurd rfl hvy
          · exact h2
      have ih' := ih hrest_nd hvr
      have hidx : indexIn v (x :: y :: rest) = indexIn v rest + 2 := by
        simp [indexIn, if_neg hvx, if_neg hvy]
      rw [hidx]
      simp only [evenSub_cons_cons, oddSub_cons_cons, List.mem_cons, Ne.symm hvx, Ne.symm hvy, false_or]
      have hm0 : (indexIn v rest + 2) % 2 = indexIn v rest % 2 := by omega
      rw [hm0]
      exact ih'

/-- Multiplicity of readout value `v` inside record list `xs`. -/
def valWeight {n : Nat} (xs : List (Fin n)) (a : Fin n → Int) (v : Int) : Nat :=
  (xs.filter fun y => decide (a y = v)).length

private theorem valWeight_cons {n : Nat} (y : Fin n) (rest : List (Fin n)) (a : Fin n → Int) (v : Int) :
    valWeight (y :: rest) a v = valWeight rest a v + if a y = v then 1 else 0 := by
  unfold valWeight
  rw [List.filter_cons]
  by_cases h : a y = v
  · rw [decide_eq_true h, if_pos h]; simp
  · rw [decide_eq_false h, if_neg h]; simp

/-- Residue count restricted to a single record list `xs`. -/
def listResidue {n : Nat} (xs : List (Fin n)) (a : Fin n → Int) : Nat :=
  (xs.map fun x => (xs.filter fun y => decide (a x ≠ a y)).length).sum

/-- Exact partition of `xs.length` by any `Nodup` value list `vals` covering `xs`. -/
private theorem sum_valWeight_eq_length {n : Nat} (xs : List (Fin n)) (a : Fin n → Int)
    (vals : List Int) (hnd : vals.Nodup) (hcov : ∀ x ∈ xs, a x ∈ vals) :
    (vals.map (valWeight xs a)).sum = xs.length := by
  induction xs with
  | nil =>
    simp only [List.length_nil]
    rw [sum_map_eq_zero_iff]
    intro v _; rfl
  | cons y rest ih =>
    have hcov_r : ∀ x ∈ rest, a x ∈ vals := fun x hx => hcov x (List.Mem.tail y hx)
    have hay : a y ∈ vals := hcov y (List.Mem.head rest)
    have hstep : (vals.map (valWeight (y :: rest) a)).sum =
        (vals.map (valWeight rest a)).sum + 1 := by
      clear ih hcov hcov_r
      induction vals with
      | nil => cases hay
      | cons u us ihv =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.sum_cons, valWeight_cons]
        by_cases huy : a y = u
        · rw [if_pos huy]
          have hsame : (us.map (valWeight (y :: rest) a)) = (us.map (valWeight rest a)) := by
            apply List.map_congr_left
            intro v hv
            have hne : a y ≠ v := fun e => hnd.1 (huy ▸ e ▸ hv)
            rw [valWeight_cons, if_neg hne, Nat.add_zero]
          rw [hsame]; omega
        · rw [if_neg huy, Nat.add_zero]
          have hay' : a y ∈ us := by
            rcases List.mem_cons.mp hay with rfl | hr
            · exact absurd rfl huy
            · exact hr
          have hsub := ihv hnd.2 hay'
          omega
    rw [hstep, ih hcov_r, List.length_cons]

/-- Exact sum-of-squares identity on any record list `xs` and covering `Nodup` value list `vals`:
`listResidue xs a + ∑_{v ∈ vals} w(v)^2 = xs.length ^ 2`. -/
private theorem listResidue_add_sumSq_eq_len_sq {n : Nat} (xs : List (Fin n)) (a : Fin n → Int)
    (vals : List Int) (hnd : vals.Nodup) (hcov : ∀ x ∈ xs, a x ∈ vals) :
    listResidue xs a + (vals.map fun v => valWeight xs a v * valWeight xs a v).sum =
      xs.length * xs.length := by
  -- First establish `(xs.map fun x => valWeight xs a (a x)).sum = (vals.map fun v => w v * w v).sum`.
  have hsq : ∀ (ys : List (Fin n)), (∀ x ∈ ys, a x ∈ vals) →
      (ys.map fun x => valWeight xs a (a x)).sum =
      (vals.map fun v => valWeight ys a v * valWeight xs a v).sum := by
    intro ys
    induction ys with
    | nil =>
      intro _
      simp only [List.map_nil, List.sum_nil]
      symm
      rw [sum_map_eq_zero_iff]
      intro v _; simp [valWeight]
    | cons y rest ihy =>
      intro hcy
      have hay : a y ∈ vals := hcy y (List.Mem.head rest)
      have hcr : ∀ x ∈ rest, a x ∈ vals := fun x hx => hcy x (List.Mem.tail y hx)
      simp only [List.map_cons, List.sum_cons, ihy hcr]
      clear ihy hcy hcr hcov
      induction vals with
      | nil => cases hay
      | cons u us ihv =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.sum_cons]
        by_cases huy : a y = u
        · rw [valWeight_cons y rest a u, if_pos huy, ← huy]
          have hsame : (us.map fun v => valWeight (y :: rest) a v * valWeight xs a v) =
              (us.map fun v => valWeight rest a v * valWeight xs a v) := by
            apply List.map_congr_left
            intro v hv
            have hne : a y ≠ v := fun e => hnd.1 (huy ▸ e ▸ hv)
            rw [valWeight_cons, if_neg hne, Nat.add_zero]
          rw [hsame, Nat.add_mul, Nat.one_mul]
          omega
        · rw [valWeight_cons y rest a u, if_neg huy, Nat.add_zero]
          have hay' : a y ∈ us := by
            rcases List.mem_cons.mp hay with rfl | hr
            · exact absurd rfl huy
            · exact hr
          have hsub := ihv hnd.2 hay'
          omega
  have hrow : ∀ x ∈ xs,
      (xs.filter fun y => decide (a x ≠ a y)).length + valWeight xs a (a x) = xs.length := by
    intro x _
    have hcomp := filter_length_add_not xs (fun y => decide (a y = a x))
    have hflip : (xs.filter fun y => !decide (a y = a x)) = (xs.filter fun y => decide (a x ≠ a y)) := by
      apply filter_eq_of_pred_eq
      intro y _
      by_cases h : a y = a x
      · have hnot : ¬ (a x ≠ a y) := fun e => e h.symm
        rw [decide_eq_true h, Bool.not_true, decide_eq_false hnot]
      · have hne : a x ≠ a y := fun e => h e.symm
        rw [decide_eq_false h, Bool.not_false, decide_eq_true hne]
    rw [hflip] at hcomp
    unfold valWeight
    omega
  have hsum := sum_map_eq_sum_map xs
    (fun x => (xs.filter fun y => decide (a x ≠ a y)).length + valWeight xs a (a x))
    (fun _ => xs.length) hrow
  rw [sum_map_add, sum_map_const, hsq xs hcov] at hsum
  exact hsum

/-- Decreasing-multiplicity alternating-bit binary channel (`DER-15020` part 4):
in each current `F`-fibre, sorts distinct readout values by decreasing record multiplicity and
assigns alternating bits `0, 1, 0, 1, ...` inside `Fin r` (`2 ≤ r`). -/
def alternatingBit {f n r : Nat} (hr : 2 ≤ r) (F : Fam f n r) (a : Fin n → Int)
    (x : Fin n) : Fin r :=
  let C := fibreOf F x
  let sorted := sortByDesc (valWeight C a) (distinctValsIn C a)
  if indexIn (a x) sorted % 2 = 1 then ⟨1, hr⟩ else ⟨0, by omega⟩

/-- One-fibre halving theorem for `alternatingBit`: for any single fibre `C`, splitting `C` by
`indexIn (a x) sorted % 2` simultaneously satisfies `2 * (R0 + R1) ≤ R(C)` and `2 * d_b ≤ d + 1`. -/
private theorem single_fibre_alternating_halving {n : Nat} (C : List (Fin n)) (a : Fin n → Int) :
    let sorted := sortByDesc (valWeight C a) (distinctValsIn C a)
    let C0 := C.filter fun x => decide (indexIn (a x) sorted % 2 = 0)
    let C1 := C.filter fun x => decide (indexIn (a x) sorted % 2 = 1)
    2 * (listResidue C0 a + listResidue C1 a) ≤ listResidue C a ∧
    2 * (distinctValsIn C0 a).length ≤ (distinctValsIn C a).length + 1 ∧
    2 * (distinctValsIn C1 a).length ≤ (distinctValsIn C a).length := by
  intro sorted C0 C1
  have hperm : List.Perm sorted (distinctValsIn C a) := sortByDesc_perm _ _
  have hnd : sorted.Nodup := hperm.nodup_iff.mpr (distinctValsIn_nodup C a)
  have hsorted : SortedDesc (sorted.map (valWeight C a)) := sortByDesc_sorted _ _
  have hcov : ∀ x ∈ C, a x ∈ sorted := fun x hx =>
    hperm.mem_iff.mpr ((mem_distinctValsIn_iff C a (a x)).mpr ⟨x, hx, rfl⟩)
  let V0 := evenSub sorted
  let V1 := oddSub sorted
  have hVperm : List.Perm (V0 ++ V1) sorted := evenSub_oddSub_perm sorted
  have hVnd : (V0 ++ V1).Nodup := hVperm.nodup_iff.mpr hnd
  have hV0nd : V0.Nodup := (List.nodup_append.mp hVnd).1
  have hV1nd : V1.Nodup := (List.nodup_append.mp hVnd).2.1
  have hdisj : ∀ v ∈ V0, v ∉ V1 := fun v hv0 hv1 => (List.nodup_append.mp hVnd).2.2 v hv0 v hv1 rfl
  -- Cover & multiplicity preservation on C0 and C1:
  have hcov0 : ∀ x ∈ C0, a x ∈ V0 := by
    intro x hx
    rw [List.mem_filter] at hx
    exact (indexIn_even_iff_mem_evenSub hnd (hcov x hx.1)).1.mp (of_decide_eq_true hx.2)
  have hcov1 : ∀ x ∈ C1, a x ∈ V1 := by
    intro x hx
    rw [List.mem_filter] at hx
    exact (indexIn_even_iff_mem_evenSub hnd (hcov x hx.1)).2.mp (of_decide_eq_true hx.2)
  have hw0 : ∀ v ∈ V0, valWeight C0 a v = valWeight C a v := by
    intro v hv
    unfold valWeight C0
    rw [List.filter_filter]
    congr 1
    apply filter_eq_of_pred_eq
    intro x hx
    by_cases hax : a x = v
    · have hev : indexIn (a x) sorted % 2 = 0 :=
        (indexIn_even_iff_mem_evenSub hnd (hcov x hx)).1.mpr (hax ▸ hv)
      rw [decide_eq_true hax, decide_eq_true hev]; rfl
    · rw [decide_eq_false hax]; rfl
  have hw1 : ∀ v ∈ V1, valWeight C1 a v = valWeight C a v := by
    intro v hv
    unfold valWeight C1
    rw [List.filter_filter]
    congr 1
    apply filter_eq_of_pred_eq
    intro x hx
    by_cases hax : a x = v
    · have hodd : indexIn (a x) sorted % 2 = 1 :=
        (indexIn_even_iff_mem_evenSub hnd (hcov x hx)).2.mpr (hax ▸ hv)
      rw [decide_eq_true hax, decide_eq_true hodd]; rfl
    · rw [decide_eq_false hax]; rfl
  -- Sums P, Q, E0, E1:
  have hP : C0.length = (V0.map (valWeight C a)).sum := by
    rw [← sum_valWeight_eq_length C0 a V0 hV0nd hcov0]
    exact sum_map_eq_sum_map V0 _ _ hw0
  have hQ : C1.length = (V1.map (valWeight C a)).sum := by
    rw [← sum_valWeight_eq_length C1 a V1 hV1nd hcov1]
    exact sum_map_eq_sum_map V1 _ _ hw1
  have hC : C.length = C0.length + C1.length := by
    have htot := filter_length_add_not C (fun x => decide (indexIn (a x) sorted % 2 = 0))
    have hflip : (C.filter fun x => !decide (indexIn (a x) sorted % 2 = 0)) = C1 := by
      apply filter_eq_of_pred_eq
      intro x _
      by_cases h : indexIn (a x) sorted % 2 = 0
      · rw [decide_eq_true h, Bool.not_true, decide_eq_false (by omega)]
      · rw [decide_eq_false h, Bool.not_false, decide_eq_true (by omega)]
    rw [hflip] at htot
    exact htot.symm
  -- Square sums:
  let sq := fun v => valWeight C a v * valWeight C a v
  have hE0 : (V0.map fun v => valWeight C0 a v * valWeight C0 a v).sum = (V0.map sq).sum :=
    sum_map_eq_sum_map V0 _ _ (fun v hv => by simp only [sq, hw0 v hv])
  have hE1 : (V1.map fun v => valWeight C1 a v * valWeight C1 a v).sum = (V1.map sq).sum :=
    sum_map_eq_sum_map V1 _ _ (fun v hv => by simp only [sq, hw1 v hv])
  have hEsum : (V0.map sq).sum + (V1.map sq).sum = (sorted.map sq).sum := by
    rw [← List.sum_append, ← List.map_append]
    exact perm_sum_map sq hVperm
  have hR0 := listResidue_add_sumSq_eq_len_sq C0 a V0 hV0nd hcov0
  have hR1 := listResidue_add_sumSq_eq_len_sq C1 a V1 hV1nd hcov1
  have hRC := listResidue_add_sumSq_eq_len_sq C a sorted hnd hcov
  rw [hE0] at hR0
  rw [hE1] at hR1
  refine ⟨?_, ?_, ?_⟩
  · have halt := alternating_sum_bounds (sorted.map (valWeight C a)) hsorted
    rw [evenSub_map (valWeight C a) sorted, oddSub_map (valWeight C a) sorted, ← hP, ← hQ] at halt
    have hpar := nat_parallelogram_sq C0.length C1.length halt.1
    have hhead_sq : (sorted.map (valWeight C a)).headD 0 * (sorted.map (valWeight C a)).headD 0 ≤
        (sorted.map sq).sum := by
      have hsqmap : ((sorted.map (valWeight C a)).map fun w => w * w) = sorted.map sq := by
        rw [List.map_map]; rfl
      rw [← hsqmap]
      exact headD_sq_le_sum_sq (sorted.map (valWeight C a))
    have hdiff_sq : (C0.length - C1.length) * (C0.length - C1.length) ≤ (sorted.map sq).sum :=
      Nat.le_trans (Nat.mul_le_mul halt.2 halt.2) hhead_sq
    rw [hC] at hRC
    dsimp only [sq] at hR0 hR1 hEsum hdiff_sq
    omega
  · have hsub0 : (distinctValsIn C0 a).length ≤ V0.length :=
      nodup_length_le_of_subset (distinctValsIn_nodup C0 a) fun v hv => by
        obtain ⟨x, hx, rfl⟩ := (mem_distinctValsIn_iff C0 a v).mp hv
        exact hcov0 x hx
    have hlen := evenSub_oddSub_lengths sorted
    rw [hperm.length_eq] at hlen
    change 2 * V0.length ≤ (distinctValsIn C a).length + 1 ∧ 2 * V1.length ≤ (distinctValsIn C a).length at hlen
    omega
  · have hsub1 : (distinctValsIn C1 a).length ≤ V1.length :=
      nodup_length_le_of_subset (distinctValsIn_nodup C1 a) fun v hv => by
        obtain ⟨x, hx, rfl⟩ := (mem_distinctValsIn_iff C1 a v).mp hv
        exact hcov1 x hx
    have hlen := evenSub_oddSub_lengths sorted
    rw [hperm.length_eq] at hlen
    change 2 * V0.length ≤ (distinctValsIn C a).length + 1 ∧ 2 * V1.length ≤ (distinctValsIn C a).length at hlen
    omega

/-- Decompose `residueCount F a` across the disjoint fibres indexed by `classReps F`. -/
private theorem residueCount_eq_sum_classReps {f n r : Nat} (F : Fam f n r) (a : Fin n → Int) :
    residueCount F a = ((classReps F).map fun rep => listResidue (fibreOf F rep) a).sum := by
  -- Every `x ∈ Fin n` lies in `fibreOf F rep` for a UNIQUE `rep ∈ classReps F`!
  let rowCost (x : Fin n) : Nat :=
    ((List.finRange n).filter fun y => sameBool F x y && decide (a x ≠ a y)).length
  have hfibre_cost : ∀ rep : Fin n,
      listResidue (fibreOf F rep) a = ((fibreOf F rep).map rowCost).sum := by
    intro rep
    unfold listResidue
    apply sum_map_eq_sum_map
    intro x hx
    have hrx : Same F rep x := (mem_fibreOf_iff F rep x).mp hx
    unfold rowCost fibreOf
    rw [List.filter_filter]
    congr 1
    apply filter_eq_of_pred_eq
    intro y _
    have hs : sameBool F rep y = sameBool F x y := by
      unfold sameBool
      by_cases h : Same F rep y
      · rw [decide_eq_true h, decide_eq_true (same_trans (same_symm hrx) h)]
      · rw [decide_eq_false h, decide_eq_false (fun hxy => h (same_trans hrx hxy))]
    rw [hs, Bool.and_comm]
  rw [sum_map_eq_sum_map (classReps F) _ _ (fun rep _ => hfibre_cost rep)]
  -- Show `(classReps F).flatMap (fibreOf F)` is a permutation of `List.finRange n`!
  have hflat_perm : List.Perm ((classReps F).flatMap (fibreOf F)) (List.finRange n) := by
    have hnd_reps : (classReps F).Nodup := (List.nodup_finRange n).filter (isClassRep F)
    have hnd_flat : ((classReps F).flatMap (fibreOf F)).Nodup := by
      apply nodup_flatMap_of_disjoint (classReps F) (fibreOf F)
      · intro rep _; exact (List.nodup_finRange n).filter _
      · have hpw : ∀ (l : List (Fin n)), l.Nodup → (∀ r ∈ l, isClassRep F r = true) →
            l.Pairwise (fun r1 r2 => ∀ z, z ∈ fibreOf F r1 → z ∉ fibreOf F r2) := by
          intro l hnd hl
          induction l with
          | nil => exact List.Pairwise.nil
          | cons r1 rs ih =>
            rw [List.nodup_cons] at hnd
            rw [List.pairwise_cons]
            refine ⟨fun r2 hr2 z hz1 hz2 => ?_,
              ih hnd.2 (fun r hr => hl r (List.Mem.tail r1 hr))⟩
            have h12 : Same F r1 r2 :=
              same_trans ((mem_fibreOf_iff F r1 z).mp hz1)
                (same_symm ((mem_fibreOf_iff F r2 z).mp hz2))
            have hle1 := (isClassRep_eq_true_iff F r1).mp (hl r1 (List.Mem.head rs)) r2 h12
            have hle2 := (isClassRep_eq_true_iff F r2).mp (hl r2 (List.Mem.tail r1 hr2)) r1 (same_symm h12)
            have heq : r1 = r2 := Fin.ext (by omega)
            exact hnd.1 (heq ▸ hr2)
        exact hpw (classReps F) hnd_reps (fun r hr => (List.mem_filter.mp hr).2)
    have hmem_iff : ∀ x : Fin n, x ∈ (classReps F).flatMap (fibreOf F) ↔ x ∈ List.finRange n := by
      intro x
      simp only [List.mem_finRange, iff_true, List.mem_flatMap]
      let rep := leastInPred (fun z => sameBool F x z) x
      have hspec := leastInPred_spec (fun z => sameBool F x z) x
        ((sameBool_eq_true_iff F x x).mpr (same_refl F x))
      have hxrep : Same F x rep := (sameBool_eq_true_iff F x rep).mp hspec.1
      refine ⟨rep, ?_, (mem_fibreOf_iff F rep x).mpr (same_symm hxrep)⟩
      unfold classReps
      rw [List.mem_filter]
      refine ⟨List.mem_finRange rep, (isClassRep_eq_true_iff F rep).mpr fun z hrz => ?_⟩
      exact hspec.2 z ((sameBool_eq_true_iff F x z).mpr (same_trans hxrep hrz))
    exact perm_of_nodup_mem_iff hnd_flat (List.nodup_finRange n) hmem_iff
  have hsum_flat : ∀ (l : List (Fin n)),
      (l.map fun rep => ((fibreOf F rep).map rowCost).sum).sum =
      ((l.flatMap (fibreOf F)).map rowCost).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append, ih]
  rw [hsum_flat]
  exact (perm_sum_map rowCost hflat_perm).symm

/-- Simultaneous pair-halving AND value-halving for `alternatingBit` (`DER-15020` part 4):
1. `2 * residueCount (appendReport F (alternatingBit hr F a)) a ≤ residueCount F a`
2. `2 * maxFibreValues (appendReport F (alternatingBit hr F a)) a ≤ maxFibreValues F a + 1`. -/
theorem alternatingBit_simultaneous_halving {f n r : Nat} (hr : 2 ≤ r)
    (F : Fam f n r) (a : Fin n → Int) :
    2 * residueCount (appendReport F (alternatingBit hr F a)) a ≤ residueCount F a ∧
    2 * maxFibreValues (appendReport F (alternatingBit hr F a)) a ≤ maxFibreValues F a + 1 := by
  let q := alternatingBit hr F a
  let F' := appendReport F q
  -- Inside each fibre `C = fibreOf F rep`, `F'` splits `C` into `C0` and `C1`.
  have hbit_eq : ∀ (rep x : Fin n), Same F rep x →
      let C := fibreOf F rep
      let sorted := sortByDesc (valWeight C a) (distinctValsIn C a)
      (q x = ⟨0, by omega⟩ ↔ indexIn (a x) sorted % 2 = 0) ∧
      (q x = ⟨1, hr⟩ ↔ indexIn (a x) sorted % 2 = 1) := by
    intro rep x hrx
    dsimp only [q, alternatingBit]
    rw [← fibreOf_eq_of_same F hrx]
    by_cases h1 : indexIn (a x) (sortByDesc (valWeight (fibreOf F rep) a) (distinctValsIn (fibreOf F rep) a)) % 2 = 1
    · rw [if_pos h1]
      constructor
      · constructor
        · intro heq; have := congrArg Fin.val heq; simp at this
        · intro h0; exfalso; omega
      · exact ⟨fun _ => h1, fun _ => rfl⟩
    · rw [if_neg h1]
      constructor
      · exact ⟨fun _ => by omega, fun _ => rfl⟩
      · constructor
        · intro heq; have := congrArg Fin.val heq; simp at this
        · intro h; exfalso; omega
  constructor
  · -- Part 1: `2 * residueCount F' a ≤ residueCount F a`.
    -- Decompose `residueCount F' a` across `classReps F`!
    have hsplit_sum :
        residueCount F' a =
        ((classReps F).map fun rep =>
          let C := fibreOf F rep
          let sorted := sortByDesc (valWeight C a) (distinctValsIn C a)
          listResidue (C.filter fun x => decide (indexIn (a x) sorted % 2 = 0)) a +
          listResidue (C.filter fun x => decide (indexIn (a x) sorted % 2 = 1)) a).sum := by
      -- For each `x ∈ fibreOf F rep`, row cost in `F'` equals row cost in `C0` (if bit 0) or `C1` (if bit 1).
      let rowF' (x : Fin n) : Nat :=
        ((List.finRange n).filter fun y => sameBool F' x y && decide (a x ≠ a y)).length
      have hrep_eq : ∀ rep : Fin n,
          let C := fibreOf F rep
          let sorted := sortByDesc (valWeight C a) (distinctValsIn C a)
          let C0 := C.filter fun x => decide (indexIn (a x) sorted % 2 = 0)
          let C1 := C.filter fun x => decide (indexIn (a x) sorted % 2 = 1)
          listResidue C0 a + listResidue C1 a = (C.map rowF').sum := by
        intro rep C sorted C0 C1
        have hC0_row : listResidue C0 a = (C0.map rowF').sum := by
          unfold listResidue
          apply sum_map_eq_sum_map
          intro x hx
          have hxC : x ∈ C := (List.mem_filter.mp hx).1
          have hrx : Same F rep x := (mem_fibreOf_iff F rep x).mp hxC
          have hx0 : indexIn (a x) sorted % 2 = 0 := of_decide_eq_true (List.mem_filter.mp hx).2
          have hqx : q x = ⟨0, by omega⟩ := (hbit_eq rep x hrx).1.mpr hx0
          dsimp only [C0, C, rowF']
          unfold fibreOf
          rw [List.filter_filter, List.filter_filter]
          congr 1
          apply filter_eq_of_pred_eq
          intro y _
          by_cases hry : Same F rep y
          · have hxy : Same F x y := same_trans (same_symm hrx) hry
            have hqy0 := (hbit_eq rep y hry).1
            have hsameF' : sameBool F' x y = decide (indexIn (a y) sorted % 2 = 0) := by
              unfold sameBool
              by_cases hy0 : indexIn (a y) sorted % 2 = 0
              · rw [decide_eq_true hy0]
                exact decide_eq_true ((same_appendReport_iff F q x y).mpr ⟨hxy, hqx.trans (hqy0.mpr hy0).symm⟩)
              · rw [decide_eq_false hy0]
                refine decide_eq_false fun hs => hy0 (hqy0.mp ?_)
                exact ((same_appendReport_iff F q x y).mp hs).2.symm.trans hqx
            rw [(sameBool_eq_true_iff F rep y).mpr hry, Bool.and_true, hsameF', Bool.and_comm]
          · have hxy_not : ¬ Same F x y := fun h => hry (same_trans hrx h)
            have hF'_not : ¬ Same F' x y := fun h => hxy_not ((same_appendReport_iff F q x y).mp h).1
            have hf1 : sameBool F rep y = false := decide_eq_false hry
            have hf2 : sameBool F' x y = false := decide_eq_false hF'_not
            rw [hf1, hf2, Bool.and_false, Bool.false_and]
        have hC1_row : listResidue C1 a = (C1.map rowF').sum := by
          unfold listResidue
          apply sum_map_eq_sum_map
          intro x hx
          have hxC : x ∈ C := (List.mem_filter.mp hx).1
          have hrx : Same F rep x := (mem_fibreOf_iff F rep x).mp hxC
          have hx1 : indexIn (a x) sorted % 2 = 1 := of_decide_eq_true (List.mem_filter.mp hx).2
          have hqx : q x = ⟨1, hr⟩ := (hbit_eq rep x hrx).2.mpr hx1
          dsimp only [C1, C, rowF']
          unfold fibreOf
          rw [List.filter_filter, List.filter_filter]
          congr 1
          apply filter_eq_of_pred_eq
          intro y _
          by_cases hry : Same F rep y
          · have hxy : Same F x y := same_trans (same_symm hrx) hry
            have hqy1 := (hbit_eq rep y hry).2
            have hsameF' : sameBool F' x y = decide (indexIn (a y) sorted % 2 = 1) := by
              unfold sameBool
              by_cases hy1 : indexIn (a y) sorted % 2 = 1
              · rw [decide_eq_true hy1]
                exact decide_eq_true ((same_appendReport_iff F q x y).mpr ⟨hxy, hqx.trans (hqy1.mpr hy1).symm⟩)
              · rw [decide_eq_false hy1]
                refine decide_eq_false fun hs => hy1 (hqy1.mp ?_)
                exact ((same_appendReport_iff F q x y).mp hs).2.symm.trans hqx
            rw [(sameBool_eq_true_iff F rep y).mpr hry, Bool.and_true, hsameF', Bool.and_comm]
          · have hxy_not : ¬ Same F x y := fun h => hry (same_trans hrx h)
            have hF'_not : ¬ Same F' x y := fun h => hxy_not ((same_appendReport_iff F q x y).mp h).1
            have hf1 : sameBool F rep y = false := decide_eq_false hry
            have hf2 : sameBool F' x y = false := decide_eq_false hF'_not
            rw [hf1, hf2, Bool.and_false, Bool.false_and]
        rw [hC0_row, hC1_row]
        -- Show `(C0.map rowF').sum + (C1.map rowF').sum = (C.map rowF').sum`:
        have hpart : ∀ (l : List (Fin n)),
            ((l.filter fun x => decide (indexIn (a x) sorted % 2 = 0)).map rowF').sum +
            ((l.filter fun x => decide (indexIn (a x) sorted % 2 = 1)).map rowF').sum =
            (l.map rowF').sum := by
          intro l
          induction l with
          | nil => rfl
          | cons u us ih =>
            simp only [List.filter_cons, List.map_cons, List.sum_cons]
            by_cases h0 : indexIn (a u) sorted % 2 = 0
            · rw [decide_eq_true h0, decide_eq_false (by omega)]
              simp only [Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.sum_cons]; omega
            · rw [decide_eq_false h0, decide_eq_true (by omega)]
              simp only [Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.sum_cons]; omega
        exact hpart C
      rw [sum_map_eq_sum_map (classReps F) _ _ (fun rep _ => hrep_eq rep)]
      -- Now reassemble `((classReps F).map fun rep => ((fibreOf F rep).map rowF').sum).sum = residueCount F' a`
      have hflat_perm : List.Perm ((classReps F).flatMap (fibreOf F)) (List.finRange n) := by
        have hnd_reps : (classReps F).Nodup := (List.nodup_finRange n).filter (isClassRep F)
        have hnd_flat : ((classReps F).flatMap (fibreOf F)).Nodup := by
          apply nodup_flatMap_of_disjoint (classReps F) (fibreOf F)
          · intro rep _; exact (List.nodup_finRange n).filter _
          · have hpw : ∀ (l : List (Fin n)), l.Nodup → (∀ r ∈ l, isClassRep F r = true) →
                l.Pairwise (fun r1 r2 => ∀ z, z ∈ fibreOf F r1 → z ∉ fibreOf F r2) := by
              intro l hnd hl
              induction l with
              | nil => exact List.Pairwise.nil
              | cons r1 rs ih =>
                rw [List.nodup_cons] at hnd
                rw [List.pairwise_cons]
                refine ⟨fun r2 hr2 z hz1 hz2 => ?_,
                  ih hnd.2 (fun r hr => hl r (List.Mem.tail r1 hr))⟩
                have h12 : Same F r1 r2 :=
                  same_trans ((mem_fibreOf_iff F r1 z).mp hz1)
                    (same_symm ((mem_fibreOf_iff F r2 z).mp hz2))
                have hle1 := (isClassRep_eq_true_iff F r1).mp (hl r1 (List.Mem.head rs)) r2 h12
                have hle2 := (isClassRep_eq_true_iff F r2).mp (hl r2 (List.Mem.tail r1 hr2)) r1 (same_symm h12)
                exact hnd.1 ((Fin.ext (by omega) : r1 = r2) ▸ hr2)
            exact hpw (classReps F) hnd_reps (fun r hr => (List.mem_filter.mp hr).2)
        have hmem_iff : ∀ x : Fin n, x ∈ (classReps F).flatMap (fibreOf F) ↔ x ∈ List.finRange n := by
          intro x
          simp only [List.mem_finRange, iff_true, List.mem_flatMap]
          let rep := leastInPred (fun z => sameBool F x z) x
          have hspec := leastInPred_spec (fun z => sameBool F x z) x
            ((sameBool_eq_true_iff F x x).mpr (same_refl F x))
          have hxrep : Same F x rep := (sameBool_eq_true_iff F x rep).mp hspec.1
          refine ⟨rep, ?_, (mem_fibreOf_iff F rep x).mpr (same_symm hxrep)⟩
          unfold classReps
          rw [List.mem_filter]
          refine ⟨List.mem_finRange rep, (isClassRep_eq_true_iff F rep).mpr fun z hrz => ?_⟩
          exact hspec.2 z ((sameBool_eq_true_iff F x z).mpr (same_trans hxrep hrz))
        exact perm_of_nodup_mem_iff hnd_flat (List.nodup_finRange n) hmem_iff
      have hsum_flat : ∀ (l : List (Fin n)),
          (l.map fun rep => ((fibreOf F rep).map rowF').sum).sum =
          ((l.flatMap (fibreOf F)).map rowF').sum := by
        intro l
        induction l with
        | nil => rfl
        | cons u us ih =>
          simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append, ih]
      rw [hsum_flat]
      exact (perm_sum_map rowF' hflat_perm).symm
    rw [hsplit_sum, residueCount_eq_sum_classReps F a, ← sum_map_mul_left]
    apply sum_map_le_sum_map
    intro rep _
    exact (single_fibre_alternating_halving (fibreOf F rep) a).1
  · -- Part 2: `2 * maxFibreValues F' a ≤ maxFibreValues F a + 1`.
    have hmax_le : maxFibreValues F' a ≤ (maxFibreValues F a + 1) / 2 := by
      let B : Nat := (maxFibreValues F a + 1) / 2
      change maxFibreValues F' a ≤ B
      unfold maxFibreValues
      apply foldl_max_le
      · exact Nat.zero_le B
      · intro d hd
        rcases List.mem_map.mp hd with ⟨x, _, rfl⟩
        let C := fibreOf F x
        let sorted := sortByDesc (valWeight C a) (distinctValsIn C a)
        have hsingle := single_fibre_alternating_halving C a
        have hx_le : (distinctValsIn C a).length ≤ maxFibreValues F a := by
          unfold maxFibreValues
          exact foldl_max_ge_mem _ 0 (List.mem_map.mpr ⟨x, List.mem_finRange x, rfl⟩)
        have hB_def : B = (maxFibreValues F a + 1) / 2 := rfl
        by_cases h0 : indexIn (a x) sorted % 2 = 0
        · have hqx : q x = ⟨0, by omega⟩ := (hbit_eq x x (same_refl F x)).1.mpr h0
          have hfeq : fibreOf F' x = C.filter fun y => decide (indexIn (a y) sorted % 2 = 0) := by
            dsimp only [C]
            unfold fibreOf
            rw [List.filter_filter]
            apply filter_eq_of_pred_eq
            intro y _
            by_cases hxy : Same F x y
            · have hqy := (hbit_eq x y hxy).1
              rw [(sameBool_eq_true_iff F x y).mpr hxy, Bool.and_true]
              unfold sameBool
              by_cases hy0 : indexIn (a y) sorted % 2 = 0
              · rw [decide_eq_true hy0, decide_eq_true ((same_appendReport_iff F q x y).mpr ⟨hxy, hqx.trans (hqy.mpr hy0).symm⟩)]
              · rw [decide_eq_false hy0, decide_eq_false (fun hs => hy0 (hqy.mp (((same_appendReport_iff F q x y).mp hs).2.symm.trans hqx)))]
            · have hF'not : ¬ Same F' x y := fun hs => hxy ((same_appendReport_iff F q x y).mp hs).1
              have hf1 : sameBool F x y = false := decide_eq_false hxy
              have hf2 : sameBool F' x y = false := decide_eq_false hF'not
              rw [hf1, hf2, Bool.and_false]
          rw [hfeq]
          have h2 : 2 * (distinctValsIn (C.filter fun y => decide (indexIn (a y) sorted % 2 = 0)) a).length ≤
              (distinctValsIn C a).length + 1 := hsingle.2.1
          omega
        · have h1 : indexIn (a x) sorted % 2 = 1 := by omega
          have hqx : q x = ⟨1, hr⟩ := (hbit_eq x x (same_refl F x)).2.mpr h1
          have hfeq : fibreOf F' x = C.filter fun y => decide (indexIn (a y) sorted % 2 = 1) := by
            dsimp only [C]
            unfold fibreOf
            rw [List.filter_filter]
            apply filter_eq_of_pred_eq
            intro y _
            by_cases hxy : Same F x y
            · have hqy := (hbit_eq x y hxy).2
              rw [(sameBool_eq_true_iff F x y).mpr hxy, Bool.and_true]
              unfold sameBool
              by_cases hy1 : indexIn (a y) sorted % 2 = 1
              · rw [decide_eq_true hy1, decide_eq_true ((same_appendReport_iff F q x y).mpr ⟨hxy, hqx.trans (hqy.mpr hy1).symm⟩)]
              · rw [decide_eq_false hy1, decide_eq_false (fun hs => hy1 (hqy.mp (((same_appendReport_iff F q x y).mp hs).2.symm.trans hqx)))]
            · have hF'not : ¬ Same F' x y := fun hs => hxy ((same_appendReport_iff F q x y).mp hs).1
              have hf1 : sameBool F x y = false := decide_eq_false hxy
              have hf2 : sameBool F' x y = false := decide_eq_false hF'not
              rw [hf1, hf2, Bool.and_false]
          rw [hfeq]
          have h2 : 2 * (distinctValsIn (C.filter fun y => decide (indexIn (a y) sorted % 2 = 1)) a).length ≤
              (distinctValsIn C a).length := hsingle.2.2
          omega
    change maxFibreValues (appendReport F (alternatingBit hr F a)) a ≤ (maxFibreValues F a + 1) / 2 at hmax_le
    omega

/-- Iterated `alternatingBit` schedule for `t` appended binary channels. -/
def iterAlternating {f n r : Nat} (hr : 2 ≤ r) (F : Fam f n r) (a : Fin n → Int) :
    (t : Nat) → Fam (f + t) n r
  | 0 => F
  | t + 1 =>
    let cur := iterAlternating hr F a t
    appendReport cur (alternatingBit hr cur a)

/-- Exponential residue decay `2^t * R_t ≤ R_0` under `iterAlternating` (`DER-15020` part 4). -/
theorem iterAlternating_residue_exp_decay {f n r : Nat} (hr : 2 ≤ r)
    (F : Fam f n r) (a : Fin n → Int) (t : Nat) :
    2 ^ t * residueCount (iterAlternating hr F a t) a ≤ residueCount F a := by
  induction t with
  | zero => simp [iterAlternating]
  | succ k ih =>
    have hstep := (alternatingBit_simultaneous_halving hr (iterAlternating hr F a k) a).1
    change 2 * residueCount (iterAlternating hr F a (k + 1)) a ≤
      residueCount (iterAlternating hr F a k) a at hstep
    have hmul : 2 ^ k * (2 * residueCount (iterAlternating hr F a (k + 1)) a) ≤
        2 ^ k * residueCount (iterAlternating hr F a k) a :=
      Nat.mul_le_mul_left (2 ^ k) hstep
    have hpow : 2 ^ (k + 1) * residueCount (iterAlternating hr F a (k + 1)) a =
        2 ^ k * (2 * residueCount (iterAlternating hr F a (k + 1)) a) := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    rw [hpow]
    exact Nat.le_trans hmul ih

/-- Value-count halving across `t` steps: `maxFibreValues F a ≤ 2^t → maxFibreValues F_t a ≤ 1`. -/
theorem iterAlternating_maxFibreValues_le_one {f n r : Nat} (hr : 2 ≤ r)
    (F : Fam f n r) (a : Fin n → Int) (t : Nat) (hD : maxFibreValues F a ≤ 2 ^ t) :
    maxFibreValues (iterAlternating hr F a t) a ≤ 1 := by
  -- Show by induction on `k ≤ t` that `maxFibreValues F_k a ≤ 2^(t - k)`.
  have hinv : ∀ (k : Nat), k ≤ t →
      maxFibreValues (iterAlternating hr F a k) a ≤ 2 ^ (t - k) := by
    intro k
    induction k with
    | zero => intro _; simpa [iterAlternating] using hD
    | succ m ihm =>
      intro hle
      have hprev := ihm (by omega)
      have hstep := (alternatingBit_simultaneous_halving hr (iterAlternating hr F a m) a).2
      change 2 * maxFibreValues (iterAlternating hr F a (m + 1)) a ≤
        maxFibreValues (iterAlternating hr F a m) a + 1 at hstep
      have hpow : 2 ^ (t - m) = 2 * 2 ^ (t - (m + 1)) := by
        have heq : t - m = (t - (m + 1)) + 1 := by omega
        rw [heq, Nat.pow_succ, Nat.mul_comm]
      omega
  have hend := hinv t (Nat.le_refl t)
  simp only [Nat.sub_self, Nat.pow_zero] at hend
  exact hend

/-- `maxFibreValues F a ≤ 1` forces `residueCount F a = 0` and `Recoverable F a`. -/
theorem recoverable_of_maxFibreValues_le_one {f n r : Nat} (F : Fam f n r) (a : Fin n → Int)
    (h1 : maxFibreValues F a ≤ 1) :
    residueCount F a = 0 ∧ Recoverable F a := by
  have hrec : Recoverable F a := by
    rw [closure_iff]
    intro x y hxy
    have hlen : (distinctValsIn (fibreOf F x) a).length ≤ 1 := by
      have hm : (distinctValsIn (fibreOf F x) a).length ≤ maxFibreValues F a := by
        unfold maxFibreValues
        exact foldl_max_ge_mem _ 0 (List.mem_map.mpr ⟨x, List.mem_finRange x, rfl⟩)
      omega
    have hmx : a x ∈ distinctValsIn (fibreOf F x) a :=
      (mem_distinctValsIn_iff _ a _).mpr ⟨x, (mem_fibreOf_iff F x x).mpr (same_refl F x), rfl⟩
    have hmy : a y ∈ distinctValsIn (fibreOf F x) a :=
      (mem_distinctValsIn_iff _ a _).mpr ⟨y, (mem_fibreOf_iff F x y).mpr hxy, rfl⟩
    cases hd : distinctValsIn (fibreOf F x) a with
    | nil => rw [hd] at hmx; cases hmx
    | cons u us =>
      cases us with
      | nil =>
        rw [hd, List.mem_singleton] at hmx hmy
        exact hmx.trans hmy.symm
      | cons _ _ =>
        rw [hd] at hlen
        simp at hlen
  exact ⟨(residueCount_eq_zero_iff_recoverable F a).mpr hrec, hrec⟩

/-- Exact instance-optimal binary termination (`DER-15020` part 4): `iterAlternating` reaches
`residueCount = 0` (`Recoverable`) at exact step `B(D) = minBits (maxFibreValues F a)`. -/
theorem iterAlternating_exact_optimal_termination {f n r : Nat} (hr : 2 ≤ r)
    (F : Fam f n r) (a : Fin n → Int) :
    residueCount (iterAlternating hr F a (minBits (maxFibreValues F a))) a = 0 ∧
    Recoverable (iterAlternating hr F a (minBits (maxFibreValues F a))) a :=
  recoverable_of_maxFibreValues_le_one _ _
    (iterAlternating_maxFibreValues_le_one hr F a (minBits (maxFibreValues F a))
      (le_two_pow_minBits (maxFibreValues F a)))

/-- Concrete `(4, 4, 4, 4, 1, 1, 1, 1)` multiplicity countercheck (`n = 20, d = 8`):
initial residue `332`, naive value-count heavy/light split `204 > 166` (fails pair-halving),
decreasing-multiplicity `alternatingBit` `132 ≤ 166`, and `B(8) = 3` -> `R_3 = 0`. -/
def mult20Readout : Fin 20 → Int
  | ⟨i, _⟩ =>
    if i < 4 then 0
    else if i < 8 then 1
    else if i < 12 then 2
    else if i < 16 then 3
    else if i = 16 then 4
    else if i = 17 then 5
    else if i = 18 then 6
    else 7

def initEmptyFam (n : Nat) : Fam 0 n 2 := fun j => Fin.elim0 j

def naiveHeavyLightBit : Fin 20 → Fin 2 :=
  fun x => if mult20Readout x < 4 then ⟨0, by decide⟩ else ⟨1, by decide⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
theorem mult20_countercheck_certified :
    residueCount (initEmptyFam 20) mult20Readout = 332 ∧
    residueCount (appendReport (initEmptyFam 20) naiveHeavyLightBit) mult20Readout = 204 ∧
    2 * residueCount (appendReport (initEmptyFam 20) naiveHeavyLightBit) mult20Readout >
      residueCount (initEmptyFam 20) mult20Readout ∧
    residueCount (appendReport (initEmptyFam 20)
      (alternatingBit (by decide) (initEmptyFam 20) mult20Readout)) mult20Readout = 132 ∧
    2 * residueCount (appendReport (initEmptyFam 20)
      (alternatingBit (by decide) (initEmptyFam 20) mult20Readout)) mult20Readout ≤
      residueCount (initEmptyFam 20) mult20Readout ∧
    maxFibreValues (initEmptyFam 20) mult20Readout = 8 ∧
    minBits (maxFibreValues (initEmptyFam 20) mult20Readout) = 3 ∧
    residueCount (iterAlternating (by decide) (initEmptyFam 20) mult20Readout 3) mult20Readout = 0 := by
  decide

/-! ## 2. `DER-15021`: Fixed-population sample coverage (Regime B) vs drift stalls (Regime C) -/

/-- Rational helpers over `FiniteHermitianization.Q`. -/
def natToQ (k : Nat) : Q := Q.ofInt (Int.ofNat k)

def qPow (x : Q) : Nat → Q
  | 0 => 1
  | k + 1 => x * qPow x k

def sumQ : List Q → Q
  | [] => 0
  | x :: xs => x + sumQ xs

def minQ (a b : Q) : Q := if a ≤ b then a else b

private theorem q_le_refl (a : Q) : a ≤ a := by
  induction a using Quotient.ind with
  | _ a => change a.num * a.den ≤ a.num * a.den; exact Int.le_refl _

private theorem q_le_trans {a b c : Q} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  rw [Q.le_iff_sub_nonneg] at h1 h2 ⊢
  have hid : c - a = (b - a) + (c - b) := by rat_ring
  rw [hid]
  exact Q.add_nonneg h1 h2

private theorem q_add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  rw [Q.le_iff_sub_nonneg] at h1 h2 ⊢
  have hid : (b + d) - (a + c) = (b - a) + (d - c) := by rat_ring
  rw [hid]
  exact Q.add_nonneg h1 h2

private theorem q_mul_le_mul_of_nonneg_left {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  rw [Q.le_iff_sub_nonneg] at h ⊢
  have hid : c * b - c * a = c * (b - a) := by rat_ring
  rw [hid]
  exact Q.mul_nonneg hc h

private theorem q_mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [Q.mul_comm a c, Q.mul_comm b c]
  exact q_mul_le_mul_of_nonneg_left h hc

private theorem natToQ_nonneg (k : Nat) : 0 ≤ natToQ k := by
  change (0 : Int) * 1 ≤ (Int.ofNat k) * 1
  simp only [Int.ofNat_eq_natCast]
  omega

private theorem natToQ_pos {k : Nat} (hk : 0 < k) : 0 < natToQ k := by
  change (0 : Int) * 1 < (Int.ofNat k) * 1
  simp only [Int.ofNat_eq_natCast]
  omega

private theorem natToQ_add (a b : Nat) : natToQ (a + b) = natToQ a + natToQ b := by
  unfold natToQ Q.ofInt
  apply Quotient.sound
  change Int.ofNat (a + b) * (1 * 1) = (Int.ofNat a * 1 + Int.ofNat b * 1) * 1
  simp only [Int.ofNat_eq_natCast]
  omega

private theorem natToQ_mul (a b : Nat) : natToQ (a * b) = natToQ a * natToQ b := by
  unfold natToQ Q.ofInt
  apply Quotient.sound
  change Int.ofNat (a * b) * (1 * 1) = (Int.ofNat a * Int.ofNat b) * 1
  simp only [Int.ofNat_eq_natCast, Int.natCast_mul, Int.mul_one]

private theorem natToQ_le {a b : Nat} (h : a ≤ b) : natToQ a ≤ natToQ b := by
  change (Int.ofNat a) * 1 ≤ (Int.ofNat b) * 1
  simp only [Int.ofNat_eq_natCast]
  omega

/-- Upper bound `residueCount F a ≤ n * n` (at most `n^2` ordered pairs). -/
theorem residueCount_le_sq {f n r : Nat} (F : Fam f n r) (a : Fin n → Int) :
    residueCount F a ≤ n * n := by
  unfold residueCount
  have hrow : ∀ x ∈ List.finRange n,
      ((List.finRange n).filter fun y => sameBool F x y && decide (a x ≠ a y)).length ≤ n := by
    intro x _
    calc ((List.finRange n).filter _).length ≤ (List.finRange n).length := List.length_filter_le _ _
      _ = n := List.length_finRange
  calc ((List.finRange n).map _).sum
      ≤ ((List.finRange n).map fun _ => n).sum := sum_map_le_sum_map _ _ _ hrow
    _ = (List.finRange n).length * n := sum_map_const _ n
    _ = n * n := by rw [List.length_finRange]

/-- Explicit normalized rational rate for `iterAlternating` (`DER-15020` part 4):
for `2 ≤ r`, `1 ≤ n`, `1 ≤ t`, `R_t / n^2 ≤ 1 / 2^t ≤ 1 / t`, explicitly instantiating
the `H_refinement` decay schema `(C, N_0, k) = (1, 1, 1)` on labelled tables. -/
theorem iterAlternating_normalized_rate_q {f n r : Nat} (hr : 2 ≤ r) (hn : 1 ≤ n)
    (F : Fam f n r) (a : Fin n → Int) (t : Nat) (ht : 1 ≤ t) :
    natToQ (residueCount (iterAlternating hr F a t) a) / natToQ (n * n) ≤ 1 / natToQ (2 ^ t) ∧
    (1 : Q) / natToQ (2 ^ t) ≤ 1 / natToQ t := by
  have hnn_pos : 0 < natToQ (n * n) := natToQ_pos (Nat.mul_pos (by omega) (by omega))
  have h2t_pos : 0 < natToQ (2 ^ t) := natToQ_pos (Nat.two_pow_pos t)
  have ht_pos : 0 < natToQ t := natToQ_pos (by omega)
  have hnn_ne : natToQ (n * n) ≠ 0 := Q.ne_of_gt hnn_pos
  have h2t_ne : natToQ (2 ^ t) ≠ 0 := Q.ne_of_gt h2t_pos
  have ht_ne : natToQ t ≠ 0 := Q.ne_of_gt ht_pos
  constructor
  · have hnat : 2 ^ t * residueCount (iterAlternating hr F a t) a ≤ n * n :=
      Nat.le_trans (iterAlternating_residue_exp_decay hr F a t) (residueCount_le_sq F a)
    apply Q.le_of_mul_le_mul_right _ (Q.mul_pos hnn_pos h2t_pos)
    have hL : natToQ (residueCount (iterAlternating hr F a t) a) / natToQ (n * n) *
        (natToQ (n * n) * natToQ (2 ^ t)) =
        natToQ (2 ^ t * residueCount (iterAlternating hr F a t) a) := by
      rw [← Q.mul_assoc, Q.div_mul_cancel hnn_ne, Q.mul_comm, natToQ_mul]
    have hR : (1 : Q) / natToQ (2 ^ t) * (natToQ (n * n) * natToQ (2 ^ t)) = natToQ (n * n) := by
      rw [Q.mul_comm (natToQ (n * n)) (natToQ (2 ^ t)), ← Q.mul_assoc, Q.div_mul_cancel h2t_ne, Q.one_mul]
    rw [hL, hR]
    exact natToQ_le hnat
  · apply Q.le_of_mul_le_mul_right _ (Q.mul_pos h2t_pos ht_pos)
    have hL : (1 : Q) / natToQ (2 ^ t) * (natToQ (2 ^ t) * natToQ t) = natToQ t := by
      rw [← Q.mul_assoc, Q.div_mul_cancel h2t_ne, Q.one_mul]
    have hR : (1 : Q) / natToQ t * (natToQ (2 ^ t) * natToQ t) = natToQ (2 ^ t) := by
      rw [Q.mul_comm (natToQ (2 ^ t)) (natToQ t), ← Q.mul_assoc, Q.div_mul_cancel ht_ne, Q.one_mul]
    rw [hL, hR]
    exact natToQ_le (nat_le_two_pow t)

private theorem qPow_succ (x : Q) (k : Nat) : qPow x (k + 1) = x * qPow x k := rfl

private theorem qPow_nonneg {x : Q} (hx : 0 ≤ x) (N : Nat) : 0 ≤ qPow x N := by
  induction N with
  | zero => exact q_le_trans (by decide) (q_le_refl 1)
  | succ k ih => exact Q.mul_nonneg hx ih

private theorem qPow_mono {x y : Q} (hx : 0 ≤ x) (hxy : x ≤ y) (N : Nat) :
    qPow x N ≤ qPow y N := by
  induction N with
  | zero => exact q_le_refl 1
  | succ k ih =>
    have hy : 0 ≤ y := q_le_trans hx hxy
    exact q_le_trans (q_mul_le_mul_of_nonneg_right hxy (qPow_nonneg hx k))
      (q_mul_le_mul_of_nonneg_left ih hy)

/-! ### 2a. Regime B1 — Constructive `Option Int` sample decoder and worst-case distinct draws -/

/-- Sampled `Option Int` decoder: returns `some (a y)` for the first sampled record `y` matching
report `ρ`, or `none` on unvisited fibres. -/
def sampleDecode {n : Nat} {K : Type} [DecidableEq K]
    (q : Fin n → K) (a : Fin n → Int) (samples : List (Fin n)) (ρ : K) : Option Int :=
  match samples.find? (fun y => decide (q y = ρ)) with
  | some y => some (a y)
  | none => none

/-- Soundness of every `some` answer under `FibreConstant q a`. -/
theorem sampleDecode_sound {n : Nat} {K : Type} [DecidableEq K]
    (q : Fin n → K) (a : Fin n → Int) (hfc : FibreConstant q a)
    (samples : List (Fin n)) (x : Fin n) (v : Int)
    (h : sampleDecode q a samples (q x) = some v) : v = a x := by
  unfold sampleDecode at h
  cases hf : samples.find? (fun y => decide (q y = q x)) with
  | none => rw [hf] at h; cases h
  | some y =>
    rw [hf] at h
    injection h with hyv
    have hqy : q y = q x := of_decide_eq_true (find?_some_spec samples _ y hf).2
    exact hyv.symm.trans (hfc y x hqy)

/-- Every visited fibre is decoded exactly. -/
theorem sampleDecode_visited_exact {n : Nat} {K : Type} [DecidableEq K]
    (q : Fin n → K) (a : Fin n → Int) (hfc : FibreConstant q a)
    (samples : List (Fin n)) (x y : Fin n) (hy : y ∈ samples) (hxy : q y = q x) :
    sampleDecode q a samples (q x) = some (a x) := by
  unfold sampleDecode
  cases hf : samples.find? (fun u => decide (q u = q x)) with
  | none =>
    have hfalse := find?_none_spec samples _ hf y hy
    rw [decide_eq_true hxy] at hfalse; cases hfalse
  | some z =>
    have hqz : q z = q x := of_decide_eq_true (find?_some_spec samples _ z hf).2
    exact congrArg some (hfc z x hqz)

/-- Number of records whose fibre has not yet been visited by `samples`. -/
def unvisitedCount {n : Nat} {K : Type} [DecidableEq K]
    (q : Fin n → K) (samples : List (Fin n)) : Nat :=
  ((List.finRange n).filter fun x => !(samples.any fun y => decide (q y = q x))).length

theorem unvisitedCount_mono {n : Nat} {K : Type} [DecidableEq K]
    (q : Fin n → K) (s1 s2 : List (Fin n)) (hsub : ∀ y ∈ s1, y ∈ s2) :
    unvisitedCount q s2 ≤ unvisitedCount q s1 := by
  unfold unvisitedCount
  apply filter_length_le_of_imp
  intro x _ hx
  simp only [Bool.not_eq_true', List.any_eq_false] at hx ⊢
  intro y hy1
  exact hx y (hsub y hy1)

/-- Worst-case distinct-record draw bound (`DER-15021`): if every fibre has size `≥ w_min`
(`w_min ≥ 1`), then any `Nodup` sample of `≥ n - w_min + 1` distinct records visits EVERY fibre. -/
theorem distinct_draws_cover_all_fibres {n : Nat} {K : Type} [DecidableEq K]
    (q : Fin n → K) (w_min : Nat) (_hw_pos : 0 < w_min)
    (hmin : ∀ x : Fin n, w_min ≤ ((List.finRange n).filter fun y => decide (q y = q x)).length)
    (samples : List (Fin n)) (hnd : samples.Nodup) (hlen : n - w_min + 1 ≤ samples.length) :
    unvisitedCount q samples = 0 := by
  unfold unvisitedCount
  rw [filter_length_eq_zero_iff]
  intro x _
  cases h : !(samples.any fun y => decide (q y = q x)) with
  | false => rfl
  | true =>
    -- Every `z` in `x`'s fibre is NOT in `samples`, so `fibre ++ samples` is a `Nodup` list in `Fin n`!
    let fib := (List.finRange n).filter fun y => decide (q y = q x)
    have hdisj : ∀ z ∈ fib, z ∉ samples := by
      intro z hz hzs
      have hqz : q z = q x := of_decide_eq_true (List.mem_filter.mp hz).2
      simp only [Bool.not_eq_true', List.any_eq_false] at h
      exact h z hzs (decide_eq_true hqz)
    have hnd_app : (fib ++ samples).Nodup := by
      rw [List.nodup_append]
      exact ⟨(List.nodup_finRange n).filter _, hnd, fun z hz u hu heq => hdisj z hz (heq ▸ hu)⟩
    have hle_n : (fib ++ samples).length ≤ n := by
      let inj : Fin (fib ++ samples).length → Fin n := fun k => (fib ++ samples).get k
      exact fin_injective_le _ n inj (fun k1 k2 heq => nodup_get_inj hnd_app heq)
    rw [List.length_append] at hle_n
    have hfib : w_min ≤ fib.length := hmin x
    omega

/-- General table-level sharpness of worst-case distinct draws (`DER-15021`): for ANY report map `q`
whose every fibre has size `≥ w_min` (`0 < w_min`) and any record `x0` whose fibre has exact size
`w_min`, sampling all `n - w_min` records outside `x0`'s fibre is duplicate-free and leaves exactly
`w_min > 0` records unvisited. -/
theorem distinct_draws_sharp_of_min_fibre {n : Nat} {K : Type} [DecidableEq K]
    (q : Fin n → K) (w_min : Nat) (hw_pos : 0 < w_min)
    (_hmin : ∀ x : Fin n, w_min ≤ ((List.finRange n).filter fun y => decide (q y = q x)).length)
    (x0 : Fin n)
    (hx0 : ((List.finRange n).filter fun y => decide (q y = q x0)).length = w_min) :
    let samples : List (Fin n) := (List.finRange n).filter fun y => !decide (q y = q x0)
    samples.Nodup ∧ samples.length = n - w_min ∧
      unvisitedCount q samples = w_min ∧ 0 < unvisitedCount q samples := by
  intro samples
  have hnd : samples.Nodup := (List.nodup_finRange n).filter _
  have htot := filter_length_add_not (List.finRange n) (fun y => decide (q y = q x0))
  rw [List.length_finRange, hx0] at htot
  change w_min + samples.length = n at htot
  have hlen : samples.length = n - w_min := by omega
  have hunvis : unvisitedCount q samples = w_min := by
    unfold unvisitedCount
    have hpred : ∀ x ∈ List.finRange n,
        (!(samples.any fun y => decide (q y = q x))) = decide (q x = q x0) := by
      intro x _
      by_cases hx : q x = q x0
      · rw [decide_eq_true hx]
        have hany : (samples.any fun y => decide (q y = q x)) = false := by
          rw [List.any_eq_false]
          intro y hy
          have hne0 : q y ≠ q x0 := by
            have hnot := (List.mem_filter.mp hy).2
            intro heq; rw [decide_eq_true heq] at hnot; cases hnot
          have hne : q y ≠ q x := fun heq => hne0 (heq.trans hx)
          rw [decide_eq_false hne]
          decide
        rw [hany]; rfl
      · rw [decide_eq_false hx]
        have hany : (samples.any fun y => decide (q y = q x)) = true := by
          rw [List.any_eq_true]
          have hmem : x ∈ samples := List.mem_filter.mpr ⟨List.mem_finRange x, by rw [decide_eq_false hx]; rfl⟩
          exact ⟨x, hmem, decide_eq_true rfl⟩
        rw [hany]; rfl
    rw [filter_eq_of_pred_eq _ _ _ hpred]
    exact hx0
  exact ⟨hnd, hlen, hunvis, by omega⟩

/-- Explicit 2-fibre worst-case sharpness (`DER-15021`): whenever `0 < w_min` and `2 * w_min ≤ n`,
the 2-fibre threshold map `q x := (x.val < w_min ? 0 : 1)` satisfies the minimum-fibre condition
`∀ x, w_min ≤ |fibre(x)|` AND has `samples` of length `n - w_min` leaving `w_min > 0` unvisited. -/
theorem distinct_draws_worst_case_sharp (n w_min : Nat) (hw_pos : 0 < w_min) (hw_two : 2 * w_min ≤ n) :
    let q : Fin n → Fin 2 := fun x => if x.val < w_min then ⟨0, by decide⟩ else ⟨1, by decide⟩
    let samples : List (Fin n) := (List.finRange n).filter fun x => decide (w_min ≤ x.val)
    (∀ x : Fin n, w_min ≤ ((List.finRange n).filter fun y => decide (q y = q x)).length) ∧
      samples.Nodup ∧ samples.length = n - w_min ∧ unvisitedCount q samples = w_min := by
  intro q samples
  have hw_le : w_min ≤ n := by omega
  have hlen : samples.length = n - w_min := finRange_ge_count n w_min hw_le
  have hflip : ((List.finRange n).filter fun x => !decide (x.val < w_min)) = samples := by
    apply filter_eq_of_pred_eq
    intro x _
    by_cases h : x.val < w_min
    · rw [decide_eq_true h, Bool.not_true, decide_eq_false (by omega)]
    · rw [decide_eq_false h, Bool.not_false, decide_eq_true (by omega)]
  have hlt_len : ((List.finRange n).filter fun x => decide (x.val < w_min)).length = w_min := by
    have htot := filter_length_add_not (List.finRange n) (fun x => decide (x.val < w_min))
    rw [hflip, hlen, List.length_finRange] at htot
    omega
  have hfib_lt : ∀ x : Fin n, x.val < w_min →
      ((List.finRange n).filter fun y => decide (q y = q x)) =
        (List.finRange n).filter fun y => decide (y.val < w_min) := by
    intro x hx
    apply filter_eq_of_pred_eq
    intro y _
    have hqx : q x = ⟨0, by decide⟩ := if_pos hx
    by_cases hy : y.val < w_min
    · have hqy : q y = ⟨0, by decide⟩ := if_pos hy
      rw [hqy, hqx, decide_eq_true rfl, decide_eq_true hy]
    · have hqy : q y = ⟨1, by decide⟩ := if_neg hy
      have hne : q y ≠ q x := by rw [hqy, hqx]; decide
      rw [decide_eq_false hne, decide_eq_false hy]
  have hfib_ge : ∀ x : Fin n, ¬(x.val < w_min) →
      ((List.finRange n).filter fun y => decide (q y = q x)) = samples := by
    intro x hx
    apply filter_eq_of_pred_eq
    intro y _
    have hqx : q x = ⟨1, by decide⟩ := if_neg hx
    by_cases hy : y.val < w_min
    · have hqy : q y = ⟨0, by decide⟩ := if_pos hy
      have hne : q y ≠ q x := by rw [hqy, hqx]; decide
      rw [decide_eq_false hne, decide_eq_false (by omega)]
    · have hqy : q y = ⟨1, by decide⟩ := if_neg hy
      rw [hqy, hqx, decide_eq_true rfl, decide_eq_true (by omega)]
  have hmin : ∀ x : Fin n, w_min ≤ ((List.finRange n).filter fun y => decide (q y = q x)).length := by
    intro x
    by_cases hx : x.val < w_min
    · rw [hfib_lt x hx, hlt_len]; exact Nat.le_refl _
    · rw [hfib_ge x hx, hlen]; omega
  let x0 : Fin n := ⟨0, by omega⟩
  have hx0_lt : x0.val < w_min := hw_pos
  have hx0_len : ((List.finRange n).filter fun y => decide (q y = q x0)).length = w_min := by
    rw [hfib_lt x0 hx0_lt, hlt_len]
  have hsamples_eq : ((List.finRange n).filter fun y => !decide (q y = q x0)) = samples := by
    apply filter_eq_of_pred_eq
    intro y _
    have hqx0 : q x0 = ⟨0, by decide⟩ := if_pos hx0_lt
    by_cases hy : y.val < w_min
    · have hqy : q y = ⟨0, by decide⟩ := if_pos hy
      rw [hqy, hqx0, decide_eq_true rfl, Bool.not_true, decide_eq_false (by omega)]
    · have hqy : q y = ⟨1, by decide⟩ := if_neg hy
      have hne : q y ≠ q x0 := by rw [hqy, hqx0]; decide
      rw [decide_eq_false hne, Bool.not_false, decide_eq_true (by omega)]
  have hsharp := distinct_draws_sharp_of_min_fibre q w_min hw_pos hmin x0 hx0_len
  dsimp only at hsharp
  rw [hsamples_eq] at hsharp
  exact ⟨hmin, hsharp.1, hsharp.2.1, hsharp.2.2.1⟩

private theorem list_filter_true {α : Type} : ∀ (l : List α), l.filter (fun _ => true) = l
  | [] => rfl
  | a :: as => congrArg (a :: ·) (list_filter_true as)

/-- Single-fibre sharpness at `w_min = n` (`0 < n`): on the constant report map, `n - n = 0` draws
leaves all `n` records unvisited while every fibre has size `n`. -/
theorem distinct_draws_single_fibre_sharp (n : Nat) (_hn : 0 < n) :
    let q : Fin n → Fin 1 := fun _ => ⟨0, by decide⟩
    let samples : List (Fin n) := []
    (∀ x : Fin n, n ≤ ((List.finRange n).filter fun y => decide (q y = q x)).length) ∧
      samples.Nodup ∧ samples.length = 0 ∧ unvisitedCount q samples = n := by
  intro q samples
  have hfib : ∀ x : Fin n, ((List.finRange n).filter fun y => decide (q y = q x)) = List.finRange n := by
    intro x
    have htrue : ((List.finRange n).filter fun y => decide (q y = q x)) =
        (List.finRange n).filter (fun _ => true) := by
      apply filter_eq_of_pred_eq; intro y _; exact decide_eq_true rfl
    rw [htrue]
    exact list_filter_true (List.finRange n)
  have hmin : ∀ x : Fin n, n ≤ ((List.finRange n).filter fun y => decide (q y = q x)).length := by
    intro x; rw [hfib x, List.length_finRange]; exact Nat.le_refl _
  have hunvis : unvisitedCount q samples = n := by
    unfold unvisitedCount
    have htrue : ((List.finRange n).filter fun x => !(samples.any fun y => decide (q y = q x))) =
        (List.finRange n).filter (fun _ => true) := by
      apply filter_eq_of_pred_eq; intro x _; rfl
    rw [htrue, list_filter_true, List.length_finRange]
  exact ⟨hmin, List.nodup_nil, rfl, hunvis⟩

/-! ### 2b. Regime B2 — Division-free Bernoulli bound, three probabilistic miss measures, and without-replacement binomial domination -/

/-- Division-free core induction (`DER-15021`): `(v - u)^N * (v + N * u) ≤ v^(N + 1)` for `u ≤ v`. -/
theorem nat_bernoulli_inv_bound (u v N : Nat) (huv : u ≤ v) :
    (v - u) ^ N * (v + N * u) ≤ v ^ (N + 1) := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hstep : (v - u) * (v + (k + 1) * u) ≤ v * (v + k * u) := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv
      have hsub : u + d - u = d := by omega
      rw [hsub]
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]
      have hc1 : d * u = u * d := Nat.mul_comm d u
      have hc2 : d * (k * u) = k * u * d := Nat.mul_comm d (k * u)
      have hc3 : u * (k * u) = k * (u * u) := by rw [← Nat.mul_assoc, Nat.mul_comm u k, Nat.mul_assoc]
      omega
    calc (v - u) ^ (k + 1) * (v + (k + 1) * u)
        = (v - u) ^ k * ((v - u) * (v + (k + 1) * u)) := by
            rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ (v - u) ^ k * (v * (v + k * u)) := Nat.mul_le_mul_left _ hstep
      _ = v * ((v - u) ^ k * (v + k * u)) := by
            rw [← Nat.mul_assoc, Nat.mul_comm ((v - u) ^ k) v, Nat.mul_assoc]
      _ ≤ v * v ^ (k + 1) := Nat.mul_le_mul_left v ih
      _ = v ^ (k + 2) := by rw [Nat.mul_comm, ← Nat.pow_succ]

/-- Rational hyperbolic decay `(1 - p)^N * (1 + N p) ≤ 1` and `(1 - p)^N ≤ 1 / (1 + N p)` over `Q`. -/
theorem q_one_sub_pow_mul_le_one (p : Q) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (N : Nat) :
    qPow (1 - p) N * (1 + natToQ N * p) ≤ 1 := by
  induction N with
  | zero =>
    have h0 : natToQ 0 = 0 := rfl
    rw [h0]
    have hid : qPow (1 - p) 0 * (1 + 0 * p) = 1 := by unfold qPow; rat_ring
    rw [hid]
    exact q_le_refl 1
  | succ k ih =>
    have h1p : 0 ≤ 1 - p := (Q.le_iff_sub_nonneg p 1).mp hp1
    have hstep : (1 - p) * (1 + natToQ (k + 1) * p) ≤ 1 + natToQ k * p := by
      rw [natToQ_add k 1]
      have h1 : natToQ 1 = 1 := rfl
      rw [h1]
      rw [Q.le_iff_sub_nonneg]
      have hid : (1 + natToQ k * p) - (1 - p) * (1 + (natToQ k + 1) * p) =
          (natToQ k + 1) * (p * p) := by rat_ring
      rw [hid]
      exact Q.mul_nonneg (Q.add_nonneg (natToQ_nonneg k) (by decide)) (Q.mul_nonneg hp0 hp0)
    have hmul := q_mul_le_mul_of_nonneg_left hstep (qPow_nonneg h1p k)
    have hassoc : qPow (1 - p) (k + 1) * (1 + natToQ (k + 1) * p) =
        qPow (1 - p) k * ((1 - p) * (1 + natToQ (k + 1) * p)) := by
      rw [qPow_succ]; rat_ring
    rw [hassoc]
    exact q_le_trans hmul ih

theorem q_one_sub_pow_le_inv (p : Q) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (N : Nat) :
    qPow (1 - p) N ≤ 1 / (1 + natToQ N * p) := by
  have hden_pos : 0 < 1 + natToQ N * p := by
    have hnp : 0 ≤ natToQ N * p := Q.mul_nonneg (natToQ_nonneg N) hp0
    have h1le : 1 ≤ 1 + natToQ N * p := by
      rw [Q.le_iff_sub_nonneg]
      have hid : (1 + natToQ N * p) - 1 = natToQ N * p := by rat_ring
      rw [hid]; exact hnp
    have h0lt1 : (0 : Q) < 1 := by decide
    have hge0 : 0 ≤ 1 + natToQ N * p := q_le_trans (by decide) h1le
    apply Q.pos_of_nonneg_of_ne_zero hge0
    intro hz
    rw [hz] at h1le
    exact absurd h1le (by decide)
  have hden_ne : 1 + natToQ N * p ≠ 0 := Q.ne_of_gt hden_pos
  apply Q.le_of_mul_le_mul_right _ hden_pos
  rw [Q.div_mul_cancel hden_ne]
  exact q_one_sub_pow_mul_le_one p hp0 hp1 N

/-- Measure 1 (Named fibre `i` miss probability): `(1 - p)^N ≤ (1 - p_min)^N ≤ 1 / (1 + N p_min)`. -/
theorem named_fibre_miss_bound (p p_min : Q) (hmin_pos : 0 < p_min)
    (hle : p_min ≤ p) (hp1 : p ≤ 1) (N : Nat) :
    qPow (1 - p) N ≤ qPow (1 - p_min) N ∧
    qPow (1 - p_min) N ≤ 1 / (1 + natToQ N * p_min) := by
  have hmin0 : 0 ≤ p_min := by
    induction p_min using Quotient.ind with
    | _ x => change 0 * x.den < x.num * 1 at hmin_pos; change 0 * x.den ≤ x.num * 1; omega
  have hmin1 : p_min ≤ 1 := q_le_trans hle hp1
  have hsub : 1 - p ≤ 1 - p_min := by
    rw [Q.le_iff_sub_nonneg] at hle ⊢
    have hid : (1 - p_min) - (1 - p) = p - p_min := by rat_ring
    rw [hid]; exact hle
  have h1p0 : 0 ≤ 1 - p := (Q.le_iff_sub_nonneg p 1).mp hp1
  exact ⟨qPow_mono h1p0 hsub N, q_one_sub_pow_le_inv p_min hmin0 hmin1 N⟩

/-- Measure 2 (Expected missing mass under the same test law):
`∑_i p_i (1 - p_i)^N ≤ (1 - p_min)^N ≤ 1 / (1 + N p_min)`. -/
theorem expected_missing_mass_bound (ps : List Q) (p_min : Q)
    (hmin_pos : 0 < p_min) (hmin1 : p_min ≤ 1)
    (hmem : ∀ p ∈ ps, p_min ≤ p ∧ p ≤ 1)
    (hsum1 : sumQ ps = 1) (N : Nat) :
    sumQ (ps.map fun p => p * qPow (1 - p) N) ≤ qPow (1 - p_min) N ∧
    qPow (1 - p_min) N ≤ 1 / (1 + natToQ N * p_min) := by
  have hmin0 : 0 ≤ p_min := by
    induction p_min using Quotient.ind with
    | _ x => change 0 * x.den < x.num * 1 at hmin_pos; change 0 * x.den ≤ x.num * 1; omega
  have haux : ∀ (l : List Q), (∀ p ∈ l, p_min ≤ p ∧ p ≤ 1) →
      sumQ (l.map fun p => p * qPow (1 - p) N) ≤ sumQ l * qPow (1 - p_min) N := by
    intro l
    induction l with
    | nil => intro _; simp only [List.map_nil, sumQ, Q.zero_mul]; exact q_le_refl 0
    | cons a rest ih =>
      intro hl
      obtain ⟨ha_min, ha1⟩ := hl a (List.Mem.head rest)
      have ha0 : 0 ≤ a := q_le_trans hmin0 ha_min
      have hterm : a * qPow (1 - a) N ≤ a * qPow (1 - p_min) N :=
        q_mul_le_mul_of_nonneg_left (named_fibre_miss_bound a p_min hmin_pos ha_min ha1 N).1 ha0
      have hrest := ih (fun p hp => hl p (List.Mem.tail a hp))
      simp only [List.map_cons, sumQ]
      have hdist : (a + sumQ rest) * qPow (1 - p_min) N =
          a * qPow (1 - p_min) N + sumQ rest * qPow (1 - p_min) N := by rat_ring
      rw [hdist]
      exact q_add_le_add hterm hrest
  have h1 := haux ps hmem
  rw [hsum1, Q.one_mul] at h1
  exact ⟨h1, q_one_sub_pow_le_inv p_min hmin0 hmin1 N⟩

/-- Measure 3 (All-fibre coverage miss union bound):
`min(1, ∑_i (1 - p_i)^N) ≤ min(1, c / (1 + N p_min))`. -/
theorem all_fibre_union_miss_bound (ps : List Q) (p_min : Q)
    (hmin_pos : 0 < p_min) (hmin1 : p_min ≤ 1)
    (hmem : ∀ p ∈ ps, p_min ≤ p ∧ p ≤ 1) (N : Nat) :
    minQ 1 (sumQ (ps.map fun p => qPow (1 - p) N)) ≤
      minQ 1 (natToQ ps.length / (1 + natToQ N * p_min)) := by
  have hmin0 : 0 ≤ p_min := by
    induction p_min using Quotient.ind with
    | _ x => change 0 * x.den < x.num * 1 at hmin_pos; change 0 * x.den ≤ x.num * 1; omega
  have hsum_le : sumQ (ps.map fun p => qPow (1 - p) N) ≤
      natToQ ps.length / (1 + natToQ N * p_min) := by
    have haux : ∀ (l : List Q), (∀ p ∈ l, p_min ≤ p ∧ p ≤ 1) →
        sumQ (l.map fun p => qPow (1 - p) N) ≤ natToQ l.length * (1 / (1 + natToQ N * p_min)) := by
      intro l
      induction l with
      | nil =>
        intro _
        simp only [List.map_nil, sumQ, List.length_nil]
        have h0 : natToQ 0 = 0 := rfl
        rw [h0, Q.zero_mul]
        exact q_le_refl 0
      | cons a rest ih =>
        intro hl
        obtain ⟨ha_min, ha1⟩ := hl a (List.Mem.head rest)
        have ha_b := named_fibre_miss_bound a p_min hmin_pos ha_min ha1 N
        have ha_le : qPow (1 - a) N ≤ 1 / (1 + natToQ N * p_min) := q_le_trans ha_b.1 ha_b.2
        have hr_le := ih (fun p hp => hl p (List.Mem.tail a hp))
        simp only [List.map_cons, sumQ, List.length_cons]
        rw [natToQ_add rest.length 1]
        have h1 : natToQ 1 = 1 := rfl
        rw [h1]
        have hdist : (natToQ rest.length + 1) * (1 / (1 + natToQ N * p_min)) =
            1 / (1 + natToQ N * p_min) + natToQ rest.length * (1 / (1 + natToQ N * p_min)) := by rat_ring
        rw [hdist]
        exact q_add_le_add ha_le hr_le
    have h := haux ps hmem
    have hmul : natToQ ps.length * (1 / (1 + natToQ N * p_min)) =
        natToQ ps.length / (1 + natToQ N * p_min) := by
      rw [Q.div_def, Q.div_def, Q.one_mul]
    rw [hmul] at h
    exact h
  unfold minQ
  by_cases hA : 1 ≤ sumQ (ps.map fun p => qPow (1 - p) N)
  · rw [if_pos hA, if_pos (q_le_trans hA hsum_le)]
    exact q_le_refl 1
  · rw [if_neg hA]
    by_cases hB : 1 ≤ natToQ ps.length / (1 + natToQ N * p_min)
    · rw [if_pos hB]
      -- `¬ (1 ≤ S)` implies `S ≤ 1`.
      have hS1 : sumQ (ps.map fun p => qPow (1 - p) N) ≤ 1 := by
        induction s : (sumQ (ps.map fun p => qPow (1 - p) N)) using Quotient.ind with
        | _ x =>
          rw [s] at hA
          change ¬ (1 * x.den ≤ x.num * 1) at hA
          change x.num * 1 ≤ 1 * x.den
          omega
      exact hS1
    · rw [if_neg hB]; exact hsum_le

/-- Concrete countercheck (`c = 2` equiprobable fibres `ps = [1/2, 1/2]` at `N = 1`):
exact all-fibre miss probability is `1`, refuting naive `1 / (1 + N p_min) = 2/3 < 1` while the
scaled bound `min(1, 2 / (1 + 1/2)) = 1` holds. -/
theorem two_equiprobable_fibres_refutes_unscaled_all_fibre_bound :
    let ps : List Q := [1 / 2, 1 / 2]
    let p_min : Q := 1 / 2
    sumQ (ps.map fun p => qPow (1 - p) 1) = 1 ∧
    1 / (1 + natToQ 1 * p_min) = 2 / 3 ∧
    1 / (1 + natToQ 1 * p_min) < 1 ∧
    minQ 1 (natToQ ps.length / (1 + natToQ 1 * p_min)) = 1 := by
  decide

/-- Binomial coefficient `choose n k` and falling factorial `fallFact n k`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

def fallFact : Nat → Nat → Nat
  | _, 0 => 1
  | n, k + 1 => (n - k) * fallFact n k

def fact : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * fact k

private theorem fact_pos (k : Nat) : 0 < fact k := by
  induction k with
  | zero => decide
  | succ m ih => exact Nat.mul_pos (Nat.succ_pos m) ih

private theorem fallFact_eq_zero_of_lt : ∀ (a b : Nat), a < b → fallFact a b = 0
  | _, 0, h => by omega
  | a, b + 1, h => by
    unfold fallFact
    by_cases hlt : a < b
    · rw [fallFact_eq_zero_of_lt a b hlt, Nat.mul_zero]
    · have hsub : a - b = 0 := by omega
      rw [hsub, Nat.zero_mul]

private theorem fallFact_succ_recurrence (a b : Nat) :
    fallFact (a + 1) (b + 1) = (b + 1) * fallFact a b + fallFact a (b + 1) := by
  induction b with
  | zero => simp [fallFact]; omega
  | succ c ihc =>
    by_cases hca : c + 1 ≤ a
    · have h1 : fallFact (a + 1) (c + 2) = (a - c) * fallFact (a + 1) (c + 1) := by
        unfold fallFact; congr 1; omega
      have h2 : fallFact a (c + 2) = (a - (c + 1)) * fallFact a (c + 1) := rfl
      have h3 : fallFact a (c + 1) = (a - c) * fallFact a c := rfl
      have hlt : a - c = (a - (c + 1)) + 1 := by omega
      change fallFact (a + 1) (c + 2) = (c + 2) * fallFact a (c + 1) + fallFact a (c + 2)
      rw [h1, ihc, h2, Nat.mul_add]
      have h1' : (a - c) * ((c + 1) * fallFact a c) = (c + 1) * ((a - c) * fallFact a c) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (a - c) (c + 1), Nat.mul_assoc]
      have h2' : (a - c) * fallFact a (c + 1) =
          (a - (c + 1)) * fallFact a (c + 1) + fallFact a (c + 1) := by
        conv => lhs; rw [hlt]
        rw [Nat.add_mul, Nat.one_mul]
      have h3' : (c + 2) * fallFact a (c + 1) = (c + 1) * fallFact a (c + 1) + fallFact a (c + 1) := by
        simp only [Nat.add_mul, Nat.one_mul]; omega
      rw [h1', ← h3, h2', h3']
      omega
    · have hzero1 : fallFact a (c + 1) = 0 := fallFact_eq_zero_of_lt a (c + 1) (by omega)
      have hzero2 : fallFact a (c + 2) = 0 := fallFact_eq_zero_of_lt a (c + 2) (by omega)
      have h1 : fallFact (a + 1) (c + 2) = (a - c) * fallFact (a + 1) (c + 1) := by
        unfold fallFact; congr 1; omega
      have hsub0 : a - c = 0 := by omega
      change fallFact (a + 1) (c + 2) = (c + 2) * fallFact a (c + 1) + fallFact a (c + 2)
      rw [h1, hsub0, Nat.zero_mul, hzero1, hzero2, Nat.mul_zero, Nat.add_zero]

private theorem choose_mul_fact_eq_fallFact (n k : Nat) :
    choose n k * fact k = fallFact n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ m =>
      simp only [choose, Nat.zero_mul, fallFact, Nat.zero_sub, Nat.zero_mul]
  | succ m ih =>
    cases k with
    | zero => simp [choose, fact, fallFact]
    | succ j =>
      simp only [choose, Nat.add_mul]
      have hleft : choose m j * fact (j + 1) = (j + 1) * fallFact m j := by
        simp only [fact]
        rw [← Nat.mul_assoc, Nat.mul_comm (choose m j) (j + 1), Nat.mul_assoc, ih j]
      rw [hleft, ih (j + 1), fallFact_succ_recurrence m j]

/-- Without-replacement binomial domination (`DER-15021`): for `w ≤ n` and `0 ≤ N ≤ n`,
`choose (n - w) N * n^N ≤ choose n N * (n - w)^N` (equivalently `C(n - w, N) / C(n, N) ≤ (1 - w/n)^N`). -/
theorem without_replacement_binomial_le_iid (n w N : Nat) (hw : w ≤ n) (hN : N ≤ n) :
    choose (n - w) N * n ^ N ≤ choose n N * (n - w) ^ N := by
  have hfall : ∀ k : Nat, k ≤ n →
      fallFact (n - w) k * n ^ k ≤ fallFact n k * (n - w) ^ k := by
    intro k
    induction k with
    | zero => intro _; simp [fallFact]
    | succ j ih =>
      intro hle
      have hprev := ih (by omega)
      have hfac : (n - w - j) * n ≤ (n - j) * (n - w) := by
        by_cases hj : j ≤ n - w
        · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
          obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hw
          have h1 : n - w - j = d := by omega
          have h2 : n - j = d + w := by omega
          have h3 : n = j + d + w := by omega
          have h4 : n - w = j + d := by omega
          rw [h1, h2, h4, h3]
          simp only [Nat.mul_add, Nat.add_mul]
          have hc1 : d * j = j * d := Nat.mul_comm d j
          have hc2 : w * d = d * w := Nat.mul_comm w d
          omega
        · have h0 : n - w - j = 0 := by omega
          rw [h0, Nat.zero_mul]; exact Nat.zero_le _
      simp only [fallFact]
      calc (n - w - j) * fallFact (n - w) j * n ^ (j + 1)
          = ((n - w - j) * n) * (fallFact (n - w) j * n ^ j) := by
              rw [Nat.pow_succ]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        _ ≤ ((n - j) * (n - w)) * (fallFact n j * (n - w) ^ j) :=
              Nat.mul_le_mul hfac hprev
        _ = (n - j) * fallFact n j * (n - w) ^ (j + 1) := by
              rw [Nat.pow_succ]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have hf := hfall N hN
  rw [← choose_mul_fact_eq_fallFact (n - w) N, ← choose_mul_fact_eq_fallFact n N] at hf
  have hmul : fact N * (choose (n - w) N * n ^ N) ≤ fact N * (choose n N * (n - w) ^ N) := by
    have hL : fact N * (choose (n - w) N * n ^ N) = choose (n - w) N * fact N * n ^ N := by
      simp only [Nat.mul_assoc, Nat.mul_comm]
    have hR : fact N * (choose n N * (n - w) ^ N) = choose n N * fact N * (n - w) ^ N := by
      simp only [Nat.mul_assoc, Nat.mul_comm]
    rw [hL, hR]; exact hf
  exact Nat.le_of_mul_le_mul_left hmul (fact_pos N)

/-! ### 2c. Regime C — Row-preserving record growth, duplicate-channel stall, drift returns, and modulo collision -/

/-- Restrict a family on `N + 1` records to its first `N` records. -/
def restrictInitFam {f N r : Nat} (F : Fam f (N + 1) r) : Fam f N r :=
  fun j i => F j ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

/-- Restrict a readout on `N + 1` records to its first `N` records. -/
def restrictInitReadout {N : Nat} (a : Fin (N + 1) → Int) : Fin N → Int :=
  fun i => a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

/-- Number of earlier records `x < N` sharing the same `F`-report as the new record `N` while
disagreeing on readout `a`. -/
def conflictsWithLast {f N r : Nat} (F : Fam f (N + 1) r) (a : Fin (N + 1) → Int) : Nat :=
  ((List.finRange N).filter fun x =>
    sameBool F ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ ⟨N, Nat.lt_succ_self N⟩ &&
    decide (a ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ ≠ a ⟨N, Nat.lt_succ_self N⟩)).length

/-- Exact one-record residue accounting law (`DER-15021` Regime C):
`R_{N+1} = R_N + 2 * #{x < N : Same F x N ∧ a x ≠ a N}`. -/
theorem record_append_residue_law {f N r : Nat} (F : Fam f (N + 1) r) (a : Fin (N + 1) → Int) :
    residueCount F a =
      residueCount (restrictInitFam F) (restrictInitReadout a) + 2 * conflictsWithLast F a := by
  let last : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
  let lift : Fin N → Fin (N + 1) := fun x => ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩
  have hfr : List.finRange (N + 1) = (List.finRange N).map lift ++ [last] := by
    -- Verify by `List.ext_getElem`: both have length `N + 1` and element `i` has `.val = i`.
    apply List.ext_getElem
    · simp [List.length_finRange]
    · intro i hi1 hi2
      rw [List.getElem_finRange]
      by_cases hi : i < N
      · rw [List.getElem_append_left (by simp [List.length_finRange, hi]),
            List.getElem_map, List.getElem_finRange]
        rfl
      · have hieq : i = N := by simp [List.length_finRange] at hi1; omega
        subst hieq
        rw [List.getElem_append_right (by simp [List.length_finRange])]
        simp [List.length_finRange, last]
  unfold residueCount
  rw [hfr, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  -- Last row equals `conflictsWithLast F a`:
  have hlast_row :
      (((List.finRange N).map lift ++ [last]).filter fun y =>
        sameBool F last y && decide (a last ≠ a y)).length =
      conflictsWithLast F a := by
    rw [List.filter_append, List.length_append]
    have hself : ([last].filter fun y => sameBool F last y && decide (a last ≠ a y)).length = 0 := by
      simp
    rw [hself, Nat.add_zero, List.filter_map, List.length_map]
    unfold conflictsWithLast
    congr 1
    apply filter_eq_of_pred_eq
    intro x _
    simp only [Function.comp_def]
    have hsym : sameBool F last (lift x) = sameBool F (lift x) last := by
      unfold sameBool
      by_cases h : Same F (lift x) last
      · rw [decide_eq_true (same_symm h), decide_eq_true h]
      · rw [decide_eq_false (fun h' => h (same_symm h')), decide_eq_false h]
    have hne_sym : decide (a last ≠ a (lift x)) = decide (a (lift x) ≠ a last) := by
      by_cases h : a (lift x) = a last
      · have hnot1 : ¬ (a last ≠ a (lift x)) := fun e => e h.symm
        have hnot2 : ¬ (a (lift x) ≠ a last) := fun e => e h
        rw [decide_eq_false hnot1, decide_eq_false hnot2]
      · have hne1 : a last ≠ a (lift x) := fun e => h e.symm
        have hne2 : a (lift x) ≠ a last := h
        rw [decide_eq_true hne1, decide_eq_true hne2]
    rw [hsym, hne_sym]
  -- Earlier rows split into (earlier columns) + (last column):
  have hearlier :
      (((List.finRange N).map lift).map fun x =>
        (((List.finRange N).map lift ++ [last]).filter fun y =>
          sameBool F x y && decide (a x ≠ a y)).length).sum =
      ((List.finRange N).map fun x =>
        ((List.finRange N).filter fun y =>
          sameBool (restrictInitFam F) x y &&
          decide (restrictInitReadout a x ≠ restrictInitReadout a y)).length).sum +
      conflictsWithLast F a := by
    rw [List.map_map]
    simp only [Function.comp_def]
    have hrow : ∀ x ∈ List.finRange N,
        (((List.finRange N).map lift ++ [last]).filter fun y =>
          sameBool F (lift x) y && decide (a (lift x) ≠ a y)).length =
        ((List.finRange N).filter fun y =>
          sameBool (restrictInitFam F) x y &&
          decide (restrictInitReadout a x ≠ restrictInitReadout a y)).length +
        (if sameBool F (lift x) last && decide (a (lift x) ≠ a last) then 1 else 0) := by
      intro x _
      rw [List.filter_append, List.length_append, List.filter_map, List.length_map]
      congr 1
      simp only [List.filter_cons, List.filter_nil]
      cases (sameBool F (lift x) last && decide (a (lift x) ≠ a last)) <;> rfl
    rw [sum_map_eq_sum_map (List.finRange N) _ _ hrow, sum_map_add]
    congr 1
    -- Sum of 0/1 indicator over `List.finRange N` equals `conflictsWithLast F a`:
    have hind : ∀ (l : List (Fin N)) (p : Fin N → Bool),
        (l.map fun x => if p x then 1 else 0).sum = (l.filter p).length := by
      intro l p
      induction l with
      | nil => rfl
      | cons u us ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        cases p u <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.length_cons, ih] <;> omega
    exact hind (List.finRange N) _
  rw [hlast_row, hearlier]
  omega

/-- Duplicate-channel stall (`DER-15021` Regime C.1): on `n = 2` conflicting records, appending `t`
copies of a constant channel keeps `residueCount = 2` forever. -/
def zeroConstFam (t n : Nat) : Fam t n 2 := fun _ _ => ⟨0, by decide⟩

theorem duplicate_channel_stall (t : Nat) :
    residueCount (zeroConstFam t 2) (idReadout 2) = 2 ∧
    ¬ Recoverable (zeroConstFam t 2) (idReadout 2) := by
  have hres : residueCount (zeroConstFam t 2) (idReadout 2) = 2 := by
    unfold residueCount
    have hfr : List.finRange 2 = [⟨0, by decide⟩, ⟨1, by decide⟩] := rfl
    rw [hfr]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.filter_cons, List.filter_nil]
    have hs : ∀ x y : Fin 2, sameBool (zeroConstFam t 2) x y = true := fun x y =>
      (sameBool_eq_true_iff _ x y).mpr (fun _ => rfl)
    simp only [hs, Bool.true_and, idReadout]
    decide
  refine ⟨hres, fun hrec => ?_⟩
  have hz := (residueCount_eq_zero_iff_recoverable _ _).mpr hrec
  omega

/-- Drift / accumulated-increment return family (`DER-15021` Regime C.2):
`N` visits sharing constant report with `a(i) = a0 + i * delta` (`delta ≠ 0`) have exact residue
`R_N = N * (N - 1)`, normalized error `R_N / N^2 ≥ 1/2` for all `N ≥ 2`, excluding every rational
`C / N^k` decay bound (`k ≥ 1`). -/
def driftReadout (a0 delta : Int) (N : Nat) : Fin N → Int :=
  fun i => a0 + (i.val : Int) * delta

theorem drift_return_family_quadratic_residue (f N : Nat) (a0 delta : Int) (hd : delta ≠ 0) :
    residueCount (zeroConstFam f N) (driftReadout a0 delta N) = N * (N - 1) := by
  induction N with
  | zero => rfl
  | succ k ih =>
    have hlaw := record_append_residue_law (zeroConstFam f (k + 1)) (driftReadout a0 delta (k + 1))
    have hrf : restrictInitFam (zeroConstFam f (k + 1)) = zeroConstFam f k := rfl
    have hra : restrictInitReadout (driftReadout a0 delta (k + 1)) = driftReadout a0 delta k := rfl
    rw [hrf, hra, ih] at hlaw
    have hconf : conflictsWithLast (zeroConstFam f (k + 1)) (driftReadout a0 delta (k + 1)) = k := by
      unfold conflictsWithLast
      have hall : ∀ x ∈ List.finRange k,
          (sameBool (zeroConstFam f (k + 1)) ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ ⟨k, Nat.lt_succ_self k⟩ &&
           decide (driftReadout a0 delta (k + 1) ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ ≠
                   driftReadout a0 delta (k + 1) ⟨k, Nat.lt_succ_self k⟩)) = true := by
        intro x _
        simp only [Bool.and_eq_true, sameBool_eq_true_iff, decide_eq_true_eq]
        refine ⟨fun _ => rfl, fun heq => ?_⟩
        dsimp only [driftReadout] at heq
        have hmul : (x.val : Int) * delta = (k : Int) * delta := Int.add_left_cancel heq
        have hxek := Int.eq_of_mul_eq_mul_right hd hmul
        have hlt := x.isLt
        omega
      rw [filter_eq_of_pred_eq _ _ (fun _ => true) hall]
      have htr : ((List.finRange k).filter fun _ => true) = List.finRange k := by
        induction (List.finRange k) with
        | nil => rfl
        | cons a rest ihf => simp [ihf]
      rw [htr, List.length_finRange]
    rw [hconf] at hlaw
    rw [hlaw]
    cases k with
    | zero => rfl
    | succ m =>
      simp only [Nat.add_sub_cancel]
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
      omega

theorem drift_return_refutes_every_polynomial_decay (C k : Nat) (hk : 1 ≤ k) :
    let N := max 2 (2 * C + 1)
    2 * (N * (N - 1)) ≥ N * N ∧
    (1 / 2 : Q) ≤ natToQ (N * (N - 1)) / natToQ (N * N) ∧
    natToQ C / natToQ (N ^ k) < 1 / 2 := by
  intro N
  have hN2 : 2 ≤ N := Nat.le_max_left 2 (2 * C + 1)
  have hNC : 2 * C + 1 ≤ N := Nat.le_max_right 2 (2 * C + 1)
  have hquad : N * N ≤ 2 * (N * (N - 1)) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hN2
    rw [hm]
    have hsub : 2 + m - 1 = 1 + m := by omega
    rw [hsub]
    simp only [Nat.mul_add, Nat.add_mul]
    omega
  refine ⟨hquad, ?_, ?_⟩
  · have hN2pos : 0 < natToQ (N * N) := natToQ_pos (Nat.mul_pos (by omega) (by omega))
    have hN2ne : natToQ (N * N) ≠ 0 := Q.ne_of_gt hN2pos
    have h2pos : (0 : Q) < 2 := by decide
    have h2ne : (2 : Q) ≠ 0 := by decide
    apply Q.le_of_mul_le_mul_right _ (Q.mul_pos h2pos hN2pos)
    have hL : (1 / 2 : Q) * (2 * natToQ (N * N)) = natToQ (N * N) := by
      rw [← Q.mul_assoc, Q.div_mul_cancel h2ne, Q.one_mul]
    have hR : natToQ (N * (N - 1)) / natToQ (N * N) * (2 * natToQ (N * N)) =
        natToQ (2 * (N * (N - 1))) := by
      rw [Q.mul_comm 2 (natToQ (N * N)), ← Q.mul_assoc, Q.div_mul_cancel hN2ne,
        Q.mul_comm, natToQ_mul 2 (N * (N - 1))]
      rfl
    rw [hL, hR]
    exact natToQ_le hquad
  · have hNlePow : N ≤ N ^ k := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      have hpos : 1 ≤ N ^ m := Nat.pow_pos (by omega)
      calc N = N * 1 := (Nat.mul_one N).symm
        _ ≤ N * N ^ m := Nat.mul_le_mul_left N hpos
        _ = N ^ (1 + m) := by rw [Nat.pow_add, Nat.pow_one]
    have h2C_lt : 2 * C < N ^ k := by omega
    have hNkpos : 0 < natToQ (N ^ k) := natToQ_pos (by omega)
    have hNkne : natToQ (N ^ k) ≠ 0 := Q.ne_of_gt hNkpos
    have h2ne : (2 : Q) ≠ 0 := by decide
    have hprod_nonneg : 0 ≤ 2 * natToQ (N ^ k) := Q.mul_nonneg (by decide) (natToQ_nonneg (N ^ k))
    -- Show `2 * C < N^k` lifts directly to `natToQ C / natToQ (N^k) < 1 / 2`.
    have hL : natToQ C / natToQ (N ^ k) * (2 * natToQ (N ^ k)) = natToQ (2 * C) := by
      rw [Q.mul_comm 2 (natToQ (N ^ k)), ← Q.mul_assoc, Q.div_mul_cancel hNkne,
        Q.mul_comm, natToQ_mul 2 C]
      rfl
    have hR : (1 / 2 : Q) * (2 * natToQ (N ^ k)) = natToQ (N ^ k) := by
      rw [← Q.mul_assoc, Q.div_mul_cancel h2ne, Q.one_mul]
    have hlt_prod : natToQ C / natToQ (N ^ k) * (2 * natToQ (N ^ k)) <
        (1 / 2 : Q) * (2 * natToQ (N ^ k)) := by
      rw [hL, hR]
      change (Int.ofNat (2 * C)) * 1 < (Int.ofNat (N ^ k)) * 1
      simp only [Int.ofNat_eq_natCast]
      omega
    -- Cancel positive right factor `(2 * natToQ (N^k))`:
    by_cases hge : (1 / 2 : Q) ≤ natToQ C / natToQ (N ^ k)
    · have hcontra := q_mul_le_mul_of_nonneg_right hge hprod_nonneg
      -- Contradicts `hlt_prod`:
      induction a : (natToQ C / natToQ (N ^ k) * (2 * natToQ (N ^ k))) using Quotient.ind with
      | _ x =>
        induction b : ((1 / 2 : Q) * (2 * natToQ (N ^ k))) using Quotient.ind with
        | _ y =>
          rw [a, b] at hlt_prod hcontra
          change x.num * y.den < y.num * x.den at hlt_prod
          change y.num * x.den ≤ x.num * y.den at hcontra
          omega
    · induction a : (natToQ C / natToQ (N ^ k)) using Quotient.ind with
      | _ x =>
        induction b : (1 / 2 : Q) using Quotient.ind with
        | _ y =>
          rw [a, b] at hge
          change ¬ (y.num * x.den ≤ x.num * y.den) at hge
          change x.num * y.den < y.num * x.den
          omega

/-- Fixed-capacity modulo report collision (`DER-15021` Regime C.3):
for `n > 2^b`, `q(i) = i mod 2^b` collides on `(0, 2^b)` for `idReadout n`. -/
def modReport (b n : Nat) : Fam 1 n (2 ^ b) :=
  fun _ x => ⟨x.val % 2 ^ b, Nat.mod_lt x.val (Nat.two_pow_pos b)⟩

theorem fixed_capacity_modulo_collision (b n : Nat) (hn : 2 ^ b < n) :
    Same (modReport b n) ⟨0, by have := Nat.two_pow_pos b; omega⟩ ⟨2 ^ b, hn⟩ ∧
    idReadout n ⟨0, by have := Nat.two_pow_pos b; omega⟩ ≠ idReadout n ⟨2 ^ b, hn⟩ ∧
    ¬ Recoverable (modReport b n) (idReadout n) := by
  have h0lt : 0 < n := by have := Nat.two_pow_pos b; omega
  have hsame : Same (modReport b n) ⟨0, h0lt⟩ ⟨2 ^ b, hn⟩ := by
    intro _
    unfold modReport
    apply Fin.ext
    simp [Nat.mod_self]
  have hne : idReadout n ⟨0, h0lt⟩ ≠ idReadout n ⟨2 ^ b, hn⟩ := by
    change ((0 : Nat) : Int) ≠ ((2 ^ b : Nat) : Int)
    have hpos := Nat.two_pow_pos b
    omega
  refine ⟨hsame, hne, fun hrec => ?_⟩
  exact hne ((closure_iff _ _).mp hrec ⟨0, h0lt⟩ ⟨2 ^ b, hn⟩ hsame)

/-! ## 3. `DER-15022` *(exploratory)* (`H_participation`): Finite continuation recovery (`OWE-11004` stays open) -/

/-- Allowed continuation set over `k` candidate next steps represented as a boolean predicate. -/
abbrev ContinuationProfile (k : Nat) : Type := Fin k → Bool

/-- Two states permit identical continuations. -/
def ContinuationEquiv {n k : Nat} (allowed : Fin n → ContinuationProfile k) (x y : Fin n) : Prop :=
  ∀ u : Fin k, allowed x u = allowed y u

/-- Allowed continuations descend through transmitted report `transmitted`. -/
def ContinuationDescends {n k : Nat} {K : Type}
    (transmitted : Fin n → K) (allowed : Fin n → ContinuationProfile k) : Prop :=
  ∃ dec : K → ContinuationProfile k, ∀ x : Fin n, ∀ u : Fin k, dec (transmitted x) u = allowed x u

/-- A supplementary channel `supp : Fin n → Fin m` recovers continuation-equivalence alongside
`transmitted`. -/
def RecoversContinuation {n k m : Nat} {K : Type}
    (transmitted : Fin n → K) (supp : Fin n → Fin m)
    (allowed : Fin n → ContinuationProfile k) : Prop :=
  ∃ dec : K → Fin m → ContinuationProfile k,
    ∀ x : Fin n, ∀ u : Fin k, dec (transmitted x) (supp x) u = allowed x u

/-- Constructive continuation lookup on `Fin n` (zero `Classical.choice`). -/
def findContinuation {n k : Nat} {K : Type} [DecidableEq K]
    (transmitted : Fin n → K) (allowed : Fin n → ContinuationProfile k) (ρ : K) :
    Nat → ContinuationProfile k
  | 0 => fun _ => false
  | idx + 1 =>
    if h : idx < n then
      if transmitted ⟨idx, h⟩ = ρ then allowed ⟨idx, h⟩
      else findContinuation transmitted allowed ρ idx
    else findContinuation transmitted allowed ρ idx

private theorem findContinuation_spec {n k : Nat} {K : Type} [DecidableEq K]
    (transmitted : Fin n → K) (allowed : Fin n → ContinuationProfile k)
    (hfc : ∀ x y : Fin n, transmitted x = transmitted y → ContinuationEquiv allowed x y)
    (x : Fin n) :
    ∀ idx : Nat, x.val < idx →
      ∀ u : Fin k, findContinuation transmitted allowed (transmitted x) idx u = allowed x u := by
  intro idx
  induction idx with
  | zero => intro hx; omega
  | succ m ih =>
    intro hx u
    unfold findContinuation
    by_cases hm : m < n
    · rw [dif_pos hm]
      by_cases he : transmitted ⟨m, hm⟩ = transmitted x
      · rw [if_pos he]; exact hfc _ _ he u
      · rw [if_neg he]
        apply ih
        by_cases hxm : x.val = m
        · exact absurd (congrArg transmitted (Fin.ext hxm.symm)) he
        · omega
    · rw [dif_neg hm]
      apply ih
      have := x.isLt
      omega

/-- Constructive descent criterion for allowed continuations (`DER-15022`). -/
theorem continuation_descends_iff_fibre_constant {n k : Nat} {K : Type} [DecidableEq K]
    (transmitted : Fin n → K) (allowed : Fin n → ContinuationProfile k) :
    ContinuationDescends transmitted allowed ↔
      ∀ x y : Fin n, transmitted x = transmitted y → ContinuationEquiv allowed x y := by
  constructor
  · rintro ⟨dec, hdec⟩ x y hxy u
    rw [← hdec x u, ← hdec y u, hxy]
  · intro hfc
    exact ⟨fun ρ => findContinuation transmitted allowed ρ n,
      fun x u => findContinuation_spec transmitted allowed hfc x n x.isLt u⟩

theorem recoversContinuation_iff_joint_fibre_constant {n k m : Nat} {K : Type} [DecidableEq K]
    (transmitted : Fin n → K) (supp : Fin n → Fin m)
    (allowed : Fin n → ContinuationProfile k) :
    RecoversContinuation transmitted supp allowed ↔
      ∀ x y : Fin n, transmitted x = transmitted y → supp x = supp y →
        ContinuationEquiv allowed x y := by
  constructor
  · rintro ⟨dec, hdec⟩ x y ht hs u
    rw [← hdec x u, ← hdec y u, ht, hs]
  · intro h
    have hfc : ∀ x y : Fin n, (transmitted x, supp x) = (transmitted y, supp y) →
        ContinuationEquiv allowed x y := fun x y hxy =>
      h x y (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)
    obtain ⟨dec, hdec⟩ := (continuation_descends_iff_fibre_constant
      (fun x => (transmitted x, supp x)) allowed).mpr hfc
    exact ⟨fun ρ s => dec (ρ, s), hdec⟩

/-- Exact pigeonhole lower bound for the minimal supplementary channel recovering
continuation-equivalence (`DER-15022`): `j` distinct continuation profiles inside one transmitted
fibre require at least `j` supplementary channel states. -/
theorem continuation_channel_lower_bound {n k m j : Nat} {K : Type} [DecidableEq K]
    (transmitted : Fin n → K) (supp : Fin n → Fin m)
    (allowed : Fin n → ContinuationProfile k)
    (hrec : RecoversContinuation transmitted supp allowed)
    (ρ : K) (e : Fin j → Fin n)
    (he : ∀ i : Fin j, transmitted (e i) = ρ)
    (hdist : ∀ i1 i2 : Fin j, ContinuationEquiv allowed (e i1) (e i2) → i1 = i2) :
    j ≤ m := by
  apply fin_injective_le j m (fun i => supp (e i))
  intro i1 i2 hsupp
  apply hdist
  exact (recoversContinuation_iff_joint_fibre_constant transmitted supp allowed).mp hrec
    (e i1) (e i2) ((he i1).trans (he i2).symm) hsupp

/-- Concrete 2-state continuation witness (`n = 2, k = 2`): identical transmitted report `0`,
distinct allowed continuation sets (`[true, false]` vs `[false, true]`), minimal supplementary
channel cardinality `m_min = 2` (`1` bit). -/
def cont2Transmitted : Fin 2 → Fin 1 := fun _ => 0

def cont2Allowed : Fin 2 → ContinuationProfile 2
  | ⟨0, _⟩, ⟨0, _⟩ => true
  | ⟨0, _⟩, ⟨1, _⟩ => false
  | ⟨1, _⟩, ⟨0, _⟩ => false
  | ⟨1, _⟩, ⟨1, _⟩ => true

theorem twoState_continuation_recovery_exact_min :
    ¬ ContinuationDescends cont2Transmitted cont2Allowed ∧
    (∀ supp : Fin 2 → Fin 1, ¬ RecoversContinuation cont2Transmitted supp cont2Allowed) ∧
    RecoversContinuation cont2Transmitted (fun x : Fin 2 => x) cont2Allowed := by
  refine ⟨?_, ?_, ?_⟩
  · intro hd
    have hfc := (continuation_descends_iff_fibre_constant _ _).mp hd
      ⟨0, by decide⟩ ⟨1, by decide⟩ rfl ⟨0, by decide⟩
    exact Bool.noConfusion hfc
  · intro supp hrec
    have hle := continuation_channel_lower_bound cont2Transmitted supp cont2Allowed hrec
      0 (fun i => i) (fun _ => rfl) (by
        intro i1 i2 heq
        match i1, i2 with
        | ⟨0, _⟩, ⟨0, _⟩ => rfl
        | ⟨1, _⟩, ⟨1, _⟩ => rfl
        | ⟨0, _⟩, ⟨1, _⟩ => exact Bool.noConfusion (heq ⟨0, by decide⟩)
        | ⟨1, _⟩, ⟨0, _⟩ => exact Bool.noConfusion (heq ⟨0, by decide⟩))
    omega
  · rw [recoversContinuation_iff_joint_fibre_constant]
    intro x y _ hxy u
    rw [hxy]

/-- Concrete 3-state continuation witness (`n = 3, k = 2`): identical transmitted report `0`,
`3` distinct allowed continuation sets (`[true, false]`, `[false, true]`, `[true, true]`),
minimal supplementary channel cardinality `m_min = 3`. -/
def cont3Transmitted : Fin 3 → Fin 1 := fun _ => 0

def cont3Allowed : Fin 3 → ContinuationProfile 2
  | ⟨0, _⟩, ⟨0, _⟩ => true
  | ⟨0, _⟩, ⟨1, _⟩ => false
  | ⟨1, _⟩, ⟨0, _⟩ => false
  | ⟨1, _⟩, ⟨1, _⟩ => true
  | ⟨2, _⟩, _ => true

theorem threeState_continuation_recovery_exact_min :
    ¬ ContinuationDescends cont3Transmitted cont3Allowed ∧
    (∀ m : Nat, m < 3 → ∀ supp : Fin 3 → Fin m,
      ¬ RecoversContinuation cont3Transmitted supp cont3Allowed) ∧
    RecoversContinuation cont3Transmitted (fun x : Fin 3 => x) cont3Allowed := by
  refine ⟨?_, ?_, ?_⟩
  · intro hd
    have hfc := (continuation_descends_iff_fibre_constant _ _).mp hd
      ⟨0, by decide⟩ ⟨1, by decide⟩ rfl ⟨0, by decide⟩
    exact Bool.noConfusion hfc
  · intro m hm supp hrec
    have hle := continuation_channel_lower_bound cont3Transmitted supp cont3Allowed hrec
      0 (fun i => i) (fun _ => rfl) (by
        intro i1 i2 heq
        match i1, i2 with
        | ⟨0, _⟩, ⟨0, _⟩ => rfl
        | ⟨1, _⟩, ⟨1, _⟩ => rfl
        | ⟨2, _⟩, ⟨2, _⟩ => rfl
        | ⟨0, _⟩, ⟨1, _⟩ => exact Bool.noConfusion (heq ⟨0, by decide⟩)
        | ⟨1, _⟩, ⟨0, _⟩ => exact Bool.noConfusion (heq ⟨0, by decide⟩)
        | ⟨0, _⟩, ⟨2, _⟩ => exact Bool.noConfusion (heq ⟨1, by decide⟩)
        | ⟨2, _⟩, ⟨0, _⟩ => exact Bool.noConfusion (heq ⟨1, by decide⟩)
        | ⟨1, _⟩, ⟨2, _⟩ => exact Bool.noConfusion (heq ⟨0, by decide⟩)
        | ⟨2, _⟩, ⟨1, _⟩ => exact Bool.noConfusion (heq ⟨0, by decide⟩))
    omega
  · rw [recoversContinuation_iff_joint_fibre_constant]
    intro x y _ hxy u
    rw [hxy]

/-! ## 4. Dependency audit (`#print axioms`, strictly within `{propext, Quot.sound}`) -/

#print axioms same_appendReport_iff
#print axioms residueCount_eq_zero_iff_recoverable
#print axioms boundary_cases_residue_and_class
#print axioms residueCount_append_le
#print axioms classCount_le_n
#print axioms classCount_append_ge
#print axioms separatingStep_progress
#print axioms firstConflictIndicator_separating
#print axioms continuation_policy_terminates_le_n_sub_classCount
#print axioms singletonPrefix_residueCount
#print axioms singletonPrefix_sharp_n_sub_one
#print axioms le_two_pow_minBits
#print axioms minBits_le_of_le_two_pow
#print axioms minBits_small_values
#print axioms transcript_lower_bound
#print axioms alternatingBit_simultaneous_halving
#print axioms iterAlternating_residue_exp_decay
#print axioms iterAlternating_maxFibreValues_le_one
#print axioms recoverable_of_maxFibreValues_le_one
#print axioms iterAlternating_exact_optimal_termination
#print axioms residueCount_le_sq
#print axioms iterAlternating_normalized_rate_q
#print axioms mult20_countercheck_certified
#print axioms sampleDecode_sound
#print axioms sampleDecode_visited_exact
#print axioms unvisitedCount_mono
#print axioms distinct_draws_cover_all_fibres
#print axioms distinct_draws_sharp_of_min_fibre
#print axioms distinct_draws_worst_case_sharp
#print axioms distinct_draws_single_fibre_sharp
#print axioms nat_bernoulli_inv_bound
#print axioms q_one_sub_pow_mul_le_one
#print axioms q_one_sub_pow_le_inv
#print axioms named_fibre_miss_bound
#print axioms expected_missing_mass_bound
#print axioms all_fibre_union_miss_bound
#print axioms two_equiprobable_fibres_refutes_unscaled_all_fibre_bound
#print axioms without_replacement_binomial_le_iid
#print axioms record_append_residue_law
#print axioms duplicate_channel_stall
#print axioms drift_return_family_quadratic_residue
#print axioms drift_return_refutes_every_polynomial_decay
#print axioms fixed_capacity_modulo_collision
#print axioms continuation_descends_iff_fibre_constant
#print axioms recoversContinuation_iff_joint_fibre_constant
#print axioms continuation_channel_lower_bound
#print axioms twoState_continuation_recovery_exact_min
#print axioms threeState_continuation_recovery_exact_min

end WitnessedDifference.ResidueRefinement
