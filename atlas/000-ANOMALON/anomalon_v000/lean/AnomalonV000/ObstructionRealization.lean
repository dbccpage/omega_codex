import AnomalonV000.Core
import AnomalonV000.Acquisition

set_option autoImplicit false

/-!
# AnomalonV000.ObstructionRealization

AuthorityEffect: None.
Terms: `AnomalonV000.Core`, `AnomalonV000.Acquisition` (`Init` only).
Zero Mathlib, zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero `unsafe`.

Adversarial integration and deep extension of Fugu derivation
`006_obstruction_hypergraph_realization.lean` (Investigation C):
1. `Init`-only propositional AND executable Boolean realization of finite obstruction
   hypergraphs (`Compatible`, `MaximalCompatible`, `MinimalIncompatible`, `Realizes`,
   `WeightedRealizes`, `execMaxCompat`, `execCanonicalA`, `execCanonical_realizes`).
2. Exact minimum assignment-space cardinality theorem (`card_maximalCompatible_le`,
   `minimum_assignment_space_cardinality`), sharper non-clutter theorem
   (`minimalIncompatible_iff_minimalEdge`), all `006` edge cases, and sharpened
   weighted lower bound (`weighted_positive_support_lower_bound`,
   `zero_weight_separates_weighted_from_unweighted`).
3. **`001`↔`006` exact complement duality:** `deletionRepair_iff_hits`,
   `maximalCompatible_iff_blocker_compl`, `obstructions_deletionRepair_iff`,
   and `min_realization_card_eq_blocker_count`.
4. **Rigidity vs non-uniqueness:**
   - `min_realization_unique_up_to_iso` (minimum-cardinality realizations are rigid up to bijection),
   - `non_isomorphic_realizations_same_hypergraph` (at `|Y| = |MaxCompat| + 1`, non-isomorphic
     realizations exist with distinct coverage and fiber cardinalities).
5. **Exponential lower bound:** `matching_clutter_exponential_lower_bound` (`m` disjoint binary
   edges require `≥ 2 ^ m` assignments in every finite realization!).
6. **Functoriality & quotient failure:** `realizes_restriction`, `realizes_disjoint_product`,
   and `quotient_destroys_incompatibility_countermodel`.
-/

namespace AnomalonV000.ObstructionRealization

open AnomalonV000.Core
open AnomalonV000.Core.BitSet
open AnomalonV000.Acquisition

/-! ## 1. Propositional & executable realization (`006` in `Init`-only `AnomalonV000`) -/

section CoreRealization

variable {n : Nat}

def Compatible (H : BitSet n → Prop) (S : BitSet n) : Prop :=
  ∀ e, H e → ¬ subset e S

def MaximalCompatible (H : BitSet n → Prop) (M : BitSet n) : Prop :=
  Compatible H M ∧ ∀ T : BitSet n, Compatible H T → subset M T → T = M

def MinimalIncompatible (H : BitSet n → Prop) (S : BitSet n) : Prop :=
  ¬ Compatible H S ∧ ∀ T : BitSet n, ssubset T S → Compatible H T

def Realizes (H : BitSet n → Prop) {Y : Type} (A : Fin n → Y → Prop) : Prop :=
  ∀ S : BitSet n, (∃ y : Y, ∀ v : Fin n, S v = true → A v y) ↔ Compatible H S

def WeightedRealizes (H : BitSet n → Prop) {Y : Type} (weight : Y → Nat)
    (A : Fin n → Y → Prop) : Prop :=
  ∀ S : BitSet n, (∃ y : Y, 0 < weight y ∧ ∀ v : Fin n, S v = true → A v y) ↔ Compatible H S

theorem compatible_downward (H : BitSet n → Prop) : DownwardClosed (Compatible H) :=
  fun _ _ hAB hB e he heA => hB e he (subset_trans heA hAB)

theorem exists_maximal_compatible (H : BitSet n → Prop) {S : BitSet n} (hS : Compatible H S) :
    ∃ M : BitSet n, MaximalCompatible H M ∧ subset S M := by
  obtain ⟨M, hSM, hM⟩ := exists_maximal_satisfiable_superset (Compatible H) hS
  refine ⟨M, ⟨hM.1, fun T hT hMT => Classical.byContradiction fun hne =>
    hM.2 T ⟨hMT, fun h => hne h.symm⟩ hT⟩, hSM⟩

def canonicalAcceptable (H : BitSet n → Prop) (v : Fin n)
    (M : {M : BitSet n // MaximalCompatible H M}) : Prop :=
  M.1 v = true

theorem canonical_realizes (H : BitSet n → Prop) : Realizes H (canonicalAcceptable H) := by
  intro S
  constructor
  · rintro ⟨M, hM⟩ e he heS
    exact M.2.1 e he (fun v hv => hM v (heS v hv))
  · intro hS
    obtain ⟨M, hM, hSM⟩ := exists_maximal_compatible H hS
    exact ⟨⟨M, hM⟩, fun v hv => hSM v hv⟩

/-- Sharper than `006`: holds for ANY hypergraph `H` (not just clutters!). -/
theorem minimalIncompatible_iff_minimalEdge (H : BitSet n → Prop) (S : BitSet n) :
    MinimalIncompatible H S ↔ MinimalEdge H S := by
  constructor
  · rintro ⟨hBad, hMin⟩
    have ⟨e, heH, heS⟩ : ∃ e, H e ∧ subset e S := Classical.byContradiction fun hNo =>
      hBad fun e he heS => hNo ⟨e, he, heS⟩
    have hEq : e = S := Classical.byContradiction fun hNe =>
      hMin e ⟨heS, hNe⟩ e heH (subset_refl e)
    subst hEq
    refine ⟨heH, fun K hKH hKS => Classical.byContradiction fun hNe =>
      hMin K ⟨hKS, hNe⟩ K hKH (subset_refl K)⟩
  · rintro ⟨hSH, hMin⟩
    refine ⟨fun hc => hc S hSH (subset_refl S), fun T hTS e heH heT => ?_⟩
    have heEq := hMin e heH (subset_trans heT hTS.1)
    subst heEq
    exact hTS.2 (subset_antisymm hTS.1 heT)

theorem minimalIncompatible_iff_mem (H : BitSet n → Prop) (hC : IsClutter H) (S : BitSet n) :
    MinimalIncompatible H S ↔ H S := by
  rw [minimalIncompatible_iff_minimalEdge]
  exact ⟨fun h => h.1, fun h => clutter_edge_is_minimal hC h⟩

def compatibleB (H : List (BitSet n)) (S : BitSet n) : Bool :=
  H.all (fun e => !(subsetb e S))

theorem compatibleB_iff (H : List (BitSet n)) (S : BitSet n) :
    compatibleB H S = true ↔ Compatible (fun e => e ∈ H) S := by
  simp [compatibleB, Compatible, List.all_eq_true, subsetb]

def maximalCompatibleB (H : List (BitSet n)) (M : BitSet n) : Bool :=
  compatibleB H M &&
  (allSubsets n).all (fun T => !(compatibleB H T && subsetb M T && !(eqb M T)))

theorem maximalCompatibleB_iff (H : List (BitSet n)) (M : BitSet n) :
    maximalCompatibleB H M = true ↔ MaximalCompatible (fun e => e ∈ H) M := by
  unfold maximalCompatibleB MaximalCompatible
  simp only [Bool.and_eq_true, compatibleB_iff, List.all_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, Bool.not_eq_false', subsetb, eqb, decide_eq_true_eq,
    decide_eq_false_iff_not]
  constructor
  · rintro ⟨hM, hAll⟩
    refine ⟨hM, fun T hT hMT => ?_⟩
    have := hAll T (mem_allSubsets T)
    rcases this with (hnotC | hnotS) | hEq
    · exact False.elim (by
        have ht := (compatibleB_iff H T).mpr hT
        rw [hnotC] at ht; cases ht)
    · exact False.elim (hnotS hMT)
    · exact hEq.symm
  · rintro ⟨hM, hMax⟩
    refine ⟨hM, fun T _ => ?_⟩
    by_cases hT : Compatible (fun e => e ∈ H) T
    · by_cases hMT : subset M T
      · exact Or.inr (hMax T hT hMT).symm
      · exact Or.inl (Or.inr hMT)
    · exact Or.inl (Or.inl (by
        cases hcb : compatibleB H T with
        | false => rfl
        | true => exact False.elim (hT ((compatibleB_iff H T).mp hcb))))

def execMaxCompat (H : List (BitSet n)) : List (BitSet n) :=
  (allSubsets n).filter (maximalCompatibleB H)

theorem mem_execMaxCompat_iff (H : List (BitSet n)) (M : BitSet n) :
    M ∈ execMaxCompat H ↔ MaximalCompatible (fun e => e ∈ H) M := by
  simp [execMaxCompat, mem_allSubsets, maximalCompatibleB_iff]

theorem execMaxCompat_nodup (H : List (BitSet n)) : (execMaxCompat H).Nodup :=
  list_filter_nodup _ (allSubsets_nodup n)

def execCanonicalA (H : List (BitSet n)) (v : Fin n) (i : Fin (execMaxCompat H).length) : Bool :=
  (execMaxCompat H)[i] v

/-- Constructive canonical realization (zero `Classical.choice`). -/
theorem execCanonical_realizes (H : List (BitSet n)) :
    Realizes (fun e => e ∈ H) (fun v i => execCanonicalA H v i = true) := by
  intro S
  constructor
  · rintro ⟨i, hi⟩ e he heS
    have hM := (mem_execMaxCompat_iff H (execMaxCompat H)[i]).mp (List.getElem_mem ..)
    exact hM.1 e he (fun v hv => hi v (heS v hv))
  · intro hS
    have ⟨M, hM, hSM⟩ : ∃ M, MaximalCompatible (fun e => e ∈ H) M ∧ subset S M := by
      let cand := (allSubsets n).filter (fun T => compatibleB H T && subsetb S T)
      have hSmem : S ∈ cand := List.mem_filter.mpr ⟨mem_allSubsets S,
        Bool.and_eq_true_iff.mpr ⟨(compatibleB_iff H S).mpr hS, decide_eq_true (subset_refl S)⟩⟩
      have hne : cand ≠ [] := fun h => by rw [h] at hSmem; cases hSmem
      obtain ⟨M, hMmem, hMmax⟩ := exists_max_key card hne
      have hMp := Bool.and_eq_true_iff.mp (List.mem_filter.mp hMmem).2
      have hMc : Compatible (fun e => e ∈ H) M := (compatibleB_iff H M).mp hMp.1
      have hSM' : subset S M := of_decide_eq_true hMp.2
      refine ⟨M, ⟨hMc, fun T hTc hMT => ?_⟩, hSM'⟩
      by_cases hEq : T = M
      · exact hEq
      · have hTmem : T ∈ cand := List.mem_filter.mpr ⟨mem_allSubsets T,
          Bool.and_eq_true_iff.mpr ⟨(compatibleB_iff H T).mpr hTc,
            decide_eq_true (subset_trans hSM' hMT)⟩⟩
        have hlt := card_lt_of_ssubset ⟨hMT, fun h => hEq h.symm⟩
        have hle := hMmax T hTmem
        omega
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((mem_execMaxCompat_iff H M).mpr hM)
    exact ⟨⟨i, hi⟩, fun v hv => hSM v hv⟩

private noncomputable def supportProp {Y : Type}
    (A : Fin n → Y → Prop) (y : Y) : BitSet n :=
  fun v => @decide (A v y) (Classical.propDecidable _)

private theorem supportProp_iff {Y : Type} (A : Fin n → Y → Prop) (y : Y) (v : Fin n) :
    supportProp A y v = true ↔ A v y := by
  dsimp only [supportProp]
  exact ⟨@of_decide_eq_true _ (Classical.propDecidable _),
         @decide_eq_true _ (Classical.propDecidable _)⟩

/-- Lower bound from `006`: any realization of `H` over `Fin m` has `|MaxCompat H| ≤ m`. -/
theorem card_maximalCompatible_le (H : List (BitSet n)) {m : Nat}
    (A : Fin n → Fin m → Prop) (hA : Realizes (fun e => e ∈ H) A) :
    (execMaxCompat H).length ≤ m := by
  cases m with
  | zero =>
    cases hMC : execMaxCompat H with
    | nil => simp
    | cons M rest =>
      have hM : MaximalCompatible (fun e => e ∈ H) M :=
        (mem_execMaxCompat_iff H M).mp (by rw [hMC]; exact List.mem_cons_self ..)
      obtain ⟨y, _⟩ := (hA M).mpr hM.1
      exact Fin.elim0 y
  | succ k =>
    letI : DecidablePred (Compatible (fun e => e ∈ H)) := fun _ => Classical.propDecidable _
    let f : BitSet n → Fin (k + 1) := fun M =>
      if h : Compatible (fun e => e ∈ H) M then
        Classical.choose ((hA M).mpr h)
      else ⟨0, Nat.zero_lt_succ k⟩
    have hfSpec : ∀ M, Compatible (fun e => e ∈ H) M → ∀ v, M v = true → A v (f M) := by
      intro M hC
      dsimp only [f]
      rw [dite_eq_left hC]
      exact Classical.choose_spec ((hA M).mpr hC)
    have hSupEq : ∀ M, MaximalCompatible (fun e => e ∈ H) M →
        supportProp A (f M) = M := by
      intro M hM
      have hSC : Compatible (fun e => e ∈ H) (supportProp A (f M)) :=
        (hA _).mp ⟨f M, fun v hv => (supportProp_iff A (f M) v).mp hv⟩
      have hMS : subset M (supportProp A (f M)) :=
        fun v hv => (supportProp_iff A (f M) v).mpr (hfSpec M hM.1 v hv)
      exact hM.2 _ hSC hMS
    exact list_length_le_of_inj (execMaxCompat H) (List.finRange (k + 1)) f
      (execMaxCompat_nodup H)
      (fun M₁ h₁ M₂ h₂ hEq => by
        have hM₁ := (mem_execMaxCompat_iff H M₁).mp h₁
        have hM₂ := (mem_execMaxCompat_iff H M₂).mp h₂
        rw [← hSupEq M₁ hM₁, ← hSupEq M₂ hM₂, hEq])
      (fun M _ => List.mem_finRange (f M))
    |> fun h => by rwa [List.length_finRange] at h

/-- Exact minimum assignment-space cardinality theorem (`006`): `execCanonicalA H`
    attains equality with the lower bound. -/
theorem minimum_assignment_space_cardinality (H : List (BitSet n)) :
    Realizes (fun e => e ∈ H) (fun v i => execCanonicalA H v i = true) ∧
    ∀ {m : Nat} (A : Fin n → Fin m → Prop),
      Realizes (fun e => e ∈ H) A → (execMaxCompat H).length ≤ m :=
  ⟨execCanonical_realizes H, fun A hA => card_maximalCompatible_le H A hA⟩

/-! ### All `006` edge cases & weighted realizations -/

theorem compatible_empty_clutter (S : BitSet n) : Compatible (fun _ => False) S :=
  fun _ h => False.elim h

theorem maximalCompatible_empty_clutter (M : BitSet n) :
    MaximalCompatible (fun _ => False) M ↔ M = univ := by
  constructor
  · intro hM
    exact (hM.2 univ (compatible_empty_clutter univ) (fun _ _ => rfl)).symm
  · rintro rfl
    exact ⟨compatible_empty_clutter univ,
           fun T _ hU => subset_antisymm (fun _ _ => rfl) hU⟩

theorem compatible_empty (H : BitSet n → Prop) : Compatible H empty ↔ ¬ H empty := by
  constructor
  · intro h hE; exact h empty hE (subset_refl empty)
  · intro h e he heS
    have hEq : e = empty := subset_antisymm heS (empty_subset e)
    exact h (hEq ▸ he)

theorem not_compatible_of_empty_mem {H : BitSet n → Prop} {S : BitSet n} (h : H empty) :
    ¬ Compatible H S :=
  fun hc => hc empty h (empty_subset S)

theorem compatible_of_zero (H : BitSet 0 → Prop) (S : BitSet 0) :
    Compatible H S ↔ ¬ H empty := by
  have hS : S = empty := ext fun i => Fin.elim0 i
  rw [hS]; exact compatible_empty H

theorem canonicalAcceptable_eq_empty_of_singleton (H : BitSet n → Prop) {v : Fin n}
    (hv : H (BitSet.singleton v)) (M : {M : BitSet n // MaximalCompatible H M}) :
    ¬ canonicalAcceptable H v M := by
  intro hvM
  apply M.2.1 (BitSet.singleton v) hv
  intro x hx
  have hEq : x = v := of_decide_eq_true hx
  rwa [hEq]

theorem minimalIncompatible_singleton (E S : BitSet n) :
    MinimalIncompatible (fun K => K = E) S ↔ S = E := by
  rw [minimalIncompatible_iff_minimalEdge]
  constructor
  · exact fun h => h.1
  · rintro rfl; exact ⟨rfl, fun _ h _ => h⟩

theorem arbitrary_minimal_obstruction_arity (k : Nat) :
    MinimalIncompatible (fun K : BitSet k => K = univ) univ ∧
    (∀ T : BitSet k, ssubset T univ → Compatible (fun K => K = univ) T) ∧
    card (univ : BitSet k) = k := by
  refine ⟨(minimalIncompatible_singleton univ univ).mpr rfl, fun T hT e he heT => ?_, ?_⟩
  · subst he; exact hT.2 (subset_antisymm hT.1 heT)
  · have : ∀ (xs : List (Fin k)), listSum (fun i : Fin k => if (univ : BitSet k) i then 1 else 0) xs = xs.length := by
      intro xs; induction xs with
      | nil => rfl
      | cons x xs ih =>
        change 1 + listSum (fun i : Fin k => if (univ : BitSet k) i = true then 1 else 0) xs = xs.length + 1
        omega
    change listSum (fun i : Fin k => if univ i then 1 else 0) (List.finRange k) = k
    rw [this, List.length_finRange]

theorem weightedRealizes_iff (H : BitSet n → Prop) {Y : Type}
    (weight : Y → Nat) (A : Fin n → Y → Prop) (hw : ∀ y, 0 < weight y) :
    WeightedRealizes H weight A ↔ Realizes H A :=
  ⟨fun hW S => ⟨fun ⟨y, hy⟩ => (hW S).mp ⟨y, hw y, hy⟩,
                fun hS => let ⟨y, _, hy⟩ := (hW S).mpr hS; ⟨y, hy⟩⟩,
   fun hR S => ⟨fun ⟨y, _, hy⟩ => (hR S).mp ⟨y, hy⟩,
                fun hS => let ⟨y, hy⟩ := (hR S).mpr hS; ⟨y, hw y, hy⟩⟩⟩

theorem canonical_weightedRealizes (H : BitSet n → Prop)
    (weight : {M : BitSet n // MaximalCompatible H M} → Nat) (hw : ∀ M, 0 < weight M) :
    WeightedRealizes H weight (canonicalAcceptable H) :=
  (weightedRealizes_iff H weight (canonicalAcceptable H) hw).mpr (canonical_realizes H)

/-- Role B sharpening of `006`'s weighted realization: zero weights are allowed, and
    the lower bound counts strictly positive-weight assignments. -/
theorem weighted_positive_support_lower_bound (H : List (BitSet n)) {m : Nat}
    (weight : Fin m → Nat) (A : Fin n → Fin m → Prop)
    (hW : WeightedRealizes (fun e => e ∈ H) weight A) :
    (execMaxCompat H).length ≤ ((List.finRange m).filter (fun y => decide (0 < weight y))).length := by
  let posList := (List.finRange m).filter (fun y => decide (0 < weight y))
  cases hPL : posList with
  | nil =>
    cases hMC : execMaxCompat H with
    | nil => simp
    | cons M rest =>
      have hM := (mem_execMaxCompat_iff H M).mp (by rw [hMC]; exact List.mem_cons_self ..)
      obtain ⟨y, hyw, _⟩ := (hW M).mpr hM.1
      have hMem : y ∈ posList := List.mem_filter.mpr ⟨List.mem_finRange y, decide_eq_true hyw⟩
      rw [hPL] at hMem; cases hMem
  | cons y₀ rest =>
    letI : DecidablePred (Compatible (fun e => e ∈ H)) := fun _ => Classical.propDecidable _
    let f : BitSet n → Fin m := fun M =>
      if h : Compatible (fun e => e ∈ H) M then Classical.choose ((hW M).mpr h) else y₀
    have hfSpec : ∀ M, Compatible (fun e => e ∈ H) M →
        0 < weight (f M) ∧ ∀ v, M v = true → A v (f M) := by
      intro M hC; dsimp only [f]; rw [dite_eq_left hC]
      exact Classical.choose_spec ((hW M).mpr hC)
    have hSupEq : ∀ M, MaximalCompatible (fun e => e ∈ H) M →
        supportProp A (f M) = M := by
      intro M hM
      have hSC : Compatible (fun e => e ∈ H) (supportProp A (f M)) :=
        (hW _).mp ⟨f M, (hfSpec M hM.1).1, fun v hv => (supportProp_iff A (f M) v).mp hv⟩
      exact hM.2 _ hSC (fun v hv => (supportProp_iff A (f M) v).mpr ((hfSpec M hM.1).2 v hv))
    have hle := list_length_le_of_inj (execMaxCompat H) posList f
      (execMaxCompat_nodup H)
      (fun M₁ h₁ M₂ h₂ hEq => by
        rw [← hSupEq M₁ ((mem_execMaxCompat_iff H M₁).mp h₁),
            ← hSupEq M₂ ((mem_execMaxCompat_iff H M₂).mp h₂), hEq])
      (fun M hM => List.mem_filter.mpr ⟨List.mem_finRange _,
        decide_eq_true (hfSpec M ((mem_execMaxCompat_iff H M).mp hM).1).1⟩)
    exact hle

/-- Role B countermodel: a zero-weight element separates `Realizes` from `WeightedRealizes`. -/
theorem zero_weight_separates_weighted_from_unweighted :
    let H : BitSet 1 → Prop := fun _ => False
    let w : Fin 1 → Nat := fun _ => 0
    let A : Fin 1 → Fin 1 → Prop := fun _ _ => True
    Realizes H A ∧ ¬ WeightedRealizes H w A := by
  intro H w A
  refine ⟨fun _ => ⟨fun _ _ h _ => False.elim h, fun _ => ⟨⟨0, by omega⟩, fun _ _ => trivial⟩⟩,
    fun hW => by
      obtain ⟨_, hw, _⟩ := (hW empty).mpr (compatible_empty_clutter empty)
      dsimp only [w] at hw
      omega⟩

end CoreRealization

/-! ## 2. Exact `001`↔`006` complement duality, rigidity, non-uniqueness, and exponential bound -/

section DualityAndNewResults

variable {n : Nat}

def DeletionRepair (H : BitSet n → Prop) (R : BitSet n) : Prop :=
  Compatible H (compl R)

theorem deletionRepair_iff_hits (H : BitSet n → Prop) (R : BitSet n) :
    DeletionRepair H R ↔ Hits H R := by
  constructor
  · intro hC e he
    exact Classical.byContradiction fun hNo =>
      hC e he (fun i hei => by
        cases hRi : R i with
        | false => simp [compl, hRi]
        | true => exact False.elim (hNo ⟨i, hRi, hei⟩))
  · intro hH e he hsub
    obtain ⟨i, hiR, hie⟩ := hH e he
    have := hsub i hie
    simp [compl, hiR] at this

theorem maximalCompatible_iff_blocker_compl (H : BitSet n → Prop) (M : BitSet n) :
    MaximalCompatible H M ↔ Blocker H (compl M) := by
  constructor
  · rintro ⟨hC, hMax⟩
    refine ⟨(deletionRepair_iff_hits H (compl M)).mp (by simpa [DeletionRepair, compl_compl] using hC),
            fun S hSM hSHit => ?_⟩
    have hCompC : Compatible H (compl S) := (deletionRepair_iff_hits H S).mpr hSHit
    have hMS : subset M (compl S) := by
      have := compl_subset_compl_iff.mpr hSM.1
      rwa [compl_compl] at this
    have hEq := hMax (compl S) hCompC hMS
    exact hSM.2 (by rw [← hEq, compl_compl])
  · rintro ⟨hHit, hMin⟩
    refine ⟨(deletionRepair_iff_hits H (compl M)).mpr hHit |> fun h => by
              simpa [DeletionRepair, compl_compl] using h,
            fun T hTC hMT => ?_⟩
    have hCHit : Hits H (compl T) := (deletionRepair_iff_hits H (compl T)).mp (by
      simpa [DeletionRepair, compl_compl] using hTC)
    have hSub : subset (compl T) (compl M) := compl_subset_compl_iff.mpr hMT
    have hEq : compl T = compl M := Classical.byContradiction fun hne =>
      hMin (compl T) ⟨hSub, hne⟩ hCHit
    have := congrArg compl hEq
    simpa [compl_compl] using this

theorem obstructions_deletionRepair_iff (H : BitSet n → Prop) (E : BitSet n) :
    Obstructions (DeletionRepair H) E ↔ MinimalEdge H E := by
  have hRep : ∀ B, DeletionRepair H B ↔ Hits H B := deletionRepair_iff_hits H
  exact (minimal_edges_of_hitting_representation (DeletionRepair H) H hRep E).symm

def blockerB (H : List (BitSet n)) (T : BitSet n) : Bool :=
  hitsListB H T &&
  (allSubsets n).all (fun S => !(hitsListB H S && subsetb S T && !(eqb S T)))

def execBlockers (H : List (BitSet n)) : List (BitSet n) :=
  (allSubsets n).filter (blockerB H)

theorem mem_execBlockers_iff (H : List (BitSet n)) (T : BitSet n) :
    T ∈ execBlockers H ↔ Blocker (fun e => e ∈ H) T := by
  simp only [execBlockers, List.mem_filter, mem_allSubsets, true_and, blockerB,
    Bool.and_eq_true, hitsListB_iff, List.all_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, Bool.not_eq_false', subsetb, eqb, decide_eq_true_eq,
    decide_eq_false_iff_not, Blocker, Hits, ssubset]
  constructor
  · rintro ⟨hHit, hAll⟩
    refine ⟨hHit, fun S ⟨hST, hne⟩ hSHit => ?_⟩
    rcases hAll S trivial with (hno | hns) | hEq
    · have ht := (hitsListB_iff H S).mpr hSHit
      rw [hno] at ht; cases ht
    · exact hns hST
    · exact hne hEq
  · rintro ⟨hHit, hMin⟩
    refine ⟨hHit, fun S _ => ?_⟩
    by_cases hS : ∀ E ∈ H, intersects S E
    · by_cases hST : subset S T
      · exact Or.inr (Classical.byContradiction fun hne => hMin S ⟨hST, hne⟩ hS)
      · exact Or.inl (Or.inr hST)
    · exact Or.inl (Or.inl (by
        cases hb : hitsListB H S with
        | false => rfl
        | true => exact False.elim (hS ((hitsListB_iff H S).mp hb))))

/-- `001`↔`006` exact cardinality duality: the minimum assignment-space size equals
    the exact count of minimal deletion repairs (blockers). -/
theorem min_realization_card_eq_blocker_count (H : List (BitSet n)) :
    (execMaxCompat H).length = (execBlockers H).length := by
  have h1 : (execMaxCompat H).length ≤ (execBlockers H).length :=
    list_length_le_of_inj (execMaxCompat H) (execBlockers H) compl
      (execMaxCompat_nodup H)
      (fun a _ b _ h => by have := congrArg compl h; simpa [compl_compl] using this)
      (fun M hM => (mem_execBlockers_iff H (compl M)).mpr
        ((maximalCompatible_iff_blocker_compl _ M).mp ((mem_execMaxCompat_iff H M).mp hM)))
  have h2 : (execBlockers H).length ≤ (execMaxCompat H).length :=
    list_length_le_of_inj (execBlockers H) (execMaxCompat H) compl
      (list_filter_nodup _ (allSubsets_nodup n))
      (fun a _ b _ h => by have := congrArg compl h; simpa [compl_compl] using this)
      (fun T hT => (mem_execMaxCompat_iff H (compl T)).mpr
        ((maximalCompatible_iff_blocker_compl _ (compl T)).mpr (by
          rw [compl_compl]; exact (mem_execBlockers_iff H T).mp hT)))
  omega

/-- Investigation C (rigidity): any realization attaining the exact minimum cardinality
    `m = (execMaxCompat H).length` is isomorphic (via a bijection on assignments) to
    the canonical realization `execCanonicalA H`. -/
theorem min_realization_unique_up_to_iso (H : List (BitSet n)) {m : Nat}
    (A : Fin n → Fin m → Prop) (hA : Realizes (fun e => e ∈ H) A)
    (hmin : m = (execMaxCompat H).length) :
    ∃ (f : Fin (execMaxCompat H).length → Fin m),
      (∀ i j, f i = f j → i = j) ∧
      (∀ y : Fin m, ∃ i, f i = y) ∧
      (∀ i v, A v (f i) ↔ execCanonicalA H v i = true) := by
  cases m with
  | zero =>
    have hlen : (execMaxCompat H).length = 0 := by omega
    refine ⟨fun i => Fin.elim0 (hlen ▸ i),
            fun i => Fin.elim0 (hlen ▸ i),
            fun y => Fin.elim0 y,
            fun i => Fin.elim0 (hlen ▸ i)⟩
  | succ k =>
    letI : DecidablePred (Compatible (fun e => e ∈ H)) := fun _ => Classical.propDecidable _
    let g : BitSet n → Fin (k + 1) := fun M =>
      if h : Compatible (fun e => e ∈ H) M then Classical.choose ((hA M).mpr h)
      else ⟨0, Nat.zero_lt_succ k⟩
    have hgSpec : ∀ M, Compatible (fun e => e ∈ H) M → ∀ v, M v = true → A v (g M) := by
      intro M hC; dsimp only [g]; rw [dite_eq_left hC]
      exact Classical.choose_spec ((hA M).mpr hC)
    have hSupEq : ∀ M, MaximalCompatible (fun e => e ∈ H) M →
        supportProp A (g M) = M := by
      intro M hM
      have hSC : Compatible (fun e => e ∈ H) (supportProp A (g M)) :=
        (hA _).mp ⟨g M, fun v hv => (supportProp_iff A (g M) v).mp hv⟩
      exact hM.2 _ hSC (fun v hv => (supportProp_iff A (g M) v).mpr (hgSpec M hM.1 v hv))
    have hInjG : ∀ M₁ ∈ execMaxCompat H, ∀ M₂ ∈ execMaxCompat H, g M₁ = g M₂ → M₁ = M₂ := by
      intro M₁ h₁ M₂ h₂ hEq
      rw [← hSupEq M₁ ((mem_execMaxCompat_iff H M₁).mp h₁),
          ← hSupEq M₂ ((mem_execMaxCompat_iff H M₂).mp h₂), hEq]
    have hSurjG := list_surj_of_inj_eq_length (execMaxCompat H) (List.finRange (k + 1)) g
      (execMaxCompat_nodup H) (List.nodup_finRange (k + 1)) hInjG
      (fun M _ => List.mem_finRange (g M)) (by rw [List.length_finRange]; omega)
    let f : Fin (execMaxCompat H).length → Fin (k + 1) := fun i => g (execMaxCompat H)[i]
    refine ⟨f, ?_, ?_, ?_⟩
    · intro i j hEq
      have hMEq := hInjG _ (List.getElem_mem ..) _ (List.getElem_mem ..) hEq
      have hInjIdx : ∀ {α : Type} {l : List α}, l.Nodup →
          ∀ {a b : Nat} (ha : a < l.length) (hb : b < l.length), l[a] = l[b] → a = b := by
        intro α l hn
        induction l with
        | nil => intro a _ ha; simp at ha
        | cons x xs ih =>
          cases hn with
          | cons hnot hxs =>
            intro a b ha hb hEq
            cases a with
            | zero =>
              cases b with
              | zero => rfl
              | succ b' =>
                simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hEq
                exact False.elim (hnot x (hEq ▸ List.getElem_mem _) rfl)
            | succ a' =>
              cases b with
              | zero =>
                simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hEq
                exact False.elim (hnot x (hEq.symm ▸ List.getElem_mem _) rfl)
              | succ b' =>
                simp only [List.getElem_cons_succ] at hEq
                exact congrArg Nat.succ (ih hxs (by simpa using ha) (by simpa using hb) hEq)
      exact Fin.ext (hInjIdx (execMaxCompat_nodup H) i.isLt j.isLt hMEq)
    · intro y
      obtain ⟨M, hM, hgy⟩ := hSurjG y (List.mem_finRange y)
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hM
      exact ⟨⟨idx, hidx⟩, hgy⟩
    · intro i v
      have hM := (mem_execMaxCompat_iff H (execMaxCompat H)[i]).mp (List.getElem_mem ..)
      have hS := hSupEq (execMaxCompat H)[i] hM
      have hv := congrFun hS v
      dsimp only [f, execCanonicalA]
      rw [← supportProp_iff A (g (execMaxCompat H)[i]) v, hv]

/-- Investigation C (non-uniqueness): at `|Y| = |MaxCompat H| + 1 = 3`, two realizations
    of `H = {{0, 1}}` are non-isomorphic (different coverage and fiber cardinality). -/
theorem non_isomorphic_realizations_same_hypergraph :
    let H : BitSet 2 → Prop := fun e => e = univ
    let A₁ : Fin 2 → Fin 3 → Prop := fun v y => (v.val = 0 ∧ y.val = 0) ∨ (v.val = 1 ∧ y.val = 1)
    let A₂ : Fin 2 → Fin 3 → Prop := fun v y =>
      (v.val = 0 ∧ (y.val = 0 ∨ y.val = 2)) ∨ (v.val = 1 ∧ y.val = 1)
    Realizes H A₁ ∧ Realizes H A₂ ∧
    (∃ y : Fin 3, ¬ A₁ ⟨0, by omega⟩ y ∧ ¬ A₁ ⟨1, by omega⟩ y) ∧
    (∀ y : Fin 3, A₂ ⟨0, by omega⟩ y ∨ A₂ ⟨1, by omega⟩ y) ∧
    (¬ ∃ (e : Fin 3 → Fin 3), ∀ v y, A₁ v y ↔ A₂ v (e y)) := by
  intro H A₁ A₂
  refine ⟨?_, ?_, ⟨⟨2, by omega⟩, by simp [A₁], by simp [A₁]⟩, ?_, ?_⟩
  · intro S
    constructor
    · rintro ⟨y, hy⟩ e he heS; subst he
      have h0 := hy ⟨0, by omega⟩ (heS _ rfl)
      have h1 := hy ⟨1, by omega⟩ (heS _ rfl)
      rcases h0 with ⟨_, hy0⟩ | ⟨h, _⟩ <;> rcases h1 with ⟨h', _⟩ | ⟨_, hy1⟩ <;> (try dsimp at h) <;> (try dsimp at h') <;> omega
    · intro hC
      by_cases h0 : S ⟨0, by omega⟩ = true
      · have h1 : S ⟨1, by omega⟩ = false := by
          cases hb1 : S ⟨1, by omega⟩ with
          | false => rfl
          | true =>
            exact False.elim (hC univ rfl fun v _ => by
              cases v with | mk vv hvv =>
                have : vv = 0 ∨ vv = 1 := by omega
                rcases this with rfl | rfl
                · exact h0
                · exact hb1)
        exact ⟨⟨0, by omega⟩, fun v hv => by
          cases v with | mk vv hvv =>
            have : vv = 0 ∨ vv = 1 := by omega
            rcases this with rfl | rfl
            · exact Or.inl ⟨rfl, rfl⟩
            · rw [h1] at hv; cases hv⟩
      · exact ⟨⟨1, by omega⟩, fun v hv => by
          cases v with | mk vv hvv =>
            have : vv = 0 ∨ vv = 1 := by omega
            rcases this with rfl | rfl
            · exact False.elim (h0 hv)
            · exact Or.inr ⟨rfl, rfl⟩⟩
  · intro S
    constructor
    · rintro ⟨y, hy⟩ e he heS; subst he
      have h0 := hy ⟨0, by omega⟩ (heS _ rfl)
      have h1 := hy ⟨1, by omega⟩ (heS _ rfl)
      rcases h0 with ⟨_, hy0 | hy2⟩ | ⟨h, _⟩ <;> rcases h1 with ⟨h', _⟩ | ⟨_, hy1⟩ <;> (try dsimp at h) <;> (try dsimp at h') <;> omega
    · intro hC
      by_cases h0 : S ⟨0, by omega⟩ = true
      · have h1 : S ⟨1, by omega⟩ = false := by
          cases hb1 : S ⟨1, by omega⟩ with
          | false => rfl
          | true =>
            exact False.elim (hC univ rfl fun v _ => by
              cases v with | mk vv hvv =>
                have : vv = 0 ∨ vv = 1 := by omega
                rcases this with rfl | rfl; exact h0; exact hb1)
        exact ⟨⟨0, by omega⟩, fun v hv => by
          cases v with | mk vv hvv =>
            have : vv = 0 ∨ vv = 1 := by omega
            rcases this with rfl | rfl
            · exact Or.inl ⟨rfl, Or.inl rfl⟩
            · rw [h1] at hv; cases hv⟩
      · exact ⟨⟨1, by omega⟩, fun v hv => by
          cases v with | mk vv hvv =>
            have : vv = 0 ∨ vv = 1 := by omega
            rcases this with rfl | rfl
            · exact False.elim (h0 hv)
            · exact Or.inr ⟨rfl, rfl⟩⟩
  · intro y
    cases y with | mk yv hyv =>
      have : yv = 0 ∨ yv = 1 ∨ yv = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact Or.inl (Or.inl ⟨rfl, Or.inl rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inl (Or.inl ⟨rfl, Or.inr rfl⟩)
  · rintro ⟨e, he⟩
    have h0 := (he ⟨0, by omega⟩ ⟨2, by omega⟩).mpr
    have h1 := (he ⟨1, by omega⟩ ⟨2, by omega⟩).mpr
    have h0f : ¬ A₁ ⟨0, by omega⟩ ⟨2, by omega⟩ := by simp [A₁]
    have h1f : ¬ A₁ ⟨1, by omega⟩ ⟨2, by omega⟩ := by simp [A₁]
    have ha0 : ¬ A₂ ⟨0, by omega⟩ (e ⟨2, by omega⟩) := fun h => h0f (h0 h)
    have ha1 : ¬ A₂ ⟨1, by omega⟩ (e ⟨2, by omega⟩) := fun h => h1f (h1 h)
    cases hval : e ⟨2, by omega⟩ with
    | mk v hv =>
      have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact ha0 (by rw [hval]; simp [A₂])
      · exact ha1 (by rw [hval]; simp [A₂])
      · exact ha0 (by rw [hval]; simp [A₂])

/-- Investigation C (exponential blowup): `m` disjoint binary conflict edges `{2i, 2i+1}`
    on `2 * m` variables force at least `2 ^ m` assignments in ANY finite realization! -/
def pairEdge (m : Nat) (i : Fin m) : BitSet (2 * m) :=
  fun v => decide (v.val = 2 * i.val ∨ v.val = 2 * i.val + 1)

def matchingClutter (m : Nat) : List (BitSet (2 * m)) :=
  (List.finRange m).map (pairEdge m)

theorem matching_clutter_exponential_lower_bound (m k : Nat)
    (A : Fin (2 * m) → Fin k → Prop)
    (hA : Realizes (fun e => e ∈ matchingClutter m) A) :
    2 ^ m ≤ k := by
  let encode : BitSet m → BitSet (2 * m) := fun b v =>
    if hv : v.val / 2 < m then
      if v.val % 2 = 0 then b ⟨v.val / 2, hv⟩ else !(b ⟨v.val / 2, hv⟩)
    else false
  have hEncMax : ∀ b : BitSet m, MaximalCompatible (fun e => e ∈ matchingClutter m) (encode b) := by
    intro b
    refine ⟨?_, ?_⟩
    · intro e he hsub
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
      have hL : encode b ⟨2 * i.val, by omega⟩ = true := hsub _ (by simp [pairEdge])
      have hR : encode b ⟨2 * i.val + 1, by omega⟩ = true := hsub _ (by simp [pairEdge])
      have hdivL : (2 * i.val) / 2 = i.val := by omega
      have hdivR : (2 * i.val + 1) / 2 = i.val := by omega
      have hmodL : (2 * i.val) % 2 = 0 := by omega
      have hmodR : (2 * i.val + 1) % 2 = 1 := by omega
      dsimp only [encode] at hL hR
      rw [dite_eq_left (by omega)] at hL hR
      have hL' : b i = true := by
        simpa [hdivL, hmodL] using hL
      have hR' : !(b i) = true := by
        simpa [hdivR, hmodR] using hR
      rw [hL'] at hR'; cases hR'
    · intro T hTC hsub
      apply ext; intro v
      cases hTv : T v with
      | false =>
        cases hEv : encode b v with
        | false => rfl
        | true => have := hsub v hEv; rw [hTv] at this; cases this
      | true =>
        cases hEv : encode b v with
        | true => rfl
        | false =>
          let i : Fin m := ⟨v.val / 2, by omega⟩
          let partner : Fin (2 * m) :=
            if v.val % 2 = 0 then ⟨2 * i.val + 1, by omega⟩ else ⟨2 * i.val, by omega⟩
          have hPenc : encode b partner = true := by
            dsimp only [partner, encode] at hEv ⊢
            split
            · next hmod =>
              have hdiv : (2 * i.val + 1) / 2 = v.val / 2 := by dsimp only [i]; omega
              have hmd : (2 * i.val + 1) % 2 = 1 := by omega
              rw [dite_eq_left (by omega)] at hEv ⊢
              simp [hmod] at hEv
              simp [hdiv, hmd, hEv]
            · next hmod =>
              have hdiv : (2 * i.val) / 2 = v.val / 2 := by dsimp only [i]; omega
              have hmd : (2 * i.val) % 2 = 0 := by omega
              rw [dite_eq_left (by omega)] at hEv ⊢
              simp [hmod] at hEv
              simp [hdiv, hmd, hEv]
          have hPT : T partner = true := hsub partner hPenc
          exact False.elim (hTC (pairEdge m i) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
            (fun u hu => by
              dsimp only [pairEdge] at hu
              rw [decide_eq_true_eq] at hu
              rcases hu with hu0 | hu1
              · by_cases hmod : v.val % 2 = 0
                · have : u = v := Fin.ext (by dsimp only [i] at hu0; omega)
                  rw [this]; exact hTv
                · have : u = partner := Fin.ext (by simp [partner, hmod, hu0])
                  rw [this]; exact hPT
              · by_cases hmod : v.val % 2 = 0
                · have : u = partner := Fin.ext (by simp [partner, hmod, hu1])
                  rw [this]; exact hPT
                · have : u = v := Fin.ext (by dsimp only [i] at hu1; omega)
                  rw [this]; exact hTv))
  have hEncInj : ∀ b₁ b₂, encode b₁ = encode b₂ → b₁ = b₂ := by
    intro b₁ b₂ hEq
    apply ext; intro i
    have h := congrFun hEq ⟨2 * i.val, by omega⟩
    dsimp only [encode] at h
    rw [dite_eq_left (by omega), dite_eq_left (by omega)] at h
    have hdiv : (2 * i.val) / 2 = i.val := by omega
    have hmod : (2 * i.val) % 2 = 0 := by omega
    simpa [hdiv, hmod] using h
  have hle1 : 2 ^ m ≤ (execMaxCompat (matchingClutter m)).length := by
    rw [← allSubsets_length m]
    exact list_length_le_of_inj (allSubsets m) (execMaxCompat (matchingClutter m)) encode
      (allSubsets_nodup m)
      (fun a _ b _ h => hEncInj a b h)
      (fun b _ => (mem_execMaxCompat_iff _ _).mpr (hEncMax b))
  have hle2 := card_maximalCompatible_le (matchingClutter m) A hA
  omega

/-! ### Functoriality & quotient failure (Investigation C) -/

theorem realizes_restriction {Y : Type} (H : BitSet n → Prop) (W : BitSet n)
    (A : Fin n → Y → Prop) (hA : Realizes H A) :
    ∀ S : BitSet n, subset S W →
      ((∃ y : Y, ∀ v : Fin n, S v = true → W v = true ∧ A v y) ↔
       Compatible (fun e => H e ∧ subset e W) S) := by
  intro S hSW
  constructor
  · rintro ⟨y, hy⟩ e ⟨heH, _⟩ heS
    exact ((hA S).mp ⟨y, fun v hv => (hy v hv).2⟩) e heH heS
  · intro hC
    have hCH : Compatible H S := fun e heH heS =>
      hC e ⟨heH, subset_trans heS hSW⟩ heS
    obtain ⟨y, hy⟩ := (hA S).mpr hCH
    exact ⟨y, fun v hv => ⟨hSW v hv, hy v hv⟩⟩

theorem realizes_disjoint_product {n₁ n₂ : Nat} {Y₁ Y₂ : Type}
    (H₁ : BitSet n₁ → Prop) (H₂ : BitSet n₂ → Prop)
    (A₁ : Fin n₁ → Y₁ → Prop) (A₂ : Fin n₂ → Y₂ → Prop)
    (h₁ : Realizes H₁ A₁) (h₂ : Realizes H₂ A₂) :
    let lift1 : BitSet n₁ → BitSet (n₁ + n₂) := fun e i =>
      if h : i.val < n₁ then e ⟨i.val, h⟩ else false
    let lift2 : BitSet n₂ → BitSet (n₁ + n₂) := fun e i =>
      if h : i.val < n₁ then false else e ⟨i.val - n₁, by omega⟩
    let H : BitSet (n₁ + n₂) → Prop := fun e =>
      (∃ e₁, H₁ e₁ ∧ e = lift1 e₁) ∨ (∃ e₂, H₂ e₂ ∧ e = lift2 e₂)
    let A : Fin (n₁ + n₂) → Y₁ × Y₂ → Prop := fun i y =>
      if h : i.val < n₁ then A₁ ⟨i.val, h⟩ y.1 else A₂ ⟨i.val - n₁, by omega⟩ y.2
    Realizes H A := by
  intro lift1 lift2 H A S
  let S₁ : BitSet n₁ := fun i => S ⟨i.val, by omega⟩
  let S₂ : BitSet n₂ := fun j => S ⟨n₁ + j.val, by omega⟩
  constructor
  · rintro ⟨⟨y₁, y₂⟩, hy⟩ e he heS
    rcases he with ⟨e₁, he₁, rfl⟩ | ⟨e₂, he₂, rfl⟩
    · refine ((h₁ S₁).mp ⟨y₁, fun i hi => ?_⟩) e₁ he₁ (fun i hi => ?_)
      · have := hy ⟨i.val, by omega⟩ hi
        dsimp only [A] at this; rwa [dite_eq_left i.isLt] at this
      · have := heS ⟨i.val, by omega⟩ (by dsimp only [lift1]; rwa [dite_eq_left i.isLt])
        exact this
    · refine ((h₂ S₂).mp ⟨y₂, fun j hj => ?_⟩) e₂ he₂ (fun j hj => ?_)
      · have := hy ⟨n₁ + j.val, by omega⟩ hj
        dsimp only [A] at this
        have hneg : ¬ (n₁ + j.val < n₁) := by omega
        rw [dite_eq_right hneg] at this
        have hsub : n₁ + j.val - n₁ = j.val := by omega
        simpa [hsub] using this
      · have := heS ⟨n₁ + j.val, by omega⟩ (by
          dsimp only [lift2]
          have hneg : ¬ (n₁ + j.val < n₁) := by omega
          rw [dite_eq_right hneg]
          simpa [Nat.add_sub_cancel_left] using hj)
        exact this
  · intro hC
    have hC₁ : Compatible H₁ S₁ := fun e₁ he₁ heS₁ =>
      hC (lift1 e₁) (Or.inl ⟨e₁, he₁, rfl⟩) (fun i hi => by
        dsimp only [lift1] at hi
        by_cases hlt : i.val < n₁
        · rw [dite_eq_left hlt] at hi; exact heS₁ ⟨i.val, hlt⟩ hi
        · rw [dite_eq_right hlt] at hi; cases hi)
    have hC₂ : Compatible H₂ S₂ := fun e₂ he₂ heS₂ =>
      hC (lift2 e₂) (Or.inr ⟨e₂, he₂, rfl⟩) (fun i hi => by
        dsimp only [lift2] at hi
        by_cases hlt : i.val < n₁
        · rw [dite_eq_left hlt] at hi; cases hi
        · rw [dite_eq_right hlt] at hi
          have hidx : (⟨n₁ + (i.val - n₁), by omega⟩ : Fin (n₁ + n₂)) = i :=
            Fin.ext (by change n₁ + (i.val - n₁) = i.val; omega)
          rw [← hidx]; exact heS₂ ⟨i.val - n₁, by omega⟩ hi)
    obtain ⟨y₁, hy₁⟩ := (h₁ S₁).mpr hC₁
    obtain ⟨y₂, hy₂⟩ := (h₂ S₂).mpr hC₂
    refine ⟨(y₁, y₂), fun i hi => ?_⟩
    dsimp only [A]
    by_cases hlt : i.val < n₁
    · rw [dite_eq_left hlt]; exact hy₁ ⟨i.val, hlt⟩ hi
    · rw [dite_eq_right hlt]
      have hidx : (⟨n₁ + (i.val - n₁), by omega⟩ : Fin (n₁ + n₂)) = i :=
        Fin.ext (by change n₁ + (i.val - n₁) = i.val; omega)
      exact hy₂ ⟨i.val - n₁, by omega⟩ (by dsimp only [S₂]; rwa [hidx])

/-- Quotienting destroys incompatibility: collapsing `Fin 2 → Fin 1` merges disjoint
    acceptable fibers and makes `{0, 1}` spuriously compatible. -/
theorem quotient_destroys_incompatibility_countermodel :
    let H : BitSet 2 → Prop := fun e => e = univ
    let A : Fin 2 → Fin 2 → Prop := fun v y => v = y
    let q : Fin 2 → Fin 1 := fun _ => ⟨0, by omega⟩
    let Aq : Fin 2 → Fin 1 → Prop := fun v z => ∃ y, q y = z ∧ A v y
    Realizes H A ∧ ¬ Realizes H Aq := by
  refine ⟨fun S => ?_, fun hq => ?_⟩
  · constructor
    · rintro ⟨y, hy⟩ e he heS; subst he
      have h0 : (⟨0, by omega⟩ : Fin 2) = y := hy ⟨0, by omega⟩ (heS _ rfl)
      have h1 : (⟨1, by omega⟩ : Fin 2) = y := hy ⟨1, by omega⟩ (heS _ rfl)
      have := congrArg Fin.val (h0.trans h1.symm); simp at this
    · intro hC
      by_cases h0 : S ⟨0, by omega⟩ = true
      · have h1 : S ⟨1, by omega⟩ = false := by
          cases hb1 : S ⟨1, by omega⟩ with
          | false => rfl
          | true => exact False.elim (hC univ rfl fun v _ => by
              cases v with | mk vv hvv =>
                have : vv = 0 ∨ vv = 1 := by omega
                rcases this with rfl | rfl; exact h0; exact hb1)
        exact ⟨⟨0, by omega⟩, fun v hv => by
          cases v with | mk vv hvv =>
            have : vv = 0 ∨ vv = 1 := by omega
            rcases this with rfl | rfl; rfl; rw [h1] at hv; cases hv⟩
      · exact ⟨⟨1, by omega⟩, fun v hv => by
          cases v with | mk vv hvv =>
            have : vv = 0 ∨ vv = 1 := by omega
            rcases this with rfl | rfl; exact False.elim (h0 hv); rfl⟩
  · have hcomp : Compatible (fun e : BitSet 2 => e = univ) univ :=
      (hq univ).mp ⟨⟨0, by omega⟩, fun v _ => ⟨v, rfl, rfl⟩⟩
    exact hcomp univ rfl (subset_refl univ)

/-- Non-vacuous executable instantiation: for `H = [univ]` on `n = 2`,
    `execMaxCompat H` has exact length `2` and `execCanonicalA H` realizes `H`. -/
theorem execMaxCompat_pair_witness :
    let H : List (BitSet 2) := [univ]
    (execMaxCompat H).length = 2 ∧
    Realizes (fun e => e ∈ H) (fun v i => execCanonicalA H v i = true) := by
  exact ⟨by decide, execCanonical_realizes [univ]⟩

end DualityAndNewResults

end AnomalonV000.ObstructionRealization
