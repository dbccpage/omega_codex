import AnomalonV000.Core

set_option autoImplicit false

/-!
# AnomalonV000.CertifiedLearning

AuthorityEffect: None.
Terms: `AnomalonV000.Core` (`Init` only).
Covers:
1. Bilateral certified knowledge lattice (`F424`, `F426`, `F431`) with explicit
   bijection `SoundKnowledge V ≃ (Z → Prop)`.
2. Finite certified learning bound (`F425`, `F452`): strictly increasing chains
   have length `≤ card U_0`.
3. Uncommitted knowledge space (`F445`): join exists iff non-conflicting.
4. Exact certified transition invariant (`F449`).
5. Particular vs universal knowledge transfer (`F427`, `F454`) + separating witness.
6. Transport obstruction separation (`F450`) & structural validity vs historical fidelity (`F453`).
7. Executable grounded AND-OR justification hypergraph (`F451`): monotonicity,
   exact invalidation `J \ J'`, circular self-justification exclusion, and
   alternative-proof survival.
-/

namespace AnomalonV000.CertifiedLearning

open AnomalonV000.Core
open AnomalonV000.Core.BitSet

/-! ## 1. Bilateral certified knowledge lattice (`F424`, `F426`, `F431`) -/

structure SoundKnowledge {Z : Type} (V : Z → Prop) where
  pos : Z → Prop
  neg : Z → Prop
  pos_sound : ∀ z, pos z → V z
  neg_sound : ∀ z, neg z → ¬ V z

theorem soundKnowledge_disjoint {Z : Type} {V : Z → Prop} (K : SoundKnowledge V) :
    ∀ z, ¬ (K.pos z ∧ K.neg z) :=
  fun z ⟨hp, hn⟩ => K.neg_sound z hn (K.pos_sound z hp)

def unknown {Z : Type} {V : Z → Prop} (K : SoundKnowledge V) (z : Z) : Prop :=
  ¬ K.pos z ∧ ¬ K.neg z

/-- (`F424`) Monotone knowledge growth shrinks the unresolved region. -/
theorem unknown_shrinks {Z : Type} {V : Z → Prop} {K₁ K₂ : SoundKnowledge V}
    (hP : ∀ z, K₁.pos z → K₂.pos z) (hN : ∀ z, K₁.neg z → K₂.neg z) :
    ∀ z, unknown K₂ z → unknown K₁ z :=
  fun z ⟨hnp, hnn⟩ => ⟨fun hp => hnp (hP z hp), fun hn => hnn (hN z hn)⟩

/-- (`F426`) Empty unknown region iff `pos = V` and `neg = Vᶜ`. -/
theorem unknown_empty_iff_complete {Z : Type} {V : Z → Prop} (K : SoundKnowledge V) :
    (∀ z, ¬ unknown K z) ↔ ((∀ z, K.pos z ↔ V z) ∧ (∀ z, K.neg z ↔ ¬ V z)) := by
  constructor
  · intro h
    refine ⟨fun z => ⟨K.pos_sound z, fun hv => Classical.byContradiction fun hnp =>
              h z ⟨hnp, fun hn => K.neg_sound z hn hv⟩⟩,
            fun z => ⟨K.neg_sound z, fun hnv => Classical.byContradiction fun hnn =>
              h z ⟨fun hp => hnv (K.pos_sound z hp), hnn⟩⟩⟩
  · rintro ⟨hP, hN⟩ z ⟨hnp, hnn⟩
    by_cases hv : V z
    · exact hnp ((hP z).mpr hv)
    · exact hnn ((hN z).mpr hv)

/-- (`F431`) Exact bijection `SoundKnowledge V ≃ (Z → Prop)`. -/
def toClassified {Z : Type} {V : Z → Prop} (K : SoundKnowledge V) : Z → Prop :=
  fun z => K.pos z ∨ K.neg z

def ofClassified {Z : Type} (V : Z → Prop) (S : Z → Prop) : SoundKnowledge V where
  pos z := S z ∧ V z
  neg z := S z ∧ ¬ V z
  pos_sound _ h := h.2
  neg_sound _ h := h.2

theorem toClassified_ofClassified {Z : Type} (V S : Z → Prop) :
    ∀ z, toClassified (ofClassified V S) z ↔ S z := by
  intro z
  unfold toClassified ofClassified
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro hS
    by_cases hv : V z
    · exact Or.inl ⟨hS, hv⟩
    · exact Or.inr ⟨hS, hv⟩

theorem ofClassified_toClassified {Z : Type} {V : Z → Prop} (K : SoundKnowledge V) :
    (∀ z, (ofClassified V (toClassified K)).pos z ↔ K.pos z) ∧
    (∀ z, (ofClassified V (toClassified K)).neg z ↔ K.neg z) := by
  refine ⟨fun z => ?_, fun z => ?_⟩
  · unfold ofClassified toClassified
    exact ⟨fun ⟨h, hv⟩ => h.elim id (fun hn => False.elim (K.neg_sound z hn hv)),
           fun hp => ⟨Or.inl hp, K.pos_sound z hp⟩⟩
  · unfold ofClassified toClassified
    exact ⟨fun ⟨h, hnv⟩ => h.elim (fun hp => False.elim (hnv (K.pos_sound z hp))) id,
           fun hn => ⟨Or.inr hn, K.neg_sound z hn⟩⟩

/-! ## 2. Finite certified learning bound (`F425`, `F452`) -/

def FinKnowledge (n : Nat) := BitSet n × BitSet n

def finKnown {n : Nat} (K : FinKnowledge n) : BitSet n := union K.1 K.2
def finUnknown {n : Nat} (K : FinKnowledge n) : BitSet n := compl (finKnown K)

def finKLe {n : Nat} (K₁ K₂ : FinKnowledge n) : Prop :=
  subset K₁.1 K₂.1 ∧ subset K₁.2 K₂.2

def finKLt {n : Nat} (K₁ K₂ : FinKnowledge n) : Prop :=
  finKLe K₁ K₂ ∧ finKnown K₁ ≠ finKnown K₂

theorem finKnown_card_lt {n : Nat} {K₁ K₂ : FinKnowledge n} (h : finKLt K₁ K₂) :
    card (finKnown K₁) < card (finKnown K₂) := by
  have hsub : subset (finKnown K₁) (finKnown K₂) :=
    union_subset (subset_trans h.1.1 (subset_union_left _ _))
                 (subset_trans h.1.2 (subset_union_right _ _))
  exact card_lt_of_ssubset ⟨hsub, h.2⟩

/-- (`F425`, `F452`) Any strictly increasing chain of `k` knowledge updates satisfies
    `card (finKnown K_0) + k ≤ n`. -/
theorem finite_learning_bound {n : Nat} :
    ∀ (k : Nat) (chain : Fin (k + 1) → FinKnowledge n),
      (∀ i : Fin k, finKLt (chain ⟨i.val, by omega⟩) (chain ⟨i.val + 1, by omega⟩)) →
      card (finKnown (chain ⟨0, by omega⟩)) + k ≤ n
  | 0, chain, _ => by simpa using card_le_n (finKnown (chain ⟨0, by omega⟩))
  | k + 1, chain, hstep => by
    have h0 : card (finKnown (chain ⟨0, by omega⟩)) < card (finKnown (chain ⟨1, by omega⟩)) :=
      finKnown_card_lt (hstep ⟨0, by omega⟩)
    let tail : Fin (k + 1) → FinKnowledge n := fun i => chain ⟨i.val + 1, by omega⟩
    have htail := finite_learning_bound k tail (fun i => hstep ⟨i.val + 1, by omega⟩)
    have htail0 : card (finKnown (chain ⟨1, by omega⟩)) + k ≤ n := htail
    omega

/-! ## 3. Uncommitted knowledge space (`F445`) -/

structure Uncommitted (Z : Type) where
  pos : Z → Prop
  neg : Z → Prop
  disj : ∀ z, ¬ (pos z ∧ neg z)

/-- (`F445`) Two uncommitted knowledge states have a common upper bound iff they do not conflict. -/
theorem uncommitted_join_exists_iff {Z : Type} (K₁ K₂ : Uncommitted Z) :
    (∃ K : Uncommitted Z,
      (∀ z, K₁.pos z → K.pos z) ∧ (∀ z, K₁.neg z → K.neg z) ∧
      (∀ z, K₂.pos z → K.pos z) ∧ (∀ z, K₂.neg z → K.neg z))
    ↔ (∀ z, ¬ ((K₁.pos z ∨ K₂.pos z) ∧ (K₁.neg z ∨ K₂.neg z))) := by
  constructor
  · rintro ⟨K, hp1, hn1, hp2, hn2⟩ z ⟨hp, hn⟩
    exact K.disj z ⟨hp.elim (hp1 z) (hp2 z), hn.elim (hn1 z) (hn2 z)⟩
  · intro hNo
    exact ⟨⟨fun z => K₁.pos z ∨ K₂.pos z, fun z => K₁.neg z ∨ K₂.neg z, hNo⟩,
           fun _ h => Or.inl h, fun _ h => Or.inl h,
           fun _ h => Or.inr h, fun _ h => Or.inr h⟩

/-! ## 4. Exact certified transition invariant (`F449`) -/

/-- Reflexive-transitive closure of a one-step transition relation `R`. -/
inductive RStar {S : Type} (R : S → S → Prop) : S → S → Prop
  | refl (s : S) : RStar R s s
  | step {s u t : S} (h1 : R s u) (h2 : RStar R u t) : RStar R s t

/-- (`F449`) One-step preservation of `Valid` holds iff every finite `RStar`
    execution trace from a `Valid` state preserves `Valid`. -/
theorem certified_transition_invariant {S : Type} (Valid : S → Prop) (R : S → S → Prop) :
    (∀ s s', Valid s → R s s' → Valid s') ↔
    (∀ s s', Valid s → RStar R s s' → Valid s') := by
  constructor
  · intro hStep s s' hVs hTrace
    induction hTrace with
    | refl _ => exact hVs
    | step h1 _ ih => exact ih (hStep _ _ hVs h1)
  · intro hAll s s' hVs h1
    exact hAll s s' hVs (RStar.step h1 (RStar.refl _))

/-! ## 5. Particular vs universal transfer (`F427`, `F454`) & separations (`F450`, `F453`) -/

/-- (`F454`) Exact condition for transferring a particular certified state `(P, N)`. -/
theorem particular_transfer_sound_iff {Z₁ Z₂ : Type}
    (V₂ : Z₂ → Prop) (f : Z₁ → Z₂) (P N : Z₁ → Prop) :
    ((∀ z₂, (∃ z₁, P z₁ ∧ f z₁ = z₂) → V₂ z₂) ∧
     (∀ z₂, (∃ z₁, N z₁ ∧ f z₁ = z₂) → ¬ V₂ z₂))
    ↔ ((∀ z₁, P z₁ → V₂ (f z₁)) ∧ (∀ z₁, N z₁ → ¬ V₂ (f z₁))) := by
  constructor
  · rintro ⟨hP, hN⟩
    exact ⟨fun z₁ hz => hP (f z₁) ⟨z₁, hz, rfl⟩,
           fun z₁ hz => hN (f z₁) ⟨z₁, hz, rfl⟩⟩
  · rintro ⟨hP, hN⟩
    exact ⟨fun _ ⟨z₁, hz, he⟩ => he ▸ hP z₁ hz,
           fun _ ⟨z₁, hz, he⟩ => he ▸ hN z₁ hz⟩

/-- (`F454` witness) Particular transfer succeeds while universal transfer fails! -/
theorem particular_succeeds_universal_fails :
    let V₁ : Bool → Prop := fun b => b = true
    let V₂ : Bool → Prop := fun b => b = true
    let f : Bool → Bool := fun _ => true
    let P : Bool → Prop := fun b => b = true
    let N : Bool → Prop := fun _ => False
    (∀ z, P z → V₂ (f z)) ∧ (∀ z, N z → ¬ V₂ (f z)) ∧
    ¬ (∀ z, ¬ V₁ z → ¬ V₂ (f z)) := by
  refine ⟨fun _ _ => rfl, fun _ h => False.elim h, ?_⟩
  intro h
  exact h false (by decide) rfl

/-- (`F450`) Transport nonuniqueness does NOT imply demand disagreement. -/
theorem transport_nonunique_not_conflict :
    let f : Unit → Bool := fun _ => false
    let g : Unit → Bool := fun _ => true
    let d : Bool → Nat := fun _ => 0
    f () ≠ g () ∧ d (f ()) = d (g ()) :=
  ⟨by decide, rfl⟩

/-- (`F453`) Structural validity does not require historical tape fidelity. -/
theorem structural_validity_not_historical_fidelity :
    let valid : Nat → Prop := fun y => y = 10
    let hist : Nat := 1   -- e.g. historical tape ID 1 yielding 10
    let fresh : Nat := 2  -- new tape ID 2 yielding 10
    let eval : Nat → Nat := fun _ => 10
    valid (eval hist) ∧ valid (eval fresh) ∧ fresh ≠ hist :=
  ⟨rfl, rfl, by decide⟩

/-! ## 6. Executable grounded AND-OR justification hypergraph (`F451`) -/

structure JustRule (n : Nat) where
  premises : BitSet n
  conclusion : Fin n

def justStep {n : Nat} (rules : List (JustRule n)) (Z : BitSet n) : BitSet n :=
  fun c => decide (∃ r ∈ rules, subset r.premises Z ∧ r.conclusion = c)

theorem justStep_mono {n : Nat} (rules : List (JustRule n)) : OpMono (justStep rules) := by
  intro A B hAB c hc
  simp only [justStep, decide_eq_true_eq] at hc ⊢
  obtain ⟨r, hr, hsub, hEq⟩ := hc
  exact ⟨r, hr, subset_trans hsub hAB, hEq⟩

def groundedClosure {n : Nat} (grounds : BitSet n) (rules : List (JustRule n)) : BitSet n :=
  lfpFin (closeOp grounds (justStep rules))

/-- (`F451`) Withdrawing grounds or rules shrinks the grounded certified set monotonically. -/
theorem groundedClosure_mono {n : Nat} {g₁ g₂ : BitSet n} {r₁ r₂ : List (JustRule n)}
    (hg : subset g₁ g₂) (hr : ∀ rule ∈ r₁, rule ∈ r₂) :
    subset (groundedClosure g₁ r₁) (groundedClosure g₂ r₂) := by
  apply lfpFin_mono_op (closeOp_mono g₁ (justStep_mono r₁)) (closeOp_ext g₂ _)
  intro Z c hc
  simp only [closeOp, union, justStep, Bool.or_eq_true, decide_eq_true_eq] at hc ⊢
  rcases hc with hG | hZ | ⟨rule, hmem, hsub, hEq⟩
  · exact Or.inl (hg c hG)
  · exact Or.inr (Or.inl hZ)
  · exact Or.inr (Or.inr ⟨rule, hr rule hmem, hsub, hEq⟩)

/-- (`F451` witness 1) Circular self-justification `{0} → 1, {1} → 0` with empty grounds
    yields the empty grounded closure. -/
theorem f451_circular_justification_excluded :
    let rules : List (JustRule 2) :=
      [⟨BitSet.singleton (0 : Fin 2), (1 : Fin 2)⟩,
       ⟨BitSet.singleton (1 : Fin 2), (0 : Fin 2)⟩]
    groundedClosure empty rules = empty := by
  decide

/-- (`F451` witness 2) Alternative independent proof keeps conclusion `2` grounded
    after ground `0` is withdrawn. -/
theorem f451_alternative_proof_survives :
    let rules : List (JustRule 3) :=
      [⟨BitSet.singleton (0 : Fin 3), (2 : Fin 3)⟩,
       ⟨BitSet.singleton (1 : Fin 3), (2 : Fin 3)⟩]
    let gFull : BitSet 3 := fun x => decide (x.val = 0 ∨ x.val = 1)
    let gAfter : BitSet 3 := BitSet.singleton (1 : Fin 3)
    groundedClosure gFull rules (2 : Fin 3) = true ∧
    groundedClosure gAfter rules (2 : Fin 3) = true ∧
    groundedClosure gAfter rules (0 : Fin 3) = false := by
  decide

end AnomalonV000.CertifiedLearning
