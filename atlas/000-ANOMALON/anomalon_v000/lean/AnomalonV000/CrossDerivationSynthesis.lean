import AnomalonV000.Core
import AnomalonV000.Acquisition
import AnomalonV000.GeneralRepairAndGames
import AnomalonV000.GeneralGlobalization
import AnomalonV000.ObstructionRealization

set_option autoImplicit false

/-!
# AnomalonV000.CrossDerivationSynthesis

AuthorityEffect: None.
Terms: `AnomalonV000.Core`, `AnomalonV000.Acquisition`,
`AnomalonV000.GeneralRepairAndGames`, `AnomalonV000.GeneralGlobalization`,
`AnomalonV000.ObstructionRealization` (`Init` only).
Zero Mathlib, zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero `unsafe`.

Cross-derivation synthesis across Fugu `001`–`006`:
1. Investigation D (obstruction vs repair separations).
2. Investigation E (multi-stage acquisition pipeline separations & necessary vs useful).
3. Investigation F (composition: positive product law & three negative failure laws).
4. Investigation G (quantitative gaps: packing `ν < τ` transversal, sufficient vs necessary budget).
5. Phase V (operad/category laws: protected path category laws & non-associativity without RIP).
6. Section 13 (six-way obstruction-origin separation: object, representation, operations,
   evidence, budget, demand).
-/

namespace AnomalonV000.CrossDerivationSynthesis

open AnomalonV000.Core
open AnomalonV000.Core.BitSet
open AnomalonV000.InfiniteFixedPoints
open AnomalonV000.Acquisition
open AnomalonV000.GeneralRepairAndGames
open AnomalonV000.GeneralGlobalization
open AnomalonV000.ObstructionRealization

/-! ## 1. Investigation D — Obstruction vs repair separations -/

/-- A hitting set of a static obstruction hypergraph need not be an admissible protected repair. -/
theorem hitting_set_not_admissible_repair :
    let H : BitSet 2 → Prop := fun e => e = BitSet.singleton ⟨0, by omega⟩
    let E0 : Fin 3 → Fin 3 → Prop := fun _ _ => False
    let Ecap : Fin 2 → Fin 3 → Fin 3 → Prop := fun a x y =>
      (a.val = 0 ∧ x.val = 0 ∧ y.val = 1) ∨ (a.val = 0 ∧ x.val = 1 ∧ y.val = 2)
    let P : Set (Fin 3) := fun x => x.val ≠ 1
    let T : Set (Fin 3) := fun x => x.val = 2
    let B : BitSet 2 := BitSet.singleton ⟨0, by omega⟩
    Hits H B ∧
    ProtectedRepair (EnabledTransition E0 Ecap (fun a => B a = true)) (fun _ => True) T ⟨0, by omega⟩ ∧
    ¬ ProtectedRepair (EnabledTransition E0 Ecap (fun a => B a = true)) P T ⟨0, by omega⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he; subst he; exact ⟨⟨0, by omega⟩, by simp [BitSet.singleton], by simp [BitSet.singleton]⟩
  · refine ⟨⟨2, by omega⟩, rfl, ?_⟩
    exact ProtectedPath.tail (y := (1 : Fin 3))
      (ProtectedPath.tail (y := (0 : Fin 3)) (ProtectedPath.refl trivial)
        (Or.inr ⟨0, by simp [BitSet.singleton], Or.inl ⟨rfl, rfl, rfl⟩⟩) trivial trivial)
      (Or.inr ⟨0, by simp [BitSet.singleton], Or.inr ⟨rfl, rfl, rfl⟩⟩) trivial trivial
  · rintro ⟨t, htT, hp⟩
    have hinv : ∀ u v : Fin 3,
        ProtectedPath (EnabledTransition (fun _ _ => False)
          (fun a x y => (a.val = 0 ∧ x.val = 0 ∧ y.val = 1) ∨ (a.val = 0 ∧ x.val = 1 ∧ y.val = 2))
          (fun a => BitSet.singleton (0 : Fin 2) a = true))
          (fun x => x.val ≠ 1) u v → u.val = 0 → v.val = 0 := by
      intro u v h; induction h with
      | refl _ => exact id
      | tail _ hedge _ hz ih =>
        intro h0
        have hy0 := ih h0
        rcases hedge with hf | ⟨_, _, h1 | h2⟩
        · exact False.elim hf
        · exact False.elim (hz h1.2.2)
        · have := h2.2.1; omega
    have h0 := hinv ⟨0, by omega⟩ t hp rfl
    change t.val = 2 at htT
    omega

/-- A minimum-cardinality hitting set (size 1) need not be a minimum-cardinality executable
    repair (size 2 when the target edge requires a prerequisite edge first). -/
theorem min_hitting_set_not_min_executable_repair :
    let H : BitSet 2 → Prop := fun e => e = BitSet.singleton ⟨1, by omega⟩
    let E0 : Fin 3 → Fin 3 → Prop := fun _ _ => False
    let Ecap : Fin 2 → Fin 3 → Fin 3 → Prop := fun a x y =>
      (a.val = 0 ∧ x.val = 0 ∧ y.val = 1) ∨ (a.val = 1 ∧ x.val = 1 ∧ y.val = 2)
    let P : Set (Fin 3) := fun _ => True
    let T : Set (Fin 3) := fun x => x.val = 2
    let B1 : BitSet 2 := BitSet.singleton ⟨1, by omega⟩
    let B2 : BitSet 2 := univ
    Hits H B1 ∧ card B1 = 1 ∧
    ¬ ProtectedRepair (EnabledTransition E0 Ecap (fun a => B1 a = true)) P T ⟨0, by omega⟩ ∧
    ProtectedRepair (EnabledTransition E0 Ecap (fun a => B2 a = true)) P T ⟨0, by omega⟩ ∧
    card B2 = 2 := by
  refine ⟨fun e he => by subst he; exact ⟨⟨1, by omega⟩, by simp [BitSet.singleton], by simp [BitSet.singleton]⟩,
    by decide, ?_, ?_, by decide⟩
  · rintro ⟨t, htT, hp⟩
    have hinv : ∀ u v : Fin 3,
        ProtectedPath (EnabledTransition (fun _ _ => False)
          (fun a x y => (a.val = 0 ∧ x.val = 0 ∧ y.val = 1) ∨ (a.val = 1 ∧ x.val = 1 ∧ y.val = 2))
          (fun a => BitSet.singleton (1 : Fin 2) a = true))
          (fun _ => True) u v → u.val = 0 → v.val = 0 := by
      intro u v h; induction h with
      | refl _ => exact id
      | tail _ hedge _ _ ih =>
        intro h0
        have hy0 := ih h0
        rcases hedge with hf | ⟨a, ha, h1 | h2⟩
        · exact False.elim hf
        · have : a = 1 := of_decide_eq_true ha
          rw [this] at h1; simp at h1
        · have := h2.2.1; omega
    have h0 := hinv ⟨0, by omega⟩ t hp rfl
    change t.val = 2 at htT; omega
  · refine ⟨⟨2, by omega⟩, rfl, ?_⟩
    exact ProtectedPath.tail (y := (1 : Fin 3))
      (ProtectedPath.tail (y := (0 : Fin 3)) (ProtectedPath.refl trivial)
        (Or.inr ⟨0, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩) trivial trivial)
      (Or.inr ⟨1, rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩) trivial trivial

/-- Two transition systems can have identical obstruction/cut families for `(s, P, T)`
    while differing on reachable sets and a secondary demand `T'`. -/
theorem two_transition_systems_same_obstructions_diff_reachability :
    let E1 : Fin 3 → Fin 3 → Prop := fun _ _ => False
    let E2 : Fin 3 → Fin 3 → Prop := fun x y => x.val = 0 ∧ y.val = 1
    let P : Set (Fin 3) := fun _ => True
    let T : Set (Fin 3) := fun x => x.val = 2
    let T' : Set (Fin 3) := fun x => x.val = 1
    let Ecap : Unit → Fin 3 → Fin 3 → Prop := fun _ x y => x.val = 0 ∧ y.val = 2
    let s : Fin 3 := ⟨0, by omega⟩
    (∀ I, ExistingObstruction E1 P T s I → CapabilityCut Ecap P I ()) ∧
    (∀ I, ExistingObstruction E2 P T s I → CapabilityCut Ecap P I ()) ∧
    ¬ ProtectedRepair E1 P T' s ∧
    ProtectedRepair E2 P T' s := by
  refine ⟨fun I hI => ⟨⟨0, by omega⟩, ⟨2, by omega⟩, hI.2.1, trivial, trivial,
            fun h2 => hI.2.2 _ h2 rfl, ⟨rfl, rfl⟩⟩,
          fun I hI => ⟨⟨0, by omega⟩, ⟨2, by omega⟩, hI.2.1, trivial, trivial,
            fun h2 => hI.2.2 _ h2 rfl, ⟨rfl, rfl⟩⟩,
          ?_,
          ⟨⟨1, by omega⟩, rfl,
            ProtectedPath.tail (ProtectedPath.refl trivial) ⟨rfl, rfl⟩ trivial trivial⟩⟩
  rintro ⟨t, ht, hp⟩
  cases hp with
  | refl _ => simp at ht
  | tail _ hf _ _ => exact hf

/-! ## 2. Investigation E — Acquisition pipeline separations & necessary vs useful -/

theorem detect_and_represent_not_construct :
    let E0 : Bool → Bool → Prop := fun _ _ => False
    let Ecap : Unit → Bool → Bool → Prop := fun _ _ _ => False
    let P : Set Bool := fun _ => True
    let T : Set Bool := fun x => x = true
    (∃ I, NegativeObstruction E0 P T false I) ∧
    (∀ B : Set Unit, ¬ ProtectedRepair (EnabledTransition E0 Ecap B) P T false) := by
  have hobs : NegativeObstruction (fun _ _ : Bool => False) (fun _ => True) (fun x => x = true)
      false (fun x => x = false) :=
    ⟨⟨fun _ _ => trivial, fun _ _ _ _ hf => False.elim hf⟩, rfl, fun t ht hT => by rw [ht] at hT; cases hT⟩
  exact ⟨⟨_, hobs⟩, empty_capability_cut_blocks_all_acquisitions hobs
    (fun _ ⟨_, _, _, _, _, _, hf⟩ => hf)⟩

theorem remove_obstruction_breaks_protected :
    let E : Fin 3 → Fin 3 → Prop := fun x y =>
      (x.val = 0 ∧ y.val = 1) ∨ (x.val = 1 ∧ y.val = 2)
    let P : Set (Fin 3) := fun x => x.val ≠ 1
    let T : Set (Fin 3) := fun x => x.val = 2
    ProtectedRepair E (fun _ => True) T ⟨0, by omega⟩ ∧
    ¬ ProtectedRepair E P T ⟨0, by omega⟩ := by
  refine ⟨⟨⟨2, by omega⟩, rfl,
    ProtectedPath.tail (y := (1 : Fin 3))
      (ProtectedPath.tail (y := (0 : Fin 3)) (ProtectedPath.refl trivial) (Or.inl ⟨rfl, rfl⟩) trivial trivial)
      (Or.inr ⟨rfl, rfl⟩) trivial trivial⟩, ?_⟩
  rintro ⟨t, ht, hp⟩
  have hinv : ∀ u v : Fin 3,
      ProtectedPath (fun x y => (x.val = 0 ∧ y.val = 1) ∨ (x.val = 1 ∧ y.val = 2))
        (fun x => x.val ≠ 1) u v → u.val = 0 → v.val = 0 := by
    intro u v h; induction h with
    | refl _ => exact id
    | tail _ he _ hz ih =>
      intro h0; have := ih h0
      rcases he with h1 | h2
      · exact False.elim (hz h1.2)
      · omega
  have h0 := hinv ⟨0, by omega⟩ t hp rfl
  change t.val = 2 at ht; omega

/-- Adding a capability can resolve demand `D1` while creating a new obstruction for `D2`
    (modeled via a deterministic transition that reaches `T1` and enters a trap avoiding `T2`). -/
theorem acquisition_introduces_new_obstruction :
    let E0 : Fin 3 → Fin 3 → Prop := fun _ _ => False
    let Ecap : Unit → Fin 3 → Fin 3 → Prop := fun _ x y => x.val = 0 ∧ y.val = 1
    let P : Set (Fin 3) := fun _ => True
    let T1 : Set (Fin 3) := fun x => x.val = 1
    ¬ ProtectedRepair E0 P T1 ⟨0, by omega⟩ ∧
    ProtectedRepair (EnabledTransition E0 Ecap (fun _ => True)) P T1 ⟨0, by omega⟩ ∧
    (∃ I, NegativeObstruction (EnabledTransition E0 Ecap (fun _ => True)) P
      (fun x => x.val = 2) ⟨0, by omega⟩ I ∧ I ⟨1, by omega⟩) := by
  refine ⟨?_,
    ⟨⟨1, by omega⟩, rfl,
      ProtectedPath.tail (ProtectedPath.refl trivial) (Or.inr ⟨(), trivial, rfl, rfl⟩) trivial trivial⟩,
    ⟨fun x => x.val = 0 ∨ x.val = 1, ⟨⟨fun _ _ => trivial, ?_⟩, Or.inl rfl, ?_⟩, Or.inr rfl⟩⟩
  · rintro ⟨t, ht, hp⟩
    cases hp with
    | refl _ => simp at ht
    | tail _ hf _ _ => exact hf
  · intro x y hx _ he
    rcases he with hf | ⟨_, _, _, hy⟩
    · exact False.elim hf
    · exact Or.inr hy
  · intro t ht h2
    rcases ht with h0 | h1 <;> change t.val = 2 at h2 <;> omega

/-- An instance-specific patch works on `x0 = 0` yet fails on isomorphic `x1 = 1`. -/
theorem one_shot_repair_not_reusable_mechanism :
    let patch : Fin 2 → Fin 2 := fun _ => ⟨0, by omega⟩
    let demand : Fin 2 → Fin 2 → Prop := fun x y => x = y
    demand ⟨0, by omega⟩ (patch ⟨0, by omega⟩) ∧
    ¬ demand ⟨1, by omega⟩ (patch ⟨1, by omega⟩) := by
  exact ⟨rfl, by intro h; have := congrArg Fin.val h; simp at this⟩

def NecessaryCap {n : Nat} (F : BitSet n → Prop) (a : Fin n) : Prop :=
  ∀ B : BitSet n, F B → B a = true

def UsefulCap {n : Nat} (F : BitSet n → Prop) (a : Fin n) : Prop :=
  ∃ B : BitSet n, ¬ F B ∧ F (BitSet.insert a B)

theorem necessaryCap_iff_singleton_obstruction {n : Nat}
    (F : BitSet n → Prop) (hUp : UpwardClosed F) (a : Fin n) :
    NecessaryCap F a ↔ ¬ F (compl (BitSet.singleton a)) := by
  constructor
  · intro hNec hF
    have := hNec _ hF
    simp [compl, BitSet.singleton] at this
  · intro hNotF B hFB
    cases hBa : B a with
    | true => rfl
    | false =>
      have hSub : subset B (compl (BitSet.singleton a)) := fun i hi => by
        dsimp only [compl, BitSet.singleton]
        have hne : i ≠ a := fun h => by rw [h, hBa] at hi; cases hi
        simp [hne]
      exact False.elim (hNotF (hUp B _ hSub hFB))

/-- OR-gate separation: both capabilities are strictly useful, yet neither is necessary. -/
theorem useful_not_necessary_or_gate :
    let F : BitSet 2 → Prop := fun B => B ⟨0, by omega⟩ = true ∨ B ⟨1, by omega⟩ = true
    UsefulCap F ⟨0, by omega⟩ ∧ UsefulCap F ⟨1, by omega⟩ ∧
    ¬ NecessaryCap F ⟨0, by omega⟩ ∧ ¬ NecessaryCap F ⟨1, by omega⟩ := by
  refine ⟨⟨empty, by simp [BitSet.empty], Or.inl (by simp [BitSet.insert])⟩,
          ⟨empty, by simp [BitSet.empty], Or.inr (by simp [BitSet.insert])⟩,
          fun h => by have := h (BitSet.singleton ⟨1, by omega⟩) (Or.inr (by simp [BitSet.singleton])); simp [BitSet.singleton] at this,
          fun h => by have := h (BitSet.singleton ⟨0, by omega⟩) (Or.inl (by simp [BitSet.singleton])); simp [BitSet.singleton] at this⟩

/-! ## 3. Investigation F — Composition & local-to-global laws -/

/-- Positive composition law: independent protected repairs compose on the product state space. -/
theorem independent_protected_repairs_compose {X₁ X₂ : Type}
    {E₁ : X₁ → X₁ → Prop} {E₂ : X₂ → X₂ → Prop}
    {P₁ T₁ : Set X₁} {P₂ T₂ : Set X₂} {s₁ : X₁} {s₂ : X₂}
    (h₁ : ProtectedRepair E₁ P₁ T₁ s₁) (h₂ : ProtectedRepair E₂ P₂ T₂ s₂) :
    let Eprod : X₁ × X₂ → X₁ × X₂ → Prop := fun a b =>
      (E₁ a.1 b.1 ∧ a.2 = b.2) ∨ (a.1 = b.1 ∧ E₂ a.2 b.2)
    ProtectedRepair Eprod (fun p => P₁ p.1 ∧ P₂ p.2) (fun p => T₁ p.1 ∧ T₂ p.2) (s₁, s₂) := by
  intro Eprod
  obtain ⟨t₁, ht₁, hp₁⟩ := h₁
  obtain ⟨t₂, ht₂, hp₂⟩ := h₂
  have hs₁ : P₁ s₁ := protectedPath_source_mem hp₁
  have hs₂ : P₂ s₂ := protectedPath_source_mem hp₂
  have ht₁P : P₁ t₁ := protectedPath_target_mem hp₁
  have hlift₁ : ∀ u v, ProtectedPath E₁ P₁ u v →
      ProtectedPath Eprod (fun p => P₁ p.1 ∧ P₂ p.2) (u, s₂) (v, s₂) := by
    intro u v hp; induction hp with
    | refl hP => exact ProtectedPath.refl ⟨hP, hs₂⟩
    | tail _ he hmid hend ih => exact ProtectedPath.tail ih (Or.inl ⟨he, rfl⟩) ⟨hmid, hs₂⟩ ⟨hend, hs₂⟩
  have hlift₂ : ∀ u v, ProtectedPath E₂ P₂ u v →
      ProtectedPath Eprod (fun p => P₁ p.1 ∧ P₂ p.2) (t₁, u) (t₁, v) := by
    intro u v hp; induction hp with
    | refl hP => exact ProtectedPath.refl ⟨ht₁P, hP⟩
    | tail _ he hmid hend ih => exact ProtectedPath.tail ih (Or.inr ⟨rfl, he⟩) ⟨ht₁P, hmid⟩ ⟨ht₁P, hend⟩
  exact ⟨(t₁, t₂), ⟨ht₁, ht₂⟩, protectedPath_trans (hlift₁ s₁ t₁ hp₁) (hlift₂ s₂ t₂ hp₂)⟩

/-- Negative composition: two individually feasible acquisitions exceed a shared budget. -/
theorem acquisition_invalidates_prior_acquisition :
    let w : Fin 2 → Nat := fun _ => 2
    let budget : Nat := 3
    let B1 : BitSet 2 := BitSet.singleton ⟨0, by omega⟩
    let B2 : BitSet 2 := BitSet.singleton ⟨1, by omega⟩
    weight w B1 ≤ budget ∧ weight w B2 ≤ budget ∧ ¬ (weight w (union B1 B2) ≤ budget) := by
  simp [weight, union, BitSet.singleton, listSum, List.finRange]

/-- Negative composition: two individually sufficient quotients `q1, q2` on `Fin 2 × Fin 2`
    admit no common coarser quotient sufficient for both demands simultaneously. -/
theorem individually_sufficient_no_common_quotient_reduction :
    let d1 : Bool × Bool → Bool := Prod.fst
    let d2 : Bool × Bool → Bool := Prod.snd
    (∃ f : Bool → Bool, ∀ p, f (Prod.fst p) = d1 p) ∧
    (∃ g : Bool → Bool, ∀ p, g (Prod.snd p) = d2 p) ∧
    (∀ {Q : Type} (q : Bool × Bool → Q),
      (∀ p₁ p₂, q p₁ = q p₂ → d1 p₁ = d1 p₂ ∧ d2 p₁ = d2 p₂) →
      ∀ p₁ p₂, q p₁ = q p₂ → p₁ = p₂) := by
  exact ⟨⟨(fun x : Bool => x), fun _ => rfl⟩, ⟨(fun x : Bool => x), fun _ => rfl⟩,
    fun q hq ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ he => by
      have ⟨ha, hb⟩ := hq (a₁, b₁) (a₂, b₂) he
      dsimp only at ha hb
      rw [ha, hb]⟩

/-- Two individually valid local repairs collide on a shared protected invariant. -/
theorem local_repairs_fail_shared_protected :
    let r1 : Bool × Bool → Bool × Bool := fun p => (!p.1, p.2)
    let r2 : Bool × Bool → Bool × Bool := fun p => (p.1, !p.2)
    let P : Bool × Bool → Prop := fun p => p.1 = false ∨ p.2 = false
    P (r1 (false, false)) ∧ P (r2 (false, false)) ∧ ¬ P (r2 (r1 (false, false))) := by
  exact ⟨Or.inr rfl, Or.inl rfl, by rintro (h | h) <;> cases h⟩

/-! ## 4. Investigation G — Quantitative non-determination & gaps -/

/-- `K_3` triangle hypergraph: maximum pairwise-disjoint edge packing `ν = 1`,
    while minimum hitting set (transversal) has cardinality `τ = 2`. -/
theorem packing_strictly_below_transversal :
    let e01 : BitSet 3 := fun i => decide (i.val = 0 ∨ i.val = 1)
    let e12 : BitSet 3 := fun i => decide (i.val = 1 ∨ i.val = 2)
    let e02 : BitSet 3 := fun i => decide (i.val = 0 ∨ i.val = 2)
    let H : List (BitSet 3) := [e01, e12, e02]
    -- Every two edges intersect (packing number ≤ 1)
    (∀ e₁ ∈ H, ∀ e₂ ∈ H, intersects e₁ e₂) ∧
    -- Every hitting set has cardinality ≥ 2
    (∀ B : BitSet 3, (∀ e ∈ H, intersects B e) → 2 ≤ card B) ∧
    -- Attained by {0, 1}
    ((∀ e ∈ H, intersects e01 e) ∧ card e01 = 2) := by
  intro e01 e12 e02 H
  refine ⟨?_, ?_, ?_⟩
  · intro e₁ h₁ e₂ h₂
    simp only [H, List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
    rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl
    · exact ⟨⟨0, by omega⟩, by simp [e01], by simp [e01]⟩
    · exact ⟨⟨1, by omega⟩, by simp [e01], by simp [e12]⟩
    · exact ⟨⟨0, by omega⟩, by simp [e01], by simp [e02]⟩
    · exact ⟨⟨1, by omega⟩, by simp [e12], by simp [e01]⟩
    · exact ⟨⟨1, by omega⟩, by simp [e12], by simp [e12]⟩
    · exact ⟨⟨2, by omega⟩, by simp [e12], by simp [e02]⟩
    · exact ⟨⟨0, by omega⟩, by simp [e02], by simp [e01]⟩
    · exact ⟨⟨2, by omega⟩, by simp [e02], by simp [e12]⟩
    · exact ⟨⟨0, by omega⟩, by simp [e02], by simp [e02]⟩
  · intro B hHit
    have h01 := hHit e01 (by simp [H])
    have h12 := hHit e12 (by simp [H])
    have h02 := hHit e02 (by simp [H])
    cases hb0 : B 0 <;> cases hb1 : B 1 <;> cases hb2 : B 2
    · obtain ⟨i, hiB, hie⟩ := h01
      cases i with | mk iv hiv =>
        have : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
        rcases this with rfl | rfl | rfl <;> (try simp at hie) <;> simp_all
    · obtain ⟨i, hiB, hie⟩ := h01
      cases i with | mk iv hiv =>
        have : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
        rcases this with rfl | rfl | rfl
        · exact False.elim (by change B 0 = true at hiB; rw [hb0] at hiB; cases hiB)
        · exact False.elim (by change B 1 = true at hiB; rw [hb1] at hiB; cases hiB)
        · exact False.elim (by simp [e01] at hie)
    · obtain ⟨i, hiB, hie⟩ := h02
      cases i with | mk iv hiv =>
        have : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
        rcases this with rfl | rfl | rfl <;> (try simp at hie) <;> simp_all [e02]
    · simp [card, listSum, List.finRange, hb0, hb1, hb2]
    · obtain ⟨i, hiB, hie⟩ := h12
      cases i with | mk iv hiv =>
        have : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
        rcases this with rfl | rfl | rfl <;> (try simp at hie) <;> simp_all [e12]
    · simp [card, listSum, List.finRange, hb0, hb1, hb2]
    · simp [card, listSum, List.finRange, hb0, hb1, hb2]
    · simp [card, listSum, List.finRange, hb0, hb1, hb2]
  · refine ⟨fun e he => ?_, by simp [card, listSum, List.finRange, e01]⟩
    simp only [H, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨⟨0, by omega⟩, by simp [e01], by simp [e01]⟩
    · exact ⟨⟨1, by omega⟩, by simp [e01], by simp [e12]⟩
    · exact ⟨⟨0, by omega⟩, by simp [e01], by simp [e02]⟩

/-- Sufficient budget strictly exceeds necessary minimum budget on a concrete weighted
    hypergraph `H = {{0, 1}, {0, 2}}` with `w(0) = 3, w(1) = 1, w(2) = 1`:
    every hitting set has weight ≥ 2, `{1, 2}` attains 2, and minimal hitting set `{0}`
    has strictly larger cost 3. -/
theorem sufficient_budget_strictly_above_necessary :
    let e01 : BitSet 3 := fun i => decide (i.val = 0 ∨ i.val = 1)
    let e02 : BitSet 3 := fun i => decide (i.val = 0 ∨ i.val = 2)
    let H : BitSet 3 → Prop := fun e => e = e01 ∨ e = e02
    let w : Fin 3 → Nat := fun i => if i.val = 0 then 3 else 1
    let minHit : BitSet 3 := fun i => decide (i.val = 1 ∨ i.val = 2)
    let altMinHit : BitSet 3 := BitSet.singleton ⟨0, by omega⟩
    (∀ B : BitSet 3, Hits H B → 2 ≤ weight w B) ∧
    (Hits H minHit ∧ weight w minHit = 2) ∧
    (Blocker H altMinHit ∧ weight w altMinHit = 3) ∧
    (1 < weight w minHit ∧ weight w minHit < weight w altMinHit) := by
  intro e01 e02 H w minHit altMinHit
  have hMinHit : Hits H minHit := fun e he => by
    rcases he with rfl | rfl
    · exact ⟨⟨1, by omega⟩, by simp [minHit], by simp [e01]⟩
    · exact ⟨⟨2, by omega⟩, by simp [minHit], by simp [e02]⟩
  have hMinW : weight w minHit = 2 := by
    simp [weight, listSum, List.finRange, w, minHit]
  have hAltW : weight w altMinHit = 3 := by
    simp [weight, listSum, List.finRange, w, altMinHit, BitSet.singleton]
  have hAltHit : Hits H altMinHit := fun e he => by
    rcases he with rfl | rfl
    · exact ⟨⟨0, by omega⟩, by simp [altMinHit, BitSet.singleton], by simp [e01]⟩
    · exact ⟨⟨0, by omega⟩, by simp [altMinHit, BitSet.singleton], by simp [e02]⟩
  have hAltBlocker : Blocker H altMinHit := by
    refine ⟨hAltHit, fun S ⟨hSsub, hSne⟩ hSHit => ?_⟩
    have h0false : S 0 = false := by
      cases hb : S 0 with
      | false => rfl
      | true =>
        exact False.elim (hSne (ext fun i => by
          cases i with | mk iv hiv =>
            have : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
            rcases this with rfl | rfl | rfl
            · change S 0 = altMinHit 0; rw [hb]; rfl
            · cases hsi : S 1 with
              | false => change S 1 = altMinHit 1; rw [hsi]; rfl
              | true =>
                have := hSsub 1 hsi
                simp [altMinHit, BitSet.singleton] at this
            · cases hsi : S 2 with
              | false => change S 2 = altMinHit 2; rw [hsi]; rfl
              | true =>
                have := hSsub 2 hsi
                simp [altMinHit, BitSet.singleton] at this))
    obtain ⟨i, hiS, hie⟩ := hSHit e01 (Or.inl rfl)
    have hsub := hSsub i hiS
    cases i with | mk iv hiv =>
      have : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
      rcases this with rfl | rfl | rfl
      · change S 0 = true at hiS; rw [h0false] at hiS; cases hiS
      · simp [altMinHit, BitSet.singleton] at hsub
      · simp [altMinHit, BitSet.singleton] at hsub
  have hLb : ∀ B : BitSet 3, Hits H B → 2 ≤ weight w B := by
    intro B hHit
    have h01 := hHit e01 (Or.inl rfl)
    have h02 := hHit e02 (Or.inr rfl)
    cases hb0 : B 0 <;> cases hb1 : B 1 <;> cases hb2 : B 2
    · obtain ⟨i, hiB, hie⟩ := h01
      cases i with | mk iv hiv =>
        have : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
        rcases this with rfl | rfl | rfl <;> (try simp at hie) <;> simp_all
    · obtain ⟨i, hiB, hie⟩ := h01
      cases i with | mk iv hiv =>
        have : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
        rcases this with rfl | rfl | rfl
        · exact False.elim (by change B 0 = true at hiB; rw [hb0] at hiB; cases hiB)
        · exact False.elim (by change B 1 = true at hiB; rw [hb1] at hiB; cases hiB)
        · exact False.elim (by simp [e01] at hie)
    · obtain ⟨i, hiB, hie⟩ := h02
      cases i with | mk iv hiv =>
        have : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
        rcases this with rfl | rfl | rfl <;> (try simp at hie) <;> simp_all [e02]
    · simp [weight, listSum, List.finRange, w, hb0, hb1, hb2]
    · simp [weight, listSum, List.finRange, w, hb0, hb1, hb2]
    · simp [weight, listSum, List.finRange, w, hb0, hb1, hb2]
    · simp [weight, listSum, List.finRange, w, hb0, hb1, hb2]
    · simp [weight, listSum, List.finRange, w, hb0, hb1, hb2]
  exact ⟨hLb, ⟨hMinHit, hMinW⟩, ⟨hAltBlocker, hAltW⟩, by omega⟩

/-! ## 5. Phase V — Operad / category law verification & failure witness -/

theorem protectedPath_comp_assoc {X : Type} {E : X → X → Prop} {P : Set X}
    {a b c d : X}
    (p : ProtectedPath E P a b) (q : ProtectedPath E P b c) (r : ProtectedPath E P c d) :
    protectedPath_trans (protectedPath_trans p q) r =
    protectedPath_trans p (protectedPath_trans q r) := by
  induction r with
  | refl _ => rfl
  | tail r' he hmid hend ih =>
    change ProtectedPath.tail (protectedPath_trans (protectedPath_trans p q) r') he hmid hend =
           ProtectedPath.tail (protectedPath_trans p (protectedPath_trans q r')) he hmid hend
    rw [ih]

theorem protectedPath_comp_id_right {X : Type} {E : X → X → Prop} {P : Set X}
    {a b : X} (p : ProtectedPath E P a b) :
    protectedPath_trans p (ProtectedPath.refl (protectedPath_target_mem p)) = p :=
  rfl

theorem protectedPath_comp_id_left {X : Type} {E : X → X → Prop} {P : Set X}
    {a b : X} (p : ProtectedPath E P a b) :
    protectedPath_trans (ProtectedPath.refl (protectedPath_source_mem p)) p = p := by
  induction p with
  | refl _ => rfl
  | tail p' he hmid hend ih =>
    change ProtectedPath.tail (protectedPath_trans (ProtectedPath.refl (protectedPath_source_mem p')) p') he hmid hend =
           ProtectedPath.tail p' he hmid hend
    rw [ih]

/-- Phase V negative operad-law witness: without Running Intersection, projecting pairwise
    join `(left ⋈ middle)` onto `middle` before joining `right` is nonempty, whereas the
    true 3-way join `(left ⋈ middle) ⋈ right` is empty. -/
theorem non_rip_projection_composition_not_associative :
    let L : Bool → Prop := fun x => x = false
    let M : Unit → Prop := fun _ => True
    let R : Bool → Prop := fun x => x = true
    (∃ u : Unit, (∃ x, L x ∧ M u) ∧ (∃ y, M u ∧ R y)) ∧
    (¬ ∃ x : Bool, L x ∧ M () ∧ R x) := by
  exact ⟨⟨(), ⟨false, rfl, trivial⟩, ⟨true, trivial, rfl⟩⟩,
         fun ⟨x, hL, _, hR⟩ => by rw [hL] at hR; cases hR⟩

/-! ## 6. Section 13 — Six-way obstruction-origin separation -/

inductive ObstructionOrigin
  | object
  | representation
  | operations
  | evidence
  | budget
  | demand
  deriving DecidableEq

/-- Minimal finite diagnostic record exposing all 6 independent sources of failure. -/
structure DiagnosticSystem where
  hasObjectConflict : Bool
  piCollides : Bool
  missingOp : Bool
  incompleteEvidence : Bool
  insufficientBudget : Bool
  overstrongDemand : Bool
  deriving DecidableEq

def originActive (s : DiagnosticSystem) : ObstructionOrigin → Bool
  | .object => s.hasObjectConflict
  | .representation => s.piCollides
  | .operations => s.missingOp
  | .evidence => s.incompleteEvidence
  | .budget => s.insufficientBudget
  | .demand => s.overstrongDemand

def singletonSystem : ObstructionOrigin → DiagnosticSystem
  | .object => ⟨true, false, false, false, false, false⟩
  | .representation => ⟨false, true, false, false, false, false⟩
  | .operations => ⟨false, false, true, false, false, false⟩
  | .evidence => ⟨false, false, false, true, false, false⟩
  | .budget => ⟨false, false, false, false, true, false⟩
  | .demand => ⟨false, false, false, false, false, true⟩

/-- Six-way separation backed by concrete mathematical witnesses for each axis:
    1. `object`: unsatisfiable demand on `Bool` (`x ≠ x`).
    2. `representation`: constant projection `pi` collides `false ≠ true`.
    3. `operations`: empty base transition relation blocks protected reachability.
    4. `evidence`: finite sample `{0}` misses discriminating input `1`.
    5. `budget`: cost-2 repair fails under budget 1, succeeds under budget 2.
    6. `demand`: `demandChange` fixes the overstrong target without adding transitions. -/
theorem six_way_origin_separation :
    (∀ o₁ o₂ : ObstructionOrigin,
      originActive (singletonSystem o₁) o₂ = decide (o₁ = o₂)) ∧
    -- Concrete witness 1 (object)
    (¬ ∃ x : Bool, x ≠ x) ∧
    -- Concrete witness 2 (representation)
    ((∃ x y : Bool, (fun _ : Bool => false) x = (fun _ : Bool => false) y ∧ x ≠ y) ∧
     (∀ x y : Bool, id x = id y → x = y)) ∧
    -- Concrete witness 3 (operations)
    (¬ ProtectedRepair (fun _ _ : Bool => False) (fun _ => True) (fun x => x = true) false ∧
       ProtectedRepair (fun _ y : Bool => y = true) (fun _ => True) (fun x => x = true) false) ∧
    -- Concrete witness 4 (evidence)
    ((∀ x : Fin 2, x.val = 0 → (fun _ : Fin 2 => false) x = (fun i : Fin 2 => decide (i.val = 1)) x) ∧
     (fun _ : Fin 2 => false) (1 : Fin 2) ≠ (fun i : Fin 2 => decide (i.val = 1)) (1 : Fin 2)) ∧
    -- Concrete witness 5 (budget)
    (let w : Fin 1 → Nat := fun _ => 2
     ¬ (weight w (BitSet.singleton ⟨0, by omega⟩) ≤ 1) ∧
       weight w (BitSet.singleton ⟨0, by omega⟩) ≤ 2) ∧
    -- Concrete witness 6 (demand)
    (¬ ProtectedRepair (fun _ _ : Bool => False) (fun _ => True) (fun x => x = true) false ∧
       ProtectedRepair (fun _ _ : Bool => False) (fun _ => True) (fun _ => True) false) := by
  refine ⟨fun o₁ o₂ => by cases o₁ <;> cases o₂ <;> rfl, fun ⟨_, h⟩ => h rfl,
    ⟨⟨false, true, rfl, by decide⟩, fun _ _ h => h⟩,
    ⟨fun ⟨t, ht, hp⟩ => by cases hp with | refl _ => simp at ht | tail _ hf _ _ => exact hf,
     ⟨true, rfl, ProtectedPath.tail (ProtectedPath.refl trivial) rfl trivial trivial⟩⟩,
    ⟨fun x hx => by have : x = (0 : Fin 2) := Fin.ext hx; rw [this]; rfl, by decide⟩,
    by simp [weight, listSum, List.finRange, BitSet.singleton],
    ⟨fun ⟨t, ht, hp⟩ => by cases hp with | refl _ => simp at ht | tail _ hf _ _ => exact hf,
     ⟨false, trivial, ProtectedPath.refl trivial⟩⟩⟩

end AnomalonV000.CrossDerivationSynthesis
