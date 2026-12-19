/-
  Aleph/IR/LiftReceipt.lean
  Ledger IDs: A08 (Lift-Receipt Theorem), A09 (obstruction != repair),
  A10 (destructive forgetting), A11 (carrier enlargement),
  A12 (no fixed finite receipt budget — proved via pigeonhole),
  A13 (internal reducedness != external adequacy),
  A14 (future-demand-relative receipt equivalence).
  Core Lean 4 only (`import Init` via sibling module).
  Zero `sorry`, zero `admit`, zero custom axioms.
-/

import Aleph.IR.SemanticQuotient

namespace Aleph.IR

/-- A08 (Lift-Receipt Theorem): a reconstructive Lift recovering `cls x` (representing the
    `≅_Q`-class of `Ref_κ(x)`) from `(ρ x, κ x)` exists iff equal receipts and equal
    evidence force equal refinement classes. -/
theorem lift_exists_iff_receipt_sufficient {X R E C : Type} [Nonempty C]
    (ρ : X → R) (κ : X → E) (cls : X → C) :
    (∃ F : R → E → C, ∀ x : X, F (ρ x) (κ x) = cls x) ↔
      ∀ x x' : X, ρ x = ρ x' → κ x = κ x' → cls x = cls x' := by
  constructor
  · rintro ⟨F, hF⟩ x x' hρ hκ
    rw [← hF x, ← hF x', hρ, hκ]
  · intro h
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    let F : R → E → C := fun r e =>
      if hex : ∃ x : X, ρ x = r ∧ κ x = e then cls (Classical.choose hex)
      else Classical.choice inferInstance
    refine ⟨F, ?_⟩
    intro x
    have hex : ∃ y : X, ρ y = ρ x ∧ κ y = κ x := ⟨x, rfl, rfl⟩
    have hspec : ρ (Classical.choose hex) = ρ x ∧ κ (Classical.choose hex) = κ x :=
      Classical.choose_spec hex
    change (if hex' : ∃ y : X, ρ y = ρ x ∧ κ y = κ x
            then cls (Classical.choose hex')
            else Classical.choice inferInstance) = cls x
    rw [dif_pos hex]
    exact h _ _ hspec.1 hspec.2

/-- A09: An obstruction certificate does not imply a repair/Lift certificate.
    Two distinct presentations share the same obstruction-only receipt `()` and evidence `()`,
    yet require different refined classes. -/
theorem obstruction_does_not_imply_repair :
    ∃ (ρ : Fin 3 → Unit) (κ : Fin 3 → Unit) (cls : Fin 3 → Bool),
      ¬ ∃ F : Unit → Unit → Bool, ∀ x : Fin 3, F (ρ x) (κ x) = cls x := by
  refine ⟨fun _ => (), fun _ => (), fun i => i.val == 0, ?_⟩
  rintro ⟨F, hF⟩
  have h0 : F () () = true := hF ⟨0, by omega⟩
  have h1 : F () () = false := hF ⟨1, by omega⟩
  rw [h0] at h1
  cases h1

/-- A10: Coarsening a receipt scheme can destroy Lift existence. -/
theorem receipt_coarsening_can_destroy_lift :
    ∃ (ρFine : Bool → Bool) (ρCoarse : Bool → Unit) (κ : Bool → Unit) (cls : Bool → Bool),
      (∃ F : Bool → Unit → Bool, ∀ x, F (ρFine x) (κ x) = cls x) ∧
      (¬ ∃ F : Unit → Unit → Bool, ∀ x, F (ρCoarse x) (κ x) = cls x) := by
  refine ⟨id, fun _ => (), fun _ => (), id, ?_, ?_⟩
  · exact ⟨fun b _ => b, fun _ => rfl⟩
  · rintro ⟨F, hF⟩
    have h0 : F () () = false := hF false
    have h1 : F () () = true := hF true
    rw [h0] at h1
    cases h1

/-- A11: Recovering 3 distinct refinement classes requires a carrier strictly larger than 2. -/
theorem lift_requires_larger_carrier :
    ¬ ∃ f : Fin 3 → Fin 2, ∀ i j : Fin 3, f i = f j → i = j := by
  rintro ⟨f, hinj⟩
  have h01 : f ⟨0, by omega⟩ ≠ f ⟨1, by omega⟩ := fun h => by
    have := hinj _ _ h; cases this
  have h02 : f ⟨0, by omega⟩ ≠ f ⟨2, by omega⟩ := fun h => by
    have := hinj _ _ h; cases this
  have h12 : f ⟨1, by omega⟩ ≠ f ⟨2, by omega⟩ := fun h => by
    have := hinj _ _ h; cases this
  match hf0 : f ⟨0, by omega⟩, hf1 : f ⟨1, by omega⟩, hf2 : f ⟨2, by omega⟩ with
  | ⟨0, _⟩, ⟨0, _⟩, _ => exact h01 (by rw [hf0, hf1])
  | ⟨0, _⟩, _, ⟨0, _⟩ => exact h02 (by rw [hf0, hf2])
  | _, ⟨0, _⟩, ⟨0, _⟩ => exact h12 (by rw [hf1, hf2])
  | ⟨1, _⟩, ⟨1, _⟩, _ => exact h01 (by rw [hf0, hf1])
  | ⟨1, _⟩, _, ⟨1, _⟩ => exact h02 (by rw [hf0, hf2])
  | _, ⟨1, _⟩, ⟨1, _⟩ => exact h12 (by rw [hf1, hf2])
  | ⟨v, hv⟩, _, _ => omega

/-- Elementary pigeonhole principle (core Lean 4, zero Mathlib). -/
theorem pigeonhole : ∀ (k : Nat) (f : Fin (k + 1) → Fin k),
    ∃ i j : Fin (k + 1), i ≠ j ∧ f i = f j
  | 0, f => Fin.elim0 (f ⟨0, by omega⟩)
  | k + 1, f => by
      let last : Fin (k + 2) := ⟨k + 1, by omega⟩
      by_cases hhit : ∃ i : Fin (k + 1), f ⟨i.val, by omega⟩ = f last
      · obtain ⟨i, hi⟩ := hhit
        exact ⟨⟨i.val, by omega⟩, last, fun h => by
          have : i.val = k + 1 := congrArg Fin.val h; omega, hi⟩
      · have hne : ∀ i : Fin (k + 1), (f ⟨i.val, by omega⟩).val ≠ (f last).val :=
          fun i heq => hhit ⟨i, Fin.ext heq⟩
        let g : Fin (k + 1) → Fin k := fun i =>
          if hlt : (f ⟨i.val, by omega⟩).val < (f last).val then
            ⟨(f ⟨i.val, by omega⟩).val, by omega⟩
          else
            ⟨(f ⟨i.val, by omega⟩).val - 1, by
              have h1 := (f ⟨i.val, by omega⟩).isLt
              have h2 := hne i
              omega⟩
        obtain ⟨i, j, hij, hgeq⟩ := pigeonhole k g
        refine ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, fun h => hij (Fin.ext (by
          have := congrArg (fun x : Fin (k + 2) => x.val) h; exact this)), ?_⟩
        apply Fin.ext
        have hval : (g i).val = (g j).val := congrArg (fun x : Fin k => x.val) hgeq
        have hni := hne i
        have hnj := hne j
        dsimp [g] at hval
        split at hval <;> split at hval <;> dsimp at hval <;> omega

/-- A12: No fixed finite `k`-state receipt budget can distinguish `k + 1` distinct classes. -/
theorem no_fixed_finite_receipt_budget (k : Nat) (ρ : Fin (k + 1) → Fin k) :
    ¬ ∃ F : Fin k → Fin (k + 1), ∀ x : Fin (k + 1), F (ρ x) = x := by
  rintro ⟨F, hF⟩
  obtain ⟨i, j, hij, hρ⟩ := pigeonhole k ρ
  have : i = j := by rw [← hF i, ← hF j, hρ]
  exact hij this

/-- A13: An internally reduced, sound quotient for `D₁` need not be adequate for `D₁ ∪ D₂`. -/
theorem internal_reducedness_not_external_adequacy :
    ∃ (act : Unit → Fin 3 → Fin 3) (D₁ D₂ : Demand (Fin 3)) (q : Fin 3 → Bool),
      Sound act D₁ q ∧
      (∀ a b : Fin 3, equivD act D₁ a b → q a = q b) ∧
      ¬ Sound act (D₁.union D₂) q := by
  let act : Unit → Fin 3 → Fin 3 := fun _ x => x
  let D₁ : Demand (Fin 3) := {
    idx := Unit
    out := fun _ => Bool
    obs := fun _ x => x.val == 0
  }
  let D₂ : Demand (Fin 3) := {
    idx := Unit
    out := fun _ => Bool
    obs := fun _ x => x.val == 1
  }
  let q : Fin 3 → Bool := fun x => x.val == 0
  have heval : ∀ (c : List Unit) (x : Fin 3), evalWord act c x = x := by
    intro c
    induction c with
    | nil => intro x; rfl
    | cons _ fs ih => intro x; exact ih x
  refine ⟨act, D₁, D₂, q, ?_, ?_, ?_⟩
  · intro a b hq _ c
    rw [heval c a, heval c b]
    exact hq
  · intro a b heq
    have := heq () []
    exact this
  · intro hS
    have h12 : q ⟨1, by omega⟩ = q ⟨2, by omega⟩ := rfl
    have := hS ⟨1, by omega⟩ ⟨2, by omega⟩ h12 (Sum.inr ()) []
    cases this

/-- A14: Future-demand-relative receipt equivalence characterizes simultaneous Lift sufficiency. -/
theorem receipt_equiv_characterizes_sufficiency {ι X R : Type}
    {E C : ι → Type} [∀ i, Nonempty (C i)]
    (ρ : X → R) (κ : ∀ i, X → E i) (cls : ∀ i, X → C i) :
    (∀ i : ι, ∃ F : R → E i → C i, ∀ x : X, F (ρ x) (κ i x) = cls i x) ↔
      ∀ x x' : X, ρ x = ρ x' → ∀ i : ι, κ i x = κ i x' → cls i x = cls i x' := by
  constructor
  · intro h x x' hρ i hκ
    exact ((lift_exists_iff_receipt_sufficient ρ (κ i) (cls i)).mp (h i)) x x' hρ hκ
  · intro h i
    exact (lift_exists_iff_receipt_sufficient ρ (κ i) (cls i)).mpr
      (fun x x' hρ hκ => h x x' hρ i hκ)

end Aleph.IR
