/-
  Aleph/Foundation/Contraction.lean
  Ledger IDs: M05 (termination of exclusive coherent contraction via decreasing measure),
  M06 (unique normal form up to equivalence via full proof of Newman's Lemma).
  Core Lean 4 only (`import Init`). Zero `sorry`, zero `admit`, zero custom axioms.
-/

import Init

namespace Aleph.Foundation

/-- M05: Any step relation strictly decreasing a `Nat` measure is terminating
    (`WellFounded (fun b a => step a b)`). -/
theorem contraction_terminates_of_measure {α : Type} (step : α → α → Prop) (m : α → Nat)
    (hdec : ∀ a b : α, step a b → m b < m a) :
    WellFounded (fun b a => step a b) :=
  Subrelation.wf (fun hab => hdec _ _ hab) (InvImage.wf m Nat.lt_wfRel.wf)

/-- Reflexive-transitive closure of a reduction step relation. -/
inductive RTC {α : Type} (step : α → α → Prop) : α → α → Prop where
  | refl (a : α) : RTC step a a
  | head {a b c : α} (h₁ : step a b) (h₂ : RTC step b c) : RTC step a c

theorem RTC.single {α : Type} {step : α → α → Prop} {a b : α} (h : step a b) :
    RTC step a b :=
  RTC.head h (RTC.refl b)

theorem RTC.trans {α : Type} {step : α → α → Prop} {a b c : α}
    (h₁ : RTC step a b) (h₂ : RTC step b c) : RTC step a c := by
  induction h₁ with
  | refl _ => exact h₂
  | head hs _ ih => exact RTC.head hs (ih h₂)

/-- `n` is a normal form when no step leaves `n`. -/
def NormalForm {α : Type} (step : α → α → Prop) (n : α) : Prop :=
  ∀ b : α, ¬ step n b

theorem RTC_of_normalForm {α : Type} {step : α → α → Prop} {n b : α}
    (hn : NormalForm step n) (h : RTC step n b) : b = n := by
  cases h with
  | refl _ => rfl
  | head hs _ => exact absurd hs (hn _)

/-- Local confluence (weak Church-Rosser). -/
def LocallyConfluent {α : Type} (step : α → α → Prop) : Prop :=
  ∀ a b c : α, step a b → step a c → ∃ d : α, RTC step b d ∧ RTC step c d

/-- Global confluence (Church-Rosser). -/
def Confluent {α : Type} (step : α → α → Prop) : Prop :=
  ∀ a b c : α, RTC step a b → RTC step a c → ∃ d : α, RTC step b d ∧ RTC step c d

/-- Newman's Lemma: termination + local confluence implies global confluence. -/
theorem newman_confluent {α : Type} (step : α → α → Prop)
    (hwf : WellFounded (fun b a => step a b))
    (hlc : LocallyConfluent step) :
    Confluent step := by
  intro a
  refine hwf.induction (C := fun a =>
    ∀ b c : α, RTC step a b → RTC step a c → ∃ d : α, RTC step b d ∧ RTC step c d) a ?_
  intro x ih b c hxb hxc
  cases hxb with
  | refl _ => exact ⟨c, hxc, RTC.refl c⟩
  | @head _ x₁ _ hx₁ hx₁b =>
      cases hxc with
      | refl _ => exact ⟨b, RTC.refl b, RTC.head hx₁ hx₁b⟩
      | @head _ x₂ _ hx₂ hx₂c =>
          obtain ⟨y, hx₁y, hx₂y⟩ := hlc x x₁ x₂ hx₁ hx₂
          obtain ⟨z₁, hbz₁, hyz₁⟩ := ih x₁ hx₁ b y hx₁b hx₁y
          obtain ⟨z₂, hyz₂, hcz₂⟩ := ih x₂ hx₂ y c hx₂y hx₂c
          obtain ⟨w, hz₁w, hz₂w⟩ :=
            ih x₁ hx₁ z₁ z₂ (hx₁y.trans hyz₁) (hx₁y.trans hyz₂)
          exact ⟨w, hbz₁.trans hz₁w, hcz₂.trans hz₂w⟩

/-- M06: Any confluent reduction system has at most one normal form per element. -/
theorem unique_normal_form_of_confluent {α : Type} (step : α → α → Prop)
    (hconf : Confluent step) {a n₁ n₂ : α}
    (h₁ : RTC step a n₁) (h₂ : RTC step a n₂)
    (hn₁ : NormalForm step n₁) (hn₂ : NormalForm step n₂) :
    n₁ = n₂ := by
  obtain ⟨d, hd₁, hd₂⟩ := hconf a n₁ n₂ h₁ h₂
  have e₁ : d = n₁ := RTC_of_normalForm hn₁ hd₁
  have e₂ : d = n₂ := RTC_of_normalForm hn₂ hd₂
  exact e₁.symm.trans e₂

end Aleph.Foundation
