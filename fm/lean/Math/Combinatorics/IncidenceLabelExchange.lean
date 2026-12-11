import Aleph.«1.2.0.0.29.IncidenceIdentity»

/-!
# Satisfiability is invariant under exchange of end labels

Section 6 of `dag/derivations/01_pregenesis/owe_05/evidence/codex_extension.md`.
At each incidence the two end labels may be exchanged. The generated
identification keeps a local pair apart exactly when the renamed links do.
This is a formal distinction. It fixes no comparison class and no cost measure.
-/

set_option autoImplicit false

namespace OmegaCodex.IncidenceLabelExchange

open OmegaCodex.IncidenceIdentity

universe u

/-- At each incidence, either end label may be left or exchanged. Both maps are involutions. -/
structure EndExchange (I : Type u) where
  onEnd : I → Bool → Bool
  involutive : ∀ i b, onEnd i (onEnd i b) = b

def push {I : Type u} (σ : EndExchange I) (p : Pole I) : Pole I :=
  (p.1, σ.onEnd p.1 p.2)

theorem push_involutive {I : Type u} (σ : EndExchange I) (p : Pole I) :
    push σ (push σ p) = p := by
  rcases p with ⟨i, b⟩
  exact Prod.ext rfl (σ.involutive i b)

theorem push_separates {I : Type u} (σ : EndExchange I) (i : I) :
    push σ (i, false) ≠ push σ (i, true) := by
  intro h
  have hends : σ.onEnd i false = σ.onEnd i true := congrArg Prod.snd h
  have : false = true := by
    calc
      false = σ.onEnd i (σ.onEnd i false) := (σ.involutive i false).symm
      _ = σ.onEnd i (σ.onEnd i true) := congrArg (σ.onEnd i) hends
      _ = true := σ.involutive i true
  exact Bool.noConfusion this

/-- A link between renamed ends. Renaming twice returns the original relation. -/
def renamedLinks {I : Type u} (σ : EndExchange I)
    (links : Pole I → Pole I → Prop) : Pole I → Pole I → Prop :=
  fun p q => links (push σ p) (push σ q)

theorem renamed_involutive {I : Type u} (σ : EndExchange I)
    (links : Pole I → Pole I → Prop) (p q : Pole I) :
    renamedLinks σ (renamedLinks σ links) p q ↔ links p q := by
  unfold renamedLinks
  rw [push_involutive, push_involutive]

theorem identified_rel {I : Type u}
    {links links' : Pole I → Pole I → Prop}
    (hrel : ∀ p q, links p q ↔ links' p q) {p q : Pole I} :
    Identified links p q ↔ Identified links' p q := by
  -- One induction: the generated relation preserves any implication of the declared links.
  have transport {L L' : Pole I → Pole I → Prop}
      (himp : ∀ p q, L p q → L' p q) {p q : Pole I}
      (h : Identified L p q) : Identified L' p q := by
    induction h with
    | link h => exact Identified.link (himp _ _ h)
    | refl r => exact Identified.refl r
    | symm _ ih => exact Identified.symm ih
    | trans _ _ ih₁ ih₂ => exact Identified.trans ih₁ ih₂
  exact ⟨
    @transport links links' (fun u v huv => (hrel u v).mp huv) p q,
    @transport links' links (fun u v huv => (hrel u v).mpr huv) p q⟩

theorem identified_push {I : Type u} (σ : EndExchange I)
    (links : Pole I → Pole I → Prop) {p q : Pole I}
    (h : Identified links p q) :
    Identified (renamedLinks σ links) (push σ p) (push σ q) := by
  induction h with
  | link hlink =>
    apply Identified.link
    unfold renamedLinks
    rw [push_involutive, push_involutive]
    exact hlink
  | refl _ => exact Identified.refl _
  | symm _ ih => exact Identified.symm ih
  | trans _ _ ih₁ ih₂ => exact Identified.trans ih₁ ih₂

theorem identified_iff_push {I : Type u} (σ : EndExchange I)
    (links : Pole I → Pole I → Prop) (p q : Pole I) :
    Identified links p q ↔
      Identified (renamedLinks σ links) (push σ p) (push σ q) := by
  constructor
  · intro h
    exact identified_push σ links h
  · intro h
    have hback := identified_push σ (renamedLinks σ links) h
    have hrel := identified_rel (renamed_involutive σ links) (p := push σ (push σ p))
      (q := push σ (push σ q))
    have : Identified links (push σ (push σ p)) (push σ (push σ q)) := hrel.mp hback
    simpa [push_involutive] using this

theorem no_collapse_of_renamed {I : Type u} (σ : EndExchange I)
    {links : Pole I → Pole I → Prop} (h : NoLocalCollapse links) :
    NoLocalCollapse (renamedLinks σ links) := by
  intro i hi
  have hpre : Identified links (push σ (i, false)) (push σ (i, true)) :=
    (identified_iff_push σ links _ _).mpr (by simpa [push_involutive] using hi)
  -- An involution that separates the two ends sends them to opposite bits.
  have hflip : σ.onEnd i true = Bool.not (σ.onEnd i false) := by
    cases hf : σ.onEnd i false <;> cases ht : σ.onEnd i true
    · exact (push_separates σ i (by simp [push, hf, ht])).elim
    · rfl
    · rfl
    · exact (push_separates σ i (by simp [push, hf, ht])).elim
  cases hb : σ.onEnd i false
  · exact h i (by simpa [push, hb, hflip] using hpre)
  · exact h i (Identified.symm (by simpa [push, hb, hflip] using hpre))

/-- The generated identification keeps each local pair apart exactly when it does so
after any exchange of the end labels. -/
theorem no_local_collapse_iff_renamed {I : Type u} (σ : EndExchange I)
    (links : Pole I → Pole I → Prop) :
    NoLocalCollapse links ↔ NoLocalCollapse (renamedLinks σ links) := by
  constructor
  · exact no_collapse_of_renamed σ
  · intro h i hi
    have hback := no_collapse_of_renamed σ h
    exact hback i ((identified_rel (renamed_involutive σ links)).mpr hi)

/-- A completion exists for the links exactly when one exists for the renamed links. -/
theorem completion_invariant {I : Type u} (σ : EndExchange I)
    (links : Pole I → Pole I → Prop) :
    (∃ (A : Type u) (fill : Pole I → A), LocallyDistinct fill ∧ RespectsLinks links fill) ↔
      (∃ (A : Type u) (fill : Pole I → A),
        LocallyDistinct fill ∧ RespectsLinks (renamedLinks σ links) fill) :=
  (completion_iff_no_local_collapse links).trans
    ((no_local_collapse_iff_renamed σ links).trans
      (completion_iff_no_local_collapse (renamedLinks σ links)).symm)

end OmegaCodex.IncidenceLabelExchange
