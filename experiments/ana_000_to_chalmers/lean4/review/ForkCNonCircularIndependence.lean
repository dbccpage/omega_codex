/-!
# ForkCNonCircularIndependence: Formal Fork C Independence Meta-Theorem (`CH-11` / `UM-07` / `OWE-117`)

Synthesized and verified from the multi-provider derivation blast (`PKT_D4`, `U8`:
`gpt-6.2-sol`, `fugu-max`).

Constructive Lean 4.33.0 core module (`set_option autoImplicit false`, zero Mathlib,
zero `Classical.choice`, zero `sorry`, `#print axioms` within `{propext, Quot.sound}`).

Formalizes:
1. **Inductive Bridge Program Interface (`BridgeExpr`, `BridgeCandidate`, `NonCircularTerms`):**
   Every candidate constitutive bridge program over a physical/computational carrier `Pi` and
   public report `pubTrace : Pi → Trace` is built from third-person report reads (`publicRead`),
   first-person encounter reads (`encounter`), two-state comparator reads (`comparator`), and
   Boolean gate compositions (`combine`). `NonCircularTerms` excludes the two-state comparator
   and requires `bridgePremiseSupplied = true` whenever `UsesEncounter` holds.
2. **Factorization Under `bridgePremiseSupplied = false` (`no_premise_factors`, `no_premise_grounded`):**
   When `bridgePremiseSupplied = false`, any `NonCircularTerms` bridge candidate factors strictly
   through `pubTrace : Pi → Trace` (`∃ f : Trace → Bool, ∀ pi b, c.run pubTrace comp (pi, b) = f (pubTrace pi)`)
   and is therefore `ThirdPersonGrounded` (`¬ SeparatesAt (c.run pubTrace comp) pi`).
3. **Necessity of Explicit First-Person Contrast Terms (`separator_requires_terms`, `forkC`):**
   With the two-state comparator excluded (`¬ c.expr.UsesComparator`), any bridge candidate that
   separates `(pi, true)` from `(pi, false)` must have `bridgePremiseSupplied = true` AND an
   explicit `FirstPersonEncounterTerms` read `t` that separates `(pi, true)` from `(pi, false)`
   and flips the bridge output while `pubTrace pi` and comparator inputs are held fixed (`ExplicitTermsContrast`).
-/

set_option autoImplicit false

universe u v w

namespace OmegaCodex.ChalmersSurvival.ForkCNonCircularIndependence

def ThirdPersonGrounded {Pi : Type u} {α : Sort w}
    (F : Pi × Bool → α) : Prop :=
  ∀ (pi : Pi) (b₁ b₂ : Bool), F (pi, b₁) = F (pi, b₂)

def SeparatesAt {Pi : Type u} {α : Sort w}
    (F : Pi × Bool → α) (pi : Pi) : Prop :=
  F (pi, true) ≠ F (pi, false)

def publicObservation {Pi : Type u} {Trace : Type v}
    (pubTrace : Pi → Trace) (s : Pi × Bool) : Trace :=
  pubTrace s.1

def rawBit {Pi : Type u} (s : Pi × Bool) : Bool :=
  s.2

theorem rawBit_separates {Pi : Type u} (pi : Pi) :
    SeparatesAt rawBit pi := by
  intro h
  change (true : Bool) = false at h
  cases h

theorem copies_share_report {Pi : Type u} {Trace : Type v}
    (pubTrace : Pi → Trace) (pi : Pi) :
    publicObservation pubTrace (pi, true) =
        publicObservation pubTrace (pi, false) ∧
      SeparatesAt rawBit pi :=
  ⟨rfl, rawBit_separates pi⟩

theorem no_grounded_separator {Pi : Type u} {α : Sort w}
    {F : Pi × Bool → α} (hg : ThirdPersonGrounded F) (pi : Pi) :
    ¬ SeparatesAt F pi :=
  fun hsep => hsep (hg pi true false)

theorem contrasting_verdict_not_grounded {Pi : Type u}
    (Pred : Pi × Bool → Prop) (pi : Pi)
    (present : Pred (pi, true)) (dark : ¬ Pred (pi, false)) :
    ¬ ThirdPersonGrounded Pred :=
  fun hg => dark (Eq.mp (hg pi true false) present)

structure FirstPersonEncounterTerms (Pi : Type u) where
  read : Pi × Bool → Bool

abbrev Comparator (Pi : Type u) :=
  (Pi × Bool) → (Pi × Bool) → Bool

inductive BridgeExpr (Trace : Type v) : Type v where
  | publicRead (f : Trace → Bool)
  | encounter
  | comparator
  | combine (op : Bool → Bool → Bool) (left right : BridgeExpr Trace)

def BridgeExpr.UsesEncounter {Trace : Type v} : BridgeExpr Trace → Prop
  | .publicRead _ => False
  | .encounter => True
  | .comparator => False
  | .combine _ l r => l.UsesEncounter ∨ r.UsesEncounter

def BridgeExpr.UsesComparator {Trace : Type v} : BridgeExpr Trace → Prop
  | .publicRead _ => False
  | .encounter => False
  | .comparator => True
  | .combine _ l r => l.UsesComparator ∨ r.UsesComparator

def BridgeExpr.eval {Trace : Type v} (tr : Trace) (e k : Bool) :
    BridgeExpr Trace → Bool
  | .publicRead f => f tr
  | .encounter => e
  | .comparator => k
  | .combine op l r => op (l.eval tr e k) (r.eval tr e k)

theorem BridgeExpr.eval_eq {Trace : Type v}
    (p : BridgeExpr Trace) (tr : Trace) (e₁ e₂ k₁ k₂ : Bool) :
    (p.UsesEncounter → e₁ = e₂) →
    (p.UsesComparator → k₁ = k₂) →
    p.eval tr e₁ k₁ = p.eval tr e₂ k₂ := by
  induction p with
  | publicRead _ =>
      intro _ _
      rfl
  | encounter =>
      intro he _
      exact he True.intro
  | comparator =>
      intro _ hk
      exact hk True.intro
  | combine op l r ihl ihr =>
      intro he hk
      have hl : l.eval tr e₁ k₁ = l.eval tr e₂ k₂ :=
        ihl (fun h => he (Or.inl h)) (fun h => hk (Or.inl h))
      have hr : r.eval tr e₁ k₁ = r.eval tr e₂ k₂ :=
        ihr (fun h => he (Or.inr h)) (fun h => hk (Or.inr h))
      change op (l.eval tr e₁ k₁) (r.eval tr e₁ k₁) =
        op (l.eval tr e₂ k₂) (r.eval tr e₂ k₂)
      exact (congrArg (fun x => op x (r.eval tr e₁ k₁)) hl).trans
        (congrArg (op (l.eval tr e₂ k₂)) hr)

structure BridgeCandidate (Pi : Type u) (Trace : Type v) where
  expr : BridgeExpr Trace
  terms : Option (FirstPersonEncounterTerms Pi)

def BridgeCandidate.bridgePremiseSupplied {Pi : Type u} {Trace : Type v}
    (c : BridgeCandidate Pi Trace) : Bool :=
  match c.terms with
  | none => false
  | some _ => true

def BridgeCandidate.encounterInput {Pi : Type u} {Trace : Type v}
    (c : BridgeCandidate Pi Trace) (s : Pi × Bool) : Bool :=
  match c.terms with
  | none => false
  | some t => t.read s

def BridgeCandidate.run {Pi : Type u} {Trace : Type v}
    (c : BridgeCandidate Pi Trace) (pubTrace : Pi → Trace)
    (comp : Comparator Pi) (s : Pi × Bool) : Bool :=
  c.expr.eval (pubTrace s.1) (c.encounterInput s) (comp s (s.1, true))

def NonCircularTerms {Pi : Type u} {Trace : Type v}
    (c : BridgeCandidate Pi Trace) : Prop :=
  (¬ c.expr.UsesComparator) ∧
    (c.expr.UsesEncounter → c.bridgePremiseSupplied = true)

theorem no_premise_factors {Pi : Type u} {Trace : Type v}
    (c : BridgeCandidate Pi Trace) (pubTrace : Pi → Trace)
    (comp : Comparator Pi) (hnc : NonCircularTerms c)
    (absent : c.bridgePremiseSupplied = false) :
    ∃ f : Trace → Bool, ∀ (pi : Pi) (b : Bool),
      c.run pubTrace comp (pi, b) = f (pubTrace pi) := by
  have he : ¬ c.expr.UsesEncounter := by
    intro h
    have hFalseEqTrue : (false : Bool) = true := absent.symm.trans (hnc.2 h)
    cases hFalseEqTrue
  refine ⟨fun tr => c.expr.eval tr false false, ?_⟩
  intro pi b
  exact c.expr.eval_eq (pubTrace pi) (c.encounterInput (pi, b)) false
    (comp (pi, b) (pi, true)) false
    (fun h => False.elim (he h)) (fun h => False.elim (hnc.1 h))

theorem no_premise_grounded {Pi : Type u} {Trace : Type v}
    (c : BridgeCandidate Pi Trace) (pubTrace : Pi → Trace)
    (comp : Comparator Pi) (hnc : NonCircularTerms c)
    (absent : c.bridgePremiseSupplied = false) :
    ThirdPersonGrounded (c.run pubTrace comp) := by
  obtain ⟨f, hf⟩ := no_premise_factors c pubTrace comp hnc absent
  intro pi b₁ b₂
  exact (hf pi b₁).trans (hf pi b₂).symm

theorem run_without_comparator {Pi : Type u} {Trace : Type v}
    (c : BridgeCandidate Pi Trace) (pubTrace : Pi → Trace)
    (comp : Comparator Pi) (excluded : ¬ c.expr.UsesComparator)
    (s : Pi × Bool) :
    c.run pubTrace comp s =
      c.expr.eval (pubTrace s.1) (c.encounterInput s) false :=
  c.expr.eval_eq (pubTrace s.1) (c.encounterInput s) (c.encounterInput s)
    (comp s (s.1, true)) false (fun _ => rfl)
    (fun h => False.elim (excluded h))

def ExplicitTermsContrast {Pi : Type u} {Trace : Type v}
    (c : BridgeCandidate Pi Trace) (pubTrace : Pi → Trace) (pi : Pi) : Prop :=
  c.bridgePremiseSupplied = true ∧
    ∃ t : FirstPersonEncounterTerms Pi,
      c.terms = some t ∧
      SeparatesAt t.read pi ∧
      c.expr.eval (pubTrace pi) (t.read (pi, true)) false ≠
        c.expr.eval (pubTrace pi) (t.read (pi, false)) false

theorem separator_requires_terms {Pi : Type u} {Trace : Type v}
    (c : BridgeCandidate Pi Trace) (pubTrace : Pi → Trace)
    (comp : Comparator Pi) (excluded : ¬ c.expr.UsesComparator)
    (pi : Pi) (hsep : SeparatesAt (c.run pubTrace comp) pi) :
    ExplicitTermsContrast c pubTrace pi := by
  have htRun := run_without_comparator c pubTrace comp excluded (pi, true)
  have hfRun := run_without_comparator c pubTrace comp excluded (pi, false)
  have hfixed :
      c.expr.eval (pubTrace pi) (c.encounterInput (pi, true)) false ≠
      c.expr.eval (pubTrace pi) (c.encounterInput (pi, false)) false := by
    intro h
    exact hsep (htRun.trans (h.trans hfRun.symm))
  cases ht : c.terms with
  | none =>
      exfalso
      apply hfixed
      simp only [BridgeCandidate.encounterInput, ht]
  | some t =>
      have hout :
          c.expr.eval (pubTrace pi) (t.read (pi, true)) false ≠
          c.expr.eval (pubTrace pi) (t.read (pi, false)) false := by
        simpa only [BridgeCandidate.encounterInput, ht] using hfixed
      refine ⟨?_, t, ht, ?_, hout⟩
      · simp only [BridgeCandidate.bridgePremiseSupplied, ht]
      · intro h
        exact hout (congrArg (fun e => c.expr.eval (pubTrace pi) e false) h)

theorem forkC {Pi : Type u} {Trace : Type v}
    (c : BridgeCandidate Pi Trace) (pubTrace : Pi → Trace)
    (comp : Comparator Pi) (hnc : NonCircularTerms c) :
    (c.bridgePremiseSupplied = false →
      ThirdPersonGrounded (c.run pubTrace comp)) ∧
    (∀ pi : Pi, SeparatesAt (c.run pubTrace comp) pi →
      ExplicitTermsContrast c pubTrace pi) :=
  ⟨fun h => no_premise_grounded c pubTrace comp hnc h,
   fun pi h => separator_requires_terms c pubTrace comp hnc.1 pi h⟩

#print axioms copies_share_report
#print axioms no_grounded_separator
#print axioms contrasting_verdict_not_grounded
#print axioms no_premise_factors
#print axioms separator_requires_terms
#print axioms forkC

end OmegaCodex.ChalmersSurvival.ForkCNonCircularIndependence
