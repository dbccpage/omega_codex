import WitnessedDifference.ExecutableReasoning
import Aleph.«1.1.3.0.1.ExecutableReasoning»

/-!
EPIC000 A1 — WDP certificate translation into the Aleph checker.

The two existing implementations
(`WitnessedDifference.ExecutableReasoning` and
`WitnessedReasoning.Executable`, the latter carried at
`Aleph.«1.1.3.0.1.ExecutableReasoning»`) are, as found, identical modulo
namespace, import lines and the import header comment. They are kept
intact. This module is the translation between them and proves, for
finite Horn theories on indexed atoms (holds_on: TFQ-0691, TFQ-0702):

* `derivable_iff`      — WDP derivability ↔ derivability in the translation;
* `proof_sound`        — Aleph acceptance of a translated proof certificate
                         implies WDP derivability;
* `countermodel_sound` — Aleph acceptance of a translated countermodel
                         implies WDP non-derivability;
* `proof_agrees`       — the two proof checkers give the same Boolean
                         verdict on every input, including rejections;
* `countermodel_agrees` — same for the countermodel checkers.

Each certificate is translated by translating the theory and goal
embedded inside that certificate (`translateProof`, `translateModel`),
independently of the theory and goal requested by the caller. The
requested theory/goal are never written into a certificate.

AuthorityEffect: None. Lean core only; no Mathlib, no `sorry`.
-/

namespace AlephIR.WdpReasoning

/-- WDP finite rule (source side). -/
abbrev WRule := WitnessedDifference.ExecutableReasoning.FiniteRule
/-- Aleph finite rule (target side). -/
abbrev ARule := WitnessedReasoning.Executable.FiniteRule
/-- WDP finite theory (source side). -/
abbrev WTheory := WitnessedDifference.ExecutableReasoning.FiniteTheory
/-- Aleph finite theory (target side). -/
abbrev ATheory := WitnessedReasoning.Executable.FiniteTheory
/-- WDP proof step (source side). -/
abbrev WStep := WitnessedDifference.ExecutableReasoning.IndexStep
/-- Aleph proof step (target side). -/
abbrev AStep := WitnessedReasoning.Executable.IndexStep
/-- WDP proof certificate (source side). -/
abbrev WProof := WitnessedDifference.ExecutableReasoning.ProofCertificate
/-- Aleph proof certificate (target side). -/
abbrev AProof := WitnessedReasoning.Executable.ProofCertificate
/-- WDP countermodel certificate (source side). -/
abbrev WModel := WitnessedDifference.ExecutableReasoning.ModelCertificate
/-- Aleph countermodel certificate (target side). -/
abbrev AModel := WitnessedReasoning.Executable.ModelCertificate

/-! ## The translation -/

/-- Translate a finite rule, preserving premise order and conclusion. -/
def translateRule (r : WRule) : ARule :=
  ⟨r.premises, r.conclusion⟩

/-- Inverse of `translateRule`. -/
def untranslateRule (r : ARule) : WRule :=
  ⟨r.premises, r.conclusion⟩

/-- Translate a finite theory, preserving atom order, facts, rule order,
premise references and conclusions. -/
def translateTheory (T : WTheory) : ATheory :=
  ⟨T.atoms, T.facts, T.rules.map translateRule⟩

/-- Inverse of `translateTheory`. -/
def untranslateTheory (T : ATheory) : WTheory :=
  ⟨T.atoms, T.facts, T.rules.map untranslateRule⟩

/-- Translate one proof step, preserving conclusion, rule reference and
premise references. -/
def translateStep (s : WStep) : AStep :=
  ⟨s.conclusion, s.rule, s.premises⟩

/-- Inverse of `translateStep`. -/
def untranslateStep (s : AStep) : WStep :=
  ⟨s.conclusion, s.rule, s.premises⟩

/-- Translate a proof certificate. The theory and goal translated are the
ones embedded in the certificate itself, not any caller-requested pair. -/
def translateProof (p : WProof) : AProof :=
  ⟨translateTheory p.theory, p.goal, p.steps.map translateStep⟩

/-- Translate a countermodel certificate. The theory and goal translated
are the ones embedded in the certificate itself, and the model values are
carried over unchanged. -/
def translateModel (m : WModel) : AModel :=
  ⟨translateTheory m.theory, m.goal, m.values⟩

theorem untranslateRule_translateRule (r : WRule) :
    untranslateRule (translateRule r) = r := rfl

theorem translateRule_untranslateRule (r : ARule) :
    translateRule (untranslateRule r) = r := rfl

theorem untranslateTheory_translateTheory (T : WTheory) :
    untranslateTheory (translateTheory T) = T := by
  cases T with
  | mk atoms facts rules =>
    have hrules : (rules.map translateRule).map untranslateRule = rules := by
      rw [List.map_map]
      show List.map (fun r => untranslateRule (translateRule r)) rules = rules
      exact List.map_id'' (fun r => untranslateRule_translateRule r) rules
    exact congrArg (WitnessedDifference.ExecutableReasoning.FiniteTheory.mk
      atoms facts) hrules

theorem translateTheory_untranslateTheory (T : ATheory) :
    translateTheory (untranslateTheory T) = T := by
  cases T with
  | mk atoms facts rules =>
    have hrules : (rules.map untranslateRule).map translateRule = rules := by
      rw [List.map_map]
      show List.map (fun r => translateRule (untranslateRule r)) rules = rules
      exact List.map_id'' (fun r => translateRule_untranslateRule r) rules
    exact congrArg (WitnessedReasoning.Executable.FiniteTheory.mk
      atoms facts) hrules

theorem translateTheory_injective :
    Function.Injective translateTheory := by
  intro T₁ T₂ h
  have h' := congrArg untranslateTheory h
  rwa [untranslateTheory_translateTheory, untranslateTheory_translateTheory] at h'

/-! ## Validity and model validity are preserved -/

theorem valid_translate (T : WTheory) :
    (translateTheory T).Valid ↔ T.Valid := by
  constructor
  · intro h
    refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
    intro r hr
    exact h.2.2.2 (translateRule r) (List.mem_map.mpr ⟨r, hr, rfl⟩)
  · intro h
    refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
    intro r hr
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hr
    exact h.2.2.2 f hf

theorem modelValid_translate (T : WTheory) (goal : Nat) (values : List Bool) :
    WitnessedReasoning.Executable.ModelValid (translateTheory T) goal values ↔
      WitnessedDifference.ExecutableReasoning.ModelValid T goal values := by
  constructor
  · intro h
    refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
    intro r hr hp
    exact h.2.2.2 (translateRule r) (List.mem_map.mpr ⟨r, hr, rfl⟩) hp
  · intro h
    refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
    intro r hr hp
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hr
    exact h.2.2.2 f hf hp

/-! ## Checker agreement

The two checkers are the same algorithm over the two copies of the
types. Agreement is proved componentwise: `references`, `checkStep`,
`replay`, then the two top-level checkers. -/

theorem decide_eq_of_iff {P Q : Prop} [Decidable P] [Decidable Q]
    (h : P ↔ Q) : decide P = decide Q := by
  by_cases hp : P
  · have hq : Q := h.mp hp
    simp [hp, hq]
  · have hq : ¬ Q := fun q => hp (h.mpr q)
    simp [hp, hq]

theorem references_agree (known ids atoms : List Nat) :
    WitnessedDifference.ExecutableReasoning.references known ids atoms =
      WitnessedReasoning.Executable.references known ids atoms := by
  induction ids generalizing atoms with
  | nil =>
    cases atoms with
    | nil => rfl
    | cons a rest => rfl
  | cons i ids ih =>
    cases atoms with
    | nil => rfl
    | cons a rest =>
      simp only [WitnessedDifference.ExecutableReasoning.references,
        WitnessedReasoning.Executable.references]
      rw [ih]

theorem rules_getElem?_translate (T : WTheory) (i : Nat) :
    (translateTheory T).rules[i]? = (T.rules[i]?).map translateRule := by
  show (T.rules.map translateRule)[i]? = _
  rw [List.getElem?_map]

theorem checkStep_agree (T : WTheory) (known : List Nat) (s : WStep) :
    WitnessedDifference.ExecutableReasoning.checkStep T known s =
      WitnessedReasoning.Executable.checkStep (translateTheory T) known
        (translateStep s) := by
  unfold WitnessedDifference.ExecutableReasoning.checkStep
    WitnessedReasoning.Executable.checkStep
  simp only [translateStep, translateTheory]
  cases hr : s.rule with
  | none => rfl
  | some i =>
    simp only [List.getElem?_map]
    cases he : T.rules[i]? with
    | none => rfl
    | some r =>
      simp only [Option.map_some, translateRule, references_agree]
      rfl

theorem replay_agree (T : WTheory) (known : List Nat) (steps : List WStep) :
    WitnessedDifference.ExecutableReasoning.replay T known steps =
      WitnessedReasoning.Executable.replay (translateTheory T) known
        (steps.map translateStep) := by
  induction steps generalizing known with
  | nil => rfl
  | cons s rest ih =>
    show WitnessedDifference.ExecutableReasoning.replay T known (s :: rest) =
      WitnessedReasoning.Executable.replay (translateTheory T) known
        (translateStep s :: rest.map translateStep)
    unfold WitnessedDifference.ExecutableReasoning.replay
      WitnessedReasoning.Executable.replay
    rw [← checkStep_agree]
    split <;> simp [ih, translateStep]

/-- **Checker agreement for proofs.** For every requested theory, goal
and proof certificate — including mismatched and rejecting inputs — the
WDP proof checker and the Aleph proof checker on the translated inputs
return the same Boolean verdict. -/
theorem proof_agrees (T : WTheory) (goal : Nat) (p : WProof) :
    WitnessedDifference.ExecutableReasoning.checkProof T goal p =
      WitnessedReasoning.Executable.checkProof (translateTheory T) goal
        (translateProof p) := by
  unfold WitnessedDifference.ExecutableReasoning.checkProof
    WitnessedReasoning.Executable.checkProof
  have hbind : (decide (T.Valid ∧ goal < T.atoms.length ∧ p.theory = T ∧
        p.goal = goal) =
      decide ((translateTheory T).Valid ∧
        goal < (translateTheory T).atoms.length ∧
        (translateProof p).theory = translateTheory T ∧
        (translateProof p).goal = goal)) := by
    apply decide_eq_of_iff
    constructor
    · intro h
      exact ⟨(valid_translate T).mpr h.1, h.2.1,
        by rw [← h.2.2.1]; rfl, h.2.2.2⟩
    · intro h
      exact ⟨(valid_translate T).mp h.1, h.2.1,
        translateTheory_injective h.2.2.1, h.2.2.2⟩
  rw [hbind]
  cases hr : WitnessedDifference.ExecutableReasoning.replay T [] p.steps with
    | none =>
      have hr' : WitnessedReasoning.Executable.replay (translateTheory T) []
          (translateProof p).steps = none := by
        have h := replay_agree T [] p.steps
        rw [hr] at h
        simpa [translateProof] using h.symm
      rw [hr']
    | some known =>
      have hr' : WitnessedReasoning.Executable.replay (translateTheory T) []
          (translateProof p).steps = some known := by
        have h := replay_agree T [] p.steps
        rw [hr] at h
        simpa [translateProof] using h.symm
      rw [hr']

/-- **Checker agreement for countermodels.** For every requested theory,
goal and countermodel certificate — including mismatched and rejecting
inputs — the two countermodel checkers return the same Boolean verdict. -/
theorem countermodel_agrees (T : WTheory) (goal : Nat) (m : WModel) :
    WitnessedDifference.ExecutableReasoning.checkCountermodel T goal m =
      WitnessedReasoning.Executable.checkCountermodel (translateTheory T) goal
        (translateModel m) := by
  unfold WitnessedDifference.ExecutableReasoning.checkCountermodel
    WitnessedReasoning.Executable.checkCountermodel
  apply decide_eq_of_iff
  constructor
  · intro h
    exact ⟨(valid_translate T).mpr h.1, h.2.1,
      by rw [← h.2.2.1]; rfl, h.2.2.2.1,
      (modelValid_translate T goal m.values).mpr h.2.2.2.2⟩
  · intro h
    exact ⟨(valid_translate T).mp h.1, h.2.1,
      translateTheory_injective h.2.2.1, h.2.2.2.1,
      (modelValid_translate T goal m.values).mp h.2.2.2.2⟩

/-! ## Derivability transport -/

theorem derivable_translate {T : WTheory} {a : Nat}
    (h : WitnessedDifference.WitnessedReasoning.Derivable T.abstract a) :
    WitnessedReasoning.Derivable (translateTheory T).abstract a := by
  induction h with
  | fact a hf =>
    exact WitnessedReasoning.Derivable.fact a hf
  | fire r hr _ ih =>
    obtain ⟨f, hf, rfl⟩ := hr
    apply WitnessedReasoning.Derivable.fire
      (WitnessedReasoning.Rule.mk f.premises f.conclusion)
    · exact ⟨translateRule f, List.mem_map.mpr ⟨f, hf, rfl⟩, rfl⟩
    · intro a ha
      exact ih a ha

theorem derivable_untranslate {T : ATheory} {a : Nat}
    (h : WitnessedReasoning.Derivable T.abstract a) :
    WitnessedDifference.WitnessedReasoning.Derivable
      (untranslateTheory T).abstract a := by
  induction h with
  | fact a hf =>
    exact WitnessedDifference.WitnessedReasoning.Derivable.fact a hf
  | fire r hr _ ih =>
    obtain ⟨f, hf, rfl⟩ := hr
    apply WitnessedDifference.WitnessedReasoning.Derivable.fire
      (WitnessedDifference.WitnessedReasoning.Rule.mk f.premises f.conclusion)
    · exact ⟨untranslateRule f, List.mem_map.mpr ⟨f, hf, rfl⟩, rfl⟩
    · intro a ha
      exact ih a ha

/-- **Derivability equivalence.** A goal is derivable in the WDP theory
if and only if it is derivable in its Aleph translation. -/
theorem derivable_iff (T : WTheory) (goal : Nat) :
    WitnessedDifference.WitnessedReasoning.Derivable T.abstract goal ↔
      WitnessedReasoning.Derivable (translateTheory T).abstract goal :=
  ⟨derivable_translate, fun h => by
    have h' := derivable_untranslate h
    rwa [untranslateTheory_translateTheory] at h'⟩

/-- **Proof soundness across the translation.** If the Aleph checker
accepts the translated proof certificate, the goal is derivable in the
original WDP theory. -/
theorem proof_sound {T : WTheory} {goal : Nat} {p : WProof}
    (h : WitnessedReasoning.Executable.checkProof (translateTheory T) goal
      (translateProof p) = true) :
    WitnessedDifference.WitnessedReasoning.Derivable T.abstract goal :=
  WitnessedDifference.ExecutableReasoning.checkProof_sound
    (proof_agrees T goal p ▸ h)

/-- **Countermodel soundness across the translation.** If the Aleph
checker accepts the translated countermodel, the goal is not derivable
in the original WDP theory. -/
theorem countermodel_sound {T : WTheory} {goal : Nat} {m : WModel}
    (h : WitnessedReasoning.Executable.checkCountermodel
      (translateTheory T) goal (translateModel m) = true) :
    ¬ WitnessedDifference.WitnessedReasoning.Derivable T.abstract goal :=
  WitnessedDifference.ExecutableReasoning.checkCountermodel_sound
    (countermodel_agrees T goal m ▸ h)

end AlephIR.WdpReasoning
