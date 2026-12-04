import Computation.AuthorizationBoundary

namespace ComputationReview.ReportVerdicts

open OmegaCodex.Computation.AuthorizationBoundary.Terminal

def Seen (report : α → ρ) (valid : α → Bool) (label : ρ) (value : Bool) : Prop :=
  ∃ x, report x = label ∧ valid x = value

def SafeAt (yes no : Prop) (v : AuthorizationTerminal) : Prop :=
  (v = .authorized → ¬ no) ∧ (v = .rejected → ¬ yes)

def Sound (report : α → ρ) (valid : α → Bool) (policy : ρ → AuthorizationTerminal) : Prop :=
  AcceptanceSound (fun x => valid x = true) (fun x => policy (report x)) ∧
  RejectionSound (fun x => valid x = true) (fun x => policy (report x))

theorem sound_iff (report : α → ρ) (valid : α → Bool) (policy : ρ → AuthorizationTerminal) :
    Sound report valid policy ↔
      ∀ label, SafeAt (Seen report valid label true) (Seen report valid label false) (policy label) := by
  constructor
  · intro ⟨accept, reject⟩ label
    constructor
    · intro verdict ⟨x, eq, invalid⟩
      have inputVerdict : policy (report x) = .authorized := by simpa only [eq] using verdict
      have good := accept x inputVerdict
      simp [invalid] at good
    · intro verdict ⟨x, eq, good⟩
      have inputVerdict : policy (report x) = .rejected := by simpa only [eq] using verdict
      exact reject x inputVerdict good
  · intro every
    constructor
    · intro x accepts
      cases status : valid x with
      | true => rfl
      | false => exact False.elim ((every (report x)).1 accepts ⟨x, rfl, status⟩)
    · intro x rejects good
      exact (every (report x)).2 rejects ⟨x, rfl, good⟩

theorem mixed_forces_unresolved (report : α → ρ) (valid : α → Bool)
    (policy : ρ → AuthorizationTerminal) (h : Sound report valid policy) (label : ρ)
    (yes : Seen report valid label true) (no : Seen report valid label false) :
    policy label = .unresolved := by
  have localSafety := (sound_iff report valid policy).mp h label
  cases e : policy label with
  | authorized => exact False.elim (localSafety.1 e no)
  | rejected => exact False.elim (localSafety.2 e yes)
  | unresolved => rfl

/-- The supplied flags say whether valid and invalid proposals attain the label. -/
def strongest (yes no : Bool) : AuthorizationTerminal :=
  match yes, no with
  | true, false => .authorized
  | false, true => .rejected
  | _, _ => .unresolved

theorem attained_iff (yes no : Bool) (attained : yes = true ∨ no = true)
    (v : AuthorizationTerminal) :
    SafeAt (yes = true) (no = true) v ↔ v = .unresolved ∨ v = strongest yes no := by
  cases yes <;> cases no <;> cases v <;> simp [SafeAt, strongest] at *

theorem strongest_is_sound (report : α → ρ) (valid : α → Bool) (yes no : ρ → Bool)
    (positive : ∀ r, yes r = true ↔ Seen report valid r true)
    (negative : ∀ r, no r = true ↔ Seen report valid r false) :
    Sound report valid (fun r => strongest (yes r) (no r)) := by
  apply (sound_iff ..).mpr
  intro r
  rw [← positive r, ← negative r]
  cases yes r <;> cases no r <;> simp [SafeAt, strongest]

theorem unseen_allows_any (v : AuthorizationTerminal) : SafeAt False False v := by
  simp [SafeAt]

end ComputationReview.ReportVerdicts
