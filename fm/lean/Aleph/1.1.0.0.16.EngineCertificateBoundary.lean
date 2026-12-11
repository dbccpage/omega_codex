import Aleph.«1.1.0.0.18.EngineObstructionGate»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/EngineCertificateBoundary.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# Bounded independent certificate checks for DER-15051

The caller supplies the finite table, equality decisions and capacity. These
checks establish a Factor or MinResidue on that table and enforce the capacity;
they do not verify disk provenance, runtime activation or a foreign test count.
The existing DER-15050 source and historical receipts are unchanged.
-/

set_option autoImplicit false

namespace WitnessedDifference.EngineCertificateBoundary

open WitnessedDifference.EngineObstructionGate

/-- The executable adapter's current record cap, a resource policy. -/
def maxRecords : Nat := 4096

/-- Finite, decidable rows contract: unique keys, all hits, no unobserved keys. -/
def RowsValid {n : Nat} {Q A : Type} [DecidableEq Q]
    (q : Fin n → Q) (a : Fin n → A) (rows : List (Q × A)) : Prop :=
  (rows.map Prod.fst).Nodup ∧
  (∀ i : Fin n, lookupRow rows (q i) = some (a i)) ∧
  (∀ p ∈ rows, ∃ i : Fin n, q i = p.1)

instance {n : Nat} {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (q : Fin n → Q) (a : Fin n → A) (rows : List (Q × A)) :
    Decidable (RowsValid q a rows) := by
  unfold RowsValid
  infer_instance

/-- Boolean acceptance includes both input and certificate row resource bounds. -/
def checkFactorRows {n : Nat} {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (cap : Nat) (q : Fin n → Q) (a : Fin n → A) (rows : List (Q × A)) : Bool :=
  decide (n ≤ cap ∧ rows.length ≤ cap ∧ RowsValid q a rows)

theorem rowsValid_to_factor {n : Nat} {Q A : Type} [DecidableEq Q]
    {q : Fin n → Q} {a : Fin n → A} {rows : List (Q × A)}
    (h : RowsValid q a rows) : ∃ F : Factor q a, F.rows = rows := by
  refine ⟨⟨rows, h.1, h.2.1, ?_⟩, rfl⟩
  intro ρ hunseen
  apply (lookupRow_eq_none_iff_not_mem_keys rows ρ).mpr
  intro hm
  obtain ⟨p, hp, heq⟩ := List.mem_map.mp hm
  obtain ⟨i, hi⟩ := h.2.2 p hp
  exact hunseen i (hi.trans heq)

theorem factor_to_rowsValid {n : Nat} {Q A : Type} [DecidableEq Q]
    {q : Fin n → Q} {a : Fin n → A} (F : Factor q a) : RowsValid q a F.rows := by
  refine ⟨F.nodup_keys, F.sound_hit, ?_⟩
  intro p hp
  by_cases h : ∃ i : Fin n, q i = p.1
  · exact h
  · have hunseen : ∀ i : Fin n, q i ≠ p.1 := fun i hi => h ⟨i, hi⟩
    have hn := (lookupRow_eq_none_iff_not_mem_keys F.rows p.1).mp
      (F.only_observed p.1 hunseen)
    exact False.elim (hn (List.mem_map.mpr ⟨p, hp, rfl⟩))

theorem checkFactorRows_iff {n : Nat} {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (cap : Nat) (q : Fin n → Q) (a : Fin n → A) (rows : List (Q × A)) :
    checkFactorRows cap q a rows = true ↔
      n ≤ cap ∧ rows.length ≤ cap ∧ ∃ F : Factor q a, F.rows = rows := by
  simp only [checkFactorRows, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨h.1, h.2.1, rowsValid_to_factor h.2.2⟩
  · rintro ⟨hn, hr, F, rfl⟩
    exact ⟨hn, hr, factor_to_rowsValid F⟩

theorem checkFactorRows_over_capacity {n : Nat} {Q A : Type}
    [DecidableEq Q] [DecidableEq A] (cap : Nat) (q : Fin n → Q) (a : Fin n → A)
    (rows : List (Q × A)) (h : cap < n) : checkFactorRows cap q a rows = false := by
  simp [checkFactorRows, Nat.not_le_of_gt h]

theorem checkFactorRows_certificate_over_capacity {n : Nat} {Q A : Type}
    [DecidableEq Q] [DecidableEq A] (cap : Nat) (q : Fin n → Q) (a : Fin n → A)
    (rows : List (Q × A)) (h : cap < rows.length) :
    checkFactorRows cap q a rows = false := by
  simp [checkFactorRows, Nat.not_le_of_gt h]

/-- The mathematical collision and lexicographic checks, separate from capacity. -/
def ResidueValid {n : Nat} {Q A : Type} (q : Fin n → Q) (a : Fin n → A)
    (i j : Fin n) : Prop :=
  i.val < j.val ∧ q i = q j ∧ a i ≠ a j ∧
  ∀ i' j' : Fin n, i'.val < j'.val → q i' = q j' → a i' ≠ a j' →
    i.val < i'.val ∨ (i.val = i'.val ∧ j.val ≤ j'.val)

instance {n : Nat} {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (q : Fin n → Q) (a : Fin n → A) (i j : Fin n) :
    Decidable (ResidueValid q a i j) := by
  unfold ResidueValid
  infer_instance

def checkMinResidue {n : Nat} {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (cap : Nat) (q : Fin n → Q) (a : Fin n → A) (i j : Fin n) : Bool :=
  decide (n ≤ cap ∧ ResidueValid q a i j)

theorem checkMinResidue_sound {n : Nat} {Q A : Type}
    [DecidableEq Q] [DecidableEq A] (cap : Nat) (q : Fin n → Q) (a : Fin n → A)
    (i j : Fin n) (h : checkMinResidue cap q a i j = true) :
    n ≤ cap ∧ ∃ R : MinResidue q a, R.i = i ∧ R.j = j := by
  have hv : n ≤ cap ∧ ResidueValid q a i j := of_decide_eq_true h
  exact ⟨hv.1, ⟨i, j, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2⟩, rfl, rfl⟩

theorem checkMinResidue_complete {n : Nat} {Q A : Type}
    [DecidableEq Q] [DecidableEq A] (cap : Nat) {q : Fin n → Q} {a : Fin n → A}
    (R : MinResidue q a) (h : n ≤ cap) : checkMinResidue cap q a R.i R.j = true := by
  apply decide_eq_true
  exact ⟨h, R.lt, R.same_report, R.diff_readout, R.lex_min⟩

theorem checkMinResidue_over_capacity {n : Nat} {Q A : Type}
    [DecidableEq Q] [DecidableEq A] (cap : Nat) (q : Fin n → Q) (a : Fin n → A)
    (i j : Fin n) (h : cap < n) : checkMinResidue cap q a i j = false := by
  simp [checkMinResidue, Nat.not_le_of_gt h]

theorem accepted_certificates_exclusive {n : Nat} {Q A : Type}
    [DecidableEq Q] [DecidableEq A] (cap : Nat) (q : Fin n → Q) (a : Fin n → A)
    (rows : List (Q × A)) (i j : Fin n)
    (hf : checkFactorRows cap q a rows = true)
    (hr : checkMinResidue cap q a i j = true) : False := by
  obtain ⟨_, _, F, _⟩ := (checkFactorRows_iff cap q a rows).mp hf
  obtain ⟨_, R, _⟩ := checkMinResidue_sound cap q a i j hr
  exact factor_minResidue_exclusive F R

end WitnessedDifference.EngineCertificateBoundary
