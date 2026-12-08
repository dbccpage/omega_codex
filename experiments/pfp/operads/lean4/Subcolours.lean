/-
OP-18 — Day-2 subcolour refinement, base erasure functor, and 5-axis lifecycle facets.
Standalone Lean 4.33.0 module (`import Init` only; zero Mathlib, zero sorry, zero custom axioms).

AuthorityEffect: None.
GenesisEffect: None.
-/
import Init

namespace PfpOperads.Subcolours

/-- Closed canonical 10-colour universe `C_10` matching `PfpOperads.Colour`. -/
inductive Colour where
  | audit
  | code
  | contract
  | diagram
  | ledger
  | paper
  | post
  | proof
  | receipt
  | state
  deriving DecidableEq, Repr

/-- Exact 8 settled `Base.sub` subcolours matching `SETTLED_SUBCOLOURS`. -/
inductive SubColour where
  | auditHypeHits
  | auditLayoutFindings
  | auditLintDiff
  | auditSfhFindings
  | auditShadowViolations
  | auditVerdict
  | codePurged
  | ledgerSourceHashes
  deriving DecidableEq, Repr

/-- Validated port colour: either a canonical base `Colour` or a settled `SubColour`. -/
inductive PortColour where
  | base (c : Colour)
  | sub (s : SubColour)
  deriving DecidableEq, Repr

/-- Erasure projection on the 8 settled subcolours: `Base.sub → Base`. -/
def eraseSub : SubColour → Colour
  | .auditHypeHits
  | .auditLayoutFindings
  | .auditLintDiff
  | .auditSfhFindings
  | .auditShadowViolations
  | .auditVerdict => .audit
  | .codePurged => .code
  | .ledgerSourceHashes => .ledger

/-- Erasure projection on ports: `PortColour → Colour`. -/
def erasePort : PortColour → Colour
  | .base c => c
  | .sub s => eraseSub s

/-- Refinement relation: `p` refines base colour `b` iff `erasePort p = b`. -/
def Refines (p : PortColour) (b : Colour) : Prop :=
  erasePort p = b

theorem erase_audit_hype_hits : eraseSub .auditHypeHits = .audit := rfl
theorem erase_audit_layout_findings : eraseSub .auditLayoutFindings = .audit := rfl
theorem erase_audit_lint_diff : eraseSub .auditLintDiff = .audit := rfl
theorem erase_audit_sfh_findings : eraseSub .auditSfhFindings = .audit := rfl
theorem erase_audit_shadow_violations : eraseSub .auditShadowViolations = .audit := rfl
theorem erase_audit_verdict : eraseSub .auditVerdict = .audit := rfl
theorem erase_code_purged : eraseSub .codePurged = .code := rfl
theorem erase_ledger_source_hashes : eraseSub .ledgerSourceHashes = .ledger := rfl

theorem refines_iff_erase (p : PortColour) (b : Colour) :
    Refines p b ↔ erasePort p = b := Iff.rfl

/-- Erasure collapses distinct subcolours of the same base: the `OI5_REFINES` swap falsifier. -/
theorem erase_collapses_swap :
    eraseSub .auditHypeHits = eraseSub .auditVerdict := rfl

/-- The swapped subcolours themselves are distinct, so refinement checks must compare `PortColour`, not `erasePort`. -/
theorem swap_is_distinct :
    SubColour.auditHypeHits ≠ SubColour.auditVerdict :=
  fun h => SubColour.noConfusion h

theorem port_swap_is_distinct :
    PortColour.sub .auditHypeHits ≠ PortColour.sub .auditVerdict := by
  decide

/-! ### Parametric Planar Operations, Trees, Well-Typedness & Associativity -/

structure GenOp (C : Type) where
  opId : String
  inputs : List C
  output : C
  isIdentity : Bool := false
  deriving DecidableEq, Repr

def GenOp.WellFormed {C : Type} (op : GenOp C) : Prop :=
  op.isIdentity = true → op.inputs = [op.output]

inductive GenTree (C : Type) where
  | leaf (c : C)
  | node (op : GenOp C) (children : List (GenTree C))

def mapOp {A B : Type} (f : A → B) (op : GenOp A) : GenOp B :=
  { opId := op.opId
    inputs := op.inputs.map f
    output := f op.output
    isIdentity := op.isIdentity }

mutual
  def mapTree {A B : Type} (f : A → B) : GenTree A → GenTree B
    | .leaf c => .leaf (f c)
    | .node op cs => .node (mapOp f op) (mapTreeList f cs)

  def mapTreeList {A B : Type} (f : A → B) : List (GenTree A) → List (GenTree B)
    | [] => []
    | c :: cs => mapTree f c :: mapTreeList f cs
end

/-- Base planar tree erasure functor from `PortColour`-typed trees to `Colour`-typed trees. -/
abbrev SubOp := GenOp PortColour
abbrev BaseOp := GenOp Colour
abbrev SubPlanarTree := GenTree PortColour
abbrev BasePlanarTree := GenTree Colour

def eraseOp : SubOp → BaseOp := mapOp erasePort
def eraseTree : SubPlanarTree → BasePlanarTree := mapTree erasePort

def treeOutput {C : Type} : GenTree C → C
  | .leaf c => c
  | .node op _ => op.output

mutual
  def leaves {C : Type} : GenTree C → List C
    | .leaf c => [c]
    | .node _ cs => leavesList cs

  def leavesList {C : Type} : List (GenTree C) → List C
    | [] => []
    | c :: cs => leaves c ++ leavesList cs
end

mutual
  def WellTyped {C : Type} : GenTree C → Prop
    | .leaf _ => True
    | .node op cs =>
      GenOp.WellFormed op ∧ cs.map treeOutput = op.inputs ∧ WellTypedList cs

  def WellTypedList {C : Type} : List (GenTree C) → Prop
    | [] => True
    | c :: cs => WellTyped c ∧ WellTypedList cs
end

mutual
  def graftAt {C : Type} [DecidableEq C] : GenTree C → Nat → GenTree C → Option (GenTree C)
    | .leaf c, 0, u => if treeOutput u = c then some u else none
    | .leaf _, _ + 1, _ => none
    | .node op cs, i, u =>
      match graftChildren cs i u with
      | some cs' => some (.node op cs')
      | none => none

  def graftChildren {C : Type} [DecidableEq C] :
      List (GenTree C) → Nat → GenTree C → Option (List (GenTree C))
    | [], _, _ => none
    | c :: cs, i, u =>
      if i < (leaves c).length then
        match graftAt c i u with
        | some c' => some (c' :: cs)
        | none => none
      else
        match graftChildren cs (i - (leaves c).length) u with
        | some cs' => some (c :: cs')
        | none => none
end

private theorem splice_append_left {α : Type} (xs ys zs : List α) (i : Nat) (hi : i < xs.length) :
    (xs.take i ++ zs ++ xs.drop (i + 1)) ++ ys =
      (xs ++ ys).take i ++ zs ++ (xs ++ ys).drop (i + 1) := by
  have htake : (xs ++ ys).take i = xs.take i := by
    rw [List.take_append]
    have : i - xs.length = 0 := by omega
    simp [this]
  have hdrop : (xs ++ ys).drop (i + 1) = xs.drop (i + 1) ++ ys := by
    rw [List.drop_append]
    have : i + 1 - xs.length = 0 := by omega
    simp [this]
  rw [htake, hdrop]
  simp [List.append_assoc]

private theorem splice_append_right {α : Type} (xs ys zs : List α) (i : Nat) (hi : xs.length ≤ i) :
    xs ++ (ys.take (i - xs.length) ++ zs ++ ys.drop (i - xs.length + 1)) =
      (xs ++ ys).take i ++ zs ++ (xs ++ ys).drop (i + 1) := by
  have htake : (xs ++ ys).take i = xs ++ ys.take (i - xs.length) := by
    rw [List.take_append]
    rw [List.take_of_length_le hi]
  have hdrop : (xs ++ ys).drop (i + 1) = ys.drop (i - xs.length + 1) := by
    rw [List.drop_append]
    have h1 : xs.drop (i + 1) = [] := List.drop_eq_nil_of_le (by omega)
    have h2 : i + 1 - xs.length = i - xs.length + 1 := by omega
    simp [h1, h2]
  rw [htake, hdrop]
  simp [List.append_assoc]

mutual
  theorem graftAt_output {C : Type} [DecidableEq C] :
      ∀ {t : GenTree C} {i : Nat} {u r : GenTree C},
        graftAt t i u = some r → treeOutput r = treeOutput t
    | .leaf c, 0, u, r, h => by
      simp only [graftAt] at h
      split at h
      · rename_i heq; cases h; exact heq
      · cases h
    | .leaf _, _ + 1, _, _, h => by simp [graftAt] at h
    | .node op cs, i, u, r, h => by
      simp only [graftAt] at h
      cases hcs : graftChildren cs i u with
      | none => simp [hcs] at h
      | some cs' => simp [hcs] at h; cases h; rfl

  theorem graftAt_leaves {C : Type} [DecidableEq C] :
      ∀ {t : GenTree C} {i : Nat} {u r : GenTree C},
        graftAt t i u = some r →
        ∃ (hi : i < (leaves t).length),
          treeOutput u = (leaves t)[i] ∧
          leaves r = (leaves t).take i ++ leaves u ++ (leaves t).drop (i + 1)
    | .leaf c, 0, u, r, h => by
      simp only [graftAt] at h
      split at h
      · rename_i heq; cases h
        exact ⟨by simp [leaves], heq, by simp [leaves]⟩
      · cases h
    | .leaf _, _ + 1, _, _, h => by simp [graftAt] at h
    | .node op cs, i, u, r, h => by
      simp only [graftAt] at h
      cases hcs : graftChildren cs i u with
      | none => simp [hcs] at h
      | some cs' =>
        simp [hcs] at h
        cases h
        simpa [leaves] using graftChildren_leaves hcs

  theorem graftChildren_leaves {C : Type} [DecidableEq C] :
      ∀ {cs : List (GenTree C)} {i : Nat} {u : GenTree C} {cs' : List (GenTree C)},
        graftChildren cs i u = some cs' →
        ∃ (hi : i < (leavesList cs).length),
          treeOutput u = (leavesList cs)[i] ∧
          leavesList cs' = (leavesList cs).take i ++ leaves u ++ (leavesList cs).drop (i + 1)
    | [], _, _, _, h => by simp [graftChildren] at h
    | c :: cs, i, u, cs', h => by
      simp only [graftChildren] at h
      split at h
      · rename_i hlt
        cases hc : graftAt c i u with
        | none => simp [hc] at h
        | some c' =>
          simp [hc] at h
          cases h
          obtain ⟨hi, hcol, hsp⟩ := graftAt_leaves hc
          refine ⟨by simp [leavesList]; omega, ?_, ?_⟩
          · simp only [leavesList]; rw [List.getElem_append_left hi]; exact hcol
          · simp only [leavesList]; rw [hsp]; exact splice_append_left (leaves c) (leavesList cs) (leaves u) i hi
      · rename_i hge
        have hle : (leaves c).length ≤ i := Nat.le_of_not_lt hge
        cases hcs : graftChildren cs (i - (leaves c).length) u with
        | none => simp [hcs] at h
        | some rest' =>
          simp [hcs] at h
          cases h
          obtain ⟨hi, hcol, hsp⟩ := graftChildren_leaves hcs
          refine ⟨by simp [leavesList]; omega, ?_, ?_⟩
          · simp only [leavesList]; rw [List.getElem_append_right hle]; exact hcol
          · simp only [leavesList]; rw [hsp]; exact splice_append_right (leaves c) (leavesList cs) (leaves u) i hle
end

theorem graftAt_leaves_length {C : Type} [DecidableEq C] {t : GenTree C} {i : Nat} {u r : GenTree C}
    (h : graftAt t i u = some r) :
    (leaves r).length = (leaves t).length + (leaves u).length - 1 := by
  obtain ⟨hi, _, hsp⟩ := graftAt_leaves h
  rw [hsp]
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

mutual
  theorem graftAt_seq_assoc_bind {C : Type} [DecidableEq C] :
      ∀ (t u v : GenTree C) (i j : Nat) {tu : GenTree C},
        graftAt t i u = some tu →
        j < (leaves u).length →
        graftAt tu (i + j) v = (graftAt u j v).bind (graftAt t i)
    | .leaf c, u, v, 0, j, tu, htu, _ => by
      simp only [graftAt] at htu
      split at htu
      · rename_i heq
        cases htu
        simp only [Nat.zero_add]
        cases huv : graftAt u j v with
        | none => rfl
        | some uv =>
          have huvc : treeOutput uv = c := (graftAt_output huv).trans heq
          simp [Option.bind, graftAt, huvc]
      · cases htu
    | .leaf _, _, _, _ + 1, _, _, htu, _ => by simp [graftAt] at htu
    | .node op cs, u, v, i, j, tu, htu, hj => by
      simp only [graftAt] at htu
      cases hcs : graftChildren cs i u with
      | none => simp [hcs] at htu
      | some cs' =>
        simp [hcs] at htu
        cases htu
        have ih := graftChildren_seq_assoc_bind cs u v i j hcs hj
        simp only [graftAt]
        rw [ih]
        cases huv : graftAt u j v with
        | none => rfl
        | some uv => simp only [Option.bind]

  theorem graftChildren_seq_assoc_bind {C : Type} [DecidableEq C] :
      ∀ (cs : List (GenTree C)) (u v : GenTree C) (i j : Nat) {cs' : List (GenTree C)},
        graftChildren cs i u = some cs' →
        j < (leaves u).length →
        graftChildren cs' (i + j) v = (graftAt u j v).bind (graftChildren cs i)
    | [], _, _, _, _, _, hcs, _ => by simp [graftChildren] at hcs
    | c :: rest, u, v, i, j, cs', hcs, hj => by
      simp only [graftChildren] at hcs
      split at hcs
      · rename_i hlt
        cases hc : graftAt c i u with
        | none => simp [hc] at hcs
        | some c' =>
          simp [hc] at hcs
          cases hcs
          have hlen := graftAt_leaves_length hc
          have hij : i + j < (leaves c').length := by omega
          have ih := graftAt_seq_assoc_bind c u v i j hc hj
          simp only [graftChildren, hij, ↓reduceIte]
          rw [ih]
          cases huv : graftAt u j v with
          | none => rfl
          | some uv => simp only [Option.bind, hlt, ↓reduceIte]
      · rename_i hge
        have hle : (leaves c).length ≤ i := Nat.le_of_not_lt hge
        cases hrest : graftChildren rest (i - (leaves c).length) u with
        | none => simp [hrest] at hcs
        | some rest' =>
          simp [hrest] at hcs
          cases hcs
          have hnotlt : ¬ (i + j < (leaves c).length) := by omega
          have hsub : i + j - (leaves c).length = i - (leaves c).length + j := by omega
          have ih := graftChildren_seq_assoc_bind rest u v (i - (leaves c).length) j hrest hj
          simp only [graftChildren, hnotlt, ↓reduceIte, hsub]
          rw [ih]
          cases huv : graftAt u j v with
          | none => rfl
          | some uv => simp only [Option.bind, hge, ↓reduceIte]
end

theorem subGraftAt_seq_assoc
    (t u v tu uv : SubPlanarTree) (i j : Nat)
    (htu : graftAt t i u = some tu)
    (huv : graftAt u j v = some uv) :
    graftAt tu (i + j) v = graftAt t i uv := by
  obtain ⟨hj, _, _⟩ := graftAt_leaves huv
  have h := graftAt_seq_assoc_bind t u v i j htu hj
  rw [huv] at h
  exact h

mutual
  theorem graftAt_par_assoc {C : Type} [DecidableEq C] :
      ∀ (t u v : GenTree C) (i k : Nat) {tu tv : GenTree C},
        i < k →
        graftAt t i u = some tu →
        graftAt t k v = some tv →
        graftAt tu (k + (leaves u).length - 1) v = graftAt tv i u
    | .leaf c, _, _, i, k, _, _, hik, _, htv => by
      cases k with
      | zero => omega
      | succ k' => simp [graftAt] at htv
    | .node op cs, u, v, i, k, tu, tv, hik, htu, htv => by
      simp only [graftAt] at htu htv
      cases hcsu : graftChildren cs i u with
      | none => simp [hcsu] at htu
      | some csu =>
        simp [hcsu] at htu
        cases htu
        cases hcsv : graftChildren cs k v with
        | none => simp [hcsv] at htv
        | some csv =>
          simp [hcsv] at htv
          cases htv
          have ih := graftChildren_par_assoc cs u v i k hik hcsu hcsv
          simp only [graftAt]
          rw [ih]

  theorem graftChildren_par_assoc {C : Type} [DecidableEq C] :
      ∀ (cs : List (GenTree C)) (u v : GenTree C) (i k : Nat) {csu csv : List (GenTree C)},
        i < k →
        graftChildren cs i u = some csu →
        graftChildren cs k v = some csv →
        graftChildren csu (k + (leaves u).length - 1) v = graftChildren csv i u
    | [], _, _, _, _, _, _, _, hcsu, _ => by simp [graftChildren] at hcsu
    | c :: rest, u, v, i, k, csu, csv, hik, hcsu, hcsv => by
      simp only [graftChildren] at hcsu hcsv
      split at hcsu
      · rename_i hi
        cases hcu : graftAt c i u with
        | none => simp [hcu] at hcsu
        | some cu =>
          simp [hcu] at hcsu
          cases hcsu
          have hlenu := graftAt_leaves_length hcu
          split at hcsv
          · rename_i hk
            cases hcv : graftAt c k v with
            | none => simp [hcv] at hcsv
            | some cv =>
              simp [hcv] at hcsv
              cases hcsv
              have hlenv := graftAt_leaves_length hcv
              have hk' : k + (leaves u).length - 1 < (leaves cu).length := by omega
              have hi' : i < (leaves cv).length := by omega
              have ih := graftAt_par_assoc c u v i k hik hcu hcv
              simp only [graftChildren, hk', hi', ↓reduceIte]
              rw [ih]
          · rename_i hk
            cases hrestv : graftChildren rest (k - (leaves c).length) v with
            | none => simp [hrestv] at hcsv
            | some restv =>
              simp [hrestv] at hcsv
              cases hcsv
              have hnotlt : ¬ (k + (leaves u).length - 1 < (leaves cu).length) := by omega
              have hsub : k + (leaves u).length - 1 - (leaves cu).length = k - (leaves c).length := by omega
              simp only [graftChildren, hnotlt, hi, ↓reduceIte, hsub, hrestv, hcu]
      · rename_i hi
        have hk : ¬ (k < (leaves c).length) := by omega
        simp only [hk, ↓reduceIte] at hcsv
        cases hrestu : graftChildren rest (i - (leaves c).length) u with
        | none => simp [hrestu] at hcsu
        | some restu =>
          simp [hrestu] at hcsu
          cases hcsu
          cases hrestv : graftChildren rest (k - (leaves c).length) v with
          | none => simp [hrestv] at hcsv
          | some restv =>
            simp [hrestv] at hcsv
            cases hcsv
            have hnotlt : ¬ (k + (leaves u).length - 1 < (leaves c).length) := by omega
            have hik' : i - (leaves c).length < k - (leaves c).length := by omega
            have hsub :
                k + (leaves u).length - 1 - (leaves c).length =
                (k - (leaves c).length) + (leaves u).length - 1 := by omega
            have ih := graftChildren_par_assoc rest u v
              (i - (leaves c).length) (k - (leaves c).length) hik' hrestu hrestv
            simp only [graftChildren, hnotlt, hi, ↓reduceIte, hsub]
            rw [ih]
end

theorem subGraftAt_par_assoc
    (t u v tu tv : SubPlanarTree) (i k : Nat)
    (hik : i < k)
    (htu : graftAt t i u = some tu)
    (htv : graftAt t k v = some tv) :
    graftAt tu (k + (leaves u).length - 1) v = graftAt tv i u :=
  graftAt_par_assoc t u v i k hik htu htv

/-! ### Erasure Functor Preservation (`WellTyped`, Boundary, `graftAt`, Associativity) -/

theorem mapTree_output {A B : Type} (f : A → B) :
    ∀ t : GenTree A, treeOutput (mapTree f t) = f (treeOutput t)
  | .leaf _ => rfl
  | .node _ _ => rfl

theorem mapTreeList_output {A B : Type} (f : A → B) :
    ∀ cs : List (GenTree A), (mapTreeList f cs).map treeOutput = (cs.map treeOutput).map f
  | [] => rfl
  | c :: cs => by
    simp [mapTreeList, mapTree_output f c, mapTreeList_output f cs]

theorem mapOp_wellFormed {A B : Type} (f : A → B) {op : GenOp A}
    (hwf : GenOp.WellFormed op) : GenOp.WellFormed (mapOp f op) := by
  intro hid
  have hop : op.inputs = [op.output] := hwf hid
  simp [mapOp, hop]

mutual
  theorem mapTree_leaves {A B : Type} (f : A → B) :
      ∀ t : GenTree A, leaves (mapTree f t) = (leaves t).map f
    | .leaf _ => rfl
    | .node _ cs => mapTreeList_leaves f cs

  theorem mapTreeList_leaves {A B : Type} (f : A → B) :
      ∀ cs : List (GenTree A), leavesList (mapTreeList f cs) = (leavesList cs).map f
    | [] => rfl
    | c :: cs => by
      simp [mapTreeList, leavesList, mapTree_leaves f c, mapTreeList_leaves f cs, List.map_append]
end

mutual
  theorem mapTree_preserves_wellTyped {A B : Type} (f : A → B) :
      ∀ {t : GenTree A}, WellTyped t → WellTyped (mapTree f t)
    | .leaf _, ht => ht
    | .node op cs, ⟨hwf, hmap, hcs⟩ => by
      refine ⟨mapOp_wellFormed f hwf, ?_, mapTreeList_preserves_wellTyped f hcs⟩
      rw [mapTreeList_output f cs, hmap]
      rfl

  theorem mapTreeList_preserves_wellTyped {A B : Type} (f : A → B) :
      ∀ {cs : List (GenTree A)}, WellTypedList cs → WellTypedList (mapTreeList f cs)
    | [], h => h
    | _ :: _, ⟨hc, hcs⟩ => ⟨mapTree_preserves_wellTyped f hc, mapTreeList_preserves_wellTyped f hcs⟩
end

theorem eraseTree_output (t : SubPlanarTree) :
    treeOutput (eraseTree t) = erasePort (treeOutput t) :=
  mapTree_output erasePort t

theorem eraseTree_leaves (t : SubPlanarTree) :
    leaves (eraseTree t) = (leaves t).map erasePort :=
  mapTree_leaves erasePort t

/-- Erasure preserves `WellTyped`: every well-typed subcolour tree erases to a well-typed base tree. -/
theorem eraseTree_preserves_wellTyped {t : SubPlanarTree} (ht : WellTyped t) :
    WellTyped (eraseTree t) :=
  mapTree_preserves_wellTyped erasePort ht

mutual
  theorem mapTree_preserves_graftAt {A B : Type} [DecidableEq A] [DecidableEq B] (f : A → B) :
      ∀ {t : GenTree A} {i : Nat} {u r : GenTree A},
        graftAt t i u = some r →
        graftAt (mapTree f t) i (mapTree f u) = some (mapTree f r)
    | .leaf c, 0, u, r, h => by
      simp only [graftAt] at h
      split at h
      · rename_i heq
        cases h
        have hEq : treeOutput (mapTree f u) = f c := by
          rw [mapTree_output, heq]
        simp [mapTree, graftAt, hEq]
      · cases h
    | .leaf _, _ + 1, _, _, h => by simp [graftAt] at h
    | .node op cs, i, u, r, h => by
      simp only [graftAt] at h
      cases hcs : graftChildren cs i u with
      | none => simp [hcs] at h
      | some cs' =>
        simp [hcs] at h
        cases h
        have ih := mapTreeList_preserves_graftChildren f hcs
        simp [mapTree, graftAt, ih]

  theorem mapTreeList_preserves_graftChildren {A B : Type} [DecidableEq A] [DecidableEq B] (f : A → B) :
      ∀ {cs : List (GenTree A)} {i : Nat} {u : GenTree A} {cs' : List (GenTree A)},
        graftChildren cs i u = some cs' →
        graftChildren (mapTreeList f cs) i (mapTree f u) = some (mapTreeList f cs')
    | [], _, _, _, h => by simp [graftChildren] at h
    | c :: cs, i, u, cs', h => by
      simp only [graftChildren] at h
      split at h
      · rename_i hlt
        cases hc : graftAt c i u with
        | none => simp [hc] at h
        | some c' =>
          simp [hc] at h
          cases h
          have hlt' : i < (leaves (mapTree f c)).length := by
            rw [mapTree_leaves]; simp; exact hlt
          have ih := mapTree_preserves_graftAt f hc
          simp [mapTreeList, graftChildren, hlt', ih]
      · rename_i hge
        have hle : (leaves c).length ≤ i := Nat.le_of_not_lt hge
        cases hrest : graftChildren cs (i - (leaves c).length) u with
        | none => simp [hrest] at h
        | some rest' =>
          simp [hrest] at h
          cases h
          have hge' : ¬ (i < (leaves (mapTree f c)).length) := by
            rw [mapTree_leaves]; simp; omega
          have hsub : i - (leaves (mapTree f c)).length = i - (leaves c).length := by
            rw [mapTree_leaves]; simp
          have ih := mapTreeList_preserves_graftChildren f hrest
          simp [mapTreeList, graftChildren, hge', hsub, ih]
end

/-- Erasure preserves planar tree grafting: `(t ∘_i u)` erases to `eraseTree t ∘_i eraseTree u`. -/
theorem eraseTree_preserves_graftAt {t u r : SubPlanarTree} {i : Nat}
    (h : graftAt t i u = some r) :
    graftAt (eraseTree t) i (eraseTree u) = some (eraseTree r) :=
  mapTree_preserves_graftAt erasePort h

/-- Erasure preserves sequential associativity on refined planar trees. -/
theorem eraseTree_preserves_seq_assoc
    (t u v tu uv : SubPlanarTree) (i j : Nat)
    (htu : graftAt t i u = some tu)
    (huv : graftAt u j v = some uv) :
    graftAt (eraseTree tu) (i + j) (eraseTree v) =
      graftAt (eraseTree t) i (eraseTree uv) := by
  have h1 := eraseTree_preserves_graftAt htu
  have h2 := eraseTree_preserves_graftAt huv
  obtain ⟨hj, _, _⟩ := graftAt_leaves h2
  have hseq := graftAt_seq_assoc_bind (eraseTree t) (eraseTree u) (eraseTree v) i j h1 hj
  rw [h2] at hseq
  exact hseq

/-- Erasure preserves parallel associativity on refined planar trees. -/
theorem eraseTree_preserves_par_assoc
    (t u v tu tv : SubPlanarTree) (i k : Nat)
    (hik : i < k)
    (htu : graftAt t i u = some tu)
    (htv : graftAt t k v = some tv) :
    graftAt (eraseTree tu) (k + (leaves (eraseTree u)).length - 1) (eraseTree v) =
      graftAt (eraseTree tv) i (eraseTree u) := by
  have h1 := eraseTree_preserves_graftAt htu
  have h2 := eraseTree_preserves_graftAt htv
  exact graftAt_par_assoc (eraseTree t) (eraseTree u) (eraseTree v) i k hik h1 h2

/-! ### Five-Axis Lifecycle Facets (`Terms` Terminology per `AGENTS.md`) -/

inductive FacetAxis where
  | declaration
  | schemaBinding
  | executorBinding
  | validation
  | terms
  deriving DecidableEq, Repr

def allFacetAxes : List FacetAxis :=
  [.declaration, .schemaBinding, .executorBinding, .validation, .terms]

theorem allFacetAxes_length : allFacetAxes.length = 5 := rfl
theorem allFacetAxes_nodup : allFacetAxes.Nodup := by decide

inductive DeclarationFacet where
  | declared | abstract | synthesized
  deriving DecidableEq, Repr

inductive SchemaBindingFacet where
  | unbound | bound | anySchema
  deriving DecidableEq, Repr

inductive ExecutorBindingFacet where
  | unbound | bound | externalService
  deriving DecidableEq, Repr

inductive ValidationFacet where
  | unchecked | validated | failed
  deriving DecidableEq, Repr

inductive TermsFacet where
  | unheld | held | retired
  deriving DecidableEq, Repr

structure LifecycleFacets where
  declaration : DeclarationFacet
  schemaBinding : SchemaBindingFacet
  executorBinding : ExecutorBindingFacet
  validation : ValidationFacet
  terms : TermsFacet
  deriving DecidableEq, Repr

def LifecycleFacets.isExecutable (lf : LifecycleFacets) : Prop :=
  lf.declaration = .declared ∧
  lf.schemaBinding = .bound ∧
  lf.executorBinding = .bound ∧
  lf.validation = .validated ∧
  lf.terms = .held

theorem executable_requires_held_terms {lf : LifecycleFacets}
    (hex : lf.isExecutable) : lf.terms = .held :=
  hex.2.2.2.2

/-! ### Complete `#print axioms` Audit for Every Public Theorem -/

#print axioms erase_audit_hype_hits
#print axioms erase_audit_layout_findings
#print axioms erase_audit_lint_diff
#print axioms erase_audit_sfh_findings
#print axioms erase_audit_shadow_violations
#print axioms erase_audit_verdict
#print axioms erase_code_purged
#print axioms erase_ledger_source_hashes
#print axioms refines_iff_erase
#print axioms erase_collapses_swap
#print axioms swap_is_distinct
#print axioms port_swap_is_distinct
#print axioms graftAt_output
#print axioms graftAt_leaves
#print axioms graftChildren_leaves
#print axioms graftAt_leaves_length
#print axioms graftAt_seq_assoc_bind
#print axioms graftChildren_seq_assoc_bind
#print axioms subGraftAt_seq_assoc
#print axioms graftAt_par_assoc
#print axioms graftChildren_par_assoc
#print axioms subGraftAt_par_assoc
#print axioms mapTree_output
#print axioms mapTreeList_output
#print axioms mapOp_wellFormed
#print axioms mapTree_leaves
#print axioms mapTreeList_leaves
#print axioms mapTree_preserves_wellTyped
#print axioms mapTreeList_preserves_wellTyped
#print axioms eraseTree_output
#print axioms eraseTree_leaves
#print axioms eraseTree_preserves_wellTyped
#print axioms mapTree_preserves_graftAt
#print axioms mapTreeList_preserves_graftChildren
#print axioms eraseTree_preserves_graftAt
#print axioms eraseTree_preserves_seq_assoc
#print axioms eraseTree_preserves_par_assoc
#print axioms allFacetAxes_length
#print axioms allFacetAxes_nodup
#print axioms executable_requires_held_terms

end PfpOperads.Subcolours
