import Init

/-!
# PFP Operads v0.0 Formal Kernel (Lean 4.33.0, Core `Init` Only)

AuthorityEffect: None. GenesisEffect: None.
Terms discipline: results hold strictly on the declared terms (`Terms`, `holds_on`),
with zero external imports, complete proof terms, and standard Lean core foundations only.

## Scope & Contents
1. **Closed Colour Universe (`C_10`) & Typed Operations**:
   Canonical 10-colour closed inductive (`Audit`, `Code`, `Contract`, `Diagram`,
   `Ledger`, `Paper`, `Post`, `Proof`, `Receipt`, `State`), binary polarity
   (`plus` = constructive `O^+`, `minus` = interrogative `O^-`), residual effect
   tags, swarm wings, explicit structural `isIdentity` flag (preventing name
   spoofing), and `OperadOp`.
2. **Genuine Planar Operad Syntax & Composition**:
   `PlanarTree`, decidable `WellTyped` predicate, leaf list `leaves`, partial
   grafting `graftAt`, structural identity normalization `normalize`, checked
   total composition `composeAt`, and genuine structural proofs of:
   - Output preservation, boundary leaf splicing, and type preservation
   - Fail-closed refusal on out-of-bounds slots and colour mismatches
   - Left and right unit laws (on leaves and on `identityTree` under `normalize`)
   - Sequential associativity (`(t ∘_i u) ∘_{i+j} v = t ∘_i (u ∘_j v)`)
   - Parallel associativity (`(t ∘_i u) ∘_{k+|u|-1} v = (t ∘_k v) ∘_i u` for `i < k`)
3. **Polarized Operad `(O^+, O^-)` & Fail-Closed Refusal**:
   Anti-op detectors, subject preservation, finding non-erasure monotonicity,
   and refusal monotonicity across operadic grafting (zero false-pass clearance).
4. **Capability Slice Confinement (`AgentSlice`) & Swarm Wings**:
   Least-privilege closure of `TreeInSlice` and wing confinement under grafting.
5. **Exact Residual Contractivity & Treg Supervision (Zero Floats)**:
   Exact `Int` tree residual additivity (fixing double-counting), contractive
   closure (`ΔΦ ≤ 0`), exact rational `ExactRat` non-positivity and somatic decay,
   and exact cleared-denominator Treg autoimmune supervision (`τ = 2/5`, `N ≥ 3`).
6. **Sovereign Non-Authority Receipts & Terms**:
   `AuthorityEffect.none` preserved across single-op, composed-tree, and Treg
   receipts, with explicit term aggregation (`holds_on`).
7. **Axiom Audit**:
   Explicit `#print axioms` verification for all public theorems.
-/

namespace PfpOperads

/-! ## Section 1: Closed Colour Universe (`C_10`) & Typed Operation Signature -/

/-- Canonical closed 10-colour universe `C_10` reconciled across
    `omega_operad_canon`, `proposal_fidelity_protocol_pfp`, and `008_oeop/atlas/03`. -/
inductive Colour where
  | audit    : Colour
  | code     : Colour
  | contract : Colour
  | diagram  : Colour
  | ledger   : Colour
  | paper    : Colour
  | post     : Colour
  | proof    : Colour
  | receipt  : Colour
  | state    : Colour
  deriving Repr, DecidableEq

/-- Exhaustive canonical list of all 10 colours in `C_10`. -/
def allColours : List Colour :=
  [ .audit, .code, .contract, .diagram, .ledger
  , .paper, .post, .proof, .receipt, .state ]

theorem allColours_length : allColours.length = 10 := rfl

theorem colour_mem_allColours (c : Colour) : c ∈ allColours := by
  cases c <;> simp [allColours]

/-- Binary polarity core: `plus` = constructive (`O^+`), `minus` = interrogative (`O^-`). -/
inductive Polarity where
  | plus  : Polarity
  | minus : Polarity
  deriving Repr, DecidableEq

/-- Canonical 4-valued residual effect classification. -/
inductive ResidualEffect where
  | unknown     : ResidualEffect
  | contractive : ResidualEffect
  | neutral     : ResidualEffect
  | dilative    : ResidualEffect
  deriving Repr, DecidableEq

/-- Four canonical swarm capability wings. -/
inductive SwarmWing where
  | techne        : SwarmWing
  | panepistimion : SwarmWing
  | ooutwire      : SwarmWing
  | thanatos      : SwarmWing
  deriving Repr, DecidableEq

def allSwarmWings : List SwarmWing :=
  [.techne, .panepistimion, .ooutwire, .thanatos]

theorem allSwarmWings_length : allSwarmWings.length = 4 := rfl

theorem swarmWing_mem_all (w : SwarmWing) : w ∈ allSwarmWings := by
  cases w <;> simp [allSwarmWings]

/-- Declared terms (`holds_on`) under which an operation or receipt has force. -/
structure Terms where
  holdsOn : List String
  deriving Repr, DecidableEq

/-- Combine terms across operadic composition. -/
def Terms.combine (a b : Terms) : Terms :=
  { holdsOn := a.holdsOn ++ b.holdsOn }

/-- Typed multi-input operadic operation.
    Identity status is carried by the explicit structural field `isIdentity`,
    never inferred from a string name prefix such as `"id_"`. -/
structure OperadOp where
  id             : Nat
  name           : String
  inputs         : List Colour
  output         : Colour
  polarity       : Polarity
  residualEffect : ResidualEffect
  wing           : SwarmWing
  terms          : Terms
  isIdentity     : Bool
  deriving Repr, DecidableEq

/-- Arity of an operadic operation (derived from its ordered input list). -/
def arity (op : OperadOp) : Nat :=
  op.inputs.length

/-- Structural well-formedness predicate for an `OperadOp`.
    Prevents identity spoofing: any op marked `isIdentity = true` must be unary
    with matching input/output colour, positive polarity, and neutral residual. -/
def OpWellFormed (op : OperadOp) : Prop :=
  op.isIdentity = true →
    op.inputs = [op.output] ∧
    op.polarity = Polarity.plus ∧
    op.residualEffect = ResidualEffect.neutral

/-- Decidable Boolean check for `OpWellFormed`. -/
def opWellFormedBool (op : OperadOp) : Bool :=
  !op.isIdentity ||
    (op.inputs == [op.output] &&
     op.polarity == Polarity.plus &&
     op.residualEffect == ResidualEffect.neutral)

theorem opWellFormedBool_iff (op : OperadOp) :
    opWellFormedBool op = true ↔ OpWellFormed op := by
  unfold opWellFormedBool OpWellFormed
  cases h : op.isIdentity <;> simp [and_assoc]

/-- Canonical structural identity operation for a colour `c`. -/
def identityOp (c : Colour) (w : SwarmWing := SwarmWing.techne) : OperadOp :=
  { id := 0
  , name := "id"
  , inputs := [c]
  , output := c
  , polarity := Polarity.plus
  , residualEffect := ResidualEffect.neutral
  , wing := w
  , terms := { holdsOn := [] }
  , isIdentity := true
  }

theorem identityOp_arity (c : Colour) (w : SwarmWing) :
    arity (identityOp c w) = 1 := rfl

theorem identityOp_output (c : Colour) (w : SwarmWing) :
    (identityOp c w).output = c := rfl

theorem identityOp_wellFormed (c : Colour) (w : SwarmWing) :
    OpWellFormed (identityOp c w) := by
  intro _
  exact ⟨rfl, rfl, rfl⟩

/-- Name-spoofed operation (`name = "id_spoof"`, `isIdentity = false`) is never
    classified as a structural identity. -/
theorem identity_not_spoofed_by_name (op : OperadOp) (h : op.isIdentity = false) :
    op.isIdentity ≠ true := by
  rw [h]
  decide

/-! ## Section 2: Genuine Planar Operad Syntax, Composition & Algebraic Laws -/

/-- Planar operad syntax tree (`leaf c` is an open typed port; `node op children`
    applies `op` to an ordered list of child subtrees). -/
inductive PlanarTree where
  | leaf : Colour → PlanarTree
  | node : OperadOp → List PlanarTree → PlanarTree
  deriving Repr

-- Decidable structural equality on `PlanarTree` and `List PlanarTree`.
mutual
  /-- Decidable Boolean equality on `PlanarTree`. -/
  def planarTreeBeq : PlanarTree → PlanarTree → Bool
    | .leaf c₁, .leaf c₂ => c₁ == c₂
    | .node op₁ cs₁, .node op₂ cs₂ => (op₁ == op₂) && planarTreeListBeq cs₁ cs₂
    | _, _ => false

  def planarTreeListBeq : List PlanarTree → List PlanarTree → Bool
    | [], [] => true
    | t₁ :: ts₁, t₂ :: ts₂ => planarTreeBeq t₁ t₂ && planarTreeListBeq ts₁ ts₂
    | _, _ => false
end

mutual
  theorem planarTreeBeq_eq_true_iff :
      ∀ (t₁ t₂ : PlanarTree), planarTreeBeq t₁ t₂ = true ↔ t₁ = t₂
    | .leaf c₁, .leaf c₂ => by
      simp [planarTreeBeq]
    | .leaf _, .node _ _ => by
      simp [planarTreeBeq]
    | .node _ _, .leaf _ => by
      simp [planarTreeBeq]
    | .node op₁ cs₁, .node op₂ cs₂ => by
      simp [planarTreeBeq, planarTreeListBeq_eq_true_iff cs₁ cs₂]

  theorem planarTreeListBeq_eq_true_iff :
      ∀ (ts₁ ts₂ : List PlanarTree), planarTreeListBeq ts₁ ts₂ = true ↔ ts₁ = ts₂
    | [], [] => by
      simp [planarTreeListBeq]
    | [], _ :: _ => by
      simp [planarTreeListBeq]
    | _ :: _, [] => by
      simp [planarTreeListBeq]
    | t₁ :: ts₁, t₂ :: ts₂ => by
      simp [planarTreeListBeq, planarTreeBeq_eq_true_iff t₁ t₂,
            planarTreeListBeq_eq_true_iff ts₁ ts₂]
end

instance : DecidableEq PlanarTree := fun t₁ t₂ =>
  if h : planarTreeBeq t₁ t₂ = true then
    isTrue ((planarTreeBeq_eq_true_iff t₁ t₂).mp h)
  else
    isFalse (fun heq => h ((planarTreeBeq_eq_true_iff t₁ t₂).mpr heq))

/-- Canonical identity tree for colour `c`. -/
def identityTree (c : Colour) (w : SwarmWing := SwarmWing.techne) : PlanarTree :=
  PlanarTree.node (identityOp c w) [PlanarTree.leaf c]

/-- Output colour of a planar tree. -/
def treeOutput : PlanarTree → Colour
  | .leaf c => c
  | .node op _ => op.output

-- Ordered list of open input leaf colours of a planar tree (left to right).
mutual
  /-- Ordered list of open input leaf colours of a planar tree (left to right). -/
  def leaves : PlanarTree → List Colour
    | .leaf c => [c]
    | .node _ cs => leavesList cs

  def leavesList : List PlanarTree → List Colour
    | [] => []
    | c :: cs => leaves c ++ leavesList cs
end

-- Well-typedness of a planar tree.
mutual
  /-- Well-typedness of a planar tree: every node's children outputs match `op.inputs`
      in order, every node operation satisfies `OpWellFormed`, and all subtrees are
      well-typed. -/
  def WellTyped : PlanarTree → Prop
    | .leaf _ => True
    | .node op cs =>
      OpWellFormed op ∧ cs.map treeOutput = op.inputs ∧ WellTypedList cs

  def WellTypedList : List PlanarTree → Prop
    | [] => True
    | c :: cs => WellTyped c ∧ WellTypedList cs
end

-- Decidable Boolean checker for `WellTyped`.
mutual
  /-- Decidable Boolean checker for `WellTyped`. -/
  def wellTypedBool : PlanarTree → Bool
    | .leaf _ => true
    | .node op cs =>
      opWellFormedBool op && (cs.map treeOutput == op.inputs) && wellTypedListBool cs

  def wellTypedListBool : List PlanarTree → Bool
    | [] => true
    | c :: cs => wellTypedBool c && wellTypedListBool cs
end

mutual
  theorem wellTypedBool_iff : ∀ t : PlanarTree, wellTypedBool t = true ↔ WellTyped t
    | .leaf _ => by simp [wellTypedBool, WellTyped]
    | .node op cs => by
      simp [wellTypedBool, WellTyped, opWellFormedBool_iff, wellTypedListBool_iff cs, and_assoc]

  theorem wellTypedListBool_iff :
      ∀ cs : List PlanarTree, wellTypedListBool cs = true ↔ WellTypedList cs
    | [] => by simp [wellTypedListBool, WellTypedList]
    | c :: cs => by
      simp [wellTypedListBool, WellTypedList, wellTypedBool_iff c, wellTypedListBool_iff cs]
end

theorem identityTree_wellTyped (c : Colour) (w : SwarmWing) :
    WellTyped (identityTree c w) := by
  refine ⟨identityOp_wellFormed c w, rfl, trivial, trivial⟩

-- Partial operadic composition (planar grafting `t ∘_i u`).
mutual
  /-- Partial operadic composition (planar grafting `t ∘_i u`):
      substitutes `u` into the `i`-th open leaf (0-based, left-to-right) of `t`,
      succeeding iff `i < (leaves t).length` and `treeOutput u = (leaves t)[i]`. -/
  def graftAt : PlanarTree → Nat → PlanarTree → Option PlanarTree
    | .leaf c, 0, u =>
      if treeOutput u == c then some u else none
    | .leaf _, _ + 1, _ => none
    | .node op cs, i, u =>
      match graftChildren cs i u with
      | some cs' => some (.node op cs')
      | none => none

  def graftChildren : List PlanarTree → Nat → PlanarTree → Option (List PlanarTree)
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

/-- Direct left unit on open leaves. -/
theorem graftAt_leaf_left (c : Colour) (u : PlanarTree) (h : treeOutput u = c) :
    graftAt (PlanarTree.leaf c) 0 u = some u := by
  simp [graftAt, h]

/-- Grafting preserves the root output colour of the outer tree. -/
theorem graftAt_output :
    ∀ {t : PlanarTree} {i : Nat} {u r : PlanarTree},
      graftAt t i u = some r → treeOutput r = treeOutput t
  | .leaf c, 0, u, r, h => by
    simp only [graftAt] at h
    split at h
    · rename_i heq
      cases h
      simpa [treeOutput] using (beq_iff_eq.mp heq)
    · cases h
  | .leaf _, _ + 1, _, _, h => by
    simp [graftAt] at h
  | .node op cs, i, u, r, h => by
    simp only [graftAt] at h
    cases hcs : graftChildren cs i u with
    | none => simp [hcs] at h
    | some cs' =>
      simp [hcs] at h
      cases h
      rfl

/-- `graftChildren` preserves the list of child output colours. -/
theorem graftChildren_map_output :
    ∀ {cs : List PlanarTree} {i : Nat} {u : PlanarTree} {cs' : List PlanarTree},
      graftChildren cs i u = some cs' → cs'.map treeOutput = cs.map treeOutput
  | [], _, _, _, h => by simp [graftChildren] at h
  | c :: cs, i, u, cs', h => by
    simp only [graftChildren] at h
    split at h
    · cases hc : graftAt c i u with
      | none => simp [hc] at h
      | some c' =>
        simp [hc] at h
        cases h
        simp [graftAt_output hc]
    · cases hcs : graftChildren cs (i - (leaves c).length) u with
      | none => simp [hcs] at h
      | some rest' =>
        simp [hcs] at h
        cases h
        simp [graftChildren_map_output hcs]

-- Type preservation under grafting.
mutual
  /-- Type preservation: grafting a well-typed tree `u` into a well-typed tree `t`
      yields a well-typed tree `r`. -/
  theorem graftAt_wellTyped :
      ∀ {t : PlanarTree} {i : Nat} {u r : PlanarTree},
        WellTyped t → WellTyped u → graftAt t i u = some r → WellTyped r
    | .leaf c, 0, u, r, _, hu, h => by
      simp only [graftAt] at h
      split at h
      · cases h; exact hu
      · cases h
    | .leaf _, _ + 1, _, _, _, _, h => by
      simp [graftAt] at h
    | .node op cs, i, u, r, ⟨hwf, hmap, hwt⟩, hu, h => by
      simp only [graftAt] at h
      cases hcs : graftChildren cs i u with
      | none => simp [hcs] at h
      | some cs' =>
        simp [hcs] at h
        cases h
        refine ⟨hwf, ?_, graftChildren_wellTyped hwt hu hcs⟩
        rw [graftChildren_map_output hcs, hmap]

  theorem graftChildren_wellTyped :
      ∀ {cs : List PlanarTree} {i : Nat} {u : PlanarTree} {cs' : List PlanarTree},
        WellTypedList cs → WellTyped u → graftChildren cs i u = some cs' → WellTypedList cs'
    | [], _, _, _, _, _, h => by simp [graftChildren] at h
    | c :: cs, i, u, cs', ⟨hwc, hwcs⟩, hu, h => by
      simp only [graftChildren] at h
      split at h
      · cases hc : graftAt c i u with
        | none => simp [hc] at h
        | some c' =>
          simp [hc] at h
          cases h
          exact ⟨graftAt_wellTyped hwc hu hc, hwcs⟩
      · cases hcs : graftChildren cs (i - (leaves c).length) u with
        | none => simp [hcs] at h
        | some rest' =>
          simp [hcs] at h
          cases h
          exact ⟨hwc, graftChildren_wellTyped hwcs hu hcs⟩
end

/-- Helper lemma: splicing at an index inside the left list of an append. -/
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

/-- Helper lemma: splicing at an index inside the right list of an append. -/
private theorem splice_append_right {α : Type} (xs ys zs : List α) (i : Nat) (hi : xs.length ≤ i) :
    xs ++ (ys.take (i - xs.length) ++ zs ++ ys.drop (i - xs.length + 1)) =
      (xs ++ ys).take i ++ zs ++ (xs ++ ys).drop (i + 1) := by
  have htake : (xs ++ ys).take i = xs ++ ys.take (i - xs.length) := by
    rw [List.take_append]
    have h1 : xs.take i = xs := List.take_of_length_le hi
    rw [h1]
  have hdrop : (xs ++ ys).drop (i + 1) = ys.drop (i - xs.length + 1) := by
    rw [List.drop_append]
    have h1 : xs.drop (i + 1) = [] := List.drop_eq_nil_of_le (by omega)
    have h2 : i + 1 - xs.length = i - xs.length + 1 := by omega
    simp [h1, h2]
  rw [htake, hdrop]
  simp [List.append_assoc]

-- Boundary & leaf-splicing theorem.
mutual
  /-- Boundary & leaf-splicing theorem:
      whenever `graftAt t i u = some r`, the index `i` is in bounds, `treeOutput u`
      matches the `i`-th leaf colour of `t`, and `leaves r` is `leaves t` with slot `i`
      replaced by `leaves u`. -/
  theorem graftAt_leaves :
      ∀ {t : PlanarTree} {i : Nat} {u r : PlanarTree},
        graftAt t i u = some r →
        ∃ (hi : i < (leaves t).length),
          treeOutput u = (leaves t)[i] ∧
          leaves r = (leaves t).take i ++ leaves u ++ (leaves t).drop (i + 1)
    | .leaf c, 0, u, r, h => by
      simp only [graftAt] at h
      split at h
      · rename_i heq
        cases h
        refine ⟨by simp [leaves], ?_, by simp [leaves]⟩
        simpa [leaves] using (beq_iff_eq.mp heq)
      · cases h
    | .leaf _, _ + 1, _, _, h => by
      simp [graftAt] at h
    | .node op cs, i, u, r, h => by
      simp only [graftAt] at h
      cases hcs : graftChildren cs i u with
      | none => simp [hcs] at h
      | some cs' =>
        simp [hcs] at h
        cases h
        simpa [leaves] using graftChildren_leaves hcs

  theorem graftChildren_leaves :
      ∀ {cs : List PlanarTree} {i : Nat} {u : PlanarTree} {cs' : List PlanarTree},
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
          · simp only [leavesList]
            rw [List.getElem_append_left hi]
            exact hcol
          · simp only [leavesList]
            rw [hsp]
            exact splice_append_left (leaves c) (leavesList cs) (leaves u) i hi
      · rename_i hge
        have hle : (leaves c).length ≤ i := Nat.le_of_not_lt hge
        cases hcs : graftChildren cs (i - (leaves c).length) u with
        | none => simp [hcs] at h
        | some rest' =>
          simp [hcs] at h
          cases h
          obtain ⟨hi, hcol, hsp⟩ := graftChildren_leaves hcs
          refine ⟨by simp [leavesList]; omega, ?_, ?_⟩
          · simp only [leavesList]
            rw [List.getElem_append_right hle]
            exact hcol
          · simp only [leavesList]
            rw [hsp]
            exact splice_append_right (leaves c) (leavesList cs) (leaves u) i hle
end

/-- Exact leaf-count formula after grafting. -/
theorem graftAt_leaves_length {t : PlanarTree} {i : Nat} {u r : PlanarTree}
    (h : graftAt t i u = some r) :
    (leaves r).length = (leaves t).length + (leaves u).length - 1 := by
  obtain ⟨hi, _, hsp⟩ := graftAt_leaves h
  rw [hsp]
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

-- Completeness of `graftAt`.
mutual
  /-- Completeness of `graftAt`: whenever `i < (leaves t).length` and `treeOutput u`
      matches `(leaves t)[i]`, grafting succeeds. -/
  theorem graftAt_some_of_valid :
      ∀ (t : PlanarTree) (i : Nat) (u : PlanarTree) (hi : i < (leaves t).length),
        treeOutput u = (leaves t)[i] →
        ∃ r, graftAt t i u = some r
    | .leaf c, 0, u, _, hcol => by
      simp only [leaves, List.getElem_cons_zero] at hcol
      exact ⟨u, by simp [graftAt, hcol]⟩
    | .leaf _, _ + 1, _, hi, _ => by
      simp [leaves] at hi
    | .node op cs, i, u, hi, hcol => by
      simp only [leaves] at hi hcol
      obtain ⟨cs', hcs⟩ := graftChildren_some_of_valid cs i u hi hcol
      exact ⟨.node op cs', by simp [graftAt, hcs]⟩

  theorem graftChildren_some_of_valid :
      ∀ (cs : List PlanarTree) (i : Nat) (u : PlanarTree) (hi : i < (leavesList cs).length),
        treeOutput u = (leavesList cs)[i] →
        ∃ cs', graftChildren cs i u = some cs'
    | [], _, _, hi, _ => by
      simp [leavesList] at hi
    | c :: cs, i, u, hi, hcol => by
      simp only [leavesList] at hi hcol
      by_cases hlt : i < (leaves c).length
      · rw [List.getElem_append_left hlt] at hcol
        obtain ⟨c', hc⟩ := graftAt_some_of_valid c i u hlt hcol
        exact ⟨c' :: cs, by simp [graftChildren, hlt, hc]⟩
      · have hle : (leaves c).length ≤ i := Nat.le_of_not_lt hlt
        rw [List.getElem_append_right hle] at hcol
        have hi' : i - (leaves c).length < (leavesList cs).length := by
          simp only [List.length_append] at hi; omega
        obtain ⟨rest', hcs⟩ := graftChildren_some_of_valid cs (i - (leaves c).length) u hi' hcol
        exact ⟨c :: rest', by simp [graftChildren, hlt, hcs]⟩
end

/-- Combined type-preservation and boundary theorem for `graftAt`. -/
theorem graftAt_wellTyped_and_boundary
    (t u : PlanarTree) (i : Nat)
    (ht : WellTyped t) (hu : WellTyped u)
    (hi : i < (leaves t).length)
    (hcol : treeOutput u = (leaves t)[i]) :
    ∃ r,
      graftAt t i u = some r ∧
      WellTyped r ∧
      treeOutput r = treeOutput t ∧
      leaves r = (leaves t).take i ++ leaves u ++ (leaves t).drop (i + 1) := by
  obtain ⟨r, hr⟩ := graftAt_some_of_valid t i u hi hcol
  obtain ⟨_, _, hsp⟩ := graftAt_leaves hr
  exact ⟨r, hr, graftAt_wellTyped ht hu hr, graftAt_output hr, hsp⟩

/-- Fail-closed refusal on out-of-bounds graft index. -/
theorem graftAt_none_of_oob (t u : PlanarTree) (i : Nat) (hoob : (leaves t).length ≤ i) :
    graftAt t i u = none := by
  cases h : graftAt t i u with
  | none => rfl
  | some r =>
    obtain ⟨hi, _, _⟩ := graftAt_leaves h
    omega

/-- Fail-closed refusal on colour mismatch at leaf `i`. -/
theorem graftAt_none_of_mismatch (t u : PlanarTree) (i : Nat)
    (hi : i < (leaves t).length) (hmis : treeOutput u ≠ (leaves t)[i]) :
    graftAt t i u = none := by
  cases h : graftAt t i u with
  | none => rfl
  | some r =>
    obtain ⟨_, hcol, _⟩ := graftAt_leaves h
    exact False.elim (hmis hcol)

-- Direct right unit on open leaves.
mutual
  /-- Direct right unit on open leaves: grafting `leaf c` at leaf `i` of colour `c`
      returns `t` identically. -/
  theorem graftAt_leaf_right :
      ∀ (t : PlanarTree) (i : Nat) (hi : i < (leaves t).length),
        graftAt t i (PlanarTree.leaf ((leaves t)[i])) = some t
    | .leaf c, 0, _ => by
      simp [graftAt, leaves, treeOutput]
    | .leaf _, _ + 1, hi => by
      simp [leaves] at hi
    | .node op cs, i, hi => by
      simp only [leaves] at hi ⊢
      rw [graftAt, graftChildren_leaf_right cs i hi]

  theorem graftChildren_leaf_right :
      ∀ (cs : List PlanarTree) (i : Nat) (hi : i < (leavesList cs).length),
        graftChildren cs i (PlanarTree.leaf ((leavesList cs)[i])) = some cs
    | [], _, hi => by
      simp [leavesList] at hi
    | c :: cs, i, hi => by
      simp only [leavesList] at hi ⊢
      by_cases hlt : i < (leaves c).length
      · simp only [graftChildren, hlt, ↓reduceIte]
        rw [List.getElem_append_left hlt]
        rw [graftAt_leaf_right c i hlt]
      · have hle : (leaves c).length ≤ i := Nat.le_of_not_lt hlt
        simp only [graftChildren, hlt, ↓reduceIte]
        rw [List.getElem_append_right hle]
        have hi' : i - (leaves c).length < (leavesList cs).length := by
          simp only [List.length_append] at hi; omega
        rw [graftChildren_leaf_right cs (i - (leaves c).length) hi']
end

-- Sequential associativity of planar tree grafting.
mutual
  /-- Sequential associativity of planar tree grafting:
      if `t ∘_i u = some tu` and `j < (leaves u).length`, then
      `(t ∘_i u) ∘_{i+j} v = (u ∘_j v).bind (t ∘_i ·)`. -/
  theorem graftAt_seq_assoc_bind :
      ∀ (t u v : PlanarTree) (i j : Nat) {tu : PlanarTree},
        graftAt t i u = some tu →
        j < (leaves u).length →
        graftAt tu (i + j) v = (graftAt u j v).bind (graftAt t i)
    | .leaf c, u, v, 0, j, tu, htu, _ => by
      simp only [graftAt] at htu
      split at htu
      · rename_i heq
        cases htu
        have huc : treeOutput u = c := beq_iff_eq.mp heq
        simp only [Nat.zero_add]
        cases huv : graftAt u j v with
        | none => rfl
        | some uv =>
          have huvc : treeOutput uv = c := (graftAt_output huv).trans huc
          simp [Option.bind, graftAt, huvc]
      · cases htu
    | .leaf _, _, _, _ + 1, _, _, htu, _ => by
      simp [graftAt] at htu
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
        | some uv =>
          simp only [Option.bind]

  theorem graftChildren_seq_assoc_bind :
      ∀ (cs : List PlanarTree) (u v : PlanarTree) (i j : Nat) {cs' : List PlanarTree},
        graftChildren cs i u = some cs' →
        j < (leaves u).length →
        graftChildren cs' (i + j) v = (graftAt u j v).bind (graftChildren cs i)
    | [], _, _, _, _, _, hcs, _ => by
      simp [graftChildren] at hcs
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
          | some uv =>
            simp only [Option.bind, hlt, ↓reduceIte]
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
          | some uv =>
            simp only [Option.bind, hge, ↓reduceIte]
end

/-- Sequential associativity (direct equation form):
    if `t ∘_i u = some tu` and `u ∘_j v = some uv`, then
    `(t ∘_i u) ∘_{i+j} v = t ∘_i (u ∘_j v)`. -/
theorem graftAt_seq_assoc
    (t u v tu uv : PlanarTree) (i j : Nat)
    (htu : graftAt t i u = some tu)
    (huv : graftAt u j v = some uv) :
    graftAt tu (i + j) v = graftAt t i uv := by
  obtain ⟨hj, _, _⟩ := graftAt_leaves huv
  have h := graftAt_seq_assoc_bind t u v i j htu hj
  rw [huv] at h
  exact h

-- Parallel associativity of planar tree grafting.
mutual
  /-- Parallel associativity of planar tree grafting:
      for `i < k`, if `t ∘_i u = some tu` and `t ∘_k v = some tv`, then
      `(t ∘_i u) ∘_{k + |u| - 1} v = (t ∘_k v) ∘_i u`
      (valid including nullary `|u| = 0` or `|v| = 0`). -/
  theorem graftAt_par_assoc :
      ∀ (t u v : PlanarTree) (i k : Nat) {tu tv : PlanarTree},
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

  theorem graftChildren_par_assoc :
      ∀ (cs : List PlanarTree) (u v : PlanarTree) (i k : Nat) {csu csv : List PlanarTree},
        i < k →
        graftChildren cs i u = some csu →
        graftChildren cs k v = some csv →
        graftChildren csu (k + (leaves u).length - 1) v = graftChildren csv i u
    | [], _, _, _, _, _, _, _, hcsu, _ => by
      simp [graftChildren] at hcsu
    | c :: rest, u, v, i, k, csu, csv, hik, hcsu, hcsv => by
      simp only [graftChildren] at hcsu hcsv
      by_cases hi : i < (leaves c).length
      · simp only [hi, ↓reduceIte] at hcsu
        cases hcu : graftAt c i u with
        | none => simp [hcu] at hcsu
        | some cu =>
          simp [hcu] at hcsu
          cases hcsu
          have hlenu := graftAt_leaves_length hcu
          by_cases hk : k < (leaves c).length
          · -- Subcase 1: both `i` and `k` fall inside `c`
            simp only [hk, ↓reduceIte] at hcsv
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
          · -- Subcase 2: `i` falls inside `c`, `k` falls inside `rest`
            simp only [hk, ↓reduceIte] at hcsv
            cases hrestv : graftChildren rest (k - (leaves c).length) v with
            | none => simp [hrestv] at hcsv
            | some restv =>
              simp [hrestv] at hcsv
              cases hcsv
              have hnotlt : ¬ (k + (leaves u).length - 1 < (leaves cu).length) := by omega
              have hsub : k + (leaves u).length - 1 - (leaves cu).length = k - (leaves c).length := by omega
              simp only [graftChildren, hnotlt, hi, ↓reduceIte, hsub, hrestv, hcu]
      · -- Subcase 3: both `i` and `k` fall inside `rest`
        have hk : ¬ (k < (leaves c).length) := by omega
        simp only [hi, ↓reduceIte] at hcsu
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

/-! ### Identity Normalization & Operadic Unit Laws -/

-- Structural normalization eliminating unary `isIdentity = true` nodes.
mutual
  /-- Structural normalization: eliminates unary nodes whose operation carries the
      explicit `isIdentity = true` flag. Never inspects string names. -/
  def normalize : PlanarTree → PlanarTree
    | .leaf c => .leaf c
    | .node op cs =>
      match normalizeList cs with
      | [child'] => if op.isIdentity then child' else .node op [child']
      | cs' => .node op cs'

  def normalizeList : List PlanarTree → List PlanarTree
    | [] => []
    | c :: cs => normalize c :: normalizeList cs
end

/-- Left unit law for `identityOp` under structural normalization. -/
theorem normalize_left_unit (c : Colour) (w : SwarmWing) (t : PlanarTree) :
    normalize (PlanarTree.node (identityOp c w) [t]) = normalize t := rfl

/-- Left unit law via `graftAt`: grafting `t` into `identityTree (treeOutput t)`
    normalizes to `normalize t`. -/
theorem normalize_graftAt_left_unit (t : PlanarTree) (w : SwarmWing) :
    (graftAt (identityTree (treeOutput t) w) 0 t).map normalize = some (normalize t) := by
  simp [identityTree, graftAt, graftChildren, leaves, identityOp, normalize, normalizeList]

-- Right unit law via `graftAt` under structural normalization.
mutual
  /-- Right unit law via `graftAt`: grafting `identityTree c` into leaf `i` (of colour `c`)
      of any tree `t` normalizes identically to `normalize t`. -/
  theorem normalize_graftAt_right_unit :
      ∀ (t : PlanarTree) (i : Nat) (w : SwarmWing) (hi : i < (leaves t).length),
        (graftAt t i (identityTree ((leaves t)[i]) w)).map normalize = some (normalize t)
    | .leaf c, 0, w, _ => by
      simp [identityTree, graftAt, leaves, treeOutput, identityOp, normalize, normalizeList]
    | .leaf _, _ + 1, _, hi => by
      simp [leaves] at hi
    | .node op cs, i, w, hi => by
      simp only [leaves] at hi ⊢
      have ih := normalize_graftChildren_right_unit cs i w hi
      cases hcs : graftChildren cs i (identityTree ((leavesList cs)[i]) w) with
      | none => simp [hcs] at ih
      | some cs' =>
        simp only [hcs, Option.map_some, Option.some.injEq] at ih
        simp only [graftAt, hcs, Option.map_some, Option.some.injEq]
        simp only [normalize, ih]

  theorem normalize_graftChildren_right_unit :
      ∀ (cs : List PlanarTree) (i : Nat) (w : SwarmWing) (hi : i < (leavesList cs).length),
        (graftChildren cs i (identityTree ((leavesList cs)[i]) w)).map normalizeList =
          some (normalizeList cs)
    | [], _, _, hi => by
      simp [leavesList] at hi
    | c :: cs, i, w, hi => by
      simp only [leavesList] at hi ⊢
      by_cases hlt : i < (leaves c).length
      · simp only [graftChildren, hlt, ↓reduceIte]
        rw [List.getElem_append_left hlt]
        have ih := normalize_graftAt_right_unit c i w hlt
        cases hc : graftAt c i (identityTree ((leaves c)[i]) w) with
        | none => simp [hc] at ih
        | some c' =>
          simp only [hc, Option.map_some, Option.some.injEq] at ih
          simp [normalizeList, ih]
      · have hle : (leaves c).length ≤ i := Nat.le_of_not_lt hlt
        simp only [graftChildren, hlt, ↓reduceIte]
        rw [List.getElem_append_right hle]
        have hi' : i - (leaves c).length < (leavesList cs).length := by
          simp only [List.length_append] at hi; omega
        have ih := normalize_graftChildren_right_unit cs (i - (leaves c).length) w hi'
        cases hcs : graftChildren cs (i - (leaves c).length)
                      (identityTree ((leavesList cs)[i - (leaves c).length]) w) with
        | none => simp [hcs] at ih
        | some rest' =>
          simp only [hcs, Option.map_some, Option.some.injEq] at ih
          simp [normalizeList, ih]
end

-- Preservation of `WellTyped`, `treeOutput`, and `leaves` under `normalize`.
mutual
  /-- `normalize` preserves `WellTyped`, `treeOutput`, and `leaves` on well-typed trees. -/
  theorem normalize_preserves_wellTyped :
      ∀ {t : PlanarTree},
        WellTyped t →
        WellTyped (normalize t) ∧
        treeOutput (normalize t) = treeOutput t ∧
        leaves (normalize t) = leaves t
    | .leaf c, _ => ⟨trivial, rfl, rfl⟩
    | .node op cs, ⟨hwf, hmap, hwt⟩ => by
      obtain ⟨hwt', hmap', hlv'⟩ := normalizeList_preserves_wellTyped hwt
      cases hcs' : normalizeList cs with
      | nil =>
        simp only [normalize, hcs']
        exact ⟨⟨hwf, by rw [← hcs', hmap', hmap], by rw [← hcs']; exact hwt'⟩,
               rfl,
               by simpa [leaves, hcs'] using hlv'⟩
      | cons c' rest' =>
        cases rest' with
        | nil =>
          simp only [normalize, hcs']
          cases hid : op.isIdentity with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact ⟨⟨hwf, by rw [← hcs', hmap', hmap], by rw [← hcs']; exact hwt'⟩,
                   rfl,
                   by simpa [leaves, hcs'] using hlv'⟩
          | true =>
            simp only [↓reduceIte]
            have ⟨hin, _, _⟩ := hwf hid
            have hwtc' : WellTyped c' := by
              rw [hcs'] at hwt'; exact hwt'.1
            have hout' : treeOutput c' = op.output := by
              have hm : (normalizeList cs).map treeOutput = [op.output] := by
                rw [hmap', hmap, hin]
              rw [hcs'] at hm
              simp only [List.map_cons, List.map_nil, List.cons.injEq] at hm
              exact hm.1
            have hlv'' : leaves c' = leavesList cs := by
              rw [hcs'] at hlv'
              simpa [leavesList] using hlv'
            exact ⟨hwtc', hout', hlv''⟩
        | cons c2' rest2' =>
          simp only [normalize, hcs']
          exact ⟨⟨hwf, by rw [← hcs', hmap', hmap], by rw [← hcs']; exact hwt'⟩,
                 rfl,
                 by simpa [leaves, hcs'] using hlv'⟩

  theorem normalizeList_preserves_wellTyped :
      ∀ {cs : List PlanarTree},
        WellTypedList cs →
        WellTypedList (normalizeList cs) ∧
        (normalizeList cs).map treeOutput = cs.map treeOutput ∧
        leavesList (normalizeList cs) = leavesList cs
    | [], _ => ⟨trivial, rfl, rfl⟩
    | c :: cs, ⟨hwc, hwcs⟩ => by
      obtain ⟨hwc', hout', hlv'⟩ := normalize_preserves_wellTyped hwc
      obtain ⟨hwcs', hmap', hlvs'⟩ := normalizeList_preserves_wellTyped hwcs
      exact ⟨⟨hwc', hwcs'⟩,
             by simp [normalizeList, hout', hmap'],
             by simp [normalizeList, leavesList, hlv', hlvs']⟩
end

-- Idempotence of `normalize`.
mutual
  /-- `normalize` is idempotent on all planar trees (`normalize (normalize t) = normalize t`). -/
  theorem normalize_idempotent :
      ∀ (t : PlanarTree), normalize (normalize t) = normalize t
    | .leaf _ => rfl
    | .node op cs => by
      have ih := normalizeList_idempotent cs
      simp only [normalize]
      cases hcs' : normalizeList cs with
      | nil =>
        simp only [normalize, normalizeList]
      | cons c' rest' =>
        cases rest' with
        | nil =>
          rw [hcs'] at ih
          simp only [normalizeList, List.cons.injEq, and_true] at ih
          cases hid : op.isIdentity with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, normalize, normalizeList, ih, hid]
          | true =>
            simp only [↓reduceIte, ih]
        | cons c2' rest2' =>
          rw [hcs'] at ih
          simp only [normalize, ih]

  theorem normalizeList_idempotent :
      ∀ (cs : List PlanarTree),
        normalizeList (normalizeList cs) = normalizeList cs
    | [] => rfl
    | c :: cs => by
      simp [normalizeList, normalize_idempotent c, normalizeList_idempotent cs]
end

/-! ### Checked Total Composition Returning Typed Refusals -/

/-- Canonical fail-closed refusal codes shared across v0.0 Lean/Python/Rust. -/
inductive RefusalCode where
  | illTypedTree               : RefusalCode
  | outOfBoundsSlot            : RefusalCode
  | colourMismatch             : RefusalCode
  | polarityBlocked            : RefusalCode
  | sliceViolation             : RefusalCode
  | dilativeResidual           : RefusalCode
  | authorityViolation         : RefusalCode
  | protectedGate              : RefusalCode
  | independentCheckerRequired : RefusalCode
  | insufficientSamples        : RefusalCode
  deriving Repr, DecidableEq

/-- Total checked operadic composition returning `Except RefusalCode PlanarTree`. -/
def composeAt (t : PlanarTree) (i : Nat) (u : PlanarTree) : Except RefusalCode PlanarTree :=
  if !wellTypedBool t || !wellTypedBool u then
    Except.error RefusalCode.illTypedTree
  else if h : i < (leaves t).length then
    if treeOutput u == (leaves t)[i] then
      match graftAt t i u with
      | some r => Except.ok r
      | none => Except.error RefusalCode.colourMismatch
    else
      Except.error RefusalCode.colourMismatch
  else
    Except.error RefusalCode.outOfBoundsSlot

theorem composeAt_ok_sound {t u r : PlanarTree} {i : Nat}
    (h : composeAt t i u = Except.ok r) :
    WellTyped t ∧ WellTyped u ∧ graftAt t i u = some r ∧ WellTyped r := by
  unfold composeAt at h
  by_cases hwt : !wellTypedBool t || !wellTypedBool u
  · simp [hwt] at h
  · simp only [hwt, Bool.false_eq_true, ↓reduceIte] at h
    have ht : WellTyped t := (wellTypedBool_iff t).mp (by
      cases ht' : wellTypedBool t <;> simp [ht'] at hwt ⊢)
    have hu : WellTyped u := (wellTypedBool_iff u).mp (by
      cases hu' : wellTypedBool u <;> simp [hu'] at hwt ⊢)
    split at h
    · split at h
      · cases hg : graftAt t i u with
        | none => simp [hg] at h
        | some r' =>
          simp [hg] at h
          cases h
          exact ⟨ht, hu, rfl, graftAt_wellTyped ht hu hg⟩
      · simp at h
    · simp at h

/-! ## Section 3: Polarized Operad `(O^+, O^-)` & Fail-Closed Refusal -/

/-- Outcome of polarized anti-op screening (`cleared` or fail-closed `refused`). -/
inductive GateOutcome where
  | cleared : GateOutcome
  | refused (code : RefusalCode) : GateOutcome
  deriving Repr, DecidableEq

/-- Interrogative anti-op detector (`O^-`) operating on individual nodes.
    Subject-preserving by construction: returns only an optional `RefusalCode`
    and never mutates the subject tree or operation. -/
structure NodeAntiOp where
  detectorId : Nat
  name       : String
  polarity   : Polarity
  checkOp    : OperadOp → Option RefusalCode

/-- Structural well-formedness of an anti-op detector: must have `Polarity.minus`. -/
def NodeAntiOp.isInterrogative (d : NodeAntiOp) : Prop :=
  d.polarity = Polarity.minus

-- Collect all operations occurring as internal nodes of a `PlanarTree`.
mutual
  /-- Collect all operations occurring as internal nodes of a `PlanarTree`. -/
  def treeOps : PlanarTree → List OperadOp
    | .leaf _ => []
    | .node op cs => op :: treeOpsList cs

  def treeOpsList : List PlanarTree → List OperadOp
    | [] => []
    | c :: cs => treeOps c ++ treeOpsList cs
end

-- Grafting membership preservation for `treeOps`.
mutual
  /-- Grafting preserves membership of every existing operation in `t` and inserts
      every operation of `u`. -/
  theorem mem_treeOps_graftAt :
      ∀ {t : PlanarTree} {i : Nat} {u r : PlanarTree} {op : OperadOp},
        graftAt t i u = some r →
        (op ∈ treeOps r ↔ op ∈ treeOps t ∨ op ∈ treeOps u)
    | .leaf c, 0, u, r, op, h => by
      simp only [graftAt] at h
      split at h
      · cases h; simp [treeOps]
      · cases h
    | .leaf _, _ + 1, _, _, _, h => by
      simp [graftAt] at h
    | .node rootOp cs, i, u, r, op, h => by
      simp only [graftAt] at h
      cases hcs : graftChildren cs i u with
      | none => simp [hcs] at h
      | some cs' =>
        simp [hcs] at h
        cases h
        simp only [treeOps, List.mem_cons]
        rw [mem_treeOpsList_graftChildren hcs]
        constructor
        · rintro (rfl | h1 | h2)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr h1)
          · exact Or.inr h2
        · rintro ((rfl | h1) | h2)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2)

  theorem mem_treeOpsList_graftChildren :
      ∀ {cs : List PlanarTree} {i : Nat} {u : PlanarTree} {cs' : List PlanarTree} {op : OperadOp},
        graftChildren cs i u = some cs' →
        (op ∈ treeOpsList cs' ↔ op ∈ treeOpsList cs ∨ op ∈ treeOps u)
    | [], _, _, _, _, h => by simp [graftChildren] at h
    | c :: cs, i, u, cs', op, h => by
      simp only [graftChildren] at h
      split at h
      · cases hc : graftAt c i u with
        | none => simp [hc] at h
        | some c' =>
          simp [hc] at h
          cases h
          simp only [treeOpsList, List.mem_append]
          rw [mem_treeOps_graftAt hc]
          constructor
          · rintro ((h1 | h2) | h3)
            · exact Or.inl (Or.inl h1)
            · exact Or.inr h2
            · exact Or.inl (Or.inr h3)
          · rintro ((h1 | h3) | h2)
            · exact Or.inl (Or.inl h1)
            · exact Or.inr h3
            · exact Or.inl (Or.inr h2)
      · cases hcs : graftChildren cs (i - (leaves c).length) u with
        | none => simp [hcs] at h
        | some rest' =>
          simp [hcs] at h
          cases h
          simp only [treeOpsList, List.mem_append]
          rw [mem_treeOpsList_graftChildren hcs]
          constructor
          · rintro (h1 | h2 | h3)
            · exact Or.inl (Or.inl h1)
            · exact Or.inl (Or.inr h2)
            · exact Or.inr h3
          · rintro ((h1 | h2) | h3)
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr h3)
end

/-- Evaluate a formulary of `O^-` detectors against a single operation, collecting
    all fired refusal findings (non-erasing). -/
def screenOpFindings (detectors : List NodeAntiOp) (op : OperadOp) : List RefusalCode :=
  detectors.filterMap (fun d => d.checkOp op)

/-- Evaluate a formulary of `O^-` detectors across an entire planar tree,
    returning the subject unchanged alongside all findings (Law 1: Subject Preservation). -/
def evaluateAntiOps (detectors : List NodeAntiOp) (t : PlanarTree) :
    PlanarTree × List RefusalCode :=
  (t, (treeOps t).flatMap (screenOpFindings detectors))

/-- Fail-closed gate decision derived from `evaluateAntiOps`:
    `cleared` iff finding list is empty; otherwise `refused` with the first finding. -/
def screenTree (detectors : List NodeAntiOp) (t : PlanarTree) : GateOutcome :=
  match (evaluateAntiOps detectors t).2 with
  | [] => GateOutcome.cleared
  | code :: _ => GateOutcome.refused code

/-- Law 1 (Subject Preservation): `O^-` evaluation returns the exact input tree unchanged. -/
theorem antiOp_subject_preservation (detectors : List NodeAntiOp) (t : PlanarTree) :
    (evaluateAntiOps detectors t).1 = t := rfl

/-- Law 8 (Finding Non-Erasure Monotonicity): appending additional `O^-` detectors
    never erases any earlier finding. -/
theorem antiOp_findings_monotone (d₁ d₂ : List NodeAntiOp) (t : PlanarTree) (c : RefusalCode)
    (h : c ∈ (evaluateAntiOps d₁ t).2) :
    c ∈ (evaluateAntiOps (d₁ ++ d₂) t).2 := by
  simp only [evaluateAntiOps, List.mem_flatMap, screenOpFindings, List.mem_filterMap] at h ⊢
  obtain ⟨op, hop, d, hd, hfire⟩ := h
  exact ⟨op, hop, d, List.mem_append_left d₂ hd, hfire⟩

/-- Zero False-Pass Theorem: if ANY detector `d ∈ detectors` fires on ANY operation
    `op ∈ treeOps t`, then `screenTree detectors t` fails closed (never `cleared`). -/
theorem screenTree_fail_closed
    (detectors : List NodeAntiOp) (t : PlanarTree)
    (op : OperadOp) (d : NodeAntiOp) (code : RefusalCode)
    (hop : op ∈ treeOps t) (hd : d ∈ detectors) (hfire : d.checkOp op = some code) :
    ∃ rcode, screenTree detectors t = GateOutcome.refused rcode := by
  have hmem : code ∈ (evaluateAntiOps detectors t).2 := by
    simp only [evaluateAntiOps, List.mem_flatMap, screenOpFindings, List.mem_filterMap]
    exact ⟨op, hop, d, hd, hfire⟩
  unfold screenTree
  cases hlist : (evaluateAntiOps detectors t).2 with
  | nil =>
    rw [hlist] at hmem
    cases hmem
  | cons first _ =>
    exact ⟨first, rfl⟩

/-- Refusal Monotonicity under Grafting (inner subtree refused -> composite refused):
    if an inner subtree `u` is refused by `detectors`, then grafting `u` into any
    outer tree `t` also fails closed. -/
theorem graftAt_refusal_monotone_inner
    (detectors : List NodeAntiOp) (t u r : PlanarTree) (i : Nat) (code : RefusalCode)
    (hg : graftAt t i u = some r)
    (href : screenTree detectors u = GateOutcome.refused code) :
    ∃ rcode, screenTree detectors r = GateOutcome.refused rcode := by
  unfold screenTree at href
  cases hu : (evaluateAntiOps detectors u).2 with
  | nil => simp [hu] at href
  | cons c rest =>
    have hmem : c ∈ (evaluateAntiOps detectors u).2 := by simp [hu]
    simp only [evaluateAntiOps, List.mem_flatMap, screenOpFindings, List.mem_filterMap] at hmem
    obtain ⟨op, hop, d, hd, hfire⟩ := hmem
    have hopr : op ∈ treeOps r := (mem_treeOps_graftAt hg).mpr (Or.inr hop)
    exact screenTree_fail_closed detectors r op d c hopr hd hfire

/-- Refusal Monotonicity under Grafting (outer tree refused -> composite refused):
    if the outer tree `t` is refused by `detectors`, then grafting any `u` into `t`
    still fails closed. -/
theorem graftAt_refusal_monotone_outer
    (detectors : List NodeAntiOp) (t u r : PlanarTree) (i : Nat) (code : RefusalCode)
    (hg : graftAt t i u = some r)
    (href : screenTree detectors t = GateOutcome.refused code) :
    ∃ rcode, screenTree detectors r = GateOutcome.refused rcode := by
  unfold screenTree at href
  cases ht : (evaluateAntiOps detectors t).2 with
  | nil => simp [ht] at href
  | cons c rest =>
    have hmem : c ∈ (evaluateAntiOps detectors t).2 := by simp [ht]
    simp only [evaluateAntiOps, List.mem_flatMap, screenOpFindings, List.mem_filterMap] at hmem
    obtain ⟨op, hop, d, hd, hfire⟩ := hmem
    have hopr : op ∈ treeOps r := (mem_treeOps_graftAt hg).mpr (Or.inl hop)
    exact screenTree_fail_closed detectors r op d c hopr hd hfire

/-! ## Section 4: Capability Slice Confinement (`AgentSlice`) & Swarm Wings -/

/-- Bounded capability slice confining an agent to declared wings, operation IDs,
    input colours, and output colours. -/
structure AgentSlice where
  agentId        : String
  allowedWings   : List SwarmWing
  licensedOpIds  : List Nat
  allowedInputs  : List Colour
  allowedOutputs : List Colour
  deriving Repr, DecidableEq

/-- An operation lies inside `slice` iff its wing, ID, all input colours, and
    output colour are permitted by `slice`. -/
def OpInSlice (s : AgentSlice) (op : OperadOp) : Prop :=
  op.wing ∈ s.allowedWings ∧
  op.id ∈ s.licensedOpIds ∧
  (∀ c ∈ op.inputs, c ∈ s.allowedInputs) ∧
  op.output ∈ s.allowedOutputs

/-- A planar tree is confined to `slice` iff every internal operation lies in `slice`. -/
def TreeInSlice (s : AgentSlice) (t : PlanarTree) : Prop :=
  ∀ op ∈ treeOps t, OpInSlice s op

/-- Wing-only confinement predicate for a planar tree. -/
def TreeInWings (wings : List SwarmWing) (t : PlanarTree) : Prop :=
  ∀ op ∈ treeOps t, op.wing ∈ wings

/-- Least-Privilege Closure Theorem:
    grafting two trees confined to `s : AgentSlice` produces a tree strictly
    confined to `s`. -/
theorem graftAt_preserves_slice
    (s : AgentSlice) (t u r : PlanarTree) (i : Nat)
    (ht : TreeInSlice s t) (hu : TreeInSlice s u)
    (hg : graftAt t i u = some r) :
    TreeInSlice s r := by
  intro op hop
  cases (mem_treeOps_graftAt hg).mp hop with
  | inl hopt => exact ht op hopt
  | inr hopu => exact hu op hopu

/-- Wing Confinement Closure Theorem:
    grafting two trees confined to `wings` stays strictly inside `wings`. -/
theorem graftAt_preserves_wings
    (wings : List SwarmWing) (t u r : PlanarTree) (i : Nat)
    (ht : TreeInWings wings t) (hu : TreeInWings wings u)
    (hg : graftAt t i u = some r) :
    TreeInWings wings r := by
  intro op hop
  cases (mem_treeOps_graftAt hg).mp hop with
  | inl hopt => exact ht op hopt
  | inr hopu => exact hu op hopu

/-! ## Section 5: Exact Residual Contractivity & Treg Supervision (Zero Floats) -/

/-- Exact rational number (`num / den` with strictly positive denominator `den > 0`).
    Zero floating-point arithmetic anywhere in the kernel. -/
structure ExactRat where
  num    : Int
  den    : Nat
  denPos : 0 < den
  deriving Repr

/-- Exact zero rational (`0 / 1`). -/
def ExactRat.zero : ExactRat :=
  { num := 0, den := 1, denPos := Nat.zero_lt_one }

/-- Exact rational addition without loss of precision. -/
def ExactRat.add (a b : ExactRat) : ExactRat :=
  { num := a.num * (b.den : Int) + b.num * (a.den : Int)
  , den := a.den * b.den
  , denPos := Nat.mul_pos a.denPos b.denPos
  }

/-- Non-positivity (`r ≤ 0`), equivalent to `r.num ≤ 0` since `r.den > 0`. -/
def ExactRat.NonPos (r : ExactRat) : Prop :=
  r.num ≤ 0

/-- Exact rational inequality `a ≤ b` by cross-multiplication (`a.num * b.den ≤ b.num * a.den`). -/
def ExactRat.le (a b : ExactRat) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

/-- Adding two non-positive exact rationals preserves non-positivity (`ΔΦ_1 + ΔΦ_2 ≤ 0`). -/
theorem ExactRat.add_nonpos (a b : ExactRat)
    (ha : a.NonPos) (hb : b.NonPos) :
    (a.add b).NonPos := by
  unfold ExactRat.NonPos ExactRat.add
  dsimp only
  have hbd : (0 : Int) ≤ (b.den : Int) := Int.natCast_nonneg b.den
  have had : (0 : Int) ≤ (a.den : Int) := Int.natCast_nonneg a.den
  have h1 : a.num * (b.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg ha hbd
  have h2 : b.num * (a.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hb had
  omega

/-- Exact rational somatic decay step: `w' = w * (decayNum / decayDen)`. -/
def somaticDecay (w : ExactRat) (decayNum decayDen : Nat) (hDen : 0 < decayDen) : ExactRat :=
  { num := w.num * (decayNum : Int)
  , den := w.den * decayDen
  , denPos := Nat.mul_pos w.denPos hDen
  }

/-- Somatic decay of a non-negative weight with factor `decayNum ≤ decayDen`
    is bounded above by the original weight (`w' ≤ w`). -/
theorem somaticDecay_le_self (w : ExactRat) (decayNum decayDen : Nat)
    (hw : 0 ≤ w.num) (hDen : 0 < decayDen) (hle : decayNum ≤ decayDen) :
    ExactRat.le (somaticDecay w decayNum decayDen hDen) w := by
  unfold ExactRat.le somaticDecay
  have hwd : (0 : Int) ≤ (w.den : Int) := Int.natCast_nonneg w.den
  have hfactor : (decayNum : Int) ≤ (decayDen : Int) := Int.ofNat_le.mpr hle
  have h1 : w.num * (decayNum : Int) ≤ w.num * (decayDen : Int) :=
    Int.mul_le_mul_of_nonneg_left hfactor hw
  have h2 : (w.num * (decayNum : Int)) * (w.den : Int) ≤ (w.num * (decayDen : Int)) * (w.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 hwd
  have hrhs :
      (w.num * (decayDen : Int)) * (w.den : Int) = w.num * ((w.den * decayDen : Nat) : Int) := by
    push_cast
    rw [Int.mul_assoc, Int.mul_comm (decayDen : Int) (w.den : Int)]
  simpa [hrhs] using h2

-- Total exact integer residual delta `ΔΦ` of a `PlanarTree`.
mutual
  /-- Total exact integer residual delta `ΔΦ` of a `PlanarTree`, summing each internal
      node exactly once (eliminating the legacy double-addition defect). -/
  def treeDeltaPhi (delta : OperadOp → Int) : PlanarTree → Int
    | .leaf _ => 0
    | .node op cs => delta op + treeDeltaPhiList delta cs

  def treeDeltaPhiList (delta : OperadOp → Int) : List PlanarTree → Int
    | [] => 0
    | c :: cs => treeDeltaPhi delta c + treeDeltaPhiList delta cs
end

-- Exact residual additivity under grafting.
mutual
  /-- Exact Residual Additivity Theorem:
      grafting `u` into `t` adds the residual deltas of `t` and `u` with zero double-counting. -/
  theorem treeDeltaPhi_graftAt :
      ∀ (delta : OperadOp → Int) {t : PlanarTree} {i : Nat} {u r : PlanarTree},
        graftAt t i u = some r →
        treeDeltaPhi delta r = treeDeltaPhi delta t + treeDeltaPhi delta u
    | delta, .leaf c, 0, u, r, h => by
      simp only [graftAt] at h
      split at h
      · cases h; simp [treeDeltaPhi]
      · cases h
    | _, .leaf _, _ + 1, _, _, h => by
      simp [graftAt] at h
    | delta, .node op cs, i, u, r, h => by
      simp only [graftAt] at h
      cases hcs : graftChildren cs i u with
      | none => simp [hcs] at h
      | some cs' =>
        simp [hcs] at h
        cases h
        have ih := treeDeltaPhiList_graftChildren delta hcs
        simp only [treeDeltaPhi]
        omega

  theorem treeDeltaPhiList_graftChildren :
      ∀ (delta : OperadOp → Int) {cs : List PlanarTree} {i : Nat} {u : PlanarTree} {cs' : List PlanarTree},
        graftChildren cs i u = some cs' →
        treeDeltaPhiList delta cs' = treeDeltaPhiList delta cs + treeDeltaPhi delta u
    | _, [], _, _, _, h => by simp [graftChildren] at h
    | delta, c :: cs, i, u, cs', h => by
      simp only [graftChildren] at h
      split at h
      · cases hc : graftAt c i u with
        | none => simp [hc] at h
        | some c' =>
          simp [hc] at h
          cases h
          have ih := treeDeltaPhi_graftAt delta hc
          simp only [treeDeltaPhiList]
          omega
      · cases hcs : graftChildren cs (i - (leaves c).length) u with
        | none => simp [hcs] at h
        | some rest' =>
          simp [hcs] at h
          cases h
          have ih := treeDeltaPhiList_graftChildren delta hcs
          simp only [treeDeltaPhiList]
          omega
end

/-- Contractive Composition Theorem:
    if `t` and `u` each have non-positive residual change (`ΔΦ ≤ 0`), then their
    grafted composite `r` has non-positive residual change (`ΔΦ_total ≤ 0`). -/
theorem graftAt_preserves_contractive
    (delta : OperadOp → Int) (t u r : PlanarTree) (i : Nat)
    (ht : treeDeltaPhi delta t ≤ 0)
    (hu : treeDeltaPhi delta u ≤ 0)
    (hg : graftAt t i u = some r) :
    treeDeltaPhi delta r ≤ 0 := by
  rw [treeDeltaPhi_graftAt delta hg]
  omega

-- Pointwise contractive operations always yield a contractive tree.
mutual
  /-- Pointwise contractive operations always yield a contractive tree. -/
  theorem treeDeltaPhi_nonpos_of_ops :
      ∀ (delta : OperadOp → Int) (t : PlanarTree),
        (∀ op ∈ treeOps t, delta op ≤ 0) → treeDeltaPhi delta t ≤ 0
    | _, .leaf _, _ => by simp [treeDeltaPhi]
    | delta, .node op cs, h => by
      have hop : delta op ≤ 0 := h op (by simp [treeOps])
      have hcs : treeDeltaPhiList delta cs ≤ 0 :=
        treeDeltaPhiList_nonpos_of_ops delta cs (fun op' hop' => h op' (by simp [treeOps, hop']))
      simp only [treeDeltaPhi]
      omega

  theorem treeDeltaPhiList_nonpos_of_ops :
      ∀ (delta : OperadOp → Int) (cs : List PlanarTree),
        (∀ op ∈ treeOpsList cs, delta op ≤ 0) → treeDeltaPhiList delta cs ≤ 0
    | _, [], _ => by simp [treeDeltaPhiList]
    | delta, c :: cs, h => by
      have hc : treeDeltaPhi delta c ≤ 0 :=
        treeDeltaPhi_nonpos_of_ops delta c (fun op hop => h op (by simp [treeOpsList, hop]))
      have hcs : treeDeltaPhiList delta cs ≤ 0 :=
        treeDeltaPhiList_nonpos_of_ops delta cs (fun op hop => h op (by simp [treeOpsList, hop]))
      simp only [treeDeltaPhiList]
      omega
end

/-! ### Treg Autoimmune Supervision (`τ = 2/5`, Sample Floor `N ≥ 3`) -/

/-- Authority level of a detector under Treg supervision. -/
inductive TregAuthorityLevel where
  | blockingGate   : TregAuthorityLevel
  | diagnosticOnly : TregAuthorityLevel
  deriving Repr, DecidableEq

/-- Canonical Treg parameters (cleared-denominator exact arithmetic for `τ = 2/5`, `N ≥ 3`). -/
def tregTauNum : Nat := 2
def tregTauDen : Nat := 5
def tregMinSuppressions : Nat := 3

/-- Exact cleared-denominator Treg supervisor rule:
    downgrades a non-protected learned detector to `diagnosticOnly` iff
    `totalSuppressed ≥ 3` and strictly `5 * falsePositives > 2 * totalSuppressed`
    (equivalently `falsePositives / totalSuppressed > 2 / 5`). -/
def tregSupervise
    (protectedGate : Bool)
    (learnedDetector : Bool)
    (falsePositives : Nat)
    (totalSuppressed : Nat)
    (current : TregAuthorityLevel) : TregAuthorityLevel :=
  if protectedGate then
    current
  else if learnedDetector &&
          decide (tregMinSuppressions ≤ totalSuppressed) &&
          decide (tregTauDen * falsePositives > tregTauNum * totalSuppressed) then
    TregAuthorityLevel.diagnosticOnly
  else
    current

/-- Treg Tolerance Downgrade Theorem:
    whenever a non-protected learned detector has `totalSuppressed ≥ 3` and
    `5 * falsePositives > 2 * totalSuppressed`, the supervisor strictly downgrades
    it to `diagnosticOnly` (never `blockingGate`). -/
theorem treg_downgrades_above_threshold
    (fp total : Nat) (current : TregAuthorityLevel)
    (hfloor : 3 ≤ total) (htox : 5 * fp > 2 * total) :
    tregSupervise false true fp total current = TregAuthorityLevel.diagnosticOnly ∧
    tregSupervise false true fp total current ≠ TregAuthorityLevel.blockingGate := by
  have h1 : tregMinSuppressions ≤ total := hfloor
  have h2 : tregTauDen * fp > tregTauNum * total := htox
  simp [tregSupervise, h1, h2]

/-- Treg Sample-Floor Guard Theorem:
    when `totalSuppressed < 3`, the supervisor cannot trigger autoimmune downgrade. -/
theorem treg_sample_floor_guard
    (protectedGate learned : Bool) (fp total : Nat) (current : TregAuthorityLevel)
    (hlt : total < 3) :
    tregSupervise protectedGate learned fp total current = current := by
  have hnot : ¬ (tregMinSuppressions ≤ total) := by
    unfold tregMinSuppressions; omega
  cases protectedGate <;> simp [tregSupervise, hnot]

/-- Treg Strict-Threshold Boundary Theorem:
    when `5 * falsePositives ≤ 2 * totalSuppressed` (including exact `2/5 = 40%`),
    the supervisor does not downgrade. -/
theorem treg_exact_boundary_no_downgrade
    (protectedGate learned : Bool) (fp total : Nat) (current : TregAuthorityLevel)
    (hle : 5 * fp ≤ 2 * total) :
    tregSupervise protectedGate learned fp total current = current := by
  have hnot : ¬ (tregTauDen * fp > tregTauNum * total) := by
    unfold tregTauDen tregTauNum; omega
  cases protectedGate <;> simp [tregSupervise, hnot]

/-- Treg Protected-Gate Immunity Theorem:
    a protected core gate is never downgraded by Treg supervision. -/
theorem treg_protected_gate_immune
    (learned : Bool) (fp total : Nat) (current : TregAuthorityLevel) :
    tregSupervise true learned fp total current = current := rfl

/-- Concrete boundary witnesses verifying exact Treg thresholds (`2/2`, `1/3`, `2/5`, `3/5`, `2/3`). -/
theorem treg_boundary_witnesses :
    tregSupervise false true 2 2 .blockingGate = .blockingGate ∧
    tregSupervise false true 1 3 .blockingGate = .blockingGate ∧
    tregSupervise false true 2 5 .blockingGate = .blockingGate ∧
    tregSupervise false true 3 5 .blockingGate = .diagnosticOnly ∧
    tregSupervise false true 2 3 .blockingGate = .diagnosticOnly := by
  decide

/-! ## Section 6: Sovereign Non-Authority Receipts & Term Aggregation -/

/-- Sovereign authority effect enum: v0.0 operad deliberation and Treg receipts
    carry strictly `AuthorityEffect.none`. -/
inductive AuthorityEffect where
  | none : AuthorityEffect
  deriving Repr, DecidableEq

/-- Canonical string serialization of `AuthorityEffect`. -/
def AuthorityEffect.toString : AuthorityEffect → String
  | .none => "None"

-- Collect all terms (`holds_on`) across every internal operation of a `PlanarTree`.
mutual
  /-- Collect all terms (`holds_on`) across every internal operation of a `PlanarTree`. -/
  def treeTerms : PlanarTree → Terms
    | .leaf _ => { holdsOn := [] }
    | .node op cs => Terms.combine op.terms (treeTermsList cs)

  def treeTermsList : List PlanarTree → Terms
    | [] => { holdsOn := [] }
    | c :: cs => Terms.combine (treeTerms c) (treeTermsList cs)
end

/-- Sovereign deliberation receipt emitted for a single operation or composed tree. -/
structure DeliberationReceipt where
  proposalId      : Nat
  proposer        : String
  reviewer        : String
  verifier        : String
  outputColour    : Colour
  inputLeaves     : List Colour
  gateOutcome     : GateOutcome
  holdsOn         : Terms
  authorityEffect : AuthorityEffect
  deriving Repr, DecidableEq

/-- Emit a sovereign deliberation receipt for a single `OperadOp`. -/
def emitOpReceipt
    (proposalId : Nat) (proposer reviewer verifier : String)
    (op : OperadOp) (outcome : GateOutcome) : DeliberationReceipt :=
  { proposalId := proposalId
  , proposer := proposer
  , reviewer := reviewer
  , verifier := verifier
  , outputColour := op.output
  , inputLeaves := op.inputs
  , gateOutcome := outcome
  , holdsOn := op.terms
  , authorityEffect := AuthorityEffect.none
  }

/-- Emit a sovereign deliberation receipt for an arbitrary composed `PlanarTree`. -/
def emitTreeReceipt
    (proposalId : Nat) (proposer reviewer verifier : String)
    (detectors : List NodeAntiOp) (t : PlanarTree) : DeliberationReceipt :=
  { proposalId := proposalId
  , proposer := proposer
  , reviewer := reviewer
  , verifier := verifier
  , outputColour := treeOutput t
  , inputLeaves := leaves t
  , gateOutcome := screenTree detectors t
  , holdsOn := treeTerms t
  , authorityEffect := AuthorityEffect.none
  }

/-- Sovereign Treg supervision receipt. -/
structure TregReceipt where
  tregId              : Nat
  targetOperation     : String
  falsePositives      : Nat
  totalSuppressed     : Nat
  resultingAuthority  : TregAuthorityLevel
  authorityEffect     : AuthorityEffect
  deriving Repr, DecidableEq

def emitTregReceipt
    (tregId : Nat) (targetOp : String)
    (protectedGate learned : Bool) (fp total : Nat) (current : TregAuthorityLevel) :
    TregReceipt :=
  { tregId := tregId
  , targetOperation := targetOp
  , falsePositives := fp
  , totalSuppressed := total
  , resultingAuthority := tregSupervise protectedGate learned fp total current
  , authorityEffect := AuthorityEffect.none
  }

/-- Single-operation receipts preserve `AuthorityEffect.none`. -/
theorem emitOpReceipt_non_authority
    (id : Nat) (p r v : String) (op : OperadOp) (out : GateOutcome) :
    (emitOpReceipt id p r v op out).authorityEffect = AuthorityEffect.none ∧
    (emitOpReceipt id p r v op out).authorityEffect.toString = "None" :=
  ⟨rfl, rfl⟩

/-- Composed-tree receipts preserve `AuthorityEffect.none` across arbitrary grafting. -/
theorem emitTreeReceipt_non_authority
    (id : Nat) (p r v : String) (ds : List NodeAntiOp) (t : PlanarTree) :
    (emitTreeReceipt id p r v ds t).authorityEffect = AuthorityEffect.none ∧
    (emitTreeReceipt id p r v ds t).authorityEffect.toString = "None" :=
  ⟨rfl, rfl⟩

/-- Composed grafting receipt preserves `AuthorityEffect.none` and root output colour. -/
theorem grafted_tree_receipt_non_authority
    (id : Nat) (p r v : String) (ds : List NodeAntiOp)
    (t u res : PlanarTree) (i : Nat) (hg : graftAt t i u = some res) :
    (emitTreeReceipt id p r v ds res).authorityEffect = AuthorityEffect.none ∧
    (emitTreeReceipt id p r v ds res).outputColour = treeOutput t :=
  ⟨rfl, graftAt_output hg⟩

/-- Treg receipts preserve `AuthorityEffect.none`. -/
theorem emitTregReceipt_non_authority
    (id : Nat) (op : String) (prot lrn : Bool) (fp tot : Nat) (cur : TregAuthorityLevel) :
    (emitTregReceipt id op prot lrn fp tot cur).authorityEffect = AuthorityEffect.none ∧
    (emitTregReceipt id op prot lrn fp tot cur).authorityEffect.toString = "None" :=
  ⟨rfl, rfl⟩

end PfpOperads

/-! ## Section 7: Axiom Audit (`#print axioms`) -/

#print axioms PfpOperads.allColours_length
#print axioms PfpOperads.colour_mem_allColours
#print axioms PfpOperads.allSwarmWings_length
#print axioms PfpOperads.swarmWing_mem_all
#print axioms PfpOperads.opWellFormedBool_iff
#print axioms PfpOperads.identityOp_arity
#print axioms PfpOperads.identityOp_output
#print axioms PfpOperads.identityOp_wellFormed
#print axioms PfpOperads.identity_not_spoofed_by_name
#print axioms PfpOperads.wellTypedBool_iff
#print axioms PfpOperads.identityTree_wellTyped
#print axioms PfpOperads.graftAt_leaf_left
#print axioms PfpOperads.graftAt_leaf_right
#print axioms PfpOperads.graftAt_output
#print axioms PfpOperads.graftAt_wellTyped
#print axioms PfpOperads.graftAt_leaves
#print axioms PfpOperads.graftAt_leaves_length
#print axioms PfpOperads.graftAt_some_of_valid
#print axioms PfpOperads.graftAt_wellTyped_and_boundary
#print axioms PfpOperads.graftAt_none_of_oob
#print axioms PfpOperads.graftAt_none_of_mismatch
#print axioms PfpOperads.graftAt_seq_assoc_bind
#print axioms PfpOperads.graftAt_seq_assoc
#print axioms PfpOperads.graftAt_par_assoc
#print axioms PfpOperads.normalize_left_unit
#print axioms PfpOperads.normalize_graftAt_left_unit
#print axioms PfpOperads.normalize_graftAt_right_unit
#print axioms PfpOperads.normalize_preserves_wellTyped
#print axioms PfpOperads.normalize_idempotent
#print axioms PfpOperads.composeAt_ok_sound
#print axioms PfpOperads.mem_treeOps_graftAt
#print axioms PfpOperads.antiOp_subject_preservation
#print axioms PfpOperads.antiOp_findings_monotone
#print axioms PfpOperads.screenTree_fail_closed
#print axioms PfpOperads.graftAt_refusal_monotone_inner
#print axioms PfpOperads.graftAt_refusal_monotone_outer
#print axioms PfpOperads.graftAt_preserves_slice
#print axioms PfpOperads.graftAt_preserves_wings
#print axioms PfpOperads.ExactRat.add_nonpos
#print axioms PfpOperads.somaticDecay_le_self
#print axioms PfpOperads.treeDeltaPhi_graftAt
#print axioms PfpOperads.graftAt_preserves_contractive
#print axioms PfpOperads.treeDeltaPhi_nonpos_of_ops
#print axioms PfpOperads.treg_downgrades_above_threshold
#print axioms PfpOperads.treg_sample_floor_guard
#print axioms PfpOperads.treg_exact_boundary_no_downgrade
#print axioms PfpOperads.treg_protected_gate_immune
#print axioms PfpOperads.treg_boundary_witnesses
#print axioms PfpOperads.emitOpReceipt_non_authority
#print axioms PfpOperads.emitTreeReceipt_non_authority
#print axioms PfpOperads.grafted_tree_receipt_non_authority
#print axioms PfpOperads.emitTregReceipt_non_authority
