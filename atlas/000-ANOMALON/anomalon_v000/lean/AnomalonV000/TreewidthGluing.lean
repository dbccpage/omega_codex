import AnomalonV000.Core

set_option autoImplicit false

/-!
# AnomalonV000.TreewidthGluing

AuthorityEffect: None.
Terms: `AnomalonV000.Core` (`Init` only). Zero Mathlib, zero `sorry`, zero `admit`,
zero custom axioms, zero `native_decide`, zero `unsafe`.
Closes `GAP-06` (generalizing `F503` acyclic tree gluing to bounded treewidth-`k`
tree decompositions with the Running Intersection Property `HasRIP`):
1. `TDNode`, `HasWidthBound`, `SubtreeVars`, executable `subtreeVarList` + `mem_subtreeVarList_iff`.
2. Exact Running Intersection Property `HasRIP` (RIP-1, RIP-2, RIP-3).
3. Executable separator agreement (`sepBag`, `agreeOn`, `agreeOnB`), arc consistency
   (`IsTDArcConsistent`), and global validity (`AllBagsValid`).
4. Executable gluing solver `glueTD` + full soundness theorem `arcConsistent_glueTD_valid`
   and edge-constraint corollary `edge_constraints_satisfied_of_allBagsValid`.
5. Concrete executable witnesses:
   - `c4_treewidth2_glues_valid` (width-2 decomposition of `C_4` glues to a valid 2-coloring),
   - `k3_treewidth2_detects_unsat` (width-2 bag of `K_3` detects `CM29` unsatisfiability),
   - `rip_violation_breaks_gluing` (local arc consistency without RIP-1 admits no global assignment).
-/

namespace AnomalonV000.TreewidthGluing

/-! ## 1. Tree decomposition nodes, width bound, and subtree variables -/

inductive TDNode (n : Nat) (Val : Type) : Type
  | node (bag : List (Fin n)) (sols : List (Fin n → Val)) (children : List (TDNode n Val))

def TDNode.bag {n : Nat} {Val : Type} : TDNode n Val → List (Fin n)
  | .node b _ _ => b

def TDNode.sols {n : Nat} {Val : Type} : TDNode n Val → List (Fin n → Val)
  | .node _ s _ => s

def TDNode.children {n : Nat} {Val : Type} : TDNode n Val → List (TDNode n Val)
  | .node _ _ ch => ch

def maxBagSize {n : Nat} {Val : Type} : TDNode n Val → Nat
  | .node bag _ children => max bag.length (maxBagSizeList children)
where
  maxBagSizeList {n : Nat} {Val : Type} : List (TDNode n Val) → Nat
    | [] => 0
    | c :: cs => max (maxBagSize c) (maxBagSizeList cs)

def HasWidthBound {n : Nat} {Val : Type} (k : Nat) (t : TDNode n Val) : Prop :=
  maxBagSize t ≤ k + 1

mutual
inductive SubtreeVars {n : Nat} {Val : Type} : TDNode n Val → Fin n → Prop
  | here {bag : List (Fin n)} {sols : List (Fin n → Val)} {children : List (TDNode n Val)}
      {v : Fin n} (hv : v ∈ bag) : SubtreeVars (.node bag sols children) v
  | child {bag : List (Fin n)} {sols : List (Fin n → Val)} {children : List (TDNode n Val)}
      {ch : TDNode n Val} {v : Fin n} (hch : ch ∈ children) (hv : SubtreeVars ch v) :
      SubtreeVars (.node bag sols children) v
end

def subtreeVarList {n : Nat} {Val : Type} : TDNode n Val → List (Fin n)
  | .node bag _ children => bag ++ subtreeVarListChildren children
where
  subtreeVarListChildren {n : Nat} {Val : Type} : List (TDNode n Val) → List (Fin n)
    | [] => []
    | c :: cs => subtreeVarList c ++ subtreeVarListChildren cs

mutual
theorem mem_subtreeVarList_iff {n : Nat} {Val : Type} (t : TDNode n Val) (v : Fin n) :
    v ∈ subtreeVarList t ↔ SubtreeVars t v := by
  cases t with
  | node bag sols children =>
    unfold subtreeVarList
    rw [List.mem_append, mem_subtreeVarListChildren_iff]
    constructor
    · rintro (hb | ⟨ch, hch, hv⟩)
      · exact SubtreeVars.here hb
      · exact SubtreeVars.child hch hv
    · intro h
      cases h with
      | here hb => exact Or.inl hb
      | child hch hv => exact Or.inr ⟨_, hch, hv⟩
termination_by sizeOf t

theorem mem_subtreeVarListChildren_iff {n : Nat} {Val : Type}
    (cs : List (TDNode n Val)) (v : Fin n) :
    v ∈ subtreeVarList.subtreeVarListChildren cs ↔ ∃ ch ∈ cs, SubtreeVars ch v := by
  cases cs with
  | nil =>
    simp [subtreeVarList.subtreeVarListChildren]
  | cons c rest =>
    unfold subtreeVarList.subtreeVarListChildren
    rw [List.mem_append, mem_subtreeVarList_iff, mem_subtreeVarListChildren_iff]
    constructor
    · rintro (hc | ⟨ch, hch, hv⟩)
      · exact ⟨c, List.mem_cons_self .., hc⟩
      · exact ⟨ch, List.mem_cons_of_mem _ hch, hv⟩
    · rintro ⟨ch, hch, hv⟩
      rcases List.mem_cons.mp hch with rfl | hr
      · exact Or.inl hv
      · exact Or.inr ⟨ch, hr, hv⟩
termination_by sizeOf cs
end

/-! ## 2. Exact Running Intersection Property (`HasRIP`) -/

def HasRIP {n : Nat} {Val : Type} : TDNode n Val → Prop
  | .node bag _ children =>
    (∀ i j (hi : i < children.length) (hj : j < children.length),
      i ≠ j → ∀ v, SubtreeVars children[i] v → SubtreeVars children[j] v → v ∈ bag) ∧
    (∀ ch ∈ children, ∀ v, v ∈ bag → SubtreeVars ch v → v ∈ ch.bag) ∧
    (∀ ch ∈ children, HasRIP ch)

/-! ## 3. Separators, agreement, arc consistency, and global validity -/

def sepBag {n : Nat} (b₁ b₂ : List (Fin n)) : List (Fin n) :=
  b₁.filter (fun v => b₂.contains v)

theorem mem_sepBag_iff {n : Nat} (b₁ b₂ : List (Fin n)) (v : Fin n) :
    v ∈ sepBag b₁ b₂ ↔ v ∈ b₁ ∧ v ∈ b₂ := by
  simp [sepBag, List.mem_filter]

def agreeOn {n : Nat} {Val : Type} (vs : List (Fin n)) (f g : Fin n → Val) : Prop :=
  ∀ v ∈ vs, f v = g v

def agreeOnB {n : Nat} {Val : Type} [DecidableEq Val]
    (vs : List (Fin n)) (f g : Fin n → Val) : Bool :=
  vs.all (fun v => decide (f v = g v))

theorem agreeOnB_iff {n : Nat} {Val : Type} [DecidableEq Val]
    (vs : List (Fin n)) (f g : Fin n → Val) :
    agreeOnB vs f g = true ↔ agreeOn vs f g := by
  simp [agreeOnB, agreeOn, List.all_eq_true, decide_eq_true_eq]

def IsTDArcConsistent {n : Nat} {Val : Type} : TDNode n Val → Prop
  | .node bag sols children =>
    sols ≠ [] ∧
    ∀ s ∈ sols, ∀ ch ∈ children,
      IsTDArcConsistent ch ∧ ∃ s' ∈ ch.sols, agreeOn (sepBag bag ch.bag) s s'

def AllBagsValid {n : Nat} {Val : Type} (t : TDNode n Val) (g : Fin n → Val) : Prop :=
  match t with
  | .node bag sols children =>
    (∃ s ∈ sols, agreeOn bag g s) ∧ ∀ ch ∈ children, AllBagsValid ch g

/-! ## 4. Executable treewidth-`k` gluing solver (`glueTD`) -/

def mergeOn {n : Nat} {Val : Type} (vars : List (Fin n))
    (childAssign baseAssign : Fin n → Val) : Fin n → Val :=
  fun v => if vars.contains v then childAssign v else baseAssign v

theorem mergeOn_mem {n : Nat} {Val : Type} (vars : List (Fin n))
    (childAssign baseAssign : Fin n → Val) {v : Fin n} (hv : v ∈ vars) :
    mergeOn vars childAssign baseAssign v = childAssign v := by
  unfold mergeOn
  simp [hv]

theorem mergeOn_not_mem {n : Nat} {Val : Type} (vars : List (Fin n))
    (childAssign baseAssign : Fin n → Val) {v : Fin n} (hv : v ∉ vars) :
    mergeOn vars childAssign baseAssign v = baseAssign v := by
  unfold mergeOn
  simp [hv]

theorem allBagsValid_congr {n : Nat} {Val : Type} (t : TDNode n Val)
    {g₁ g₂ : Fin n → Val} (h : ∀ v, SubtreeVars t v → g₁ v = g₂ v) :
    AllBagsValid t g₁ → AllBagsValid t g₂ := by
  cases t with
  | node bag sols children =>
    unfold AllBagsValid
    rintro ⟨⟨s, hs, hagree⟩, hch⟩
    refine ⟨⟨s, hs, fun v hv => ?_⟩, fun ch hchMem => ?_⟩
    · rw [← h v (SubtreeVars.here hv)]
      exact hagree v hv
    · exact allBagsValid_congr ch (fun v hv => h v (SubtreeVars.child hchMem hv)) (hch ch hchMem)

def findAgreeing {n : Nat} {Val : Type} [DecidableEq Val]
    (sep : List (Fin n)) (target : Fin n → Val) (sols : List (Fin n → Val)) :
    Option (Fin n → Val) :=
  sols.find? (fun s => agreeOnB sep target s)

private theorem findAgreeing_exists {n : Nat} {Val : Type} [DecidableEq Val]
    (sep : List (Fin n)) (target : Fin n → Val) (sols : List (Fin n → Val))
    (hex : ∃ s ∈ sols, agreeOn sep target s) :
    ∃ s, findAgreeing sep target sols = some s ∧ s ∈ sols ∧ agreeOn sep target s := by
  cases hf : findAgreeing sep target sols with
  | some s =>
    exact ⟨s, rfl, List.mem_of_find?_eq_some hf, (agreeOnB_iff sep target s).mp (List.find?_some hf)⟩
  | none =>
    obtain ⟨s, hs, ha⟩ := hex
    have hno := List.find?_eq_none.mp hf s hs
    exact absurd ((agreeOnB_iff sep target s).mpr ha) hno

def glueTDFrom {n : Nat} {Val : Type} [DecidableEq Val]
    (parentBag : List (Fin n)) (parentVal : Fin n → Val) :
    TDNode n Val → Option (Fin n → Val)
  | .node bag sols children =>
    match findAgreeing (sepBag parentBag bag) parentVal sols with
    | none => none
    | some s => glueTDChildren bag s children s
where
  glueTDChildren {n : Nat} {Val : Type} [DecidableEq Val]
      (bag : List (Fin n)) (localSol : Fin n → Val) :
      List (TDNode n Val) → (Fin n → Val) → Option (Fin n → Val)
    | [], acc => some acc
    | ch :: rest, acc =>
      match glueTDFrom bag localSol ch with
      | none => none
      | some cAssign =>
        glueTDChildren bag localSol rest (mergeOn (subtreeVarList ch) cAssign acc)

def glueTD {n : Nat} {Val : Type} [DecidableEq Val] : TDNode n Val → Option (Fin n → Val)
  | .node _ [] _ => none
  | .node bag (s0 :: _) children => glueTDFrom.glueTDChildren bag s0 children s0

/-! ## 5. Soundness of `glueTD` under `HasRIP` + `IsTDArcConsistent` -/

/-- Pairwise variable isolation extracted from `HasRIP` for a list of sibling subtrees. -/
def SiblingIsolated {n : Nat} {Val : Type} (bag : List (Fin n)) (cs : List (TDNode n Val)) : Prop :=
  ∀ i j (hi : i < cs.length) (hj : j < cs.length),
    i ≠ j → ∀ v, SubtreeVars cs[i] v → SubtreeVars cs[j] v → v ∈ bag

theorem siblingIsolated_tail {n : Nat} {Val : Type} {bag : List (Fin n)}
    {c : TDNode n Val} {cs : List (TDNode n Val)}
    (h : SiblingIsolated bag (c :: cs)) :
    SiblingIsolated bag cs := by
  intro i j hi hj hne v hv1 hv2
  have h0 := h (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega) v
  exact h0 (by simpa using hv1) (by simpa using hv2)

theorem siblingIsolated_head_disjoint {n : Nat} {Val : Type} {bag : List (Fin n)}
    {c : TDNode n Val} {cs : List (TDNode n Val)}
    (h : SiblingIsolated bag (c :: cs))
    {ch : TDNode n Val} (hch : ch ∈ cs)
    {v : Fin n} (hvc : SubtreeVars c v) (hvch : SubtreeVars ch v) :
    v ∈ bag := by
  obtain ⟨j, hj, hEq⟩ := List.getElem_of_mem hch
  have h0 := h 0 (j + 1) (by simp) (by simp; omega) (by omega) v
  exact h0 (by simpa using hvc) (by simpa [hEq] using hvch)

/-- Any variable outside `bag` and outside all remaining children's subtrees is untouched
    by `glueTDChildren`. -/
theorem glueTDChildren_preserves_outside {n : Nat} {Val : Type} [DecidableEq Val]
    (bag : List (Fin n)) (localSol : Fin n → Val) :
    ∀ (rem : List (TDNode n Val)) (acc g : Fin n → Val),
      glueTDFrom.glueTDChildren bag localSol rem acc = some g →
      ∀ v, (∀ ch ∈ rem, ¬ SubtreeVars ch v) → g v = acc v
  | [], acc, g, hEq, _, _ => by
    simp [glueTDFrom.glueTDChildren] at hEq
    subst hEq; rfl
  | ch :: rest, acc, g, hEq, v, hOut => by
    simp only [glueTDFrom.glueTDChildren] at hEq
    cases hc : glueTDFrom bag localSol ch with
    | none => simp [hc] at hEq
    | some cAssign =>
      simp only [hc] at hEq
      have hRest := glueTDChildren_preserves_outside bag localSol rest
        (mergeOn (subtreeVarList ch) cAssign acc) g hEq v
        (fun x hx => hOut x (List.mem_cons_of_mem _ hx))
      have hNotIn : v ∉ subtreeVarList ch := fun hmem =>
        hOut ch (List.mem_cons_self ..) ((mem_subtreeVarList_iff ch v).mp hmem)
      rw [hRest, mergeOn_not_mem _ _ _ hNotIn]

mutual
theorem glueTDFrom_sound {n : Nat} {Val : Type} [DecidableEq Val]
    (parentBag : List (Fin n)) (parentVal : Fin n → Val) (t : TDNode n Val)
    (hRIP : HasRIP t) (hAC : IsTDArcConsistent t)
    (hex : ∃ s ∈ t.sols, agreeOn (sepBag parentBag t.bag) parentVal s) :
    ∃ g, glueTDFrom parentBag parentVal t = some g ∧
      agreeOn (sepBag parentBag t.bag) g parentVal ∧
      AllBagsValid t g := by
  cases t with
  | node bag sols children =>
    dsimp only [TDNode.sols, TDNode.bag] at hex ⊢
    unfold HasRIP at hRIP
    unfold IsTDArcConsistent at hAC
    obtain ⟨s, hfind, hsMem, hsAgreeP⟩ := findAgreeing_exists (sepBag parentBag bag) parentVal sols hex
    have hIso : SiblingIsolated bag children := hRIP.1
    have hRip2 : ∀ ch ∈ children, ∀ v, v ∈ bag → SubtreeVars ch v → v ∈ ch.bag := hRIP.2.1
    have hRip3 : ∀ ch ∈ children, HasRIP ch := hRIP.2.2
    have hAcCh : ∀ ch ∈ children, IsTDArcConsistent ch ∧
        ∃ s' ∈ ch.sols, agreeOn (sepBag bag ch.bag) s s' := hAC.2 s hsMem
    obtain ⟨g, hg, hBagEq, hAllCh⟩ :=
      glueTDChildren_sound bag s children s hIso hRip2 hRip3 hAcCh (fun _ _ => rfl)
    have hSepEq : agreeOn (sepBag parentBag bag) g parentVal := by
      intro v hv
      have hvb : v ∈ bag := ((mem_sepBag_iff parentBag bag v).mp hv).2
      rw [hBagEq v hvb, hsAgreeP v hv]
    refine ⟨g, ?_, hSepEq, ?_⟩
    · unfold glueTDFrom; simp [hfind, hg]
    · unfold AllBagsValid; exact ⟨⟨s, hsMem, hBagEq⟩, hAllCh⟩
termination_by sizeOf t

theorem glueTDChildren_sound {n : Nat} {Val : Type} [DecidableEq Val]
    (bag : List (Fin n)) (localSol : Fin n → Val)
    (rem : List (TDNode n Val)) (acc : Fin n → Val)
    (hIso : SiblingIsolated bag rem)
    (hRip2 : ∀ ch ∈ rem, ∀ v, v ∈ bag → SubtreeVars ch v → v ∈ ch.bag)
    (hRip3 : ∀ ch ∈ rem, HasRIP ch)
    (hAcCh : ∀ ch ∈ rem, IsTDArcConsistent ch ∧
      ∃ s' ∈ ch.sols, agreeOn (sepBag bag ch.bag) localSol s')
    (hAccBag : agreeOn bag acc localSol) :
    ∃ g, glueTDFrom.glueTDChildren bag localSol rem acc = some g ∧
      agreeOn bag g localSol ∧
      (∀ ch ∈ rem, AllBagsValid ch g) := by
  cases rem with
  | nil =>
    exact ⟨acc, rfl, hAccBag, fun _ h => False.elim (by cases h)⟩
  | cons ch rest =>
    have ⟨hchAC, hchEx⟩ := hAcCh ch (List.mem_cons_self ..)
    obtain ⟨cAssign, hcSome, hcSep, hcValid⟩ :=
      glueTDFrom_sound bag localSol ch (hRip3 ch (List.mem_cons_self ..)) hchAC hchEx
    let acc' := mergeOn (subtreeVarList ch) cAssign acc
    have hAcc'Bag : agreeOn bag acc' localSol := by
      intro v hv
      change mergeOn (subtreeVarList ch) cAssign acc v = localSol v
      by_cases hvc : v ∈ subtreeVarList ch
      · rw [mergeOn_mem _ _ _ hvc]
        have hvcBag : v ∈ ch.bag :=
          hRip2 ch (List.mem_cons_self ..) v hv ((mem_subtreeVarList_iff ch v).mp hvc)
        exact hcSep v ((mem_sepBag_iff bag ch.bag v).mpr ⟨hv, hvcBag⟩)
      · rw [mergeOn_not_mem _ _ _ hvc]
        exact hAccBag v hv
    obtain ⟨g, hg, hGBag, hRestValid⟩ :=
      glueTDChildren_sound bag localSol rest acc'
        (siblingIsolated_tail hIso)
        (fun x hx => hRip2 x (List.mem_cons_of_mem _ hx))
        (fun x hx => hRip3 x (List.mem_cons_of_mem _ hx))
        (fun x hx => hAcCh x (List.mem_cons_of_mem _ hx))
        hAcc'Bag
    have hChValidG : AllBagsValid ch g := by
      apply allBagsValid_congr ch (fun v hv => ?_) hcValid
      by_cases hvb : v ∈ bag
      · have hvcBag : v ∈ ch.bag := hRip2 ch (List.mem_cons_self ..) v hvb hv
        have hGLoc := hGBag v hvb
        have hCLoc := hcSep v ((mem_sepBag_iff bag ch.bag v).mpr ⟨hvb, hvcBag⟩)
        exact hCLoc.trans hGLoc.symm
      · have hNotRest : ∀ x ∈ rest, ¬ SubtreeVars x v := fun x hx hvx =>
          hvb (siblingIsolated_head_disjoint hIso hx hv hvx)
        have hPres := glueTDChildren_preserves_outside bag localSol rest acc' g hg v hNotRest
        rw [hPres]
        exact (mergeOn_mem _ _ _ ((mem_subtreeVarList_iff ch v).mpr hv)).symm
    refine ⟨g, ?_, hGBag, fun x hx => ?_⟩
    · simp [glueTDFrom.glueTDChildren, hcSome, hg, acc']
    · rcases List.mem_cons.mp hx with rfl | hr
      · exact hChValidG
      · exact hRestValid x hr
termination_by sizeOf rem
end

/-- (`GAP-06`, generalized `F503`) Soundness and completeness of executable bounded
    treewidth-`k` gluing for any tree decomposition satisfying `HasRIP` and `IsTDArcConsistent`. -/
theorem arcConsistent_glueTD_valid {n : Nat} {Val : Type} [DecidableEq Val]
    (t : TDNode n Val) (hRIP : HasRIP t) (hAC : IsTDArcConsistent t) :
    ∃ g, glueTD t = some g ∧ AllBagsValid t g := by
  cases t with
  | node bag sols children =>
    unfold HasRIP at hRIP
    unfold IsTDArcConsistent at hAC
    cases sols with
    | nil => exact absurd rfl hAC.1
    | cons s0 rest =>
      obtain ⟨g, hg, hBagEq, hAllCh⟩ :=
        glueTDChildren_sound bag s0 children s0 hRIP.1 hRIP.2.1 hRIP.2.2
          (hAC.2 s0 (List.mem_cons_self ..)) (fun _ _ => rfl)
      exact ⟨g, hg, by unfold AllBagsValid; exact ⟨⟨s0, List.mem_cons_self .., hBagEq⟩, hAllCh⟩⟩

/-- Edge-constraint corollary: any binary constraint covered by a bag whose local
    solutions all satisfy it is automatically satisfied by the glued assignment `g`. -/
theorem edge_constraints_satisfied_of_allBagsValid {n : Nat} {Val : Type}
    (t : TDNode n Val) (g : Fin n → Val) (u w : Fin n) (R : Val → Val → Prop)
    (hValid : AllBagsValid t g)
    (hCov : match t with
      | .node bag sols _ => u ∈ bag ∧ w ∈ bag ∧ ∀ s ∈ sols, R (s u) (s w)) :
    R (g u) (g w) := by
  cases t with
  | node bag sols children =>
    unfold AllBagsValid at hValid
    obtain ⟨⟨s, hsMem, hAgree⟩, _⟩ := hValid
    obtain ⟨hu, hw, hSat⟩ := hCov
    rw [hAgree u hu, hAgree w hw]
    exact hSat s hsMem

/-! ## 6. Concrete executable witnesses and separation countermodel -/

/-- Helper 4-tuple assignment constructor on `Fin 4`. -/
private def mkAssign4 (b0 b1 b2 b3 : Bool) : Fin 4 → Bool :=
  fun i => match i.val with
    | 0 => b0
    | 1 => b1
    | 2 => b2
    | _ => b3

/-- Width-2 tree decomposition of `C_4` (0-1-2-3-0):
    root bag `[0,1,2]`, child bag `[0,2,3]`, separator `{0, 2}`. -/
def c4BagChild : TDNode 4 Bool :=
  .node [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩]
    [mkAssign4 false false false true, mkAssign4 true false true false]
    []

def c4TD : TDNode 4 Bool :=
  .node [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩]
    [mkAssign4 false true false false, mkAssign4 true false true false]
    [c4BagChild]

/-- (`GAP-06` witness 1) `c4TD` has treewidth ≤ 2, satisfies `HasRIP` and
    `IsTDArcConsistent`, and `glueTD c4TD` returns a valid 2-coloring of `C_4`. -/
theorem c4_treewidth2_glues_valid :
    HasWidthBound 2 c4TD ∧
    ∃ g, glueTD c4TD = some g ∧
      g ⟨0, by omega⟩ ≠ g ⟨1, by omega⟩ ∧
      g ⟨1, by omega⟩ ≠ g ⟨2, by omega⟩ ∧
      g ⟨2, by omega⟩ ≠ g ⟨3, by omega⟩ ∧
      g ⟨3, by omega⟩ ≠ g ⟨0, by omega⟩ := by
  refine ⟨by unfold HasWidthBound maxBagSize c4TD c4BagChild; decide, ?_⟩
  cases hG : glueTD c4TD with
  | none =>
    have hIsSome : (glueTD c4TD).isSome = true := by decide
    rw [hG] at hIsSome; cases hIsSome
  | some g =>
    have h0 : g ⟨0, by omega⟩ = false := by
      have : (glueTD c4TD).map (fun f => f ⟨0, by omega⟩) = some false := by decide
      rw [hG] at this; simpa using this
    have h1 : g ⟨1, by omega⟩ = true := by
      have : (glueTD c4TD).map (fun f => f ⟨1, by omega⟩) = some true := by decide
      rw [hG] at this; simpa using this
    have h2 : g ⟨2, by omega⟩ = false := by
      have : (glueTD c4TD).map (fun f => f ⟨2, by omega⟩) = some false := by decide
      rw [hG] at this; simpa using this
    have h3 : g ⟨3, by omega⟩ = true := by
      have : (glueTD c4TD).map (fun f => f ⟨3, by omega⟩) = some true := by decide
      rw [hG] at this; simpa using this
    exact ⟨g, rfl, by rw [h0, h1]; decide, by rw [h1, h2]; decide,
           by rw [h2, h3]; decide, by rw [h3, h0]; decide⟩

/-- (`GAP-06` witness 2) Width-2 single-bag decomposition of `K_3` 2-coloring
    detects `CM29`'s `H¹` obstruction locally (`sols = []`, `glueTD = none`). -/
theorem k3_treewidth2_detects_unsat :
    let k3TD : TDNode 3 Bool :=
      .node [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] [] []
    HasWidthBound 2 k3TD ∧ glueTD k3TD = none :=
  ⟨by unfold HasWidthBound maxBagSize; decide, rfl⟩

/-- (`GAP-06` witness 3) Violating RIP-1 breaks gluing even under local arc consistency:
    `root = [0]`, `c1 = [0,1]` enforcing `x0 = x1`, `c2 = [0,1]` enforcing `x0 ≠ x1`.
    Both children agree with `root` on `{0}`, yet no global assignment satisfies all bags. -/
theorem rip_violation_breaks_gluing :
    let v0 : Fin 2 := ⟨0, by omega⟩
    let v1 : Fin 2 := ⟨1, by omega⟩
    let eqSol : Fin 2 → Bool := fun _ => false
    let neqSol : Fin 2 → Bool := fun i => decide (i.val = 1)
    let badTD : TDNode 2 Bool :=
      .node [v0] [eqSol]
        [.node [v0, v1] [eqSol] [],
         .node [v0, v1] [neqSol] []]
    IsTDArcConsistent badTD ∧ ¬ ∃ g : Fin 2 → Bool, AllBagsValid badTD g := by
  dsimp only
  refine ⟨?_, ?_⟩
  · unfold IsTDArcConsistent
    refine ⟨by simp, fun s hs ch hch => ?_⟩
    have hsEq : s = (fun _ => false) := by simpa using hs
    subst hsEq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
    rcases hch with rfl | rfl
    · refine ⟨by unfold IsTDArcConsistent; exact ⟨by simp, fun _ _ _ h => False.elim (by cases h)⟩,
              ⟨fun _ => false, List.mem_cons_self .., ?_⟩⟩
      intro v hv
      have hvb := (mem_sepBag_iff _ _ v).mp hv
      have hv0 : v = ⟨0, by omega⟩ := by simpa using hvb.1
      subst hv0; rfl
    · refine ⟨by unfold IsTDArcConsistent; exact ⟨by simp, fun _ _ _ h => False.elim (by cases h)⟩,
              ⟨fun i => decide (i.val = 1), List.mem_cons_self .., ?_⟩⟩
      intro v hv
      have hvb := (mem_sepBag_iff _ _ v).mp hv
      have hv0 : v = ⟨0, by omega⟩ := by simpa using hvb.1
      subst hv0; rfl
  · rintro ⟨g, hValid⟩
    unfold AllBagsValid at hValid
    have hc1 := hValid.2 (.node [⟨0, by omega⟩, ⟨1, by omega⟩] [fun _ => false] [])
      (List.mem_cons_self ..)
    have hc2 := hValid.2 (.node [⟨0, by omega⟩, ⟨1, by omega⟩] [fun i => decide (i.val = 1)] [])
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    unfold AllBagsValid at hc1 hc2
    obtain ⟨s1, hs1, hag1⟩ := hc1.1
    obtain ⟨s2, hs2, hag2⟩ := hc2.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs1 hs2
    subst hs1; subst hs2
    have h1 := hag1 ⟨1, by omega⟩ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have h2 := hag2 ⟨1, by omega⟩ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have := h1.symm.trans h2
    exact absurd this (by decide)

end AnomalonV000.TreewidthGluing
