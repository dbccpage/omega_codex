import Mathlib.Data.Set.Image

/-!
# Frontier A (`TS-FRONTIER-004`): Set-Level Partial-Move Quotient Descent Theorem

This file formalizes the exact set-level partial-map quotient theorem, exhaustive same-fiber
failure certificate, composition closure, surjective specialization, and three-point
logical-independence witnesses from `TS-FRONTIER-004`.

- **Sections 1–6** contain complete proofs with no `sorry` and no custom axioms.
- **Section 7** records the `anticipated_lifts`, unbound `Phi_1`/`Gamma_2`/`Xi` complex, and
  `next_step` stochastic/nondeterministic rival as explicit Lean `structure` interfaces.
-/

namespace FrontierA

/-! ## Section 1: Partial Moves, Extensionality, Identity, and Composition -/

/-- A partial move on `X` is a pair `(dom, run)` with `dom ⊆ X` and a total map `run : dom → X`. -/
structure PartialMove (X : Type*) where
  dom : Set X
  run : dom → X

/-- Extensionality for partial moves without `HEq`. -/
theorem PartialMove.ext {X : Type*} {m₁ m₂ : PartialMove X}
    (hdom : m₁.dom = m₂.dom)
    (hrun : ∀ (x : X) (h₁ : x ∈ m₁.dom) (h₂ : x ∈ m₂.dom),
      m₁.run ⟨x, h₁⟩ = m₂.run ⟨x, h₂⟩) :
    m₁ = m₂ := by
  cases m₁ with
  | mk d₁ r₁ =>
    cases m₂ with
    | mk d₂ r₂ =>
      dsimp at hdom hrun
      subst hdom
      congr 1
      funext ⟨x, hx⟩
      exact hrun x hx hx

/-- The total identity move on `X`. -/
def PartialMove.id (X : Type*) : PartialMove X where
  dom := Set.univ
  run := fun x => x.val

/-- Exact-domain partial composition `n ∘ m`: enabled at `x` iff `x ∈ dom(m)` and
`m(x) ∈ dom(n)`. -/
def PartialMove.comp {X : Type*} (n m : PartialMove X) : PartialMove X where
  dom := {x : X | ∃ hx : x ∈ m.dom, m.run ⟨x, hx⟩ ∈ n.dom}
  run := fun ⟨x, hx⟩ =>
    have h₁ : x ∈ m.dom := hx.elim fun h _ => h
    have h₂ : m.run ⟨x, h₁⟩ ∈ n.dom := hx.elim fun _ h => h
    n.run ⟨m.run ⟨x, h₁⟩, h₂⟩

lemma PartialMove.mem_comp_dom {X : Type*} (n m : PartialMove X) (x : X) :
    x ∈ (n.comp m).dom ↔ ∃ hx : x ∈ m.dom, m.run ⟨x, hx⟩ ∈ n.dom := Iff.rfl

lemma PartialMove.comp_run {X : Type*} (n m : PartialMove X) (x : X)
    (hx : x ∈ m.dom) (hmx : m.run ⟨x, hx⟩ ∈ n.dom) :
    (n.comp m).run ⟨x, ⟨hx, hmx⟩⟩ = n.run ⟨m.run ⟨x, hx⟩, hmx⟩ := rfl

theorem PartialMove.comp_assoc {X : Type*} (p n m : PartialMove X) :
    (p.comp n).comp m = p.comp (n.comp m) := by
  apply PartialMove.ext
  · apply Set.ext
    intro x
    constructor
    · intro hx
      let ⟨hxm, hpn⟩ := hx
      let ⟨hmn, hp⟩ := hpn
      exact ⟨⟨hxm, hmn⟩, hp⟩
    · intro hx
      let ⟨hnm, hp⟩ := hx
      let ⟨hxm, hmn⟩ := hnm
      exact ⟨hxm, hmn, hp⟩
  · intro x h₁ h₂
    rfl


/-! ## Section 2: Quotient Corestriction `Q₀ = q(X)`, Conditions `(E)` and `(O)`, and Descent -/

/-- Corestriction of `q : X → Q` onto its image `Q₀ := Set.range q`. -/
def toRange {X Q : Type*} (q : X → Q) (x : X) : Set.range q :=
  ⟨q x, x, rfl⟩

@[simp] lemma toRange_val {X Q : Type*} (q : X → Q) (x : X) :
    (toRange q x).val = q x := rfl

lemma toRange_eq_iff {X Q : Type*} (q : X → Q) {x x' : X} :
    toRange q x = toRange q x' ↔ q x = q x' :=
  Subtype.ext_iff

lemma toRange_surjective {X Q : Type*} (q : X → Q) :
    Function.Surjective (toRange q) := by
  intro y
  let ⟨_, x, hqx⟩ := y
  exact ⟨x, Subtype.ext hqx⟩

/-- Exact-domain descent of `m` through `q` to a partial move `mbar` on `Q₀ = q(X)`. -/
structure Descends {X Q : Type*} (q : X → Q) (m : PartialMove X)
    (mbar : PartialMove (Set.range q)) : Prop where
  dom_iff : ∀ x : X, toRange q x ∈ mbar.dom ↔ x ∈ m.dom
  comm : ∀ (x : X) (hx : x ∈ m.dom),
    mbar.run ⟨toRange q x, (dom_iff x).mpr hx⟩ = toRange q (m.run ⟨x, hx⟩)

/-- Condition `(E)`: `D` is `q`-saturated, `D = q⁻¹(q(D))`. -/
def IsSaturated {X Q : Type*} (q : X → Q) (D : Set X) : Prop :=
  D = q ⁻¹' (q '' D)

/-- Fiberwise characterization of `q`-saturation. -/
theorem isSaturated_iff_fiber {X Q : Type*} (q : X → Q) (D : Set X) :
    IsSaturated q D ↔ ∀ x x' : X, q x = q x' → x ∈ D → x' ∈ D := by
  constructor
  · intro hsat x x' hq hx
    rw [hsat]
    exact ⟨x, hx, hq⟩
  · intro hfiber
    apply Set.ext
    intro x'
    constructor
    · intro hx'
      exact ⟨x', hx', rfl⟩
    · intro hpre
      let ⟨x, hx, hq⟩ := hpre
      exact hfiber x x' hq hx

/-- Condition `(O)`: fiber-constant output on `D_m`. -/
def FiberConstantOutput {X Q : Type*} (q : X → Q) (m : PartialMove X) : Prop :=
  ∀ (x x' : X) (hx : x ∈ m.dom) (hx' : x' ∈ m.dom),
    q x = q x' → q (m.run ⟨x, hx⟩) = q (m.run ⟨x', hx'⟩)

/-- Necessity of `(E)` and `(O)` for exact-domain descent. -/
theorem descends_necessity {X Q : Type*} {q : X → Q} {m : PartialMove X}
    {mbar : PartialMove (Set.range q)} (h : Descends q m mbar) :
    IsSaturated q m.dom ∧ FiberConstantOutput q m := by
  constructor
  · rw [isSaturated_iff_fiber]
    intro x x' hq hx
    have htr : toRange q x = toRange q x' := Subtype.ext hq
    have hmem : toRange q x' ∈ mbar.dom := by
      rw [← htr]
      exact (h.dom_iff x).mpr hx
    exact (h.dom_iff x').mp hmem
  · intro x x' hx hx' hq
    have htr : toRange q x = toRange q x' := Subtype.ext hq
    have hsub :
        (⟨toRange q x, (h.dom_iff x).mpr hx⟩ : mbar.dom) =
          ⟨toRange q x', (h.dom_iff x').mpr hx'⟩ :=
      Subtype.ext htr
    have heq : toRange q (m.run ⟨x, hx⟩) = toRange q (m.run ⟨x', hx'⟩) := by
      rw [← h.comm x hx, ← h.comm x' hx']
      exact congrArg mbar.run hsub
    exact congrArg Subtype.val heq

/-- Explicit construction of the candidate descended partial move on `Q₀ = q(X)` with domain
`q₀(D_m)`. -/
noncomputable def descendedMove {X Q : Type*} (q : X → Q) (m : PartialMove X) :
    PartialMove (Set.range q) where
  dom := toRange q '' m.dom
  run := fun y =>
    let x : X := Classical.choose y.property
    let hx : x ∈ m.dom := (Classical.choose_spec y.property).1
    toRange q (m.run ⟨x, hx⟩)

/-- Sufficiency: under `(E)` and `(O)`, `descendedMove q m` descends `m` through `q`. -/
theorem descendedMove_descends {X Q : Type*} (q : X → Q) (m : PartialMove X)
    (hE : IsSaturated q m.dom) (hO : FiberConstantOutput q m) :
    Descends q m (descendedMove q m) where
  dom_iff x := by
    constructor
    · intro hx_img
      let ⟨x', hx', hq'⟩ := hx_img
      have hq : q x' = q x := congrArg Subtype.val hq'
      exact (isSaturated_iff_fiber q m.dom).mp hE x' x hq hx'
    · intro hx
      exact ⟨x, hx, rfl⟩
  comm x hx := by
    have hmem : toRange q x ∈ (descendedMove q m).dom := ⟨x, hx, rfl⟩
    have hspec := Classical.choose_spec hmem
    have hq : q (Classical.choose hmem) = q x := congrArg Subtype.val hspec.2
    exact Subtype.ext (hO (Classical.choose hmem) x hspec.1 hx hq)

/-- Uniqueness of the descended partial move on `Q₀ = q(X)`. -/
theorem descends_unique {X Q : Type*} {q : X → Q} {m : PartialMove X}
    {mbar₁ mbar₂ : PartialMove (Set.range q)}
    (h₁ : Descends q m mbar₁) (h₂ : Descends q m mbar₂) :
    mbar₁ = mbar₂ := by
  apply PartialMove.ext
  · apply Set.ext
    intro y
    let ⟨x, hqx⟩ := toRange_surjective q y
    subst hqx
    rw [h₁.dom_iff x, h₂.dom_iff x]
  · intro y hy₁ hy₂
    let ⟨x, hqx⟩ := toRange_surjective q y
    subst hqx
    have hx : x ∈ m.dom := (h₁.dom_iff x).mp hy₁
    rw [h₁.comm x hx, h₂.comm x hx]

/-- Exact-domain characterization: `dom(m̄) = q₀(D_m)` inside `Q₀`, and its image in `Q` is
`q(D_m)`. -/
theorem descends_dom_eq_image {X Q : Type*} {q : X → Q} {m : PartialMove X}
    {mbar : PartialMove (Set.range q)} (h : Descends q m mbar) :
    mbar.dom = toRange q '' m.dom := by
  apply Set.ext
  intro y
  let ⟨x, hqx⟩ := toRange_surjective q y
  subst hqx
  constructor
  · intro hy
    exact ⟨x, (h.dom_iff x).mp hy, rfl⟩
  · intro himg
    let ⟨x', hx', hq'⟩ := himg
    rw [← hq']
    exact (h.dom_iff x').mpr hx'

theorem descends_val_dom_eq_image {X Q : Type*} {q : X → Q} {m : PartialMove X}
    {mbar : PartialMove (Set.range q)} (h : Descends q m mbar) :
    Subtype.val '' mbar.dom = q '' m.dom := by
  rw [descends_dom_eq_image h, ← Set.image_comp]
  rfl

/-- **Main Theorem (`TS-FRONTIER-004`)**: existence and uniqueness of a descended partial move
on `Q₀ = q(X)` is equivalent to `(E)` domain saturation and `(O)` fiber-constant output. -/
theorem existsUnique_descent_iff {X Q : Type*} (q : X → Q) (m : PartialMove X) :
    (∃! mbar : PartialMove (Set.range q), Descends q m mbar) ↔
      IsSaturated q m.dom ∧ FiberConstantOutput q m := by
  constructor
  · intro hex
    let ⟨_, hd, _⟩ := hex
    exact descends_necessity hd
  · intro hEO
    refine ⟨descendedMove q m, descendedMove_descends q m hEO.1 hEO.2, ?_⟩
    intro mbar h
    exact descends_unique h (descendedMove_descends q m hEO.1 hEO.2)

theorem exists_descent_iff {X Q : Type*} (q : X → Q) (m : PartialMove X) :
    (∃ mbar : PartialMove (Set.range q), Descends q m mbar) ↔
      IsSaturated q m.dom ∧ FiberConstantOutput q m := by
  constructor
  · intro hex
    let ⟨_, hd⟩ := hex
    exact descends_necessity hd
  · intro hEO
    exact ⟨descendedMove q m, descendedMove_descends q m hEO.1 hEO.2⟩


/-! ## Section 3: Exhaustive Same-Fiber Failure Certificate (`TS-FRONTIER-004`) -/

/-- A same-`q` failure certificate pair `(x, x')`: `q(x) = q(x')` with either exactly one in
`D_m`, or both in `D_m` with `q(m(x)) ≠ q(m(x'))`. -/
def FailurePair {X Q : Type*} (q : X → Q) (m : PartialMove X) (x x' : X) : Prop :=
  q x = q x' ∧
    ((x ∈ m.dom ∧ x' ∉ m.dom) ∨
     (x ∉ m.dom ∧ x' ∈ m.dom) ∨
     (∃ (hx : x ∈ m.dom) (hx' : x' ∈ m.dom), q (m.run ⟨x, hx⟩) ≠ q (m.run ⟨x', hx'⟩)))

theorem not_isSaturated_iff {X Q : Type*} (q : X → Q) (m : PartialMove X) :
    ¬ IsSaturated q m.dom ↔ ∃ x x' : X, q x = q x' ∧ x ∈ m.dom ∧ x' ∉ m.dom := by
  constructor
  · intro hnot
    apply Classical.byContradiction
    intro hno
    apply hnot
    rw [isSaturated_iff_fiber]
    intro x x' hq hx
    apply Classical.byContradiction
    intro hx'
    exact hno ⟨x, x', hq, hx, hx'⟩
  · intro hex hsat
    let ⟨x, x', hq, hx, hx'⟩ := hex
    exact hx' ((isSaturated_iff_fiber q m.dom).mp hsat x x' hq hx)

theorem not_fiberConstantOutput_iff {X Q : Type*} (q : X → Q) (m : PartialMove X) :
    ¬ FiberConstantOutput q m ↔
      ∃ x x' : X, q x = q x' ∧
        ∃ (hx : x ∈ m.dom) (hx' : x' ∈ m.dom), q (m.run ⟨x, hx⟩) ≠ q (m.run ⟨x', hx'⟩) := by
  constructor
  · intro hnot
    apply Classical.byContradiction
    intro hno
    apply hnot
    intro x x' hx hx' hq
    apply Classical.byContradiction
    intro hne
    exact hno ⟨x, x', hq, hx, hx', hne⟩
  · intro hex hO
    let ⟨x, x', hq, hx, hx', hne⟩ := hex
    exact hne (hO x x' hx hx' hq)

/-- Failure of descent is equivalent to the existence of a same-`q` `FailurePair`. -/
theorem not_exists_descent_iff_exists_failurePair {X Q : Type*} (q : X → Q) (m : PartialMove X) :
    (¬ ∃ mbar : PartialMove (Set.range q), Descends q m mbar) ↔
      ∃ x x' : X, FailurePair q m x x' := by
  constructor
  · intro hnot
    rw [exists_descent_iff] at hnot
    by_cases hE : IsSaturated q m.dom
    · have hO : ¬ FiberConstantOutput q m := fun hO => hnot ⟨hE, hO⟩
      let ⟨x, x', hq, hx, hx', hne⟩ := (not_fiberConstantOutput_iff q m).mp hO
      exact ⟨x, x', hq, Or.inr (Or.inr ⟨hx, hx', hne⟩)⟩
    · let ⟨x, x', hq, hx, hx'⟩ := (not_isSaturated_iff q m).mp hE
      exact ⟨x, x', hq, Or.inl ⟨hx, hx'⟩⟩
  · intro hfail hex
    let ⟨x, x', hq, hcase⟩ := hfail
    let ⟨hE, hO⟩ := (exists_descent_iff q m).mp hex
    cases hcase with
    | inl h1 =>
      exact h1.2 ((isSaturated_iff_fiber q m.dom).mp hE x x' hq h1.1)
    | inr hrest =>
      cases hrest with
      | inl h2 =>
        exact h2.1 ((isSaturated_iff_fiber q m.dom).mp hE x' x hq.symm h2.2)
      | inr h3 =>
        let ⟨hx, hx', hne⟩ := h3
        exact hne (hO x x' hx hx' hq)

/-- Exact dichotomy: either a unique descended partial move exists, or a same-`q` pair
certifies failure. -/
theorem descent_dichotomy {X Q : Type*} (q : X → Q) (m : PartialMove X) :
    (∃! mbar : PartialMove (Set.range q), Descends q m mbar) ∨
      (∃ x x' : X, FailurePair q m x x') := by
  by_cases h : ∃ mbar : PartialMove (Set.range q), Descends q m mbar
  · exact Or.inl ((existsUnique_descent_iff q m).mpr ((exists_descent_iff q m).mp h))
  · exact Or.inr ((not_exists_descent_iff_exists_failurePair q m).mp h)


/-! ## Section 4: Composition Closure & Surjective Specialization (`TS-FRONTIER-004`) -/

/-- The identity move always descends to the identity move on `Q₀ = q(X)`. -/
theorem descends_id {X Q : Type*} (q : X → Q) :
    Descends q (PartialMove.id X) (PartialMove.id (Set.range q)) where
  dom_iff _ := Iff.rfl
  comm _ _ := rfl

/-- **Composition Corollary (`TS-FRONTIER-004`)**: if `m` descends to `m̄` and `n` descends to
`n̄`, then `n ∘ m` descends (with exact domain) to `n̄ ∘ m̄`. -/
theorem descends_comp {X Q : Type*} {q : X → Q}
    {m n : PartialMove X} {mbar nbar : PartialMove (Set.range q)}
    (hm : Descends q m mbar) (hn : Descends q n nbar) :
    Descends q (n.comp m) (nbar.comp mbar) where
  dom_iff x := by
    constructor
    · intro hcomp
      let ⟨h₁, h₂⟩ := hcomp
      have hx : x ∈ m.dom := (hm.dom_iff x).mp h₁
      have h₂' : toRange q (m.run ⟨x, hx⟩) ∈ nbar.dom := by
        rw [← hm.comm x hx]
        exact h₂
      exact ⟨hx, (hn.dom_iff (m.run ⟨x, hx⟩)).mp h₂'⟩
    · intro hcomp
      let ⟨hx, hmx⟩ := hcomp
      have h₁ : toRange q x ∈ mbar.dom := (hm.dom_iff x).mpr hx
      have h₂ : mbar.run ⟨toRange q x, h₁⟩ ∈ nbar.dom := by
        rw [hm.comm x hx]
        exact (hn.dom_iff (m.run ⟨x, hx⟩)).mpr hmx
      exact ⟨h₁, h₂⟩
  comm x hx := by
    let ⟨hx₁, hmx⟩ := hx
    have h₁ : toRange q x ∈ mbar.dom := (hm.dom_iff x).mpr hx₁
    have h₂ : mbar.run ⟨toRange q x, h₁⟩ ∈ nbar.dom := by
      rw [hm.comm x hx₁]
      exact (hn.dom_iff (m.run ⟨x, hx₁⟩)).mpr hmx
    have hstep :
        nbar.run ⟨mbar.run ⟨toRange q x, h₁⟩, h₂⟩ =
          nbar.run ⟨toRange q (m.run ⟨x, hx₁⟩), (hn.dom_iff _).mpr hmx⟩ :=
      congrArg nbar.run (Subtype.ext (hm.comm x hx₁))
    exact hstep.trans (hn.comm (m.run ⟨x, hx₁⟩) hmx)

theorem comp_preserves_descent_conditions {X Q : Type*} {q : X → Q} {m n : PartialMove X}
    (hm : IsSaturated q m.dom ∧ FiberConstantOutput q m)
    (hn : IsSaturated q n.dom ∧ FiberConstantOutput q n) :
    IsSaturated q (n.comp m).dom ∧ FiberConstantOutput q (n.comp m) :=
  descends_necessity
    (descends_comp (descendedMove_descends q m hm.1 hm.2)
      (descendedMove_descends q n hn.1 hn.2))

/-- Direct descent on `Q` itself (for use when `q : X → Q` is surjective, `Q₀ = Q`). -/
structure DescendsTo {X Q : Type*} (q : X → Q) (m : PartialMove X)
    (mbar : PartialMove Q) : Prop where
  dom_iff : ∀ x : X, q x ∈ mbar.dom ↔ x ∈ m.dom
  comm : ∀ (x : X) (hx : x ∈ m.dom),
    mbar.run ⟨q x, (dom_iff x).mpr hx⟩ = q (m.run ⟨x, hx⟩)

noncomputable def descendedMoveTo {X Q : Type*} (q : X → Q) (m : PartialMove X) :
    PartialMove Q where
  dom := q '' m.dom
  run := fun y =>
    let x : X := Classical.choose y.property
    let hx : x ∈ m.dom := (Classical.choose_spec y.property).1
    q (m.run ⟨x, hx⟩)

theorem descendedMoveTo_descendsTo {X Q : Type*} (q : X → Q) (m : PartialMove X)
    (hE : IsSaturated q m.dom) (hO : FiberConstantOutput q m) :
    DescendsTo q m (descendedMoveTo q m) where
  dom_iff x := by
    constructor
    · intro hx_img
      let ⟨x', hx', hq'⟩ := hx_img
      exact (isSaturated_iff_fiber q m.dom).mp hE x' x hq' hx'
    · intro hx
      exact ⟨x, hx, rfl⟩
  comm x hx := by
    have hmem : q x ∈ (descendedMoveTo q m).dom := ⟨x, hx, rfl⟩
    have hspec := Classical.choose_spec hmem
    exact hO (Classical.choose hmem) x hspec.1 hx hspec.2

theorem descendsTo_unique {X Q : Type*} {q : X → Q} (hq : Function.Surjective q)
    {m : PartialMove X} {mbar₁ mbar₂ : PartialMove Q}
    (h₁ : DescendsTo q m mbar₁) (h₂ : DescendsTo q m mbar₂) :
    mbar₁ = mbar₂ := by
  apply PartialMove.ext
  · apply Set.ext
    intro y
    let ⟨x, hqx⟩ := hq y
    subst hqx
    rw [h₁.dom_iff x, h₂.dom_iff x]
  · intro y hy₁ hy₂
    let ⟨x, hqx⟩ := hq y
    subst hqx
    have hx : x ∈ m.dom := (h₁.dom_iff x).mp hy₁
    rw [h₁.comm x hx, h₂.comm x hx]

theorem descendsTo_dom_eq_image {X Q : Type*} {q : X → Q} (hq : Function.Surjective q)
    {m : PartialMove X} {mbar : PartialMove Q} (h : DescendsTo q m mbar) :
    mbar.dom = q '' m.dom := by
  apply Set.ext
  intro y
  let ⟨x, hqx⟩ := hq y
  subst hqx
  constructor
  · intro hy
    exact ⟨x, (h.dom_iff x).mp hy, rfl⟩
  · intro himg
    let ⟨x', hx', hq'⟩ := himg
    rw [← hq']
    exact (h.dom_iff x').mpr hx'

theorem existsUnique_descentTo_iff {X Q : Type*} {q : X → Q} (hq : Function.Surjective q)
    (m : PartialMove X) :
    (∃! mbar : PartialMove Q, DescendsTo q m mbar) ↔
      IsSaturated q m.dom ∧ FiberConstantOutput q m := by
  constructor
  · intro hex
    let ⟨mbar, h, _⟩ := hex
    constructor
    · rw [isSaturated_iff_fiber]
      intro x x' hqx hx
      have hmem : q x' ∈ mbar.dom := by
        rw [← hqx]
        exact (h.dom_iff x).mpr hx
      exact (h.dom_iff x').mp hmem
    · intro x x' hx hx' hqx
      have hsub :
          (⟨q x, (h.dom_iff x).mpr hx⟩ : mbar.dom) = ⟨q x', (h.dom_iff x').mpr hx'⟩ :=
        Subtype.ext hqx
      rw [← h.comm x hx, ← h.comm x' hx']
      exact congrArg mbar.run hsub
  · intro hEO
    refine ⟨descendedMoveTo q m, descendedMoveTo_descendsTo q m hEO.1 hEO.2, ?_⟩
    intro mbar h
    exact descendsTo_unique hq h (descendedMoveTo_descendsTo q m hEO.1 hEO.2)

theorem descendsTo_comp {X Q : Type*} {q : X → Q}
    {m n : PartialMove X} {mbar nbar : PartialMove Q}
    (hm : DescendsTo q m mbar) (hn : DescendsTo q n nbar) :
    DescendsTo q (n.comp m) (nbar.comp mbar) where
  dom_iff x := by
    constructor
    · intro hcomp
      let ⟨h₁, h₂⟩ := hcomp
      have hx : x ∈ m.dom := (hm.dom_iff x).mp h₁
      have h₂' : q (m.run ⟨x, hx⟩) ∈ nbar.dom := by
        rw [← hm.comm x hx]
        exact h₂
      exact ⟨hx, (hn.dom_iff (m.run ⟨x, hx⟩)).mp h₂'⟩
    · intro hcomp
      let ⟨hx, hmx⟩ := hcomp
      have h₁ : q x ∈ mbar.dom := (hm.dom_iff x).mpr hx
      have h₂ : mbar.run ⟨q x, h₁⟩ ∈ nbar.dom := by
        rw [hm.comm x hx]
        exact (hn.dom_iff (m.run ⟨x, hx⟩)).mpr hmx
      exact ⟨h₁, h₂⟩
  comm x hx := by
    let ⟨hx₁, hmx⟩ := hx
    have h₁ : q x ∈ mbar.dom := (hm.dom_iff x).mpr hx₁
    have h₂ : mbar.run ⟨q x, h₁⟩ ∈ nbar.dom := by
      rw [hm.comm x hx₁]
      exact (hn.dom_iff (m.run ⟨x, hx₁⟩)).mpr hmx
    have hstep :
        nbar.run ⟨mbar.run ⟨q x, h₁⟩, h₂⟩ =
          nbar.run ⟨q (m.run ⟨x, hx₁⟩), (hn.dom_iff _).mpr hmx⟩ :=
      congrArg nbar.run (Subtype.ext (hm.comm x hx₁))
    exact hstep.trans (hn.comm (m.run ⟨x, hx₁⟩) hmx)


/-! ## Section 5: Current-Demand Factorization & Three-Point Independence Witnesses -/

/-- A current demand `d : X → D` factors through `q : X → Q` when `q(x) = q(x') → d(x) = d(x')`. -/
def FactorsThrough {X Q D : Type*} (q : X → Q) (d : X → D) : Prop :=
  ∀ x x' : X, q x = q x' → d x = d x'

theorem factorsThrough_iff_exists_map {X Q D : Type*} (q : X → Q) (d : X → D) :
    FactorsThrough q d ↔ ∃ dbar : Set.range q → D, ∀ x : X, dbar (toRange q x) = d x := by
  constructor
  · intro hfac
    refine ⟨fun y => d (Classical.choose y.property), ?_⟩
    intro x
    exact hfac (Classical.choose (toRange q x).property) x
      (Classical.choose_spec (toRange q x).property)
  · intro hex x x' hq
    let ⟨dbar, hdbar⟩ := hex
    have htr : toRange q x = toRange q x' := Subtype.ext hq
    rw [← hdbar x, ← hdbar x', htr]

/-- Two-class quotient codomain `Q = {A, B}` for the `TS-FRONTIER-004` witnesses. -/
inductive Q2
  | A
  | B
  deriving DecidableEq

/-- Three-point quotient map `q3 : Fin 3 → Q2` with `q3(0) = q3(1) = A`, `q3(2) = B`. -/
def q3 : Fin 3 → Q2
  | ⟨0, _⟩ => .A
  | ⟨1, _⟩ => .A
  | ⟨2, _⟩ => .B

lemma q3_surjective : Function.Surjective q3 := by
  intro y
  cases y with
  | A => exact ⟨0, rfl⟩
  | B => exact ⟨2, rfl⟩

lemma q3_factors_self : FactorsThrough q3 q3 :=
  fun _ _ h => h

/-! ### Witness 1: Enabledness Witness (`d = q` factors, `(O)` holds, `(E)` fails) -/

/-- Enabledness countermodel: `D_m = {0, 2}`, `m(0) = 2`, `m(2) = 0`. -/
def mEnabled : PartialMove (Fin 3) where
  dom := {0, 2}
  run := fun x => if x.val = 0 then 2 else 0

lemma mEnabled_dom_0 : (0 : Fin 3) ∈ mEnabled.dom := by
  simp [mEnabled]

lemma mEnabled_not_dom_1 : (1 : Fin 3) ∉ mEnabled.dom := by
  simp only [mEnabled, Set.mem_insert_iff, Set.mem_singleton_iff]
  intro h
  cases h with
  | inl h0 => exact absurd h0 (by decide)
  | inr h2 => exact absurd h2 (by decide)

lemma mEnabled_dom_2 : (2 : Fin 3) ∈ mEnabled.dom := by
  simp [mEnabled]

theorem mEnabled_fiberConstantOutput : FiberConstantOutput q3 mEnabled := by
  intro x x' hx hx' hq
  simp only [mEnabled, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hx'
  cases hx with
  | inl hx0 =>
    subst hx0
    cases hx' with
    | inl hx'0 => subst hx'0; rfl
    | inr hx'2 => subst hx'2; cases hq
  | inr hx2 =>
    subst hx2
    cases hx' with
    | inl hx'0 => subst hx'0; cases hq
    | inr hx'2 => subst hx'2; rfl

theorem mEnabled_failurePair : FailurePair q3 mEnabled 0 1 :=
  ⟨rfl, Or.inl ⟨mEnabled_dom_0, mEnabled_not_dom_1⟩⟩

theorem mEnabled_not_saturated : ¬ IsSaturated q3 mEnabled.dom :=
  (not_isSaturated_iff q3 mEnabled).mpr ⟨0, 1, rfl, mEnabled_dom_0, mEnabled_not_dom_1⟩

theorem mEnabled_not_descends : ¬ ∃ mbar : PartialMove (Set.range q3), Descends q3 mEnabled mbar :=
  (not_exists_descent_iff_exists_failurePair q3 mEnabled).mpr ⟨0, 1, mEnabled_failurePair⟩

/-! ### Witness 2: Output Witness (`d = q` factors, `(E)` holds, `(O)` fails) -/

/-- Output countermodel: `D_m = Fin 3`, `m(0) = 0`, `m(1) = 2`, `m(2) = 2`. -/
def mOutput : PartialMove (Fin 3) where
  dom := Set.univ
  run := fun x => if x.val = 0 then 0 else 2

theorem mOutput_saturated : IsSaturated q3 mOutput.dom :=
  (isSaturated_iff_fiber q3 mOutput.dom).mpr fun _ _ _ _ => trivial

theorem mOutput_failurePair : FailurePair q3 mOutput 0 1 :=
  ⟨rfl, Or.inr (Or.inr ⟨trivial, trivial, by decide⟩)⟩

theorem mOutput_not_fiberConstantOutput : ¬ FiberConstantOutput q3 mOutput :=
  (not_fiberConstantOutput_iff q3 mOutput).mpr ⟨0, 1, rfl, trivial, trivial, by decide⟩

theorem mOutput_not_descends : ¬ ∃ mbar : PartialMove (Set.range q3), Descends q3 mOutput mbar :=
  (not_exists_descent_iff_exists_failurePair q3 mOutput).mpr ⟨0, 1, mOutput_failurePair⟩

/-! ### Logical Independence Summary (`TS-FRONTIER-004`) -/

/-- Full separation of current-demand factorization, `(E)`, and `(O)`:
1. `d = q3` factors AND `(O)` holds, yet `(E)` and descent fail (`mEnabled`);
2. `d = q3` factors AND `(E)` holds, yet `(O)` and descent fail (`mOutput`);
3. A move descends (`PartialMove.id`), yet the finer demand `d = id` fails to factor through `q3`. -/
theorem current_demand_independent_of_descent :
    (FactorsThrough q3 q3 ∧ FiberConstantOutput q3 mEnabled ∧
      ¬ IsSaturated q3 mEnabled.dom ∧ ¬ ∃ mbar, Descends q3 mEnabled mbar) ∧
    (FactorsThrough q3 q3 ∧ IsSaturated q3 mOutput.dom ∧
      ¬ FiberConstantOutput q3 mOutput ∧ ¬ ∃ mbar, Descends q3 mOutput mbar) ∧
    ((∃! mbar, Descends q3 (PartialMove.id (Fin 3)) mbar) ∧ ¬ FactorsThrough q3 (id : Fin 3 → Fin 3)) := by
  refine ⟨⟨q3_factors_self, mEnabled_fiberConstantOutput,
      mEnabled_not_saturated, mEnabled_not_descends⟩,
    ⟨q3_factors_self, mOutput_saturated,
      mOutput_not_fiberConstantOutput, mOutput_not_descends⟩,
    ⟨?_, ?_⟩⟩
  · refine ⟨PartialMove.id (Set.range q3), descends_id q3, ?_⟩
    intro mbar h
    exact descends_unique h (descends_id q3)
  · intro hfac
    have h01 : (0 : Fin 3) = 1 := hfac 0 1 rfl
    exact absurd h01 (by decide)


/-! ## Section 6: Open Obligation Interfaces (`TS-FRONTIER-004` Lifts & Next Step) -/

/-- Open lift interface: coarsest quotient / greatest bisimulation under which every partial
move in a declared family `I → PartialMove X` descends. -/
structure FamilyDescentObligation (X I : Type*) where
  moves : I → PartialMove X
  Q : Type*
  q : X → Q
  allDescend : ∀ i : I, IsSaturated q (moves i).dom ∧ FiberConstantOutput q (moves i)
  coarsest : ∀ {Q' : Type*} (q' : X → Q'),
    (∀ i : I, IsSaturated q' (moves i).dom ∧ FiberConstantOutput q' (moves i)) →
    FactorsThrough q q'

/-- Unbound repository comparison-complex data (`bindings_missing` of `TS-FRONTIER-004`):
kept explicitly unbound as an interface type rather than asserted as axioms. -/
structure UnboundComparisonComplex where
  C0 : Type
  C1 : Type
  C2 : Type
  d0 : C0 → C1
  d1 : C1 → C2
  weight : C1 → Float
  Phi_1 : C1 → Float
  Gamma_2 : C2 → Float
  Xi : C2 → Float

/-- Open adversarial interface for the chosen `next_step`: a nondeterministic / relational
quotient move `rel` on `Q₀ = q(X)` that reproduces all `q`-projected transitions of `m`
without requiring deterministic fiber-constant output `(O)`. -/
structure NondeterministicQuotientRival {X Q : Type*} (q : X → Q) (m : PartialMove X) where
  rel : Set.range q → Set.range q → Prop
  sound : ∀ (x : X) (hx : x ∈ m.dom), rel (toRange q x) (toRange q (m.run ⟨x, hx⟩))
  complete : ∀ (y y' : Set.range q), rel y y' →
    ∃ (x : X) (hx : x ∈ m.dom), toRange q x = y ∧ toRange q (m.run ⟨x, hx⟩) = y'

end FrontierA