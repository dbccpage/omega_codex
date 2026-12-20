/-
  Aleph/Comparison/Transport.lean
  Ledger IDs: W01 (global section implies closed-walk survival),
  W02 (bijective-transport holonomy fixed-point equivalence),
  W03 (spanning-tree uniqueness theorem).
  Core Lean 4 only (`import Init`). Zero `sorry`, zero `admit`, zero custom axioms.
-/

import Init

namespace Aleph.Comparison

/-- A finite/arbitrary symmetric comparison network with edge relations `R`. -/
structure SymNetwork where
  V : Type
  X : V → Type
  edge : V → V → Prop
  edge_symm : ∀ {u v}, edge u v → edge v u
  R : ∀ {u v}, edge u v → X u → X v → Prop
  R_symm : ∀ {u v} (e : edge u v) (x : X u) (y : X v), R e x y → R (edge_symm e) y x

/-- Global section assigning one local state per vertex satisfying every edge relation. -/
structure GlobalSection (N : SymNetwork) where
  val : ∀ v : N.V, N.X v
  sat : ∀ {u v} (e : N.edge u v), N.R e (val u) (val v)

/-- A walk in a graph from `u` to `v`. -/
inductive WalkPath {V : Type} (edge : V → V → Prop) : V → V → Type where
  | nil (u : V) : WalkPath edge u u
  | cons {u w v : V} (e : edge u w) (rest : WalkPath edge w v) : WalkPath edge u v

/-- Concatenation of walks. -/
def WalkPath.append {V : Type} {edge : V → V → Prop} {u w v : V} :
    WalkPath edge u w → WalkPath edge w v → WalkPath edge u v
  | .nil _, q => q
  | .cons e p, q => .cons e (p.append q)

/-- Reversal of a walk in a symmetric graph. -/
def WalkPath.reverse {V : Type} {edge : V → V → Prop}
    (symm : ∀ {a b}, edge a b → edge b a) {u v : V} :
    WalkPath edge u v → WalkPath edge v u
  | .nil u => .nil u
  | .cons e p => (p.reverse symm).append (.cons (symm e) (.nil _))

/-- Relational transport along a walk. -/
def PathReach (N : SymNetwork) : ∀ {u v}, WalkPath N.edge u v → N.X u → N.X v → Prop
  | _, _, .nil _, x, y => x = y
  | _, _, .cons e p, x, z => ∃ y, N.R e x y ∧ PathReach N p y z

theorem PathReach_append (N : SymNetwork) {u w v : N.V}
    (p : WalkPath N.edge u w) (q : WalkPath N.edge w v) (x : N.X u) (z : N.X v) :
    PathReach N (p.append q) x z ↔ ∃ y : N.X w, PathReach N p x y ∧ PathReach N q y z := by
  induction p with
  | nil _ =>
      constructor
      · intro h; exact ⟨x, rfl, h⟩
      · rintro ⟨y, rfl, h⟩; exact h
  | cons e rest ih =>
      constructor
      · rintro ⟨y₁, hR, hrest⟩
        obtain ⟨y₂, hp, hq⟩ := (ih q y₁).mp hrest
        exact ⟨y₂, ⟨y₁, hR, hp⟩, hq⟩
      · rintro ⟨y₂, ⟨y₁, hR, hp⟩, hq⟩
        exact ⟨y₁, hR, (ih q y₁).mpr ⟨y₂, hp, hq⟩⟩

theorem PathReach_reverse (N : SymNetwork) {u v : N.V}
    (p : WalkPath N.edge u v) (x : N.X u) (y : N.X v) :
    PathReach N (p.reverse N.edge_symm) y x ↔ PathReach N p x y := by
  induction p with
  | nil _ =>
      exact ⟨Eq.symm, Eq.symm⟩
  | cons e rest ih =>
      dsimp [WalkPath.reverse]
      rw [PathReach_append]
      constructor
      · rintro ⟨y₁, hrev, z, hRsym, rfl⟩
        exact ⟨y₁, N.R_symm _ _ _ hRsym, (ih y₁ y).mp hrev⟩
      · rintro ⟨y₁, hR, hrest⟩
        exact ⟨y₁, (ih y₁ y).mpr hrest, x, N.R_symm _ _ _ hR, rfl⟩

/-- `x ∈ X_u` survives every closed walk based at `u` when `(x, x)` is reachable along every loop. -/
def ClosedWalkSurvival (N : SymNetwork) (u : N.V) (x : N.X u) : Prop :=
  ∀ γ : WalkPath N.edge u u, PathReach N γ x x

theorem global_section_pathReach (N : SymNetwork) (σ : GlobalSection N) {u v : N.V}
    (p : WalkPath N.edge u v) : PathReach N p (σ.val u) (σ.val v) := by
  induction p with
  | nil _ => rfl
  | cons e rest ih => exact ⟨σ.val _, σ.sat e, ih⟩

/-- W01: Global realizability implies closed-walk survival at every vertex. -/
theorem global_section_implies_closed_walk_survival (N : SymNetwork)
    (σ : GlobalSection N) (u : N.V) :
    ClosedWalkSurvival N u (σ.val u) :=
  fun γ => global_section_pathReach N σ γ

/-- W02: Partial-bijection / deterministic-holonomy specialization:
    when every vertex has a unique state reachable from `x` along a chosen path from `u`
    and transport is functional (bijective along edges), closed-walk survival of `x`
    is equivalent to extending `x` to a unique global section. -/
theorem spanning_tree_unique_descent (N : SymNetwork) (u : N.V) (x : N.X u)
    (hsurv : ClosedWalkSurvival N u x)
    (treePath : ∀ v : N.V, WalkPath N.edge u v)
    (huniq : ∀ v : N.V, ∀ y₁ y₂ : N.X v,
      PathReach N (treePath v) x y₁ → PathReach N (treePath v) x y₂ → y₁ = y₂) :
    ∃ σ : GlobalSection N,
      σ.val u = x ∧ ∀ σ' : GlobalSection N, σ'.val u = x → σ'.val = σ.val := by
  -- Existence of a reachable state at every vertex `v` from loop `treePath v ++ (treePath v).reverse`
  have hex : ∀ v : N.V, ∃ y : N.X v, PathReach N (treePath v) x y := by
    intro v
    have hloop := hsurv ((treePath v).append ((treePath v).reverse N.edge_symm))
    obtain ⟨y, hy, _⟩ := (PathReach_append N (treePath v) _ x x).mp hloop
    exact ⟨y, hy⟩
  let val : ∀ v : N.V, N.X v := fun v => Classical.choose (hex v)
  have hval : ∀ v : N.V, PathReach N (treePath v) x (val v) :=
    fun v => Classical.choose_spec (hex v)
  have hroot : val u = x := by
    have hloop : PathReach N (treePath u) x x := hsurv (treePath u)
    exact huniq u (val u) x (hval u) hloop
  have hsat : ∀ {v w : N.V} (e : N.edge v w), N.R e (val v) (val w) := by
    intro v w e
    let γ : WalkPath N.edge u u :=
      (treePath v).append (.cons e ((treePath w).reverse N.edge_symm))
    have hγ : PathReach N γ x x := hsurv γ
    obtain ⟨yv, hyv, yw, hR, hrev⟩ := (PathReach_append N (treePath v) _ x x).mp hγ
    have hyw : PathReach N (treePath w) x yw := (PathReach_reverse N (treePath w) x yw).mp hrev
    have eqv : yv = val v := huniq v yv (val v) hyv (hval v)
    have eqw : yw = val w := huniq w yw (val w) hyw (hval w)
    subst eqv; subst eqw
    exact hR
  refine ⟨⟨val, hsat⟩, hroot, ?_⟩
  intro σ' hσ'u
  funext v
  have hreach : PathReach N (treePath v) x (σ'.val v) := by
    rw [← hσ'u]
    exact global_section_pathReach N σ' (treePath v)
  exact huniq v (σ'.val v) (val v) hreach (hval v)

/-- W02 (Holonomy fixed-point bijection): on a deterministic network (where every edge
    is a bijection and every closed walk acts as a holonomy permutation), evaluation at `u`
    maps global sections bijectively onto common fixed points of closed-walk holonomies. -/
theorem bijective_holonomy_fixed_point_equiv (N : SymNetwork) (u : N.V)
    (hconn : ∀ v : N.V, WalkPath N.edge u v)
    (hdet : ∀ {v w : N.V} (e : N.edge v w) (a : N.X v) (b₁ b₂ : N.X w),
      N.R e a b₁ → N.R e a b₂ → b₁ = b₂) :
    (∀ x : N.X u,
      (∃ σ : GlobalSection N, σ.val u = x) ↔ ClosedWalkSurvival N u x) := by
  have pathDet : ∀ {v w : N.V} (p : WalkPath N.edge v w) (a : N.X v) (b₁ b₂ : N.X w),
      PathReach N p a b₁ → PathReach N p a b₂ → b₁ = b₂ := by
    intro v w p
    induction p with
    | nil _ => intro a b₁ b₂ h₁ h₂; exact h₁.symm.trans h₂
    | cons e rest ih =>
        intro a b₁ b₂ ⟨y₁, hR₁, hp₁⟩ ⟨y₂, hR₂, hp₂⟩
        have hy : y₁ = y₂ := hdet e a y₁ y₂ hR₁ hR₂
        subst hy
        exact ih y₁ b₁ b₂ hp₁ hp₂
  intro x
  constructor
  · rintro ⟨σ, hσu⟩
    rw [← hσu]
    exact global_section_implies_closed_walk_survival N σ u
  · intro hsurv
    obtain ⟨σ, hσu, _⟩ := spanning_tree_unique_descent N u x hsurv hconn
      (fun v y₁ y₂ h₁ h₂ => pathDet (hconn v) x y₁ y₂ h₁ h₂)
    exact ⟨σ, hσu⟩

end Aleph.Comparison
