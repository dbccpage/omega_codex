/-!
# Signed-graph gauge criterion (general, core-only)

AuthorityEffect: None.  Lean 4 core only: no imports, no Mathlib, no
`sorry`/`axiom`/`admit`.

This module mechanizes the general statement behind the triangle and
4-cycle instances in `FiniteSignCore.lean` and the triangle switching
normal form in `NormalFormLaws.lean` (NF-002), for the ledger claim
`FSP-SWITCHING-NORMAL-FORM` / `ORIGIN-001`: a diagonal sign gauge removes
every negative entry exactly when every cycle holonomy is `+1`.

Encoding.  A sign cochain is `σ : V → V → Bool`, `false = +1`, `true = -1`
(exponent of `-1`).  A vertex gauge `g : V → Bool` acts by
`σ'(u,v) = σ(u,v) xor g(u) xor g(v)`, which is conjugation of a real
matrix by `diag((-1)^(g v))` read on signs.  The theorem is stated for a
cochain defined on all ordered pairs (complete graph, loops included);
the sparse-graph form follows by the same root-path argument on each
connected component and is proved in prose in the accompanying note and
checked exhaustively for small graphs in `code/sign_exact/`.  Loops are
not a defect of the encoding: `σ(u,u)` is gauge-invariant, so a negative
diagonal entry can never be gauged away, and the triangle condition at
`(u,u,u)` says exactly that.

Two targets are distinguished.  Making every sign `+1` (removing negative
entries) needs every cycle product `+1`.  Making every off-diagonal sign
`-1` (stoquastic form) needs cycle product `(-1)^length`.  The two differ
exactly by the constant cochain `1`, a coboundary iff the graph is
bipartite; the triangle witnesses the difference.

The `Int` section is the additive (phase/winding) form: the same proof
works verbatim in any abelian group, in particular for `U(1)` phases
modulo `2π`, where the criterion is that every cycle phase sum vanish.
-/

namespace SignedGraphGauge

/-- Bool algebra, variable form so `cases` substitutes everywhere. -/
theorem xor_gauge_triangle (a b c d e f : Bool)
    (h1 : (a.xor (d.xor e)) = false) (h2 : (b.xor (e.xor f)) = false)
    (h3 : (c.xor (f.xor d)) = false) : ((a.xor b).xor c) = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp_all

theorem xor_root_gauge (a b c d e : Bool)
    (h : ((a.xor b).xor c) = false) (hsym : ((d.xor c).xor e) = false)
    (hloop : e = false) : (b.xor (a.xor d)) = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp_all

theorem xor_loop (e : Bool) (h : ((e.xor e).xor e) = false) : e = false := by
  cases e <;> simp_all

theorem xor_flip_gauge (a d e : Bool)
    (h : (a.xor (d.xor e)) = true) : ((a.xor true).xor (d.xor e)) = false := by
  cases a <;> cases d <;> cases e <;> simp_all

theorem xor_unflip_gauge (a d e : Bool)
    (h : ((a.xor true).xor (d.xor e)) = false) : (a.xor (d.xor e)) = true := by
  cases a <;> cases d <;> cases e <;> simp_all

theorem xor_flip_triangle (a b c : Bool)
    (h : (((a.xor true).xor (b.xor true)).xor (c.xor true)) = false) :
    ((a.xor b).xor c) = true := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem xor_unflip_triangle (a b c : Bool)
    (h : ((a.xor b).xor c) = true) :
    (((a.xor true).xor (b.xor true)).xor (c.xor true)) = false := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- Gauge action on a sign cochain. -/
def gauge {V : Type} (σ : V → V → Bool) (g : V → Bool) (u v : V) : Bool :=
  (σ u v).xor ((g u).xor (g v))

/-- Holonomy of a walk `a → b₁ → b₂ → …` given by the vertex list. -/
def holFrom {V : Type} (σ : V → V → Bool) (a : V) : List V → Bool
  | [] => false
  | b :: rest => (σ a b).xor (holFrom σ b rest)

/-- Last vertex of a walk starting at `a`. -/
def lastFrom {V : Type} (a : V) : List V → V
  | [] => a
  | b :: rest => lastFrom b rest

theorem lastFrom_append_singleton {V : Type} (a x : V) (l : List V) :
    lastFrom a (l ++ [x]) = x := by
  induction l generalizing a with
  | nil => rfl
  | cons b rest ih => exact ih (a := b)

/-- Open-walk holonomy changes only by the endpoint gauge values:
the interior vertex signs telescope. -/
theorem holFrom_gauge {V : Type} (σ : V → V → Bool) (g : V → Bool)
    (a : V) (l : List V) :
    holFrom (gauge σ g) a l =
      (holFrom σ a l).xor ((g a).xor (g (lastFrom a l))) := by
  induction l generalizing a with
  | nil =>
    show false = (false).xor ((g a).xor (g a))
    cases g a <;> rfl
  | cons b rest ih =>
    show ((σ a b).xor ((g a).xor (g b))).xor (holFrom (gauge σ g) b rest) = _
    rw [ih]
    show ((σ a b).xor ((g a).xor (g b))).xor
        ((holFrom σ b rest).xor ((g b).xor (g (lastFrom b rest)))) =
      ((σ a b).xor (holFrom σ b rest)).xor ((g a).xor (g (lastFrom b rest)))
    cases σ a b <;> cases holFrom σ b rest <;> cases g a <;> cases g b <;>
      cases g (lastFrom b rest) <;> rfl

/-- Closed-walk holonomy is gauge-invariant.  This is the obstruction:
a closed walk with holonomy `true` (product `-1`) can never be gauged
to all-`+1` signs. -/
theorem closed_holonomy_gauge_invariant {V : Type} (σ : V → V → Bool)
    (g : V → Bool) (a : V) (l : List V) :
    holFrom (gauge σ g) a (l ++ [a]) = holFrom σ a (l ++ [a]) := by
  rw [holFrom_gauge, lastFrom_append_singleton a a l]
  cases holFrom σ a (l ++ [a]) <;> cases g a <;> rfl

/-- The cycle criterion, complete-graph form.  A gauge making every sign
`+1` exists iff every triangle holonomy is `+1` (equivalently, by
`closed_holonomy_gauge_invariant` and decomposition into triangles,
every closed-walk holonomy is `+1`).  The gauge is constructed from a
root: `g v = σ r v`.  Symmetry `σ v r = σ r v` and `σ r r = false` are
not assumed; the triangle condition at `(r,v,r)` and `(r,r,r)` forces
them. -/
theorem gaugeable_iff_triangle {V : Type} (σ : V → V → Bool) (r : V) :
    (∃ g : V → Bool, ∀ u v, gauge σ g u v = false) ↔
    ∀ u v w, ((σ u v).xor (σ v w)).xor (σ w u) = false := by
  constructor
  · rintro ⟨g, hg⟩ u v w
    have h1 := hg u v
    have h2 := hg v w
    have h3 := hg w u
    unfold gauge at h1 h2 h3
    exact xor_gauge_triangle _ _ _ _ _ _ h1 h2 h3
  · intro htri
    refine ⟨fun v => σ r v, fun u v => ?_⟩
    have h := htri r u v
    have hsym := htri r v r
    have hloop := htri r r r
    unfold gauge
    exact xor_root_gauge _ _ _ _ _ h hsym (xor_loop _ hloop)

/-- Stoquastic target: a gauge making every sign `-1` exists iff every
triangle holonomy is `-1` (cycle product `(-1)^length` in general).
This is `gaugeable_iff_triangle` applied to the flipped cochain; on a
sparse graph it is read on edges only, loops excluded, since a diagonal
entry is gauge-invariant and is not part of the stoquastic condition. -/
theorem stoquastic_gaugeable_iff_triangle {V : Type} (σ : V → V → Bool)
    (r : V) :
    (∃ g : V → Bool, ∀ u v, gauge σ g u v = true) ↔
    ∀ u v w, ((σ u v).xor (σ v w)).xor (σ w u) = true := by
  have key := gaugeable_iff_triangle (fun u v => (σ u v).xor true) r
  constructor
  · intro h u v w
    have h' : ∃ g : V → Bool,
        ∀ u v, gauge (fun u v => (σ u v).xor true) g u v = false := by
      obtain ⟨g, hg⟩ := h
      exact ⟨g, fun u v => by
        have h1 := hg u v
        unfold gauge at h1 ⊢
        exact xor_flip_gauge _ _ _ h1⟩
    have htri := (key.mp h') u v w
    exact xor_flip_triangle _ _ _ htri
  · intro h
    have h' : ∀ u v w,
        (((σ u v).xor true).xor ((σ v w).xor true)).xor
          ((σ w u).xor true) = false := by
      intro u v w
      exact xor_unflip_triangle _ _ _ (h u v w)
    obtain ⟨g, hg⟩ := key.mpr h'
    exact ⟨g, fun u v => by
      have h1 := hg u v
      unfold gauge at h1 ⊢
      exact xor_unflip_gauge _ _ _ h1⟩

/-- Negative diagonal entries are gauge-invariant: no diagonal sign
gauge changes `σ u u`. -/
theorem loop_sign_invariant {V : Type} (σ : V → V → Bool) (g : V → Bool)
    (u : V) : gauge σ g u u = σ u u := by
  unfold gauge
  cases σ u u <;> cases g u <;> rfl

/-- The two targets genuinely differ: on a triangle with all signs `+1`
the all-`+1` gauge exists (identity) and the stoquastic gauge does not.
Bipartiteness is exactly the gap between the two criteria. -/
theorem triangle_targets_differ :
    (∃ g : Fin 3 → Bool,
      ∀ u v, gauge (fun _ _ => false) g u v = false) ∧
    ¬ ∃ g : Fin 3 → Bool,
      ∀ u v, gauge (fun _ _ => false) g u v = true := by
  constructor
  · exact ⟨fun _ => false, fun u v => rfl⟩
  · intro h
    have htri := (stoquastic_gaugeable_iff_triangle
      (fun _ _ => false) 0).mp h 0 1 2
    exact absurd htri (by decide)

/-! ## Additive phase form -/

/-- Gauge action on an additive phase cochain (winding numbers; the same
proof works in any abelian group, e.g. `U(1)` phases mod `2π`). -/
def phaseGauge {V : Type} (θ : V → V → Int) (φ : V → Int) (u v : V) : Int :=
  θ u v + φ v - φ u

/-- A phase gauge removing every phase exists iff every triangle phase
sum vanishes.  Antisymmetry `θ v r = -θ r v` is forced by the triangle
condition, not assumed. -/
theorem phase_gaugeable_iff_triangle {V : Type} (θ : V → V → Int) (r : V) :
    (∃ φ : V → Int, ∀ u v, phaseGauge θ φ u v = 0) ↔
    ∀ u v w, θ u v + θ v w + θ w u = 0 := by
  constructor
  · rintro ⟨φ, hφ⟩ u v w
    have h1 := hφ u v
    have h2 := hφ v w
    have h3 := hφ w u
    unfold phaseGauge at h1 h2 h3
    omega
  · intro htri
    refine ⟨fun v => -θ r v, fun u v => ?_⟩
    have h := htri r u v
    have hsym := htri r v r
    have hloop := htri r r r
    unfold phaseGauge
    show θ u v + (-θ r v) - (-θ r u) = 0
    omega

/-- Phase holonomy of a walk. -/
def phaseHolFrom {V : Type} (θ : V → V → Int) (a : V) : List V → Int
  | [] => 0
  | b :: rest => θ a b + phaseHolFrom θ b rest

/-- Open-walk phase holonomy changes only by endpoint phases. -/
theorem phaseHolFrom_gauge {V : Type} (θ : V → V → Int) (φ : V → Int)
    (a : V) (l : List V) :
    phaseHolFrom (phaseGauge θ φ) a l =
      phaseHolFrom θ a l + φ (lastFrom a l) - φ a := by
  induction l generalizing a with
  | nil => show (0 : Int) = 0 + φ a - φ a; omega
  | cons b rest ih =>
    show (θ a b + φ b - φ a) + phaseHolFrom (phaseGauge θ φ) b rest = _
    rw [ih]
    show (θ a b + φ b - φ a) + (phaseHolFrom θ b rest + φ (lastFrom b rest) - φ b) =
      (θ a b + phaseHolFrom θ b rest) + φ (lastFrom b rest) - φ a
    omega

/-- Closed-walk phase holonomy is gauge-invariant: a cycle whose phases
sum to a nonzero value mod `2π` is a genuine obstruction to removing
the phases by a diagonal unitary gauge, for that fixed basis. -/
theorem closed_phase_holonomy_gauge_invariant {V : Type}
    (θ : V → V → Int) (φ : V → Int) (a : V) (l : List V) :
    phaseHolFrom (phaseGauge θ φ) a (l ++ [a]) =
      phaseHolFrom θ a (l ++ [a]) := by
  rw [phaseHolFrom_gauge, lastFrom_append_singleton a a l]
  omega

#print axioms holFrom_gauge
#print axioms closed_holonomy_gauge_invariant
#print axioms gaugeable_iff_triangle
#print axioms stoquastic_gaugeable_iff_triangle
#print axioms loop_sign_invariant
#print axioms triangle_targets_differ
#print axioms phase_gaugeable_iff_triangle
#print axioms phaseHolFrom_gauge
#print axioms closed_phase_holonomy_gauge_invariant

end SignedGraphGauge
