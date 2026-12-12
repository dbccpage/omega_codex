import Aleph.«0.4.1.6.0.SignedCoordinateGauge»

/-!
# An explicit path and its edge-flip automorphism

Source: GS-000 Theorems 2 and 3. The graph has vertices `Fin 3` and undirected
edges with ordered endpoints `0 → 1` and `1 → 2`. The vertex flip `0 ↔ 2`
swaps the edges and reverses their endpoint orders. That map is the nontrivial element of this graph's
automorphism action on edges.

If an integer edge gauge is invariant under the flip, the two basis weights
agree, and the gauge is one scalar times the absolute-value sum. The equality
is derived from the vertex bijection. It is not an extra identification hypothesis.

AuthorityEffect: None.

Terms: the path edges, the vertex flip, and `CoordIntL1 2` are supplied.
-/

namespace Aleph.GraphAutomorphisms

open Aleph.SignedCoordinateGauge

def src : Fin 2 → Fin 3
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩

def tgt : Fin 2 → Fin 3
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩

def flipV : Fin 3 → Fin 3
  | ⟨0, _⟩ => ⟨2, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨0, by decide⟩

def flipE : Fin 2 → Fin 2
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨0, by decide⟩

theorem flipV_invol : ∀ v : Fin 3, flipV (flipV v) = v
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl

theorem flipE_invol : ∀ e : Fin 2, flipE (flipE e) = e
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- The vertex flip sends each edge to an edge. -/
theorem flip_preserves_edge (e : Fin 2) :
    src (flipE e) = flipV (tgt e) ∧ tgt (flipE e) = flipV (src e) := by
  have hv : e.val = 0 ∨ e.val = 1 := by omega
  rcases hv with hv | hv
  · have he : e = ⟨0, by decide⟩ := Fin.ext hv
    subst he
    decide
  · have he : e = ⟨1, by decide⟩ := Fin.ext hv
    subst he
    decide

def push (x : Fin 2 → Int) : Fin 2 → Int :=
  fun e => x (flipE e)

theorem push_basis_zero :
    push (basis ⟨0, by decide⟩) = basis ⟨1, by decide⟩ := by
  funext e
  match e with
  | ⟨0, _⟩ => simp [push, flipE, basis, ray]
  | ⟨1, _⟩ => simp [push, flipE, basis, ray]

/-- Theorem 2 for this path: flip invariance equates the two edge weights. -/
theorem path_orbit_weights_equal (A : CoordIntL1 2)
    (hinv : ∀ x, A.ν (push x) = A.ν x) :
    A.ν (basis ⟨0, by decide⟩) = A.ν (basis ⟨1, by decide⟩) := by
  have h := hinv (basis ⟨0, by decide⟩)
  rw [push_basis_zero] at h
  exact h.symm

/-- Theorem 3 for this edge-transitive pair: one orbit weight gives the
unweighted absolute sum. -/
theorem path_unweighted (A : CoordIntL1 2)
    (hinv : ∀ x, A.ν (push x) = A.ν x) (x : Fin 2 → Int) :
    A.ν x = A.ν (basis ⟨1, by decide⟩) * absSum x := by
  have hswap : ∀ i, A.ν (basis i) = A.ν (basis ⟨1, by decide⟩) := by
    intro i
    match i with
    | ⟨0, _⟩ => exact path_orbit_weights_equal A hinv
    | ⟨1, _⟩ => rfl
  exact coord_int_l1_scalar_of_swaps A hswap x

#print axioms path_orbit_weights_equal
#print axioms path_unweighted
#print axioms flip_preserves_edge

end Aleph.GraphAutomorphisms
