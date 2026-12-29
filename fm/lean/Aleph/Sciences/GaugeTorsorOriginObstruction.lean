import Mathlib.Algebra.Torsor.Basic

/-!
# AlephExternal.Sciences.Physics.Quantum.Gauge.GaugeTorsorOriginObstruction

Moved verbatim from `fm/lean/Sciences/Physics/Quantum/Gauge/GaugeTorsorOriginObstruction.lean` (pin `abc966fa`) when the
`fm/lean/Sciences` folder was eliminated (no shims). Route: aleph-external-substantive-mathlib.
AuthorityEffect: None. Original sha256: 0c873823924e5ac8ecf3f2a7d5fca752c3c82a491bf733ef67c608a7ecf641d8
-/

/-!
The heap argument on PDF p. 55 of the supplied gauge manuscript does not
select an origin. We use Mathlib's existing additive torsor, rather than
introducing a replacement affine or connection structure.

These results concern the stated algebraic inference. They do not exclude a
distinguished connection after a metric, symmetry condition, or other datum
has been supplied. No differential-geometric classification is asserted.
-/
namespace GaugeTorsorOriginObstruction

variable {G P : Type*} [AddCommGroup G] [AddTorsor G P]

/-- Translating every input preserves the ternary torsor operation. -/
theorem translation_preserves_heap (g : G) (p q r : P) :
    (((g +ᵥ p) -ᵥ (g +ᵥ q) : G) +ᵥ (g +ᵥ r)) =
      g +ᵥ ((p -ᵥ q : G) +ᵥ r) := by
  simp only [vadd_vsub_vadd_cancel_left, ← add_vadd]
  rw [add_comm]

/-- Every nonzero translation moves every point of the torsor. -/
theorem nonzero_translation_moves (g : G) (hg : g ≠ 0) (p : P) :
    g +ᵥ p ≠ p := by
  intro h
  have difference := congrArg (fun q : P => (q -ᵥ p : G)) h
  exact hg (by simpa using difference)

/-- There is no origin invariant under all translations in a nontrivial torsor. -/
theorem no_translation_invariant_origin [Nontrivial G] :
    ¬ ∃ p : P, ∀ g : G, g +ᵥ p = p := by
  rintro ⟨p, hp⟩
  obtain ⟨g, hg⟩ := exists_ne (0 : G)
  exact nonzero_translation_moves g hg p (hp g)

/-- Choosing a point does give the two identity laws; this does not select it. -/
theorem every_chosen_point_has_identity_laws (e p : P) :
    (e -ᵥ e : G) +ᵥ p = p ∧ (p -ᵥ e : G) +ᵥ e = p := by
  simp

end GaugeTorsorOriginObstruction

#print axioms GaugeTorsorOriginObstruction.translation_preserves_heap
#print axioms GaugeTorsorOriginObstruction.nonzero_translation_moves
#print axioms GaugeTorsorOriginObstruction.no_translation_invariant_origin
#print axioms GaugeTorsorOriginObstruction.every_chosen_point_has_identity_laws
