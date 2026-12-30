import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.TraceFormGram

noncomputable section
open Matrix
namespace ProPGrothendieck.GrothendieckReductions.S
theorem tr_of (ni : NI) : TR := by
  intro G k k' _ _ _ _ f ρ r U u1 um h t
  have a := IR.span_eq_top_of_irreducible_monoid (S := {x | ∃ g, U g ∧ toLin' (ρ g) = x}) ⟨1, u1, by rw [map_one, toLin'_one]; rfl⟩
    (by rintro _ ⟨a, x, rfl⟩ _ ⟨b, y, rfl⟩; exact ⟨a * b, um a b x y, by rw [map_mul, toLin'_mul]; rfl⟩)
    fun W w => (ni G k ρ U).1 h W fun g u => w _ ⟨g, u, rfl⟩
  obtain ⟨x, m, d⟩ := (IR.span_top_iff_trace_gram_det_ne_zero (r := 2) (by simp)).1 a
  choose g u e using m
  obtain rfl : (fun i => toLin' (ρ (g i))) = x := funext e
  have b := (IR.span_top_iff_trace_gram_det_ne_zero (S := {x | ∃ g, U g ∧ toLin' (r g) = x}) (r := 2) (by simp)).2 ⟨fun i => toLin' (r (g i)), fun i => ⟨_, u i, rfl⟩, by
    rw [← map_ne_zero f, RingHom.map_det] at d
    convert d using 2
    ext i j
    simp only [RingHom.mapMatrix_apply, map_apply, of_apply, Module.End.mul_eq_comp, ← toLin'_mul, ← map_mul, trace_toLin'_eq]
    exact t _ (um _ _ (u j) (u i))⟩
  exact (ni G k' r U).2 fun W w => IR.irreducible_of_span_end_eq_top b W (by rintro _ ⟨g, u, rfl⟩; exact w g u)
end ProPGrothendieck.GrothendieckReductions.S
