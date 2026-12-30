import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierReduction.TranscendenceStatement
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierCurve.Irreducible

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B

theorem artinSchreier_transcendental_z (p : ℕ) (hp : 1 < p) (K Y : Type) [Field K] [Field Y] [Algebra K Y]
    (M : ℕ) (c : K) (z y : Y) (hfun : IsFunField K Y)
    (hrel : y ^ p - y = z ^ (2 * M) + algebraMap K Y c * z ^ M)
    (hgen : ∀ a : Y, a ∈ IntermediateField.adjoin K ({z, y} : Set Y)) : Transcendental K z := by
  intro hza
  have hzL : z ∈ algebraicClosure K Y := mem_algebraicClosure_iff.2 hza
  have hbL : z ^ (2 * M) + algebraMap K Y c * z ^ M ∈ algebraicClosure K Y :=
    add_mem (pow_mem hzL _) (mul_mem ((algebraicClosure K Y).algebraMap_mem c) (pow_mem hzL _))
  have hyS : IsAlgebraic (algebraicClosure K Y) y := by
    refine ⟨X ^ p - X - C ⟨_, hbL⟩, (monic_X_pow_sub_X_sub_C p hp _).ne_zero, ?_⟩
    simp only [map_sub, map_pow, aeval_X, aeval_C]
    rw [sub_eq_zero, hrel]
    rfl
  have hyL : y ∈ algebraicClosure K Y := mem_algebraicClosure_iff.2 (hyS.restrictScalars K)
  have hall : ∀ a : Y, a ∈ algebraicClosure K Y := fun a =>
    (IntermediateField.adjoin_le_iff.2 (by
      intro x hx
      rcases hx with rfl | rfl
      exacts [hzL, hyL])) (hgen a)
  obtain ⟨x, hx, -⟩ := hfun.2.1
  exact hx (mem_algebraicClosure_iff.1 (hall x))

theorem transcendence_and_constant_transfer : TranscendenceAndConstantTransfer := by
  refine ⟨fun p hp K Y _ _ _ M c z y hfun hrel hgen =>
    artinSchreier_transcendental_z p hp K Y M c z y hfun hrel hgen, ?_⟩
  intro k L Y₀ _ _ _ _ e z₀ y₀
  letI : Algebra k Y₀ := ((algebraMap L Y₀).comp e.toRingHom).toAlgebra
  refine ⟨fun ht ⟨q, hq0, hq⟩ => ht ⟨q.map (e : k →+* L), ?_, ?_⟩, fun hg a => ?_⟩
  · exact (Polynomial.map_ne_zero_iff e.injective).2 hq0
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hq
  · have hr : Set.range (algebraMap k Y₀) = Set.range (algebraMap L Y₀) := by
      ext b
      constructor
      · rintro ⟨u, rfl⟩; exact ⟨e u, rfl⟩
      · rintro ⟨u, rfl⟩
        refine ⟨e.symm u, ?_⟩
        change algebraMap L Y₀ (e (e.symm u)) = _
        rw [RingEquiv.apply_symm_apply]
    have h1 := hg a
    rw [← IntermediateField.mem_toSubfield, IntermediateField.adjoin_toSubfield] at h1 ⊢
    rwa [hr]

end G
end PadicSections
