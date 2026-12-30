import Mathlib

noncomputable section
namespace PadicSections
namespace G
namespace NotMemAdjoinPower

open Polynomial IntermediateField

theorem not_mem_adjoin_pow {F E : Type} [Field F] [Field E] [Algebra F E] (p : ℕ) [Fact p.Prime]
    [CharP F p] {x : E} (hx : IsIntegral F x) (hs : ¬ IsSeparable F x) :
    x ∉ F⟮x ^ p⟯ := by
  intro hmem
  have hirr := minpoly.irreducible hx
  obtain ⟨-, g, hg, hge⟩ := ((minpoly F x).separable_or p hirr).resolve_left hs
  have hmon : g.Monic := by
    have h1 := minpoly.monic hx
    rw [← hge] at h1
    exact (Polynomial.monic_expand_iff (Fact.out : p.Prime).pos).1 h1
  have hroot : aeval (x ^ p) g = 0 := by
    rw [← Polynomial.expand_aeval, hge, minpoly.aeval]
  have hxp : IsIntegral F (x ^ p) := hx.pow p
  have hmin : minpoly F (x ^ p) = g := (minpoly.eq_of_irreducible_of_monic hg hroot hmon).symm
  have hle : F⟮x⟯ = F⟮x ^ p⟯ := by
    apply le_antisymm
    · rw [adjoin_simple_le_iff]; exact hmem
    · rw [adjoin_simple_le_iff]; exact pow_mem (mem_adjoin_simple_self F x) p
  have h1 := IntermediateField.adjoin.finrank hx
  have h2 := IntermediateField.adjoin.finrank hxp
  rw [hle, h2, hmin, ← hge, Polynomial.natDegree_expand] at h1
  have hpos : 0 < g.natDegree := Irreducible.natDegree_pos hg
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  nlinarith

end NotMemAdjoinPower
end G
end PadicSections
