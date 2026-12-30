import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.Main

namespace PadicSections.G.Mv.PlaceBelow₂

open PadicSections.B PadicSections.V

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E]

theorem ne_top [Algebra.IsAlgebraic F E] (W : HPlace k E) : W.1.comap (algebraMap F E) ≠ ⊤ := by
  intro htop
  have hall : ∀ c : F, algebraMap F E c ∈ W.1 := fun c => by
    have : c ∈ W.1.comap (algebraMap F E) := by rw [htop]; trivial
    exact this
  apply W.2.2
  rw [eq_top_iff]
  intro x _
  have hx : IsIntegral F x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  obtain ⟨p, hpm, hp⟩ := hx
  let φ : F →+* W.1 := (algebraMap F E).codRestrict W.1.toSubring hall
  have hxi : IsIntegral W.1 x := by
    refine ⟨p.map φ, hpm.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    have : (algebraMap W.1 E).comp φ = algebraMap F E := by
      ext c; rfl
    rw [this]; exact hp
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hxi
  rw [← hy]; exact y.2

def bl [Algebra.IsAlgebraic F E] (W : HPlace k E) : HPlace k F :=
  ⟨W.1.comap (algebraMap F E), fun c => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact W.2.1 c, ne_top W⟩

theorem place_over_bl [Algebra.IsAlgebraic F E] (W : HPlace k E) : PlaceLiesOver₅ W (bl (F := F) W) := rfl

theorem placeBelow_eq_of_over [Algebra.IsAlgebraic F E] {W : HPlace k E} {V : HPlace k F} (h : PlaceLiesOver₅ W V) :
    bl W = V := Subtype.ext h

end PadicSections.G.Mv.PlaceBelow₂
