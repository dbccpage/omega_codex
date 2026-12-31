import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreier.PrincipalPullback
import Gln.AnabelianGeometry.Foundations.FunctionFields.ArtinSchreierCurve.PlaceAtInfinity
noncomputable section
open Classical Polynomial
namespace PadicSections.G.ArtinSchreierPicard.ValuationAtInfinity
open PadicSections.B PadicSections.H PadicSections.G.ArtinSchreierPicard PadicSections.G.ArtinSchreierPicard.ArtinSchreierExistence₂ PadicSections.G.ArtinSchreierPicard.FunctionFieldMap

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem inf_w {l : ℕ} {Y w : F} (hA : IsArtinSchreierCurve (k := k) l Y w) (U : HPlace k F) (hU : Y ∉ U.1)
    (π : F) (hπ : IsUnif U π) : U.1.valuation w = U.1.valuation π ^ (-2 : ℤ) := by
  have : Fact l.Prime := ⟨hA.1⟩
  have := hA.2.2.1
  have : IsDomain (ArtinSchreierRing l k) := artinSchreier_ring_isDomain l k hA.2.1
  obtain ⟨x, rfl⟩ := Phi_surj hA π
  have hV : ArtinSchreierBaseCoord l k ∉ (pb hA U).1 := by
    change Phi hA (ArtinSchreierBaseCoord l k) ∉ U.1
    rw [phi_artinSchreierBaseCoord]; exact hU
  have hx := (ValuationPullbackPrincipal.unif_iff hA U x).2 hπ
  have hq2 : 2 ≤ l := hA.1.two_le
  have hodd : Odd l := hA.1.odd_of_ne_two hA.2.1
  have h1 := valuation_uniformizer_eq_poleValue_inv hq2 hodd _ hV x hx
  have h2 := (artinSchreierPoleValue_spec hq2 hodd _ hV).1
  have hx0 : x ≠ 0 := fun h => Voc_unif_ne_zero _ hx (by rw [h, map_zero])
  have e := (ValuationPullbackPrincipal.eq_iff hA U (ArtinSchreierRoot l k) x hx0 (-2)).1 ?_
  · rwa [Phi_s] at e
  rw [h1, ← h2, inv_zpow', neg_neg]
  norm_cast
end PadicSections.G.ArtinSchreierPicard.ValuationAtInfinity
