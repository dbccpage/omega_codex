import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.Defs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Pole.Generators
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.CohomologyCoordinates.LinearAlgebra
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.CohomologyCoordinates
open ArtinAllFieldsProofs.RankOneLaplace
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinAllFields.EF.MC ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open ArtinAllFields.EF.An (HolOn IsPt)
open ArtinAllFields.EF.LocalAtP (OfType IsOrd V2)
open scoped ArtinAllFields.EF.An
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}

theorem coord_of {χ : F.G →* Rˣ} {ι : 𝕆 R →+* C} (hι : IsPoint ι) (χ' : Chars 𝒯.G C)
    (hp : ((p : ℕ) : Iwasawa R 𝒯.G) ∈ maximalIdeal (Iwasawa R 𝒯.G))
    (hc : (locTw 𝒯.π (cpt (.ofChar χ) u)).Cont (Iwasawa R 𝒯.G))
    (h₀ : ∃ g₀, ev hι χ' (atU (RingHom.id _) ((locTw 𝒯.π (cpt (.ofChar χ) u)) g₀ () ())) ≠ 1)
    (h₁ : ∃ g₁, ev hι χ' (atU (RingHom.id _)
      ((locTw 𝒯.π (cpt (.ofChar χ) u)) g₁ - padicIntHom p (Iwasawa R 𝒯.G) ↑(fixingCyclotomicCharacter g₁) • 1).det) ≠ 0) :
    ∃ fs, IsCoord u (.ofChar χ) (ev hι χ') fs := by
  obtain ⟨g₀, h₀⟩ := h₀
  obtain ⟨g₁, h₁⟩ := h₁
  obtain ⟨m, n, D, uu, P, hn, hX⟩ := CohomologyPosition.CocycleGenerators.exists_presents hp hc (padicIntHom p _)
  obtain ⟨Xm, hX⟩ := hX g₁
  have hN : m + 2 * hu u + 1 ≤ n := by
    rw [hn]; simp only [Fintype.card_unit, mul_one, hu]
    have := Nat.mul_div_le (Module.finrank ℚ_[p] u.K) 2; omega
  obtain ⟨c, z, cyc, cyc', det⟩ := exists_coords (locTw 𝒯.π (cpt (.ofChar χ) u)) (atU (RingHom.id _)) (ev hι χ') P hX h₁ h₀ hN
  exact ⟨c, cyc, ⟨cyc', z, isUnit_iff_ne_zero.2 det⟩⟩
end ArtinAllFieldsProofs.CohomologyCoordinates
