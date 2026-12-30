import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.Defs
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.CentreConditions.IndependentConditions
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Lemmas
import Gln.ArtinConjecture.AllFields.EveryField.Companions.PositionLimit
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.RegularTaylorPoint
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinAllFields.EF.MC ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open ArtinAllFields.EF.An (HolOn IsPt)
open ArtinAllFields.EF.LocalAtP (OfType IsOrd V2)
open scoped ArtinAllFields.EF.An
open ArtinAllFieldsProofs.RankOneLaplace
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {j : CompletedUnramifiedIntegers p u.K →+* R}
variable [Algebra (Z2 p) R]

theorem regular_tay {χ : F.G →* Rˣ} {k : ℤ} {ι : 𝕆 R →+* C} (pt : IsCoefficientCompatiblePoint (baseCoefficientHom j) ι) {m : Emb p u.K → ℤ} (hi : High t m ![k])
    (γ : Path 𝒯 t C m) {V : MatRep u.K.fixingSubgroup Unit C} (o : IsOrd V (fun _ => k))
    (hV : ∀ g, V g () () = restrictToBase ι (χ (B.loc F.K u.emb g))) :
    Regular (atU (γ.tay pt.point)) (locTw 𝒯.π (cpt (.ofChar χ) u)) fun g => padicIntHom p _ (fixingCyclotomicCharacter g) := by
  have pt' : IsPoint (restrictToBase ι) := (isPoint_restrictToBase₂ pt.point).1
  have hVe : (cpt (.ofChar χ) u).map (restrictToBase ι) = V := by
    ext g a b
    cases a; cases b
    rw [hV g]
    simp [cpt, MatRep.map, MatRep.pull, MatRep.ofChar, MatRep.twist]
  have hi' : High t m (fun _ : Unit => k) := fun σ hσ _ => by simpa using hi σ hσ 0
  rw [γ.atU_taylor pt.point pt']
  exact γ.regular pt' (hVe ▸ o) hi'

end ArtinAllFieldsProofs.RegularTaylorPoint
