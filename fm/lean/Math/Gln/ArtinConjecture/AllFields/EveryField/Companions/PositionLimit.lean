import Gln.ArtinConjecture.AllFields.EveryField.Companions.HyperplaneJets
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.PositionFarTwists
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistRegularity.Main
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.DiagonalCharacters.Main
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {𝒯 : Torus K} {t : Bool} {C : CompleteFieldOverPadicComplex p}
  {Λ : Type} [CommRing Λ] [IsCNL Λ] [PComplete p Λ] {m : Emb p K → ℤ}
variable {ν σ : Type} [Fintype ν] [DecidableEq ν] [Fintype σ] [DecidableEq σ] {ι : Λ →+* C} (γ : Path 𝒯 t C m) (pt : IsPoint ι)

theorem Path.regular {r : MatRep K.fixingSubgroup ν Λ} {w} (o : IsOrd (r.map ι) w) (hi : High t m w) :
    Regular (γ.tay pt) (locTw 𝒯.π r) fun g => padicIntHom p _ (fixingCyclotomicCharacter g) :=
  ArtinAllFieldsProofs.TwistRegularityAtCentre.regular γ pt o hi

theorem Path.diag_constantCoeff_ne_zero {r : MatRep K.fixingSubgroup ν Λ} {w} (o : IsOrd (r.map ι) w) (hi : High t m w) (i) :
    ∀ e ≤ 1, ∃ g, (γ.tay pt (locTw 𝒯.π r g i i - padicIntHom p _ (fixingCyclotomicCharacter g) ^ e)).constantCoeff ≠ 0 :=
  fun _ he => ArtinAllFieldsProofs.DiagonalCharactersCentre.constantCoeff_diagonal_sub_cyclotomic_pow_ne_zero γ pt o hi i he
theorem Path.diag_ne {r : MatRep K.fixingSubgroup ν Λ} {w} (o : IsOrd (r.map ι) w) (hi : High t m w) (i) :
    ∀ e ≤ 1, ∃ g, γ.tay pt (locTw 𝒯.π r g i i - padicIntHom p _ (fixingCyclotomicCharacter g) ^ e) ≠ 0 :=
  fun e l => (γ.diag_constantCoeff_ne_zero pt o hi i e l).imp fun _ h z => h (by rw [z, map_zero])

end ArtinAllFields.EF.Companions₂
