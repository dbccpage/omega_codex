import Gln.ArtinConjecture.AllFields.EveryField.Companions.HyperplaneJets
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.AlgebraicWeights
noncomputable section
open scoped Classical PowerSeries
namespace ArtinAllFields.EF.Companions₂.OrderRationality
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing
open ArtinSoluble.L.Loc (Z2 Curve Model)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers Pole)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {M : Model 𝔈 K} {𝒯 : Torus K} {t : Bool}
  {C : CompleteFieldOverPadicComplex p} {m : Emb p K → ℤ} {𝒱 : ArtinSoluble.L.Loc.Weight N} {I : Type}

variable (p) in
abbrev cp : CompleteFieldOverPadicComplex p := ⟨ℂ_[p]⟩

def quo (f : GL (Fin N) K → Z2 p) (χ : Chars 𝒯.G C) (x : GL (Fin N) K) : C := (χ (𝒯.S.π x.det) : C)⁻¹ * algebraMap ℂ_[p] C (f x : PadicAlgCl p)
variable (M t) in
def vec (f : GL (Fin N) K → Z2 p) (α : Pole p (M.Idx N)) (χ : Chars 𝒯.G C) : C := An.tt M t (quo f χ) α

variable (M t m 𝒱) in
structure IsRow (f : GL (Fin N) K → Z2 p) : Prop where
  mem : f ∈ Vec.lat K (Z2 p) 𝒱
  neb : An.HasNebentypus M 𝒱 1 f
  pos : ∀ σ ∈ cmType K t, 1 - 𝒱.low ≤ m σ

end ArtinAllFields.EF.Companions₂.OrderRationality
