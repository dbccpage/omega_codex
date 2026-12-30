import Gln.ArtinConjecture.AllFields.EveryField.Companions.Rationality.GaloisAction
noncomputable section
open scoped Classical PowerSeries
namespace ArtinAllFields.EF.Companions₂.OrderRationality
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing
open ArtinSoluble.L.Loc (Z2 Curve Model)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers Pole)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {M : Model 𝔈 K} {𝒯 : Torus K} {t : Bool}
  {C : CompleteFieldOverPadicComplex p} {m : Emb p K → ℤ} {𝒱 : ArtinSoluble.L.Loc.Weight N} {I : Type}

theorem ratio_mem {f f' : GL (Fin N) K → Z2 p} (h : IsRow M t m 𝒱 f) (h' : IsRow M t m 𝒱 f') {χ} (mem : χ ∈ 𝒯.hyp t (cp p) m) (rat : ∀ g, (χ g).1 ∈ CompletedUnramifiedIntegers p K) (α β) :
    vec M t f α χ / vec M t f' β χ ∈ ArtinSoluble.C.Rec.CompletedUnramifiedField p K := ratio_mem' h h' mem rat α β

end ArtinAllFields.EF.Companions₂.OrderRationality
