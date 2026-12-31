import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Places
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Tower
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles
open Filter Chars Multivectors

variable {p : ℕ} [Fact p.Prime] {C : Type} [NontriviallyNormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [IsAlgClosed C] [IsScalarTower ℚ_[p] (PadicAlgCl p) C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C]
  {D : Setting p} (S : Lev D) (L : D.Layer) (Q : Finset D.Probe)

variable {L Q}

section
variable {S} {l : Cl L.U.toSubgroup (S.plus Q) →ₜ* Multiplicative ℤ_[p]}

end

variable (Q) in
theorem hasPrim {Λ : Type} [CommRing Λ] [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ]
    [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [Fam.IsIso D.B] (𝒯 : Fam.Tower D Λ) {V : Fam.Values D.B D.basic} (hV : V.Laws)
    (prim : Fam.Prim D V (𝒯.forms (Z.reached_K _))) (mu : ∃ ζ : Λ, IsPrimitiveRoot ζ p) (h : Z.Reached D.toR L.U) :
    HasPrim V (𝒯.forms h) (Fam.Ch.res (Fam.br D false) h.le) (S.plus Q) :=
  let ⟨T, _, i, le, _, k⟩ := 𝒯.exists_primitive h hV (S.plus Q) prim mu (AnticyclotomicPlaces.pReached L)
  ⟨T, i, le, k false⟩

end ArtinSoluble.L.LagrangianBundles
