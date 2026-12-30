import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.Dimension
namespace ArtinAllFields.BaseChange₃
open ArtinSoluble

variable {p : ℕ} (A : Type) {Γ : Type} [CommRing A] [CommGroup Γ] [TopologicalSpace Γ]

instance isRegularRing_iwasawa [IsFiniteZpModule p Γ] [IsMulTorsionFree Γ] [IsRegularLocalRing A] [PComplete p A] :
    IsRegularRing (Iwasawa A Γ) := RegularLocalRings.isRegularRing _

theorem ringKrullDim_iwasawa [Fact p.Prime] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A] {ι : Type} [Fintype ι]
    (e : Γ ≃ₜ* Multiplicative (ι → ℤ_[p])) : ringKrullDim (Iwasawa A Γ) = ringKrullDim A + Fintype.card ι := by
  classical
  rw [ringKrullDim_eq_of_ringEquiv (Iwasawa.coords A e).toRingEquiv, CA.ringKrullDim_mvPowerSeries]

example [IsFiniteZpModule p Γ] [IsMulTorsionFree Γ] (k : Type) [Field k] [CharP k p] : IsRegularRing (Iwasawa k Γ) := inferInstance

example [IsFiniteZpModule p Γ] [IsMulTorsionFree Γ] [IsDomain A] [IsDiscreteValuationRing A] [PComplete p A] :
    IsRegularRing (Iwasawa A Γ) := inferInstance

end ArtinAllFields.BaseChange₃
