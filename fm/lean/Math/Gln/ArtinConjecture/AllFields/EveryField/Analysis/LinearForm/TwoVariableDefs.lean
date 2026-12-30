import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.Defs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Ring
noncomputable section
namespace ArtinAllFields.EF.An
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa PowerSeries MC
variable {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (E : Edge p G) (R : Type) [CommRing R] [IsCNL R]

def Two : Type := Bdry ((maximalIdeal R).map (algebraMap R (𝕀 R G)) ⊔ augIdeal R⟦X⟧ {g | g ∈ E.D ∧ E.ℓ g = 1})
  (algebraMap R⟦X⟧ (𝕀 R G) X * (Iwasawa.of R⟦X⟧ E.γ - 1))

namespace Two
instance instCommRing : CommRing (Two E R) := inferInstanceAs (CommRing (Bdry _ _))
instance instAlgebra : Algebra R (Two E R) := inferInstanceAs (Algebra R (Bdry _ _))
def of : 𝕀 R G →+* Two E R := algebraMap _ (Bdry _ _)

variable [PComplete p R] (d : G →* Multiplicative ℤ_[p])

structure Maps where
  mc : Two E R →+* MC.𝔸 R G
  edge : Two E R →+* E.𝔸 (𝕆 R)
  here : E.𝔸 R →+* Two E R
  away : 𝕆 R →+* Two E R
  mc_of : ∀ a, mc (of E R a) = MC.inc R G
    (ArtinAllFields.Pt.ofChr (algebraMap R⟦X⟧ (𝕀 R G)) ((Units.map (algebraMap R⟦X⟧ (𝕀 R G)).toMonoidHom).comp ((onePow R).comp d) * univChar _ G) a)
  edge_of : ∀ a, edge (of E R a) = algebraMap _ _ (mapCoeff G (𝕆.of R) a)
  here_of : ∀ a : Iwasawa R G, here (algebraMap _ _ a) = of E R (mapCoeff G PowerSeries.C a)
  away_of : ∀ a, away (𝕆.of R a) = of E R (algebraMap _ _ a)

end Two
end ArtinAllFields.EF.An
