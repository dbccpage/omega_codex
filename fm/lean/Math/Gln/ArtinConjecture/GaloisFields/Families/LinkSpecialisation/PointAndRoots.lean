import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.PointExistence

set_option autoImplicit false

open scoped Classical NumberField Polynomial
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes
noncomputable section
namespace ArtinGaloisProofs.TamePointReduction
open ArtinGaloisProofs.TameLinkPieces

theorem heart_of (hP : PointX1) (hR : RootsStep) : Heart := by
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 S x₀ x₁ r₀ r₁ hAt d11 Q hQP auxDataAdmissible hrig h82 htemp Gm hGm ρ hρ K0 _
    hQ' hSol hF2
  obtain ⟨T1, Sr, i1, i2, i3, i4, sT, sO, u, o, t, H1, hall⟩ := hF2.ex
  obtain ⟨y, hy, hrel⟩ := hP p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 S x₀ x₁ r₀ r₁ hAt d11 Q hQP auxDataAdmissible hrig h82 Gm hGm ρ hρ
    K0 hQ' hSol T1 Sr sT sO u o t H1 hall
  exact hR p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 S x₀ x₁ r₀ r₁ hAt htemp Gm K0 hQ' hSol T1 Sr sT sO u o t H1 hall y hy hrel

end ArtinGaloisProofs.TamePointReduction
