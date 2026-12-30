import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.WideLevels
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.NormRelations.Tower
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Parameters.GenericLimitForm
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Construction.LocalModels
noncomputable section
namespace ArtinSoluble.L.Purity₂.Mod
open Fam
variable {p : ℕ} [Fact p.Prime]

namespace TowerClassicalPoints
scoped instance (priority := low) alg : NormedAlgebra (PadicAlgCl p) (Ultra ℂ_[p]) := .restrictScalars _ ℂ_[p] _
scoped instance : IsScalarTower (PadicAlgCl p) ℂ_[p] (Ultra ℂ_[p]) := .of_algebraMap_eq' rfl
end TowerClassicalPoints

variable (C : Type) [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedAlgebra (Ultra ℂ_[p]) C] {D : Setting p} (V : Values D.B D.basic) (𝔏 : Multivectors.Locals p)

abbrev toC (O : Coef p) : O.WW →+* C := (algebraMap (Ultra ℂ_[p]) C).comp O.WW.subtype

def HasMultivector₂ : Prop := ∀ (L : LimitField p) [D.B.Over L.toSubgroup] (le : L ≤ D.K) π O (h : IsLim D.B D.basic L π D.pR O)
  (J : Multivectors.Jet h.forms ℂ_[p] C), J.IsOne → ∀ b, Nonempty (Multivectors.Multivector C V 𝔏 h.forms (Ch.res (br D b) le) J.ι J.chars)

variable {C V 𝔏} {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ]

structure Point.IsAt (𝒯 : Fam.Tower D Λ) {y : Pt p Λ} {ι : y.C.WW →+* C} (P : Point V 𝔏 ι) {L : LimitField p} (h : Z.Reached D.toR L) : Prop where
  ok : P.Ok L.toSubgroup
  mem : y.x ∈ (𝒯.forms h).pts
  π_eq : P.π L = (𝒯.fam L h).π y.x
  theta : ∀ [D.B.Over L.toSubgroup] b S [Fact (IsLevel L.toSubgroup S)], D.pR ⊆ S → ∀ t,
    (edge D.B L S).spec y.f (𝒯.Θ h V b S t) = V.Θ (P.lim ok).forms (Ch.res (br D b) h.le) S t
  euler : ∀ w ∉ D.pR, P.H L.toSubgroup w = ((𝒯.fam L h).H w).map y.f

end ArtinSoluble.L.Purity₂.Mod
