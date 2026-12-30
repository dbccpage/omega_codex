import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.MeasureHypotheses
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.LargeModuli.Defs

namespace ArtinSoluble.R

open IsLocalRing Iwasawa

variable {p : ℕ} [Fact p.Prime] {D : Setting p}

variable (D) in
noncomputable def Setting.halfEps (A : Type) [CommRing A] [Algebra ℤ_[p] A] : D.GK →* Aˣ :=
  (Units.map (algebraMap ℤ_[p] A).toMonoidHom).comp D.sqrtEps

@[simp] theorem Setting.coe_halfEps (A : Type) [CommRing A] [Algebra ℤ_[p] A] (g : D.GK) :
    (D.halfEps A g : A) = algebraMap ℤ_[p] A (D.sqrtEps g) := rfl

structure MainRep (X : Slice D) where
  A : Type
  [commRing : CommRing A]
  [isDomain : IsDomain A]
  [isLocalRing : IsLocalRing A]
  [isNoetherianRing : IsNoetherianRing A]
  [isAdicComplete : IsAdicComplete (maximalIdeal A) A]
  [algebra : Algebra X.Λ A]
  [padic : Algebra ℤ_[p] A]
  [tower : IsScalarTower ℤ_[p] X.Λ A]
  [isLocalHom : IsLocalHom (algebraMap X.Λ A)]
  injective : Function.Injective (algebraMap X.Λ A)
  residue_surj : ∀ a : A, ∃ l : X.Λ, a - algebraMap X.Λ A l ∈ maximalIdeal A
  ρ : MatRep D.GK (ZMod p) A
  isRep : ρ.IsRep A D.pR
  ρ_N : ∀ g : D.GK, (g : 𝔾 p) ∈ D.N → ρ g = 1
  residual : ρ.map (residue A) = D.PermutationModuleBar _
  main : ∀ t b S, D.IsLarge S → D.CStable S → Associated (mapCoeff _ (algebraMap X.Λ A) (X.Θ t b S))
    ((D.univ (ρ.twist (D.halfEps A)) b S).SelmerDeterminant (Iwasawa A (Cl D.K.toSubgroup S)) (D.side t) S)

namespace MainRep

attribute [instance] commRing isDomain isLocalRing isNoetherianRing isAdicComplete algebra padic tower isLocalHom

variable {X : Slice D} (M : MainRep X)

instance : CharZero M.A := charZero_of_injective_algebraMap M.injective

theorem p_mem : (p : M.A) ∈ maximalIdeal M.A := M.isRep.p_mem

instance : PComplete p M.A := .of_mem _ M.p_mem

end MainRep

end ArtinSoluble.R
