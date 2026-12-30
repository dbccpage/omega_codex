import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.Assembly.FreeBasisStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.FoxMatrices
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.FoxData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.FoxMagnusCoordinates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.CuspFoxDerivatives
namespace AbsoluteGrothendieck.MagnusFoxCusps.FoxCalculus
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo
  AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.MagnusFoxCusps MvPowerSeries
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def fE (g m : ℕ) : Matrix (Fin (g * 2 + m)) (Fin (g * 2 + m)) ℤ_[p] :=
  Matrix.diagonal (Fin.append (fun _ : Fin (g * 2) => (1 : ℤ_[p])) fun _ : Fin m => 0)

def k0 (g m : ℕ) (f : padicIntMvPowerSeries p (g * 2 + m)) : padicIntMvPowerSeries p (g * 2 + m) :=
  galoisSubst p (fun _ => fE p g m) 1 f

def fQ (g m : ℕ) (c : Fin (g * 2) → ℤ_[p]) : padicIntMvPowerSeries p (g * 2 + m) :=
  ∏ j, onePlusXPadicPow p (ab m j) (c j)

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V]
  {ρ : H0 →* MulAut V} {g m : ℕ} {b : Fin (g * 2 + m) → (⊤ : Subgroup V)}
  (hg : IsFreeProPBasis p (⊤ : Subgroup V) (g * 2 + m) b) (hK : actionPreservesSubgroup p ρ H0 (⊤ : Subgroup V))

def fU (σ : padicInertiaSubgroup p) : Matrix (Fin (g * 2 + m)) (Fin (g * 2 + m)) (padicIntMvPowerSeries p (g * 2 + m)) :=
  (foxMatrix hg hK σ).map (k0 p g m)

def cuspCocycle (σ : padicInertiaSubgroup p) (c : Fin m) (j : Fin (g * 2)) : ℤ_[p] :=
  (((inertiaCyclotomicChar p σ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) *
    coeff (Finsupp.single (ab m j) 1) (fU p hg hK σ (cu g c) (cu g c))

def fa (σ : padicInertiaSubgroup p) : Matrix (Fin (g * 2 + m)) (Fin (g * 2 + m)) ℤ_[p] :=
  Matrix.of fun i j =>
    Fin.addCases (fun i' : Fin (g * 2) =>
        Fin.addCases (fun j' : Fin (g * 2) => abelianizationMatrix hg hK σ (ab m i') (ab m j'))
          (fun _ : Fin m => (0 : ℤ_[p])) j)
      (fun c : Fin m =>
        Fin.addCases (fun j' : Fin (g * 2) => -cuspCocycle p hg hK σ c j')
          (fun c' : Fin m => if c = c' then (1 : ℤ_[p]) else 0) j) i
end

def foxRelationVector (g m : ℕ) (j : Fin (g * 2 + m)) : padicIntMvPowerSeries p (g * 2 + m) :=
  Fin.addCases (fun i : Fin (g * 2) =>
      if (finProdFinEquiv.symm i).2 = 0 then -X (ab m (symplecticIndexSwap g i)) else X (ab m (symplecticIndexSwap g i)))
    (fun _ : Fin m => 1) j

end
end AbsoluteGrothendieck.MagnusFoxCusps.FoxCalculus
