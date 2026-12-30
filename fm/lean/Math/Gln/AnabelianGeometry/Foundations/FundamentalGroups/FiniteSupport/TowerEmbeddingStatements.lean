import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FiniteSupport.FactorisationSteps

noncomputable section

namespace PadicSections
namespace G
namespace FiniteSupportSections

open FunctionFieldLFunctionRoots HR

def ExistsClosureIsoOfRatFunc : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (k' : Type) [Field k'] [IsAlgClosed k']
    (e : AlgebraicClosure F ≃+* k'),
  ∃ (Ph : AlgebraicClosure (RatFunc k') ≃+* HE.Cl (RatFunc F))
    (ι : AlgebraicClosure F →+* HE.Cl (RatFunc F)),
    (∀ a : F, ι (algebraMap F (AlgebraicClosure F) a) =
      algebraMap (RatFunc F) (HE.Cl (RatFunc F)) (algebraMap F (RatFunc F) a)) ∧
    Ph (algebraMap (RatFunc k') (AlgebraicClosure (RatFunc k')) RatFunc.X) = HE.ratFuncVariableInClosure (F := F) ∧
    ∀ c : AlgebraicClosure F,
      Ph (algebraMap (RatFunc k') (AlgebraicClosure (RatFunc k')) (algebraMap k' (RatFunc k') (e c))) = ι c

def ClosureAutPreservesTower : Prop :=
  ∀ (l : ℕ) (k' : Type) [Field k'] [IsAlgClosed k'],
  ∀ σ : AlgebraicClosure (RatFunc k') ≃+* AlgebraicClosure (RatFunc k'),
    σ (algebraMap (RatFunc k') _ RatFunc.X) = algebraMap (RatFunc k') _ RatFunc.X →
    (∀ c : k', ∃ c' : k', σ (algebraMap (RatFunc k') _ (algebraMap k' (RatFunc k') c)) =
      algebraMap (RatFunc k') _ (algebraMap k' (RatFunc k') c')) →
    (∀ c' : k', ∃ c : k', σ (algebraMap (RatFunc k') _ (algebraMap k' (RatFunc k') c)) =
      algebraMap (RatFunc k') _ (algebraMap k' (RatFunc k') c')) →
    ∀ x ∈ MarkedLineTower l (a0 k'), σ x ∈ MarkedLineTower l (a0 k')

def TowerAutExtendsToClosure : Prop :=
  ∀ (l : ℕ) (k' : Type) [Field k'] [IsAlgClosed k'] (ps : MarkedLineTower l (a0 k') ≃+* MarkedLineTower l (a0 k')),
  ∃ σ : AlgebraicClosure (RatFunc k') ≃+* AlgebraicClosure (RatFunc k'),
    ∀ x : MarkedLineTower l (a0 k'), σ (x : AlgebraicClosure (RatFunc k')) = (ps x : AlgebraicClosure (RatFunc k'))

def TowerPlaceLiftsToClosure : Prop :=
  ∀ (l : ℕ) (k' : Type) [Field k'] [IsAlgClosed k'],
  ∀ W : towerPlace k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (ptS (a0 k')),
    (∃ w' : ValuationSubring (AlgebraicClosure (RatFunc k')),
      W.1 = w'.comap (MarkedLineTower l (a0 k')).val.toRingHom) ∧
    ∀ w' w'' : ValuationSubring (AlgebraicClosure (RatFunc k')),
      W.1 = w'.comap (MarkedLineTower l (a0 k')).val.toRingHom → W.1 = w''.comap (MarkedLineTower l (a0 k')).val.toRingHom →
      ∃ τ : AlgebraicClosure (RatFunc k') ≃+* AlgebraicClosure (RatFunc k'),
        (∀ x : MarkedLineTower l (a0 k'), τ (x : AlgebraicClosure (RatFunc k')) = x) ∧
        ∀ a, τ a ∈ w' ↔ a ∈ w''

def GaloisPreservesConstants : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (ι : AlgebraicClosure F →+* HE.Cl (RatFunc F)),
  (∀ a : F, ι (algebraMap F (AlgebraicClosure F) a) =
    algebraMap (RatFunc F) (HE.Cl (RatFunc F)) (algebraMap F (RatFunc F) a)) →
  ∀ (g : HE.GK (RatFunc F)) (c : AlgebraicClosure F), ∃ c' : AlgebraicClosure F, g (ι c) = ι c'

end FiniteSupportSections
end G
end PadicSections
