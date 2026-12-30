import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.UniversalCharacter
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFieldsProofs.CentralActionTwist
open ArtinAllFields.EF.Op
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
open ArtinSoluble.C.Rec (Pole)
open ArtinAllFields.Kron (IsTest IsDist)
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool) {N : ℕ}
  [NeZero N] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E)


theorem univ_flat [IsLocalRing (UnivRing p G)] [IsNoetherianRing (UnivRing p G)]
    [IsAdicComplete (maximalIdeal (UnivRing p G)) (UnivRing p G)] [PComplete p (UnivRing p G)] : Module.Flat (Z2 p) (E.𝔸 (UnivRing p G)) := by
  have : Module.Flat (Z2 p) (UnivRing p G) := inferInstance
  have : IsScalarTower (Z2 p) (UnivRing p G) (E.𝔸 (UnivRing p G)) := .of_algebraMap_eq fun z => by
    rw [IsScalarTower.algebraMap_apply (Z2 p) (ArtinSoluble.Iwasawa (UnivRing p G) G) (E.𝔸 (UnivRing p G)),
      IsScalarTower.algebraMap_apply (UnivRing p G) (ArtinSoluble.Iwasawa (UnivRing p G) G) (E.𝔸 (UnivRing p G)),
      IsScalarTower.algebraMap_apply (Z2 p) (UnivRing p G) (ArtinSoluble.Iwasawa (UnivRing p G) G)]
  exact Module.Flat.trans (Z2 p) (UnivRing p G) _

end ArtinAllFieldsProofs.CentralActionTwist
