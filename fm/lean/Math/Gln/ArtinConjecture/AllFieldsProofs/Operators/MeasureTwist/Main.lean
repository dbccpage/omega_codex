import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.UniversalCharacter
import Gln.ArtinConjecture.AllFieldsProofs.Operators.UniversalTwist.Gluing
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


variable (N) in
theorem univ_case [IsLocalRing (UnivRing p G)] [IsNoetherianRing (UnivRing p G)]
    [IsAdicComplete (maximalIdeal (UnivRing p G)) (UnivRing p G)] [PComplete p (UnivRing p G)] (hS : S.IsUniv)
    (hu : ∀ g, ((ArtinSoluble.Iwasawa.univChar (Z2 p) G g : UnivRing p G) - 1) ∈ maximalIdeal (UnivRing p G)) :
    ∃ v : Set (Z2 p)ˣ → E.𝔸 (UnivRing p G), IsUnitDist v ∧ ∀ U : Set (GL (Fin N) K), IsTest .univ U → ∀ α,
      E.twist (ArtinSoluble.Iwasawa.univChar (Z2 p) G) hu (mu F s S (UnivRing p G) (fun y => if y ∈ U then (1 : E.𝔸 (UnivRing p G)) else 0) α) =
        adic (E.𝕀 (UnivRing p G)) v fun z => mu F s S (UnivRing p G) (fun g => (ArtinSoluble.Iwasawa.univChar (Z2 p) G (S.π (cen N F z * g).det))⁻¹.val •
          E.twist (ArtinSoluble.Iwasawa.univChar (Z2 p) G) hu (if cen N F z * g ∈ U then (1 : E.𝔸 (UnivRing p G)) else 0)) α := by
  haveI : Module.Flat (Z2 p) (E.𝔸 (UnivRing p G)) := univ_flat (E := E)
  exact ArtinAllFieldsProofs.UniversalTwistGluing.glue F s N S (UnivRing p G) (ArtinSoluble.Iwasawa.univChar (Z2 p) G) hu
    (fun Z' χ hZ' f g hf hg hf' hg' i j => prop_univ F s N S hS hu Z' χ hZ' f g hf hg hf' hg' i j)
    (fun χ hχ h2 => exists_unit F s N S (UnivRing p G) _ hu χ hχ h2)

end ArtinAllFieldsProofs.CentralActionTwist
