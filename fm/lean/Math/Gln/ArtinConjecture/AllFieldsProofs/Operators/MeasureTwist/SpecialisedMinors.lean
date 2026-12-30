import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.TwoMaps
import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.CentreAction
import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.ProportionalityLemma
import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.UniversalCharacter
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Systems.ShearAlgebra
import Gln.ArtinConjecture.AllFieldsProofs.Operators.SpecialisedMinors.Lemmas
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
theorem spec_minor [IsLocalRing (UnivRing p G)] [IsNoetherianRing (UnivRing p G)]
    [IsAdicComplete (maximalIdeal (UnivRing p G)) (UnivRing p G)] [PComplete p (UnivRing p G)]
    (hu : ∀ g, ((ArtinSoluble.Iwasawa.univChar (Z2 p) G g : UnivRing p G) - 1) ∈ maximalIdeal (UnivRing p G)) (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] [PComplete p O]
    [Algebra (Z2 p) O] [Module.Finite (Z2 p) O]
    (ψ : UnivRing p G →+* O) [IsLocalHom ψ] (hψ : ∀ z : Z2 p, ψ (algebraMap _ _ z) = algebraMap _ O z)
    (hO : ∀ g, (((Units.map ψ.toMonoidHom).comp (ArtinSoluble.Iwasawa.univChar (Z2 p) G) g : Oˣ) : O) - 1 ∈ maximalIdeal O)
    (Z' : OpenSubgroup (Z2 p)ˣ) (χ : (Z2 p)ˣ →* ℂ_[p]ˣ) (V W : Set (GL (Fin N) K)) (hV : IsTest .univ V) (hW : IsTest .univ W)
    (i j : Pole p (F.Idx N)) : letI := act F N; LinearMap.rTensor ℂ_[p] (specLin ψ hψ)
      (twSum₂ Z' χ (mE F s N S (UnivRing p G) (ArtinSoluble.Iwasawa.univChar (Z2 p) G) hu) (fun x => if x ∈ V then (1 : E.𝔸 (UnivRing p G)) else 0) i *
        twSum₂ Z' χ (mT F s N S (UnivRing p G) (ArtinSoluble.Iwasawa.univChar (Z2 p) G) hu) (fun x => if x ∈ W then (1 : E.𝔸 (UnivRing p G)) else 0) j -
       twSum₂ Z' χ (mT F s N S (UnivRing p G) (ArtinSoluble.Iwasawa.univChar (Z2 p) G) hu) (fun x => if x ∈ V then (1 : E.𝔸 (UnivRing p G)) else 0) i *
        twSum₂ Z' χ (mE F s N S (UnivRing p G) (ArtinSoluble.Iwasawa.univChar (Z2 p) G) hu) (fun x => if x ∈ W then (1 : E.𝔸 (UnivRing p G)) else 0) j) =
      twSum₂ Z' χ (mE F s N S O ((Units.map ψ.toMonoidHom).comp (ArtinSoluble.Iwasawa.univChar (Z2 p) G)) hO) (fun x => if x ∈ V then (1 : E.𝔸 O) else 0) i *
        twSum₂ Z' χ (mT F s N S O ((Units.map ψ.toMonoidHom).comp (ArtinSoluble.Iwasawa.univChar (Z2 p) G)) hO) (fun x => if x ∈ W then (1 : E.𝔸 O) else 0) j -
       twSum₂ Z' χ (mT F s N S O ((Units.map ψ.toMonoidHom).comp (ArtinSoluble.Iwasawa.univChar (Z2 p) G)) hO) (fun x => if x ∈ V then (1 : E.𝔸 O) else 0) i *
        twSum₂ Z' χ (mE F s N S O ((Units.map ψ.toMonoidHom).comp (ArtinSoluble.Iwasawa.univChar (Z2 p) G)) hO) (fun x => if x ∈ W then (1 : E.𝔸 O) else 0) j := by
  let _ := act F N
  have hc : ∀ V : Set (GL (Fin N) K), IsTest .univ V → ∀ c : (Z2 p)ˣ,
      IsCont (E.𝕀 (UnivRing p G)) fun x : GL (Fin N) K => if c • x ∈ V then (1 : E.𝔸 (UnivRing p G)) else 0 := by
    intro V hV c
    have h := (IsCont.of_isSchwartz (I := E.𝕀 (UnivRing p G)) (ArtinAllFields.Cx.Lc.IsSch.ite hV (1 : E.𝔸 (UnivRing p G)))).translate (cen N F c) 1
    simp only [mul_one] at h
    exact h
  have hs : ∀ (V : Set (GL (Fin N) K)) (c : (Z2 p)ˣ),
      (fun x : GL (Fin N) K => E.spec ψ (if c • x ∈ V then (1 : E.𝔸 (UnivRing p G)) else 0)) =
        fun x => if c • x ∈ V then (1 : E.𝔸 O) else 0 := by
    intro V c
    funext x
    split_ifs <;> simp
  rw [ArtinAllFieldsProofs.SpecialisationCommutes.rTensor_minor,
    ArtinAllFieldsProofs.SpecialisationCommutes.rTensor_twSum (specLin ψ hψ) Z' χ (mE F s N S (UnivRing p G) (ArtinSoluble.Iwasawa.univChar (Z2 p) G) hu) (mE F s N S O ((Units.map ψ.toMonoidHom).comp (ArtinSoluble.Iwasawa.univChar (Z2 p) G)) hO)
      (fun x => if x ∈ V then (1 : E.𝔸 (UnivRing p G)) else 0) (fun x => if x ∈ V then (1 : E.𝔸 O) else 0) i
      (fun c => (ArtinAllFieldsProofs.SpecialisationCommutes.specialisation_comm_secondTwistMap F s N S ψ hψ _ hu hO (hc V hV c) i).trans (by rw [hs V c])),
    ArtinAllFieldsProofs.SpecialisationCommutes.rTensor_twSum (specLin ψ hψ) Z' χ (mT F s N S (UnivRing p G) (ArtinSoluble.Iwasawa.univChar (Z2 p) G) hu) (mT F s N S O ((Units.map ψ.toMonoidHom).comp (ArtinSoluble.Iwasawa.univChar (Z2 p) G)) hO)
      (fun x => if x ∈ W then (1 : E.𝔸 (UnivRing p G)) else 0) (fun x => if x ∈ W then (1 : E.𝔸 O) else 0) j
      (fun c => (ArtinAllFieldsProofs.SpecialisationCommutes.specialisation_comm_firstTwistMap F s N S ψ hψ _ hu hO (hc W hW c) j).trans (by rw [hs W c])),
    ArtinAllFieldsProofs.SpecialisationCommutes.rTensor_twSum (specLin ψ hψ) Z' χ (mT F s N S (UnivRing p G) (ArtinSoluble.Iwasawa.univChar (Z2 p) G) hu) (mT F s N S O ((Units.map ψ.toMonoidHom).comp (ArtinSoluble.Iwasawa.univChar (Z2 p) G)) hO)
      (fun x => if x ∈ V then (1 : E.𝔸 (UnivRing p G)) else 0) (fun x => if x ∈ V then (1 : E.𝔸 O) else 0) i
      (fun c => (ArtinAllFieldsProofs.SpecialisationCommutes.specialisation_comm_firstTwistMap F s N S ψ hψ _ hu hO (hc V hV c) i).trans (by rw [hs V c])),
    ArtinAllFieldsProofs.SpecialisationCommutes.rTensor_twSum (specLin ψ hψ) Z' χ (mE F s N S (UnivRing p G) (ArtinSoluble.Iwasawa.univChar (Z2 p) G) hu) (mE F s N S O ((Units.map ψ.toMonoidHom).comp (ArtinSoluble.Iwasawa.univChar (Z2 p) G)) hO)
      (fun x => if x ∈ W then (1 : E.𝔸 (UnivRing p G)) else 0) (fun x => if x ∈ W then (1 : E.𝔸 O) else 0) j
      (fun c => (ArtinAllFieldsProofs.SpecialisationCommutes.specialisation_comm_secondTwistMap F s N S ψ hψ _ hu hO (hc W hW c) j).trans (by rw [hs W c]))]

end ArtinAllFieldsProofs.CentralActionTwist
