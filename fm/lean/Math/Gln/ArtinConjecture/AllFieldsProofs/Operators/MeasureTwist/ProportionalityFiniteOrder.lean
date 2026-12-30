import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.UniversalCharacter
import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.CentreAction
import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.ProportionalityLemma
import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.MinorsOnIndicators
import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.FiniteOrderSeparation
import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.MinorVanishing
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
theorem prop_univ [IsLocalRing (UnivRing p G)] [IsNoetherianRing (UnivRing p G)]
    [IsAdicComplete (maximalIdeal (UnivRing p G)) (UnivRing p G)] [PComplete p (UnivRing p G)] (hS : S.IsUniv)
    (hu : ∀ g, ((ArtinSoluble.Iwasawa.univChar (Z2 p) G g : UnivRing p G) - 1) ∈ maximalIdeal (UnivRing p G))
    (Z' : OpenSubgroup (Z2 p)ˣ) (χ : (Z2 p)ˣ →* ℂ_[p]ˣ) (hZ' : (Z' : Subgroup (Z2 p)ˣ) ≤ χ.ker)
    (f g : GL (Fin N) K → E.𝔸 (UnivRing p G)) (hf : IsCc f) (hg : IsCc g)
    (hf' : ∀ z ∈ Z', ∀ x, f (cen N F z * x) = f x) (hg' : ∀ z ∈ Z', ∀ x, g (cen N F z * x) = g x) (i j : Pole p (F.Idx N)) :
    letI := act F N
    let mE := fun (f : GL (Fin N) K → E.𝔸 (UnivRing p G)) α => mu F s S (UnivRing p G)
      (fun g => (ArtinSoluble.Iwasawa.univChar (Z2 p) G (S.π g.det))⁻¹.val • E.twist (ArtinSoluble.Iwasawa.univChar (Z2 p) G) hu (f g)) α
    let mT := fun (f : GL (Fin N) K → E.𝔸 (UnivRing p G)) α => E.twist (ArtinSoluble.Iwasawa.univChar (Z2 p) G) hu (mu F s S (UnivRing p G) f α)
    twSum₂ Z' χ mE f i * twSum₂ Z' χ mT g j = twSum₂ Z' χ mT f i * twSum₂ Z' χ mE g j := by
  refine red_ind F s N S (UnivRing p G) (ArtinSoluble.Iwasawa.univChar (Z2 p) G) hu Z' χ hZ' (fun V W hV hW hV' hW' i j => ?_) f g hf hg hf' hg' i j
  letI := act F N
  exact sub_eq_zero.1 (sep _ fun O _ _ _ _ _ _ _ ι hι hp hz ψ _ hψ hfin =>
    pt_minor F s N S hS hu Z' χ hZ' V W hV hW hV' hW' i j O ι hι hp hz ψ hψ hfin)

end ArtinAllFieldsProofs.CentralActionTwist
