import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.FunctionalEquation.Complex
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.FunctionalEquation.ToralPlaces
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.FunctionalEquation.Quotient

noncomputable section
namespace ArtinSoluble.L.Fam.FamilyFunctionalEquation
open Filter Topology
open Z (Form IsFieldSeq IsSetSeq IsPadicAvatar₂ los los_eventually_forall)
open ArtinGalois.Z (epsF)
open C.Zeta (pl grp)
variable {p : ℕ} [hp : Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {t : Bool} {k l : GQ → ℤ}
  {L : LimitField p} [B.Over L.toSubgroup] {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] {X : Z.Family B.toZ L A} {S U : Set (Place p)} [lev : Fact (IsLevel L.toSubgroup S)]
  {ν : Ch L} {per : ℤ → ℂ_[p]}
open Ultra
open C.Mix.MixedFunctionalEquation renaming sq → sets
open C.Mix.MixedFunctionalEquation (sq_spec sq_eq)

variable (W t X S U ν per) in
def Deep : Prop := ∃ v : Iwasawa A (Cl L.toSubgroup S), IsUnit v ∧ ∀ x ∈ X.pts, ∃ κ : ℕ → ℂ_[p], ∀ χ χ' k, IsLift B (tw ν χ) χ' k → Crit B W t k →
  (∃ n : ℕ, Z.UnrOut (pPlaces p) ⇑(tw ν χ ^ p ^ n)) → (∃ y, HasL B (X.π x) per (pPlaces p) (tw ν χ) y) →
  ∃ y a u, HasLim (fun m => NormalizedLValue B per (twist B (X.π x m) (χ' m)) (sets U m)) y ∧ HasLim a y ∧ HasLim u (ev x v χ) ∧
    ∀ᶠ m in NatHyperfilter, Rel B (twist B (X.π x m) (χ' m)) (sets U m) per (a m) (κ m * u m)

theorem setSeq_p : IsSetSeq (pPlaces p) fun _ => {v | v.char = p} := fun _ => char_iff

end ArtinSoluble.L.Fam.FamilyFunctionalEquation
