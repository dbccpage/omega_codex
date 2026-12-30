import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreNebentypus.Deformations
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.TypeAndThorneRelation
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.TameRelation
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.RegularFunctions
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Gln.Functoriality.SmallRank.Statements.SerreConjecture.PrimeFieldTame
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.LiftingAtRepresentatives
import Gln.Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.DecompositionGroupFamilies
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.DimensionCount
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineLiftingRings.Dimension
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
open PolarisedDeformation (integralCyclotomicChar Pt V van IsGeometricallyIrreducibleSet quotientKrullDim Lim Big Pol IsUnitaryConjSelfDual Fd kp Sph FieldTower₃ Spl tn eta)
open AutomorphicRepresentationsGL (Cusp)
open EllipticTateModule (IsOpenKernelHom IsValuationRingOf)
open TotallyRealModularity.SerreNebentypus (eQ eO IsTeichmullerCharacter dI)
open TotallyRealModularity.G (IsResiduallyAutomorphicOverCM LargeResidualData HasLargeImage₂ PotCrystallineOddWeightRep ResidualPotentialAutomorphy LgK entriesInPrimeField)
open AutomorphyLifting.E (Known IsAttachedHalfExponent hf IsPlaceCMType InfinityTypeMatchesHodgeTate htx HarrisFieldsEveryRank Fil stepProductWeight)
noncomputable section
namespace TotallyRealModularity.H
variable {l : ℕ} [Fact l.Prime]
def AutomorphyLiftingFiniteness : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι (π' : Cusp K (Fin a)) (R' : Rep a (Ol l))
  (T₁ : Finset (Ideal Zb)), Known K ι π' R' → Big K (red R') → PolarisedDeformation.GreenbergWilesCohomology.Reps (kp K) T₁ → (∀ P ∈ T₁, (l : Zb) ∈ P) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ P' ∈ T₁, Same (kp K) P' P) →
  ∃ E₀ : Cf l, FiniteDimensional ℚ_[l] E₀ ∧ ∀ E, E₀ ≤ E → FiniteDimensional ℚ_[l] E → ∀ (A : CompleteNoetherianLocalAlgebra E) (r : Rep a A.R),
    IsDomain A.R → (l : A.R) = 0 → IsLift E (Gal K) (red R') (maximalIdeal A.R) r →
    Pol (kp K) K (fun g => algebraMap _ A.R (integralCyclotomicChar E g)) r → (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → Unram K P r) →
    (∀ P ∈ T₁, Lim (loc K P) (red R') A r fun τ => simB PadicHodge.D a l K P τ R') →
    ∀ g ∈ Gal K, IsIntegral (OE E) (r g).val.trace
def KnF : Prop := ∀ (l : ℕ) [Fact l.Prime] (L N₀ : Fld) [NumberField L] [IsCMField L] (ι : Ql l ≃+* ℂ) (ρb : Rep 2 (kl l))
  (B : Finset ℕ), l ≠ 2 → IsResiduallyAutomorphicOverCM ι L ρb → Big L ρb → FiniteDimensional ℚ N₀ →
  ∃ (K : Fld) (_ : NumberField K) (Φ : Set (Ideal Zb)) (a : ℤ) (π : Cusp K (Fin 2)) (r : Rep 2 (Ol l)), L ≤ K ∧
    kp L ≤ kp K ∧ AutomorphyLifting.IsDefiniteUnitaryBaseField l 4 K ∧ IsPlaceCMType l K Φ ∧ IsUnitaryConjSelfDual π ∧ InfinityTypeMatchesHodgeTate ι π (htx l Φ 2 2 a) ∧ (∀ P : Ideal Zb, P.IsMaximal → Sph π P) ∧
    IsAttachedHalfExponent π ι (hf 2) r ∧ Iso (Gal K) ρb (red r) ∧ Big K ρb ∧
    ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → loc K P ≤ Gal N₀
def RankTwoLocalRepLiftingStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (a : ℤ) (Φ : Set (Ideal Zb)) (K : Fld) (ι : Ql l ≃+* ℂ) (r : Rep 2 (Ol l))
  (T₀ : Finset (Ideal Zb)) (x : Ideal Zb → Rep 2 (Ol l)), l ≠ 2 → IsPlaceCMType l K Φ → Fd K → IsRep (Gal K) r → Big K (red r) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris 2 l K P r ∧ PadicHodge.D.dR 2 l K P r (htx l Φ 2 2 a)) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ P₀ ∈ T₀, ∃ s ∈ Gal K, P = s • P₀) →
  (∀ P ∈ T₀, P.IsMaximal ∧ (l : Zb) ∈ P ∧ IsRep (loc K P) (x P) ∧ Iso (loc K P) (red (x P)) (red r) ∧
    PadicHodge.D.cris 2 l K P (x P) ∧ PadicHodge.D.dR 2 l K P (x P) (eta l 2)) →
  ∃ (L M : Fld) (_ : NumberField M) (σ : Fin (2 * 1) → G) (θ : Bool → G → (Ol l)ˣ) (W : Bool → Rep (2 * 1) (Ol l))
    (χ : Bool → Cusp M (Fin 1)) (T₁ : Finset (Ideal Zb)), FieldTower₃ K L ∧ HarrisFieldsEveryRank _ L M M L σ ∧
    (∀ g ∈ Gal L, red (W false) g = red (W true) g) ∧
    Fil L M M L σ ι 1 Φ (stepProductWeight 2 1 1 (-a)) ∅ (θ false) (W false) (χ false) ∧
    Fil L M M L σ ι 1 Φ (stepProductWeight 2 1 2 0) ∅ (θ true) (W true) (χ true) ∧ Irr (Gal M) (red r) ∧
    Big L (red (tn r (W false))) ∧ PolarisedDeformation.GreenbergWilesCohomology.Reps (kp L) T₁ ∧ (∀ P ∈ T₁, (l : Zb) ∈ P) ∧
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ P' ∈ T₁, Same (kp L) P' P) ∧
    ∀ Q ∈ T₁, ∃ P₀ ∈ T₀, ∃ s ∈ Gal K, Q = s • P₀ ∧
      simB PadicHodge.D (2 * (2 * 1)) l L Q (tn (fun g => x P₀ (s⁻¹ * g * s)) (W true)) (tn r (W false))
def ClosureConditionsTensorRestrict : Prop := ∀ (l c : ℕ) [Fact l.Prime] (E : Cf l) (k K : Fld) (P : Ideal Zb) (s : G) (ρb : Rep 2 (kl l)) (A : CompleteNoetherianLocalAlgebra E)
  (r : Rep 2 A.R) (x : Rep 2 (Ol l)) (W : Rep c (OE E)) (W' : Rep c (Ol l)) (R' : Rep (2 * c) (Ol l))
  (X : GL (Fin (2 * c)) (OE E)), FiniteDimensional ℚ_[l] E → k ≤ K → FiniteDimensional ℚ K → P.IsMaximal → (l : Zb) ∈ P →
  s ∈ Gal k → IsLift E (Gal k) ρb (maximalIdeal A.R) r → IsRep (Gal K) W' → PadicHodge.D.IsPotentiallyCrystalline₂ K (s • P) W' →
  (∃ h, PadicHodge.D.dR c l K (s • P) W' h) → (∀ g i j, (((W g).val i j : OE E) : Ql l) = ((W' g).val i j : Ql l)) →
  IsLift E (Gal K) (red R') (maximalIdeal A.R)
    (cj (Matrix.GeneralLinearGroup.map (algebraMap (OE E) A.R) X) (tn r (push (algebraMap (OE E) A.R) W))) →
  Lim (loc k P) ρb A r (fun τ => simB PadicHodge.D 2 l k P τ x) →
  simB PadicHodge.D (2 * c) l K (s • P) (tn (fun g => x (s⁻¹ * g * s)) W') R' →
  Lim (loc K (s • P)) (red R') A
    (cj (Matrix.GeneralLinearGroup.map (algebraMap (OE E) A.R) X) (tn r (push (algebraMap (OE E) A.R) W)))
    fun τ => simB PadicHodge.D (2 * c) l K (s • P) τ R'
def FinitenessOverCMField : Prop := ∀ (l : ℕ) [Fact l.Prime] (L N₁ : Fld) [NumberField L] [IsCMField L] (ι : Ql l ≃+* ℂ) (ρb : Rep 2 (kl l))
  (B : Finset ℕ) (T₀ : Finset (Ideal Zb)) (x : Ideal Zb → Rep 2 (Ol l)), l ≠ 2 → IsResiduallyAutomorphicOverCM ι L ρb → Big L ρb →
  FiniteDimensional ℚ N₁ → (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ P₀ ∈ T₀, ∃ s ∈ Gal L, P = s • P₀) →
  (∀ P ∈ T₀, P.IsMaximal ∧ (l : Zb) ∈ P ∧ x P ∈ Lifts (loc L P) ρb ∧ PadicHodge.D.IsPotentiallyCrystalline₂ L P (x P) ∧ PadicHodge.D.dR 2 l L P (x P) (eta l 2)) →
  ∃ (E₀ : Cf l) (N : Fld), FiniteDimensional ℚ_[l] E₀ ∧ FiniteDimensional ℚ N ∧ ∀ E, E₀ ≤ E → FiniteDimensional ℚ_[l] E →
    ∀ (A : CompleteNoetherianLocalAlgebra E) (r : Rep 2 A.R), IsDomain A.R → (l : A.R) = 0 → IsLift E (Gal L) ρb (maximalIdeal A.R) r →
    Pol (kp L) L (fun g => algebraMap _ A.R (integralCyclotomicChar E g)) r →
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → (Off B P → Unram L P r) ∧ ∀ g ∈ Ine P ⊓ Gal L ⊓ Gal N₁, ¬ Off B P → r g = 1) →
    (∀ P ∈ T₀, Lim (loc L P) ρb A r fun τ => simB PadicHodge.D 2 l L P τ (x P)) →
    ∀ g ∈ Gal L ⊓ Gal N, IsIntegral (OE E) (r g).val.trace
def FinCOf : Prop := AutomorphyLiftingFiniteness → KnF → RankTwoLocalRepLiftingStatement → ClosureConditionsTensorRestrict → AutomorphyLifting.E.T.CrystallineExpectedWeightsEveryRank → AutomorphyLifting.E.T.AbelianInductionEveryRank → AutomorphyLifting.T.BfF → AutomorphyLifting.E.GaloisRepresentationExistsEveryRank → AutomorphyLifting.E.At → FinitenessOverCMField
def PotCrystallineLiftingRingDimension : Prop := ∀ (n l : ℕ) [Fact l.Prime] (k k' : Fld) P (E : Cf l) (ρb : Rep n (kl l)) (R : CompleteNoetherianLocalAlgebra E) ρ h I,
  PerfectRingCohomology.UniversalLiftingRingData k P E ρb R ρ → k ≤ k' → FiniteDimensional ℚ k' → IsQuot (loc k P) R ρ (PadicHodge.D.S k k' P h) I →
  ∀ 𝔮 ∈ I.minimalPrimes, ((PerfectRingCohomology.dm n k P h + 1 : ℕ) : WithBot ℕ∞) ≤ quotientKrullDim R 𝔮
def CrystallineDeterminant : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) (σ : Rep 2 (Ol l)), FiniteDimensional ℚ k → P.IsMaximal →
  (l : Zb) ∈ P → IsRep (loc k P) σ → PadicHodge.D.cris 2 l k P σ → PadicHodge.D.dR 2 l k P σ (eta l 2) →
  ∀ g ∈ Ine P ⊓ Gal k, eps l g * (gen σ g).val.det = 1
structure IsPotCrystallineLocalLift (w : G → ℤ_[l]ˣ) (F : Fld) (P : Ideal Zb) (ρb : Rep 2 (kl l)) (σ : Rep 2 (Ol l)) : Prop where
  lift : σ ∈ Lifts (loc F P) ρb
  det : ∀ g ∈ Ine P ⊓ Gal F, eQ w g * (gen σ g).val.det = 1
  ell : (l : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F P σ ∧ PadicHodge.D.dR 2 l F P σ (eta l 2)
  off : (l : Zb) ∉ P → ∃ e, 0 < e ∧ ∀ g ∈ Ine P ⊓ Gal F, σ g ^ e = 1
structure LocalLiftingProblemData (w : G → ℤ_[l]ˣ) (E : Cf l) (F : Fld) (P : Ideal Zb) (ρb : Rep 2 (kl l)) (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep 2 R.R)
    (σ : Rep 2 (Ol l)) : Prop where
  two : l ≠ 2
  fF : FiniteDimensional ℚ F
  max : P.IsMaximal
  fE : FiniteDimensional ℚ_[l] E
  tch : IsTeichmullerCharacter (loc F P) w
  univ : IsUniv E (loc F P) ρb R ρ
  det : ∀ g ∈ loc F P, rs E (eO w E g) * (ρb g).val.det = 1
  pnt : IsPotCrystallineLocalLift w F P ρb σ
  rat : ∀ g ∈ loc F P, ∀ i j, (((σ g).val i j : Ol l) : Ql l) ∈ E
def LocalFamilyAtL : Prop := ∀ (l : ℕ) [Fact l.Prime] w (E : Cf l) F P ρb (R : CompleteNoetherianLocalAlgebra E) ρ σ, LocalLiftingProblemData w E F P ρb R ρ σ → (l : Zb) ∈ P →
  LocalLiftingRing.Large E F P → ∃ (Z : Set (Pt R)) (x : Rep 2 (Ol l)), IsGeometricallyIrreducibleSet R Z ∧ (3 + PerfectRingCohomology.deg l F P + 1 : ℕ) ≤ quotientKrullDim R (van R Z) ∧
    dI w (loc F P) R ρ ≤ van R Z ∧ x ∈ Lifts (loc F P) ρb ∧ PadicHodge.D.IsPotentiallyCrystalline₂ F P x ∧ PadicHodge.D.dR 2 l F P x (eta l 2) ∧
    ∀ y ∈ V R (van R Z), ∀ τ, IsPt (loc F P) ρ (y : R.R →+* Ql l) τ → simB PadicHodge.D 2 l F P τ x
def FamLOf : Prop := CrystallineQuotientRingExists PadicHodge.D → PotCrystallineLiftingRingDimension → CrystallineDeterminant → SerreNebentypus.T.Retr → LocalFamilyAtL
def LocalFamilyAwayFromL : Prop := ∀ (l : ℕ) [Fact l.Prime] w (E : Cf l) F P ρb (R : CompleteNoetherianLocalAlgebra E) ρ σ, LocalLiftingProblemData w E F P ρb R ρ σ → (l : Zb) ∉ P →
  ∃ (Z : Set (Pt R)) (N : Fld), IsGeometricallyIrreducibleSet R Z ∧ (3 + 1 : ℕ) ≤ quotientKrullDim R (van R Z) ∧ dI w (loc F P) R ρ ≤ van R Z ∧
    FiniteDimensional ℚ N ∧ ∀ g ∈ Ine P ⊓ Gal F ⊓ Gal N, ∀ i j, ((ρ g).val - 1) i j ∈ van R Z
def FamVOf : Prop := TameTaylorWilesSystems.T.KhareWintenbergerFiniteInertiaFamily → SerreNebentypus.T.Retr → LocalFamilyAwayFromL
def LiftG2 (C : ℕ) (Q : G.ResidualMatrixCondition) : Prop := ∀ (l : ℕ) [Fact l.Prime] (w : G → ℤ_[l]ˣ) (F : Fld) (ρb : Rep 2 (kl l)) k₀ Y, C < l →
  TR F → LargeResidualData Q F ρb k₀ Y → IsTeichmullerCharacter (Gal F) w → (∀ c ∈ Gal F, PolarisedDeformation.GreenbergWilesCohomology.Conj c → w c = 1) →
  (∀ g ∈ Gal F, ((SerreNebentypus.eZ w g).val : kl l) * (ρb g).val.det = 1) →
  (∀ P : Ideal Zb, P.IsMaximal → ∃ σ, IsPotCrystallineLocalLift w F P ρb σ) → ∃ R, PotCrystallineOddWeightRep 1 0 F R ∧ ∀ g ∈ Gal F, red R g = ρb g
def PotCrystallineLiftImplication : Prop := SerreNebentypus.T.KhareWintenbergerNebentypus → LocalFamilyAtL → LocalFamilyAwayFromL → FinitenessOverCMField → LgK → ∀ C Q, 6 ≤ C → ResidualPotentialAutomorphy C Q → LiftG2 C Q
end TotallyRealModularity.H
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open PolarisedDeformation (Pt V van IsGeometricallyIrreducibleSet quotientKrullDim)
open TotallyRealModularity.SerreNebentypus (dI)
open TotallyRealModularity.G (ResidualPotentialAutomorphy LgK)
namespace TotallyRealModularity.H
def LocalComponentAtL : Prop := ∀ (l : ℕ) [Fact l.Prime] w (E : Cf l) F P ρb (R : CompleteNoetherianLocalAlgebra E) ρ σ, LocalLiftingProblemData w E F P ρb R ρ σ → (l : Zb) ∈ P →
  LocalLiftingRing.Large E F P → ∃ Z : Set (Pt R), IsGeometricallyIrreducibleSet R Z ∧ (3 + PerfectRingCohomology.deg l F P + 1 : ℕ) ≤ quotientKrullDim R (van R Z) ∧
    dI w (loc F P) R ρ ≤ van R Z ∧
    ∀ y ∈ V R (van R Z), ∀ τ, IsPt (loc F P) ρ (y : R.R →+* Ql l) τ → simB PadicHodge.D 2 l F P τ σ
def FamSOf : Prop := CrystallineQuotientRingExists PadicHodge.D → PotCrystallineLiftingRingDimension → CrystallineDeterminant → SerreNebentypus.T.Retr → LocalComponentAtL
def PotCrystallineLiftImplicationB : Prop := SerreNebentypus.T.KhareWintenbergerNebentypus → LocalComponentAtL → LocalFamilyAwayFromL → FinitenessOverCMField → LgK → ∀ C Q, 6 ≤ C → ResidualPotentialAutomorphy C Q → LiftG2 C Q
end TotallyRealModularity.H
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open PolarisedDeformation (Pt V van IsGeometricallyIrreducibleSet quotientKrullDim)
open TotallyRealModularity.SerreNebentypus (dI)
open TotallyRealModularity.G (ResidualPotentialAutomorphy LgK)
namespace TotallyRealModularity.H
def LocalComponentAwayFromL : Prop := ∀ (l : ℕ) [Fact l.Prime] w (E : Cf l) F P ρb (R : CompleteNoetherianLocalAlgebra E) ρ σ, LocalLiftingProblemData w E F P ρb R ρ σ → (l : Zb) ∉ P →
  ∃ Z : Set (Pt R), IsGeometricallyIrreducibleSet R Z ∧ (3 + 1 : ℕ) ≤ quotientKrullDim R (van R Z) ∧ dI w (loc F P) R ρ ≤ van R Z ∧
    ∀ g ∈ Ine P ⊓ Gal F, σ g = 1 → ∀ i j, ((ρ g).val - 1) i j ∈ van R Z
def FamWOf : Prop := TameTaylorWilesSystems.T.KhareWintenbergerFiniteInertiaFamily → SerreNebentypus.T.Retr → LocalComponentAwayFromL
def PotCrystallineLiftImplicationC : Prop := SerreNebentypus.T.KhareWintenbergerNebentypus → LocalComponentAtL → LocalComponentAwayFromL → FinitenessOverCMField → LgK → ∀ C Q, 6 ≤ C → ResidualPotentialAutomorphy C Q → LiftG2 C Q
end TotallyRealModularity.H
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
noncomputable section
namespace TotallyRealModularity.H.g
variable {l : ℕ} [Fact l.Prime]

abbrev M2 (l : ℕ) [Fact l.Prime] : Type := Matrix (Fin 2) (Fin 2) (Ol l)

lemma res_l : residue (Ol l) (l : Ol l) = 0 := by
  have : CharP (kl l) l := AutomorphicRepresentationsGL.LB.char_kl
  rw [map_natCast]; exact CharP.cast_eq_zero _ _

lemma map_l (V : M2 l) : (residue (Ol l)).mapMatrix (l • V) = 0 := by
  rw [RingHom.mapMatrix_apply]
  ext i j
  change residue (Ol l) (l • V i j) = 0
  rw [nsmul_eq_mul, map_mul, res_l, zero_mul]

lemma unit_of {S : M2 l} {c : kl l} (hc : c ≠ 0) (h : (residue (Ol l)).mapMatrix S = c • 1) : IsUnit S := by
  rw [Matrix.isUnit_iff_isUnit_det, ← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det, h]
  simp [Matrix.det_smul, hc]

lemma one_of_coprime {x : M2 l} (hx : (residue (Ol l)).mapMatrix x = 1) {n : ℕ} (hn : ¬ l ∣ n) (h : x ^ n = 1) : x = 1 := by
  have : CharP (kl l) l := AutomorphicRepresentationsGL.LB.char_kl
  have e := mul_geom_sum x n
  rw [h, sub_self] at e
  have u : IsUnit (∑ i ∈ Finset.range n, x ^ i) := unit_of (c := (n : kl l))
    (by rwa [Ne, CharP.cast_eq_zero_iff (kl l) l]) (by
      rw [map_sum]
      simp [map_pow, hx, Nat.cast_smul_eq_nsmul, Algebra.smul_def])
  exact sub_eq_zero.1 (u.mul_left_eq_zero.1 e)

lemma pow_form (u : M2 l) (i : ℕ) : ∃ W : M2 l, (1 + l • u) ^ i = 1 + (i * l) • u + (l * l) • (u * u * W) := by
  induction i with
  | zero => exact ⟨0, by simp⟩
  | succ i ih =>
    obtain ⟨W, h⟩ := ih
    refine ⟨i • 1 + W + l • (W * u), ?_⟩
    rw [pow_succ, h]
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add, mul_one, one_mul, smul_smul, add_smul, mul_assoc]
    module

lemma one_of_pow (hl : l ≠ 2) {u : M2 l} (h : (1 + l • u) ^ l = 1) : u = 0 := by
  have lp : l.Prime := Fact.out
  obtain ⟨m, hm⟩ := lp.odd_of_ne_two hl
  choose W hW using pow_form u
  have e := mul_geom_sum (1 + l • u) l
  rw [h, sub_self, add_sub_cancel_left] at e
  let V : M2 l := m • u + u * u * ∑ i ∈ Finset.range l, W i
  have hS : ∑ i ∈ Finset.range l, (1 + l • u) ^ i = l • (1 + l • V) := by
    have g : ∑ i ∈ Finset.range l, i = l * m := by
      have := Finset.sum_range_id_mul_two l
      have a : l - 1 = 2 * m := by omega
      rw [a] at this
      nlinarith
    simp only [hW, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, ← Finset.smul_sum, ← Finset.mul_sum, ← Finset.sum_smul,
      ← Finset.sum_mul, g, V]
    module
  have u1 : IsUnit (1 + l • V) := unit_of (c := 1) one_ne_zero (by rw [map_add, map_l]; simp)
  rw [hS, smul_mul_smul_comm] at e
  have e2 : u * (1 + l • V) = 0 := by
    ext i j
    have := congrFun₂ e i j
    simpa [lp.ne_zero] using this
  exact u1.mul_left_eq_zero.1 e2

lemma tors (hl : l ≠ 2) {u : M2 l} {e : ℕ} (he : 0 < e) (h : (1 + l • u) ^ e = 1) : u = 0 := by
  have lp : l.Prime := Fact.out
  induction e using Nat.strong_induction_on generalizing u with
  | _ e ih =>
    by_cases d : l ∣ e
    · obtain ⟨e', rfl⟩ := d
      have e0 : 0 < e' := Nat.pos_of_ne_zero (by rintro rfl; simp at he)
      obtain ⟨W, hW⟩ := pow_form u l
      have f : (1 + l • u) ^ l = 1 + l • (l • u + (l • (u * u * W))) := by
        rw [hW]; simp only [smul_add, smul_smul]; abel
      have := ih e' (by nlinarith [lp.two_le]) e0 (u := l • u + (l • (u * u * W))) (by rw [← f, ← pow_mul, h])
      exact one_of_pow hl (by rw [f, this]; simp)
    · have := one_of_coprime (x := 1 + l • u) (by rw [map_add, map_l]; simp) d h
      have z : l • u = 0 := by simpa using this
      ext i j
      have := congrFun₂ z i j
      simpa [lp.ne_zero] using this

lemma exists_open_trivial_of_torsion {H H' : Subgroup G} {σ : Rep 2 (Ol l)} (hr : IsRep H σ) (le : H' ≤ H) (hl : l ≠ 2) {e : ℕ} (he : 0 < e)
    (h : ∀ g ∈ H', σ g ^ e = 1) : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ H' ⊓ Gal N, σ g = 1 := by
  have lp : l.Prime := Fact.out
  have l0 : (0 : ℝ) < ‖(l : Ql l)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 lp.ne_zero)
  have s1 : σ 1 = 1 := by
    have := hr.1 1 H.one_mem 1 H.one_mem
    rw [mul_one] at this
    exact left_eq_mul.1 this
  have g1 : (gen σ 1).val = 1 := by simp [gen, s1]
  have ev : ∀ᶠ g in nhdsWithin (1 : G) H, ∀ i j, ‖(gen σ g).val i j - (1 : Matrix (Fin 2) (Fin 2) (Ql l)) i j‖ < ‖(l : Ql l)‖ := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    have c : ContinuousWithinAt (fun g => (gen σ g).val i j) H 1 :=
      ((continuous_apply_apply i j).continuousAt.comp_continuousWithinAt (hr.2 1 H.one_mem) :)
    have := c.tendsto
    simp only [g1] at this
    have := this.eventually (Metric.ball_mem_nhds _ l0)
    simpa [dist_eq_norm] using this
  obtain ⟨U, hU, sU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 ev
  obtain ⟨N, fN, hN⟩ := nhds_Gal hU
  refine ⟨N, fN, fun g hg => ?_⟩
  have b := sU ⟨hN hg.2, le hg.1⟩
  let u : M2 l := fun i j => ⟨((gen σ g).val i j - (1 : Matrix (Fin 2) (Fin 2) (Ql l)) i j) / l, mem_padicClosureIntegers_iff_norm_le_one₂.2 (by
    rw [norm_div, div_le_one l0]; exact (b i j).le)⟩
  have e1 : (σ g).val = 1 + l • u := by
    ext i j
    have : ((l • u) i j : Ql l) = (gen σ g).val i j - (1 : Matrix (Fin 2) (Fin 2) (Ql l)) i j := by
      have l1 : (l : Ql l) ≠ 0 := Nat.cast_ne_zero.2 lp.ne_zero
      change ((l • u i j : Ol l) : Ql l) = _
      rw [nsmul_eq_mul]
      change (((l : Ol l) : Ql l)) * (((gen σ g).val i j - (1 : Matrix (Fin 2) (Fin 2) (Ql l)) i j) / l) = _
      simp only [map_natCast, SubringClass.coe_natCast]
      field_simp
    have b2 := congrArg (fun z : Ql l => z) this
    rw [show ((σ g).val i j : Ql l) = (gen σ g).val i j from rfl]
    change _ = (((1 : M2 l) i j : Ol l) : Ql l) + ((l • u) i j : Ql l)
    rw [this]
    have : (((1 : M2 l) i j : Ol l) : Ql l) = (1 : Matrix (Fin 2) (Fin 2) (Ql l)) i j := by
      by_cases c : i = j <;> simp [Matrix.one_apply, c]
    rw [this]; ring
  have z := tors hl he (u := u) (by rw [← e1, ← Units.val_pow_eq_pow_val, h g hg.1]; rfl)
  exact Units.ext (by rw [e1, z]; simp)
end TotallyRealModularity.H.g
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
open PolarisedDeformation (eta c1)
open EllipticTateModule (IsOpenKernelHom IsValuationRingOf ez)
open TotallyRealModularity.SerreNebentypus (eQ IsTeichmullerCharacter)
noncomputable section
namespace TotallyRealModularity.H
variable {l : ℕ} [Fact l.Prime]
def IsCompatibleRootsOfUnity₂ (l : ℕ) (ζ : ℕ → Qb) : Prop := ∀ n, IsPrimitiveRoot (ζ n) (l ^ n) ∧ ζ (n + 1) ^ l = ζ n
def IsKummerCocycle₄ (ζ y : ℕ → Qb) (H : Subgroup G) (κ : G → ℤ_[l]) : Prop := y 0 ≠ 0 ∧ (∀ n, y (n + 1) ^ l = y n) ∧
  ∀ g ∈ H, ∀ n, g (y n) = ζ n ^ (PadicInt.toZModPow n (κ g)).val * y n
def KummerUnitExtensionsCrystalline : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) (ζ : ℕ → Qb) (I : Type) [Fintype I] (y : I → ℕ → Qb)
  (κ : I → G → ℤ_[l]) (a : I → Ol l) (σ : Rep 2 (Ol l)), l ≠ 2 → FiniteDimensional ℚ k → P.IsMaximal → (l : Zb) ∈ P → IsCompatibleRootsOfUnity₂ l ζ →
  (∀ i, IsKummerCocycle₄ ζ (y i) (loc k P) (κ i) ∧ ∀ O, IsValuationRingOf O P → O.valuation (y i 0) = 1) → IsRep (loc k P) σ →
  (∀ g ∈ loc k P, (gen σ g).val = !![1, (∑ i, (a i : Ql l) * (EllipticTateModule.zO l (κ i g) : Ol l)) * (eps l g)⁻¹; 0, (eps l g)⁻¹]) →
  PadicHodge.D.cris 2 l k P σ ∧ PadicHodge.D.dR 2 l k P σ (eta l 2)
def CrystallineCharacterUnramQuadratic : Prop := ∀ (l : ℕ) [Fact l.Prime] (k k₂ : Fld) (P : Ideal Zb) (s : G), FiniteDimensional ℚ k₂ → k ≤ k₂ → P.IsMaximal →
  (l : Zb) ∈ P → s ∈ loc k P → s ∉ Gal k₂ → (∀ g ∈ loc k P, g ∈ Gal k₂ ∨ s⁻¹ * g ∈ Gal k₂) →
  ∃ (θ : G → (Ol l)ˣ) (v : (Qb →+* Ql l) → ℤ), IsRep (loc k₂ P) (c1 θ) ∧ PadicHodge.D.IsPotentiallyCrystalline₂ k₂ P (c1 θ) ∧
    (PadicHodge.D.dR 1 l k₂ P (c1 θ) fun j => {v j}) ∧ ∀ j, Induces j P → (v j = 0 ∨ v j = 1) ∧ v j + v (j.comp (s : Qb →+* Qb)) = 1
structure ResidualLocalData (w : G → ℤ_[l]ˣ) (F : Fld) (P : Ideal Zb) (ρb : Rep 2 (kl l)) : Prop where
  five : 5 ≤ l
  fF : FiniteDimensional ℚ F
  max : P.IsMaximal
  tch : IsTeichmullerCharacter (loc F P) w
  fz : IsOpenKernelHom (loc F P) ρb
  det : ∀ g ∈ loc F P, ((SerreNebentypus.eZ w g).val : kl l) * (ρb g).val.det = 1
def OvP (H : Subgroup G) (ρb : Rep 2 (kl l)) : Prop := ∃ Y : GL (Fin 2) (kl l), ∀ g ∈ H, G.entriesInPrimeField l (Y⁻¹ * ρb g * Y)
def PtI : Prop := ∀ (l : ℕ) [Fact l.Prime] w F P (ρb : Rep 2 (kl l)), ResidualLocalData w F P ρb → (l : Zb) ∈ P → Irr (loc F P) ρb →
  ∃ σ, IsPotCrystallineLocalLift w F P ρb σ
def LocalPointCrystallineDetImplication : Prop := CrystallineCharacterUnramQuadratic → CrystallineDeterminant → PtI
def ReducibleLocalLiftExists : Prop := ∀ (l : ℕ) [Fact l.Prime] w F P (ρb : Rep 2 (kl l)), ResidualLocalData w F P ρb → (l : Zb) ∈ P → ¬ Irr (loc F P) ρb →
  OvP (loc F P) ρb → ∃ σ, IsPotCrystallineLocalLift w F P ρb σ
def ReducibleLocalLiftImplication : Prop := KummerUnitExtensionsCrystalline → ReducibleLocalLiftExists
def Tame (F : Fld) (P : Ideal Zb) (ρb : Rep 2 (kl l)) : Prop :=
  (∃ e, ¬ l ∣ e ∧ ∀ g ∈ Ine P ⊓ Gal F, ρb g ^ e = 1) ∨ (GaloisComparison.qq F P : ZMod l) ^ 2 = 1
def PtV : Prop := ∀ (l : ℕ) [Fact l.Prime] w F P (ρb : Rep 2 (kl l)), ResidualLocalData w F P ρb → (l : Zb) ∉ P → OvP (loc F P) ρb →
  Tame F P ρb → ∃ σ, IsPotCrystallineLocalLift w F P ρb σ
def LocalPointTameImplication : Prop := KhareWintenbergerLifts.T.MinEx → SerreNebentypus.T.NebentypusInertiaDichotomy → TameTaylorWilesSystems.T.TameGal → PtV
end TotallyRealModularity.H
end
end
section
open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
noncomputable section
namespace TotallyRealModularity.H.i
section
variable {K : Type} [Field K]
theorem uni_aux {a b c d p q r t : K} (h1 : a + d = 0) (h2 : a * d - b * c = 0) (h3 : p + t = 0) (h4 : p * t - q * r = 0)
    (h5 : p * a + q * c + r * b + t * d = 0) :
    (p * a + q * c = 0 ∧ r * a + t * c = 0) ∧ p * b + q * d = 0 ∧ r * b + t * d = 0 := by
  obtain rfl : d = -a := by linear_combination h1
  obtain rfl : t = -p := by linear_combination h3
  have E2 : a ^ 2 + b * c = 0 := by linear_combination -h2
  have E1 : p ^ 2 + q * r = 0 := by linear_combination -h4
  have h5' : 2 * p * a + q * c + r * b = 0 := by linear_combination h5
  refine ⟨⟨pow_eq_zero_iff (n := 2) two_ne_zero |>.1 ?_, pow_eq_zero_iff (n := 2) two_ne_zero |>.1 ?_⟩,
    pow_eq_zero_iff (n := 2) two_ne_zero |>.1 ?_, pow_eq_zero_iff (n := 2) two_ne_zero |>.1 ?_⟩
  · linear_combination q * c * h5' + p ^ 2 * E2 - b * c * E1
  · linear_combination -r * c * h5' + r ^ 2 * E2 + c ^ 2 * E1
  · linear_combination -q * b * h5' + q ^ 2 * E2 + b ^ 2 * E1
  · linear_combination r * b * h5' + p ^ 2 * E2 - b * c * E1
theorem fix_vec (S : Set (GL (Fin 2) K)) (hm : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S)
    (hu : ∀ x ∈ S, x.val.trace = 2 ∧ x.val.det = 1) : ∃ v : Fin 2 → K, v ≠ 0 ∧ ∀ x ∈ S, x.val *ᵥ v = v := by
  by_cases h : ∀ x ∈ S, x = 1
  · exact ⟨![1, 0], fun e => one_ne_zero (congrFun e 0), fun x hx => by simp [h x hx]⟩
  push Not at h
  obtain ⟨u, hu', n1⟩ := h
  have fixed : ∀ x ∈ S, (x.val 0 0 - 1) * (u.val 0 0 - 1) + x.val 0 1 * u.val 1 0 + x.val 1 0 * u.val 0 1 +
      (x.val 1 1 - 1) * (u.val 1 1 - 1) = 0 := fun x hx => by
    obtain ⟨a1, a2⟩ := hu x hx
    obtain ⟨b1, b2⟩ := hu u hu'
    obtain ⟨c1, -⟩ := hu _ (hm x hx u hu')
    rw [Matrix.trace_fin_two] at a1 b1 c1
    rw [Units.val_mul, Matrix.mul_apply, Matrix.mul_apply] at c1
    simp only [Fin.sum_univ_two] at c1
    linear_combination c1 - a1 - b1
  have aux : ∀ x ∈ S, _ := fun x hx => by
    obtain ⟨a1, a2⟩ := hu x hx
    obtain ⟨b1, b2⟩ := hu u hu'
    rw [Matrix.trace_fin_two] at a1 b1
    rw [Matrix.det_fin_two] at a2 b2
    exact uni_aux (a := u.val 0 0 - 1) (b := u.val 0 1) (c := u.val 1 0) (d := u.val 1 1 - 1) (p := x.val 0 0 - 1)
      (q := x.val 0 1) (r := x.val 1 0) (t := x.val 1 1 - 1) (by linear_combination b1) (by linear_combination b2 - b1)
      (by linear_combination a1) (by linear_combination a2 - a1) (by linear_combination fixed x hx)
  by_cases c : u.val 0 0 - 1 = 0 ∧ u.val 1 0 = 0
  · refine ⟨![u.val 0 1, u.val 1 1 - 1], fun e => n1 (Units.ext ?_), fun x hx => ?_⟩
    · have e0 := congrFun e 0
      have e1 := congrFun e 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at e0 e1
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> grind
    · obtain ⟨-, b1, b2⟩ := aux x hx
      ext i
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linear_combination b1
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linear_combination b2
  · refine ⟨![u.val 0 0 - 1, u.val 1 0], fun e => c ?_, fun x hx => ?_⟩
    · exact ⟨by simpa using congrFun e 0, by simpa using congrFun e 1⟩
    · obtain ⟨⟨b1, b2⟩, -⟩ := aux x hx
      ext i
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linear_combination b1
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linear_combination b2
theorem uni_of_pow {l b : ℕ} [Fact l.Prime] [CharP K l] {x : GL (Fin 2) K} (h : x ^ l ^ b = 1) :
    x.val.trace = 2 ∧ x.val.det = 1 := by
  have e : (x.val - 1) ^ l ^ b = 0 := by
    rw [sub_pow_char_pow_of_commute l b (Commute.one_right _), one_pow, ← Units.val_pow_eq_pow_val, h]
    simp
  have n : IsNilpotent (x.val - 1) := ⟨_, e⟩
  have t0 : (x.val - 1).trace = 0 := (Matrix.isNilpotent_trace_of_isNilpotent n).eq_zero
  have d0 : (x.val - 1).det = 0 := by
    have : (x.val - 1).det ^ l ^ b = 0 := by rw [← Matrix.det_pow, e]; simp
    exact pow_eq_zero_iff (pow_ne_zero _ (Fact.out : l.Prime).ne_zero) |>.1 this
  rw [Matrix.trace_fin_two] at t0
  rw [Matrix.det_fin_two] at d0
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, one_ne_zero, sub_zero] at t0 d0
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]
  exact ⟨by linear_combination t0, by linear_combination d0 + t0⟩
theorem diag_of [IsAlgClosed K] {t : GL (Fin 2) K} {e : ℕ} (he : (e : K) ≠ 0) (ht : t ^ e = 1) (ns : ∀ c : K, t.val ≠ c • 1) :
    ∃ (Y : GL (Fin 2) K) (a b : K), a ≠ b ∧ (Y * t * Y⁻¹).val = !![a, 0; 0, b] := by
  set p := t.val 0 0 with hp
  set q := t.val 0 1 with hq
  set r := t.val 1 0 with hr
  set s := t.val 1 1 with hs
  have tv : t.val = !![p, q; r, s] := Matrix.eta_fin_two _
  have dt : p * s - q * r ≠ 0 := by
    have := t.det_ne_zero
    rwa [Matrix.det_fin_two] at this
  obtain ⟨a, ha⟩ : ∃ a : K, a ^ 2 - (p + s) * a + (p * s - q * r) = 0 := by
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C (p + s) * Polynomial.X + Polynomial.C (p * s - q * r))
      (by rw [show (Polynomial.X ^ 2 - Polynomial.C (p + s) * Polynomial.X + Polynomial.C (p * s - q * r) : Polynomial K).degree = 2 by compute_degree!]; norm_num)
    exact ⟨a, by simpa [Polynomial.IsRoot] using ha⟩
  set b := p + s - a with hb
  have hab : a * b = p * s - q * r := by rw [hb]; linear_combination -ha
  have mk : ∀ (Q : Matrix (Fin 2) (Fin 2) K) (u v : K), Q.det ≠ 0 → u ≠ v → t.val * Q = Q * !![u, 0; 0, v] →
      ∃ (Y : GL (Fin 2) K) (a b : K), a ≠ b ∧ (Y * t * Y⁻¹).val = !![a, 0; 0, b] := fun Q u v h0 h1 h2 => by
    let Qg : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero Q h0
    have e : Qg.val = Q := rfl
    refine ⟨Qg⁻¹, u, v, h1, ?_⟩
    rw [inv_inv, Units.val_mul, Units.val_mul, mul_assoc, e, h2, ← e, ← mul_assoc, ← Units.val_mul]
    simp
  by_cases ec : a = b
  · exfalso
    have a0 : a ≠ 0 := fun h => dt (by rw [← hab, h, zero_mul])
    set N : Matrix (Fin 2) (Fin 2) K := t.val - a • 1 with hN
    have N2 : N * N = 0 := by
      have e1 : p + s = 2 * a := by rw [hb] at ec; linear_combination -ec
      have e2 : p * s - q * r = a ^ 2 := by rw [← hab, ← ec]; ring
      rw [hN, tv]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
      · linear_combination p * e1 - e2
      · linear_combination q * e1
      · linear_combination r * e1
      · linear_combination s * e1 - e2
    have tN : t.val = a • 1 + N := by rw [hN]; abel
    have Nt : N * t.val = a • N := by
      calc N * t.val = N * (a • 1 + N) := by rw [← tN]
        _ = a • N := by rw [mul_add, N2, add_zero, mul_smul_comm, mul_one]
    have pw : ∀ k : ℕ, a • t.val ^ k = a ^ (k + 1) • 1 + ((k : K) * a ^ k) • N := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← smul_mul_assoc, ih, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, Nt, smul_smul, tN, smul_add,
          smul_smul, add_assoc, ← add_smul]
        congr 2
        · ring
        · push_cast; ring
    have key := pw e
    rw [← Units.val_pow_eq_pow_val, ht, Units.val_one] at key
    have u0 : (e : K) * a ^ e ≠ 0 := mul_ne_zero he (pow_ne_zero _ a0)
    have k2 : N = (((e : K) * a ^ e)⁻¹ * (a - a ^ (e + 1))) • 1 := by
      rw [mul_smul, sub_smul, sub_eq_iff_eq_add'.2 (show a • (1 : Matrix (Fin 2) (Fin 2) K) = _ by simpa using key), smul_smul,
        inv_mul_cancel₀ u0, one_smul]
    exact ns (a + ((e : K) * a ^ e)⁻¹ * (a - a ^ (e + 1))) (by rw [add_smul, ← k2]; exact tN)
  · have hb2 : b ^ 2 - (p + s) * b + (p * s - q * r) = 0 := by rw [hb]; linear_combination ha
    by_cases q0 : q = 0
    · have ps : p ≠ s := fun h => ec (by
        have h1 : (a - b) ^ 2 = 0 := by
          rw [q0, h] at hab
          have : a + b = 2 * s := by rw [hb, h]; ring
          linear_combination (a + b + 2 * s) * this - 4 * hab
        exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1))
      refine mk !![p - s, 0; r, 1] p s ?_ ps ?_
      · rw [Matrix.det_fin_two_of]
        simpa [sub_eq_zero] using ps
      · rw [tv, q0]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
        all_goals ring
    · refine mk !![q, q; a - p, b - p] a b ?_ ec ?_
      · rw [Matrix.det_fin_two_of]
        intro h
        exact ec (by
          have : q * (b - a) = 0 := by linear_combination h
          rcases mul_eq_zero.1 this with h | h
          · exact absurd h q0
          · linear_combination -h)
      · rw [tv]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
        all_goals first | ring1 | linear_combination -ha | linear_combination -hb2
end
end TotallyRealModularity.H.i
end
end
section
open scoped Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing LocalLiftingRing.B
noncomputable section
namespace TotallyRealModularity.H.i
variable {l : ℕ} [Fact l.Prime]
local instance : CharP (kl l) l := AutomorphicRepresentationsGL.LB.char_kl
theorem no_line {H : Subgroup G} {ρb : Rep 2 (kl l)} (h : Irr H ρb) {v : Fin 2 → kl l} (v0 : v ≠ 0)
    (hv : ∀ g ∈ H, ∃ c : kl l, (ρb g).val *ᵥ v = c • v) : False := by
  rcases h (Submodule.span (kl l) {v}) (fun g hg u hu => by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hu
      obtain ⟨c, hc⟩ := hv g hg
      rw [Matrix.mulVec_smul, hc, smul_smul]
      exact Submodule.mem_span_singleton.2 ⟨_, rfl⟩) with e | e
  · exact v0 (Submodule.span_singleton_eq_bot.1 e)
  · have := finrank_span_singleton (K := kl l) v0
    rw [e, finrank_top] at this
    simp at this
theorem kill {F : Fld} {P : Ideal Zb} {ρb : Rep 2 (kl l)} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P)
    (hfz : EllipticTateModule.IsOpenKernelHom (loc F P) ρb) (hI : Irr (loc F P) ρb) : ∃ (s₁ : G) (e : ℕ), s₁ ∈ Ine P ⊓ Gal F ∧ e.Coprime l ∧
      ρb s₁ ^ e = 1 ∧ ∀ τ ∈ Ine P ⊓ Gal F, ∃ i : ℕ, ρb τ = ρb s₁ ^ i := by
  obtain ⟨hom, N, fN, hN⟩ := hfz
  have hp : l.Prime := Fact.out
  have := fN
  obtain ⟨e, he, H⟩ := wild hP hp hl N
  have e0 := cop_pos hp he
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (l : Qb) e0
  have z0 := root_ne hp e0 hz
  have e2 : ∀ g ∈ Ine P, ∀ φ : G, g (φ z) = g z / z * φ z := fun g hg φ => by
    have e1 : φ z = φ z / z * z := by field_simp
    rw [e1, map_mul, inertia_fixes_rootOfUnity₃ hP hp hl he (ratio_pow hp hz) hg]; field_simp
  let T : Set G := {w | w ∈ Ine P ⊓ Gal F ∧ w z = z}
  have Tl : ∀ w ∈ T, w ∈ loc F P := fun w hw => ⟨Ine_le_Dec P hw.1.1, hw.1.2⟩
  have Tm : ∀ a ∈ T, ∀ b ∈ T, a * b ∈ T := fun a ha b hb => ⟨mul_mem ha.1 hb.1, by
    rw [AlgEquiv.mul_apply, hb.2, ha.2]⟩
  have Tc : ∀ h ∈ loc F P, ∀ w ∈ T, h⁻¹ * w * h ∈ T := fun h hh w hw => by
    have i : h⁻¹ * w * (h⁻¹)⁻¹ ∈ Ine P := conj_mem_inertia₅ ((Dec P).inv_mem hh.1) hw.1.1
    rw [inv_inv] at i
    refine ⟨⟨i, (Gal F).mul_mem ((Gal F).mul_mem ((Gal F).inv_mem hh.2) hw.1.2) hh.2⟩, ?_⟩
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, e2 w hw.1.1, hw.2, div_self z0, one_mul]
    exact h.symm_apply_apply _ ▸ rfl
  have Tu : ∀ w ∈ T, (ρb w).val.trace = 2 ∧ (ρb w).val.det = 1 := fun w hw => by
    obtain ⟨b, hb⟩ := H z hz w hw.1.1 hw.2
    have m := Tl w hw
    have := hN _ ⟨pow_mem m _, hb⟩
    rw [hom.pow m] at this
    exact uni_of_pow this
  obtain ⟨v, v0, hv⟩ := fix_vec (ρb '' T) (by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨_, Tm a ha b hb, hom a (Tl a ha) b (Tl b hb)⟩) (by
    rintro _ ⟨w, hw, rfl⟩
    exact Tu w hw)
  let V : Submodule (kl l) (Fin 2 → kl l) :=
    { carrier := {u | ∀ w ∈ T, (ρb w).val *ᵥ u = u}
      add_mem' := fun {a b} ha hb w hw => by rw [Matrix.mulVec_add, ha w hw, hb w hw]
      zero_mem' := fun w _ => by simp
      smul_mem' := fun c a ha w hw => by rw [Matrix.mulVec_smul, ha w hw] }
  have Vs : ∀ h ∈ loc F P, ∀ u ∈ V, (ρb h).val *ᵥ u ∈ V := fun h hh u hu w hw => by
    have a := hu _ (Tc h hh w hw)
    have e : ρb (h⁻¹ * w * h) = (ρb h)⁻¹ * ρb w * ρb h := by
      rw [hom _ (mul_mem (inv_mem hh) (Tl w hw)) _ hh, hom _ (inv_mem hh) _ (Tl w hw), hom.inv hh]
    rw [e] at a
    calc (ρb w).val *ᵥ ((ρb h).val *ᵥ u) = (ρb h).val *ᵥ (((ρb h)⁻¹ * ρb w * ρb h).val *ᵥ u) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul, ← Units.val_mul]
          congr 2
          group
      _ = (ρb h).val *ᵥ u := by rw [a]
  have T1 : ∀ w ∈ T, ρb w = 1 := fun w hw => by
    rcases hI V Vs with h | h
    · exact absurd ((Submodule.mem_bot _).1 (h ▸ (show v ∈ V from fun w hw => hv _ ⟨w, hw, rfl⟩))) v0
    · refine Units.ext (Matrix.ext fun i j => ?_)
      have a : Pi.single j 1 ∈ V := h ▸ Submodule.mem_top
      have := congrFun (a w hw) i
      simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using this
  have pw : ∀ g ∈ Ine P, ∀ k : ℕ, (g ^ k) z = (g z / z) ^ k * z := fun g hg =>
    pow_apply_root (by field_simp) (inertia_fixes_rootOfUnity₃ hP hp hl he (ratio_pow hp hz) hg)
  have : NeZero e := ⟨e0.ne'⟩
  let θ : ↥(Ine P ⊓ Gal F) →* rootsOfUnity e Qb := MonoidHom.mk'
    (fun g => rootsOfUnity.mkOfPowEq _ (ratio_pow (g := g.1) hp hz)) fun a b => by
      ext
      simp only [rootsOfUnity.coe_mkOfPowEq, Subgroup.coe_mul, Units.val_mul, AlgEquiv.mul_apply]
      rw [e2 _ a.2.1]; field_simp
  obtain ⟨⟨_, s, rfl⟩, hs⟩ := IsCyclic.exists_monoid_generator (α := θ.range)
  have sl : (s : G) ∈ loc F P := ⟨Ine_le_Dec P s.2.1, s.2.2⟩
  refine ⟨s, e, s.2, he, ?_, fun τ hτ => ?_⟩
  · rw [← hom.pow sl]
    refine T1 _ ⟨pow_mem s.2 _, ?_⟩
    rw [pw _ s.2.1, ratio_pow hp hz, one_mul]
  · obtain ⟨i, hi⟩ := hs ⟨_, ⟨τ, hτ⟩, rfl⟩
    have hi' := congrArg (fun x : θ.range => ((x.1.1 : Qbˣ) : Qb)) hi
    simp only [θ, SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val, MonoidHom.mk'_apply,
      rootsOfUnity.coe_mkOfPowEq] at hi'
    have e3 : (s.1 ^ i) z = τ z := by
      rw [pw _ s.2.1, hi']; field_simp
    refine ⟨i, ?_⟩
    have m : (s.1 ^ i)⁻¹ * τ ∈ T := ⟨mul_mem (inv_mem (pow_mem s.2 i)) hτ, by
      rw [AlgEquiv.mul_apply, ← e3]; exact (s.1 ^ i).symm_apply_apply z⟩
    have := T1 _ m
    have tl : τ ∈ loc F P := ⟨Ine_le_Dec P hτ.1, hτ.2⟩
    rw [hom _ (inv_mem (pow_mem sl i)) _ tl, hom.inv (pow_mem sl i), inv_mul_eq_one] at this
    rw [← this, hom.pow sl]
end TotallyRealModularity.H.i
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing NumberField
open PolarisedDeformation (V van IsGeometricallyIrreducibleSet quotientKrullDim Pt)
open TotallyRealModularity.OrdinaryLocalFamily
open TotallyRealModularity.SerreNebentypus (eO eQ dI)
noncomputable section
namespace TotallyRealModularity.H.v
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem two_det {A : Type} [CommRing A] (M : Matrix (Fin 2) (Fin 2) A) :
    2 * M.det = M.trace ^ 2 - (M * M).trace := by
  simp only [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem unip {K : Type} [Field K] [CharZero K] {M : Matrix (Fin 2) (Fin 2) K} {e : ℕ} (e0 : 0 < e)
    (h1 : M ^ e = 1) (ht : M.trace = 2) (hd : M.det = 1) : M = 1 := by
  obtain ⟨N, rfl⟩ : ∃ N, M = 1 + N := ⟨M - 1, by simp⟩
  have hN : N * N = 0 := by
    have a := two_det (1 + N)
    simp only [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.add_apply, Matrix.one_apply_eq] at ht hd
    simp only [Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide),
      zero_add] at hd
    have t : N 1 1 = - N 0 0 := by linear_combination ht
    have d : N 0 0 * N 0 0 + N 0 1 * N 1 0 = 0 := by
      rw [t] at hd; linear_combination -hd
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, t]
    · exact d
    · ring
    · ring
    · linear_combination d
  have hp : ∀ k : ℕ, (1 + N) ^ k = 1 + (k : K) • N := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih]
      simp only [mul_add, add_mul, one_mul, mul_one, Matrix.smul_mul, hN, smul_zero, add_zero, Nat.cast_add, Nat.cast_one,
        add_smul, one_smul]
      abel
  rw [hp e] at h1
  have : (e : K) • N = 0 := by simpa using h1
  have e' : (e : K) ≠ 0 := by exact_mod_cast e0.ne'
  simpa [smul_eq_zero, e'] using this

theorem famWOf : FamWOf := by
  intro hKW hRe l _ w E F P ρb R ρ σ h hP
  have fd := h.fE
  have hA : TameTaylorWilesSystems.Away l F P := ⟨h.fF, h.max, hP⟩
  obtain ⟨e, e0, he⟩ := h.pnt.off hP
  have hIH : ∀ g ∈ Ine P ⊓ Gal F, g ∈ loc F P := fun g hg => ⟨Ideal.inertia_le_stabilizer P hg.1, hg.2⟩
  obtain ⟨σE, p, hh, hc⟩ := alg.lift_self fd h.pnt.lift.1 fun g hg i j => h.rat g hg i j
  have hs : IsLift E (loc F P) ρb (maximalIdeal (alg.self E fd).R) σE := lift_of h.pnt.lift p hh hc
  obtain ⟨f, hf, -⟩ := h.univ.2 (alg.self E fd) σE hs
  let j : (alg.self E fd).R →ₐ[OE E] Ql l := Algebra.ofId (OE E) (Ql l)
  let y : Pt R := j.comp f
  have hy : ∀ g ∈ loc F P, Matrix.GeneralLinearGroup.map (y : R.R →+* Ql l) (ρ g) = gen σ g := fun g hg => by
    have e1 : Matrix.GeneralLinearGroup.map (y : R.R →+* Ql l) (ρ g) =
      Matrix.GeneralLinearGroup.map (j : (alg.self E fd).R →+* Ql l) (σE g) := by rw [← hf g hg]; rfl
    rw [e1]
    ext a b
    exact congrArg (fun u : GL (Fin 2) (Ol l) => ((u.val a b : Ol l) : Ql l)) (p g hg)
  have hyv : ∀ g ∈ loc F P, (ρ g).val.map y = (gen σ g).val := fun g hg => congrArg Units.val (hy g hg)
  have hp : ∀ g ∈ Ine P ⊓ Gal F, (ρ g ^ e).val.map y = 1 := fun g hg => by
    have h1 : Matrix.GeneralLinearGroup.map (y : R.R →+* Ql l) (ρ g ^ e) = 1 := by
      rw [map_pow, hy g (hIH g hg)]
      have : gen σ g = Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) (σ g) := rfl
      rw [this, ← map_pow, he g hg, map_one]
    exact congrArg Units.val h1
  have htr : ∀ g ∈ Ine P ⊓ Gal F, ∃ o : OE E, y (ρ g).val.trace = (o : Ql l) := fun g hg =>
    ⟨(σE g).val.trace, by
      have h1 : Matrix.GeneralLinearGroup.map (y : R.R →+* Ql l) (ρ g) =
        Matrix.GeneralLinearGroup.map (j : (alg.self E fd).R →+* Ql l) (σE g) := by rw [← hf g (hIH g hg)]; rfl
      have h2 : y (ρ g).val.trace = ((ρ g).val.map y).trace := tr_map (y : R.R →+* Ql l) _
      rw [h2]
      refine (congrArg Matrix.trace (congrArg Units.val h1)).trans ?_
      exact (tr_map (j : (alg.self E fd).R →+* Ql l) _).symm⟩
  obtain ⟨Z, -, hZ, hk, hZp⟩ := hKW l 2 e E F P ρb R ρ y hA fd e0 h.univ hp htr
  have hV : ∀ x ∈ Z, x ∈ V R (van R Z) := fun x hx r hr => mem_van.1 hr x hx
  have hdt : ∀ x ∈ Z, ∀ g ∈ Ine P ⊓ Gal F, x (ρ g).val.det = y (ρ g).val.det := fun x hx g hg => by
    have hm : (ρ (g * g)).val = (ρ g).val * (ρ g).val := by
      rw [h.univ.1.hom g (hIH g hg) g (hIH g hg)]; rfl
    have a := two_det (ρ g).val
    rw [← hm] at a
    have ax := congrArg x a
    have ay := congrArg y a
    simp only [map_mul, map_sub, map_pow, map_ofNat] at ax ay
    rw [(hZp x (hV x hx) g hg).2, (hZp x (hV x hx) _ (mul_mem hg hg)).2, ← ay] at ax
    exact mul_left_cancel₀ two_ne_zero ax
  have hyd : ∀ g ∈ loc F P, y (ρ g).val.det = (gen σ g).val.det := fun g hg => by
    rw [← hyv g hg]; exact (y : R.R →+* Ql l).map_det _
  have hI : dI w (Ine P ⊓ Gal F) R ρ ≤ van R Z := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨g, hg, rfl⟩
    refine mem_van.2 fun x hx => ?_
    rw [map_sub, map_mul, map_one, hdt x hx g hg, hyd g (hIH g hg), AlgHom.commutes]
    exact sub_eq_zero.2 (h.pnt.det g hg)
  obtain ⟨Z₀, h1, h2, h3, h4⟩ := hRe l w E F P ρb R ρ Z 3 h.two h.tch h.fF h.max fd h.univ h.det hZ
    (by simpa using hk) hI
  refine ⟨Z₀, h1, by simpa using h2, h3, fun g hg hsg a b => mem_van.2 fun y₀ hy₀ => ?_⟩
  obtain ⟨y₁, hy₁, ψ, -, hψ1, hψ2⟩ := h4 y₀ hy₀
  have hg1 : (gen σ g).val = 1 := by
    have : gen σ g = Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) (σ g) := rfl
    rw [this, hsg, map_one]; rfl
  have e1 : (ρ g).val.map y₁ = 1 := by
    refine unip e0 ?_ ?_ ?_
    · have := (hZp y₁ (hV _ hy₁) g hg).1
      rw [Units.val_pow_eq_pow_val] at this
      exact (map_pow ((y₁ : R.R →+* Ql l).mapMatrix) (ρ g).val e).symm.trans this
    · have t1 : ((ρ g).val.map y₁).trace = y₁ (ρ g).val.trace := (tr_map (y₁ : R.R →+* Ql l) _).symm
      have t2 : y (ρ g).val.trace = ((ρ g).val.map y).trace := tr_map (y : R.R →+* Ql l) _
      rw [t1, (hZp y₁ (hV _ hy₁) g hg).2, t2, hyv g (hIH g hg), hg1]
      simp
    · have t1 : ((ρ g).val.map y₁).det = y₁ (ρ g).val.det := ((y₁ : R.R →+* Ql l).map_det _).symm
      rw [t1, hdt y₁ hy₁ g hg, hyd g (hIH g hg), hg1, Matrix.det_one]
  have e2 := hψ2 g (hIH g hg)
  rw [hψ1 g hg, e1] at e2
  have e3 := congrFun (congrFun e2 a) b
  simp only [Matrix.map_apply] at e3
  simp only [Matrix.sub_apply, map_sub, e3]
  simp [Matrix.one_apply, apply_ite y₀]

end TotallyRealModularity.H.v
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open TotallyRealModularity.NebentypusAwayFromL (om toZMod_teichmullerCharacter teichmullerCharacter_pow_sub_one sc sc_comm sc_det sc_map sc_val)
open EllipticTateModule.BigImagePersistence (zmodCastToCharField f_eq)
open EllipticTateModule (zO)
noncomputable section
namespace TotallyRealModularity.H.v
variable {l : ℕ} [Fact l.Prime]

section grp
variable {Γ : Type} [Group Γ] (T W : Γ)
def PowZModVal (b : ZMod l) : Γ := T ^ b.val
def OneOrElement (e : ZMod l) : Γ := if e = 1 then 1 else W
def CosetRepresentative₃ (b e : ZMod l) : Γ := OneOrElement W e * PowZModVal T b
variable {T W}
theorem powZModVal_add (hT : T ^ l = 1) (b b' : ZMod l) : PowZModVal T (b + b') = PowZModVal T b * PowZModVal T b' := by
  rw [PowZModVal, ZMod.val_add, ← pow_eq_pow_mod _ hT, pow_add]; rfl
theorem powZModVal_zero : PowZModVal T (0 : ZMod l) = 1 := by simp [PowZModVal]
theorem Tz_neg_eq_inv (hT : T ^ l = 1) (b : ZMod l) : PowZModVal T (-b) = (PowZModVal T b)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← powZModVal_add hT, neg_add_cancel, powZModVal_zero])
theorem powZModVal_mul_involution (hT : T ^ l = 1) (hW : W * W = 1) (hWT : W * T * W = T⁻¹) (b : ZMod l) :
    PowZModVal T b * W = W * PowZModVal T (-b) := by
  have hi : W⁻¹ = W := inv_eq_of_mul_eq_one_left hW
  have h1 : W * T ^ b.val * W = (T ^ b.val)⁻¹ := by
    have := conj_pow (a := W) (b := T) (i := b.val)
    rw [hi, hWT, inv_pow] at this
    exact this.symm
  rw [Tz_neg_eq_inv hT, PowZModVal, ← h1, ← mul_assoc, ← mul_assoc, hW, one_mul]
theorem Ps_mul (h2 : (1 : ZMod l) ≠ -1) (hT : T ^ l = 1) (hW : W * W = 1) (hWT : W * T * W = T⁻¹) {b b' e e' : ZMod l}
    (he : e = 1 ∨ e = -1) (he' : e' = 1 ∨ e' = -1) : CosetRepresentative₃ T W b e * CosetRepresentative₃ T W b' e' = CosetRepresentative₃ T W (b' + b * e') (e * e') := by
  have w1 : OneOrElement W (1 : ZMod l) = 1 := by simp [OneOrElement]
  have w2 : OneOrElement W (-1 : ZMod l) = W := by simp [OneOrElement, h2.symm]
  rcases he' with rfl | rfl
  · simp only [CosetRepresentative₃, w1, one_mul, mul_one, powZModVal_add hT, add_comm b', mul_assoc]
  · have e1 : OneOrElement W e * W = OneOrElement W (e * -1) := by
      rcases he with rfl | rfl
      · simp [w1, w2]
      · simp [w1, w2, hW]
    have e2 : PowZModVal T (b' + b * -1) = PowZModVal T (-b) * PowZModVal T b' := by rw [mul_neg_one, add_comm, powZModVal_add hT]
    simp only [CosetRepresentative₃, w2]
    rw [e2, ← e1, mul_assoc (OneOrElement W e), ← mul_assoc (PowZModVal T b), powZModVal_mul_involution hT hW hWT]
    simp only [mul_assoc]
end grp

theorem T_pow {A : Type} [CommRing A] [IsDomain A] (u : Aˣ) {a c : A} {n : ℕ} (hu : (u : A) ^ n = 1)
    (hne : (u : A) ≠ (u⁻¹ : Aˣ)) (h2 : 2 * a = u + (u⁻¹ : Aˣ)) (hc : c = a ^ 2 - 1) :
    (!![a, 1; c, a] : Matrix (Fin 2) (Fin 2) A) ^ n = 1 := by
  obtain ⟨v, hv⟩ : ∃ v : A, v = (u⁻¹ : Aˣ) := ⟨_, rfl⟩
  rw [← hv] at hne h2
  have uv : (u : A) * v = 1 := by rw [hv]; simp
  have vn : v ^ n = 1 := by
    have := congrArg (· * v ^ n) hu
    simpa [← mul_pow, uv] using this.symm
  set M : Matrix (Fin 2) (Fin 2) A := !![a, 1; c, a] with hM
  have eig : ∀ x y : A, x + y = 2 * a → x * y = 1 → M * (M - y • 1) = x • (M - y • 1) := fun x y h h' => by
    subst hc
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hM, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    · linear_combination (-a) * h + h'
    · linear_combination (-1 : A) * h
    · linear_combination (-(a ^ 2 - 1)) * h
    · linear_combination (-a) * h + h'
  have pw : ∀ x y : A, x + y = 2 * a → x * y = 1 → ∀ k : ℕ, M ^ k * (M - y • 1) = x ^ k • (M - y • 1) :=
    fun x y h h' k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, mul_assoc, eig x y h h', Matrix.mul_smul, ih, smul_smul, pow_succ']
  have a1 := pw u v h2.symm uv n
  have a2 := pw v u (by rw [add_comm]; exact h2.symm) (by rw [mul_comm]; exact uv) n
  rw [hu, one_smul] at a1
  rw [vn, one_smul] at a2
  have d := congrArg₂ (· - ·) a2 a1
  simp only [← mul_sub] at d
  have e1 : M - (u : A) • (1 : Matrix (Fin 2) (Fin 2) A) - (M - v • 1) = (v - u) • 1 := by
    rw [sub_smul]; abel
  rw [e1] at d
  rw [Matrix.mul_smul, mul_one] at d
  ext i j
  have := congrFun (congrFun d i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ (sub_ne_zero.2 hne.symm) this

theorem mkT {A : Type} [CommRing A] (a : A) : ∃ T W : GL (Fin 2) A, T.val = !![a, 1; a ^ 2 - 1, a] ∧
    W.val = !![1, 0; 0, -1] ∧ W * W = 1 ∧ W * T * W = T⁻¹ := by
  let T : GL (Fin 2) A := ⟨!![a, 1; a ^ 2 - 1, a], !![a, -1; -(a ^ 2 - 1), a], by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring, by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring⟩
  let W : GL (Fin 2) A := ⟨!![1, 0; 0, -1], !![1, 0; 0, -1], by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two], by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  refine ⟨T, W, rfl, rfl, Units.ext ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [W, Matrix.mul_apply, Fin.sum_univ_two]
  · refine eq_inv_of_mul_eq_one_left (Units.ext ?_)
    ext i j; fin_cases i <;> fin_cases j <;> simp [W, T, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem res_root {z : Ol l} (h : z ^ l = 1) : residue (Ol l) z = 1 := by
  have h1 : (residue (Ol l) z - 1) ^ l = 0 := by
    rw [sub_pow_char, ← map_pow, h]; simp
  exact sub_eq_zero.1 (pow_eq_zero_iff (Fact.out : l.Prime).ne_zero |>.1 h1)

theorem ex_T (h2 : l ≠ 2) : ∃ T W : GL (Fin 2) (Ol l), T ^ l = 1 ∧ W * W = 1 ∧ W * T * W = T⁻¹ ∧ T.val.det = 1 ∧
    W.val = !![1, 0; 0, -1] ∧ (Matrix.GeneralLinearGroup.map (residue (Ol l)) T).val = !![1, 1; 0, 1] := by
  have lp : l.Prime := Fact.out
  have : NeZero l := ⟨lp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Ql l) l
  have hm : ζ ∈ Ol l := by
    rcases (Ol l).mem_or_inv_mem ζ with h | h
    · exact h
    · have e : ζ = (ζ⁻¹) ^ (l - 1) := by
        have z0 : ζ ≠ 0 := hζ.ne_zero lp.ne_zero
        rw [inv_pow]
        refine eq_inv_of_mul_eq_one_left ?_
        rw [← pow_succ', Nat.sub_add_cancel lp.one_le, hζ.pow_eq_one]
      rw [e]; exact pow_mem h _
  let z : Ol l := ⟨ζ, hm⟩
  have hz : z ^ l = 1 := Subtype.ext (by simpa [z] using hζ.pow_eq_one)
  let u : (Ol l)ˣ := Units.ofPowEqOne z l hz lp.ne_zero
  have uz : (u : Ol l) = z := rfl
  have ul : (u : Ol l) ^ l = 1 := hz
  have hne : (u : Ol l) ≠ (u⁻¹ : (Ol l)ˣ) := fun e => by
    have e1 : (u : Ol l) ^ 2 = 1 := by
      rw [sq]; nth_rw 2 [e]; simp
    have e2 : ζ ^ 2 = 1 := by simpa [uz, z] using congrArg (Subtype.val) e1
    exact h2 ((Nat.prime_dvd_prime_iff_eq lp Nat.prime_two).1 ((hζ.pow_eq_one_iff_dvd 2).1 e2))
  have r2 : (2 : kl l) ≠ 0 := fun e => h2 ((Nat.prime_dvd_prime_iff_eq lp Nat.prime_two).1
    ((CharP.cast_eq_zero_iff (kl l) l 2).1 (by exact_mod_cast e)))
  obtain ⟨t, ht⟩ : IsUnit (2 : Ol l) := (residue_ne_zero_iff_isUnit _).1 (by rw [map_ofNat]; exact r2)
  let a : Ol l := ((u : Ol l) + (u⁻¹ : (Ol l)ˣ)) * (t⁻¹ : (Ol l)ˣ)
  have ha : 2 * a = u + (u⁻¹ : (Ol l)ˣ) := by
    simp only [a]; rw [← ht, mul_comm, mul_assoc]; simp
  let c : Ol l := a ^ 2 - 1
  have ru : residue (Ol l) (u : Ol l) = 1 := res_root ul
  have ru' : residue (Ol l) ((u⁻¹ : (Ol l)ˣ) : Ol l) = 1 := by
    have := congrArg (residue (Ol l)) (Units.mul_inv u)
    rwa [map_mul, ru, one_mul, map_one] at this
  have ra : residue (Ol l) a = 1 := by
    have := congrArg (residue (Ol l)) ha
    rw [map_mul, map_add, ru, ru', map_ofNat] at this
    refine mul_left_cancel₀ r2 ?_
    rw [this]; norm_num
  have rc : residue (Ol l) c = 0 := by simp [c, ra]
  obtain ⟨T, W, hT, hW, WW, WT⟩ := mkT a
  have Tl := T_pow u ul hne ha rfl (c := c)
  refine ⟨T, W, Units.ext ?_, WW, WT, ?_, hW, ?_⟩
  · rw [Units.val_pow_eq_pow_val, hT]; exact Tl
  · rw [hT, Matrix.det_fin_two_of]; ring
  · have : (Matrix.GeneralLinearGroup.map (residue (Ol l)) T).val = T.val.map (residue (Ol l)) := rfl
    rw [this, hT]
    ext i j; fin_cases i <;> fin_cases j <;> simp [ra]
end TotallyRealModularity.H.v
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing Matrix.GeneralLinearGroup
open TotallyRealModularity.NebentypusAwayFromL (om toZMod_teichmullerCharacter teichmullerCharacter_pow_sub_one sc sc_comm sc_det sc_map sc_val)
open TotallyRealModularity.SerreNebentypus (eQ eZ)
open EllipticTateModule.BigImagePersistence (zmodCastToCharField f_eq)
open EllipticTateModule (zO IsOpenKernelHom)
noncomputable section
namespace TotallyRealModularity.H.v
variable {l : ℕ} [Fact l.Prime]

def TeichmullerLiftIntegralClosure (l : ℕ) [Fact l.Prime] : (ZMod l)ˣ →* (Ol l)ˣ := (Units.map (zO l).toMonoidHom).comp (om l)
theorem residue_teichmullerLiftIntegralClosure (x : (ZMod l)ˣ) : residue (Ol l) (TeichmullerLiftIntegralClosure l x : Ol l) = zmodCastToCharField l x := by
  show residue (Ol l) (zO l (om l x : ℤ_[l])) = _
  rw [f_eq, toZMod_teichmullerCharacter]
theorem Tu_pow_sub_one_eq_one (x : (ZMod l)ˣ) : TeichmullerLiftIntegralClosure l x ^ (l - 1) = 1 := by
  rw [← map_pow, ZMod.units_pow_card_sub_one_eq_one, map_one]

theorem U_pow {K : Type} [CommRing K] (n : ℕ) : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) K) ^ n = !![1, (n : K); 0, 1] := by
  induction n with
  | zero => simp [Matrix.one_fin_two]
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem res_Ps {T W : GL (Fin 2) (Ol l)} (hT : (map (residue (Ol l)) T).val = !![1, 1; 0, 1])
    (hW : W.val = !![1, 0; 0, -1]) (h2 : (1 : ZMod l) ≠ -1) (b : ZMod l) {e : ZMod l} (he : e = 1 ∨ e = -1) :
    (map (residue (Ol l)) (CosetRepresentative₃ T W b e)).val = !![1, zmodCastToCharField l b; 0, zmodCastToCharField l e] := by
  have t1 : (map (residue (Ol l)) (PowZModVal T b)).val = !![1, zmodCastToCharField l b; 0, 1] := by
    rw [PowZModVal, map_pow, Units.val_pow_eq_pow_val, hT, U_pow]
    congr 2
    rw [← map_natCast (zmodCastToCharField l), ZMod.natCast_zmod_val]
  rw [CosetRepresentative₃, map_mul, Units.val_mul, t1]
  rcases he with rfl | rfl
  · simp [OneOrElement, Matrix.one_fin_two]
  · have w2 : (map (residue (Ol l)) (OneOrElement W (-1 : ZMod l))).val = !![1, 0; 0, -1] := by
      have : OneOrElement W (-1 : ZMod l) = W := by simp [OneOrElement, h2.symm]
      rw [this]
      show W.val.map (residue (Ol l)) = _
      rw [hW]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [w2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem det_Ps {T W : GL (Fin 2) (Ol l)} (hT : T.val.det = 1) (hW : W.val = !![1, 0; 0, -1]) (b e : ZMod l) :
    (CosetRepresentative₃ T W b e).val.det ^ 2 = 1 := by
  rw [CosetRepresentative₃, Units.val_mul, Matrix.det_mul, PowZModVal, Units.val_pow_eq_pow_val, Matrix.det_pow, hT, one_pow, mul_one, OneOrElement]
  split_ifs
  · simp
  · rw [hW, Matrix.det_fin_two_of]; ring

theorem borel₂ (h2 : l ≠ 2) {H : Subgroup G} {t : Rep 2 (ZMod l)} (ht : IsHom H t) (h0 : ∀ g ∈ H, (t g).val 1 0 = 0)
    (he : ∀ g ∈ H, (t g).val 1 1 ^ 2 = (t g).val 0 0 ^ 2) :
    ∃ σ₀ : Rep 2 (Ol l), IsHom H σ₀ ∧ (∀ g ∈ H, t g = 1 → σ₀ g = 1) ∧
      (∀ g ∈ H, red σ₀ g = map (zmodCastToCharField l) (t g)) ∧ ∀ g ∈ H, (σ₀ g).val.det ^ (2 * (l - 1)) = 1 := by
  have lp : l.Prime := Fact.out
  have h2' : (1 : ZMod l) ≠ -1 := fun e => h2 ((Nat.prime_dvd_prime_iff_eq lp Nat.prime_two).1 (by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    linear_combination e))
  obtain ⟨T, W, Tl, WW, WT, dT, vW, rT⟩ := ex_T (l := l) h2
  have dt : ∀ g ∈ H, (t g).val 0 0 * (t g).val 1 1 ≠ 0 := fun g hg => by
    have := (Matrix.isUnits_det_units (t g)).ne_zero
    rwa [Matrix.det_fin_two, h0 g hg, mul_zero, sub_zero] at this
  have a0 : ∀ g ∈ H, (t g).val 0 0 ≠ 0 := fun g hg => left_ne_zero_of_mul (dt g hg)
  have ex : ∀ g, ∃ u : (ZMod l)ˣ, g ∈ H → (u : ZMod l) = (t g).val 0 0 := fun g => by
    by_cases c : g ∈ H
    · exact ⟨Units.mk0 _ (a0 g c), fun _ => rfl⟩
    · exact ⟨1, fun c' => absurd c' c⟩
  choose a ha using ex
  let b : G → ZMod l := fun g => (t g).val 0 1 / (t g).val 0 0
  let e : G → ZMod l := fun g => (t g).val 1 1 / (t g).val 0 0
  have he' : ∀ g ∈ H, e g = 1 ∨ e g = -1 := fun g hg => by
    refine mul_self_eq_one_iff.1 ?_
    simp only [e]
    have := a0 g hg
    field_simp
    linear_combination he g hg
  have mm : ∀ x ∈ H, ∀ y ∈ H, (t (x * y)).val = (t x).val * (t y).val := fun x hx y hy => by
    rw [ht x hx y hy]; rfl
  have m00 : ∀ x ∈ H, ∀ y ∈ H, (t (x * y)).val 0 0 = (t x).val 0 0 * (t y).val 0 0 := fun x hx y hy => by
    rw [mm x hx y hy, Matrix.mul_apply, Fin.sum_univ_two, h0 y hy, mul_zero, add_zero]
  have m01 : ∀ x ∈ H, ∀ y ∈ H, (t (x * y)).val 0 1 = (t x).val 0 0 * (t y).val 0 1 + (t x).val 0 1 * (t y).val 1 1 :=
    fun x hx y hy => by rw [mm x hx y hy, Matrix.mul_apply, Fin.sum_univ_two]
  have m11 : ∀ x ∈ H, ∀ y ∈ H, (t (x * y)).val 1 1 = (t x).val 1 1 * (t y).val 1 1 := fun x hx y hy => by
    rw [mm x hx y hy, Matrix.mul_apply, Fin.sum_univ_two, h0 x hx, zero_mul, zero_add]
  refine ⟨fun g => sc (TeichmullerLiftIntegralClosure l (a g)) * CosetRepresentative₃ T W (b g) (e g), fun x hx y hy => ?_, fun g hg h1 => ?_, fun g hg => ?_, fun g hg => ?_⟩
  · have ea : a (x * y) = a x * a y := Units.ext (by
      rw [Units.val_mul, ha _ (mul_mem hx hy), ha x hx, ha y hy, m00 x hx y hy])
    have eb' : b (x * y) = b y + b x * e y := by
      have := a0 x hx
      have := a0 y hy
      simp only [b, e]
      rw [m00 x hx y hy, m01 x hx y hy]
      field_simp
    have ee : e (x * y) = e x * e y := by
      have := a0 x hx
      have := a0 y hy
      simp only [e]
      rw [m00 x hx y hy, m11 x hx y hy]
      field_simp
    dsimp only
    rw [ea, eb', ee, ← Ps_mul h2' Tl WW WT (he' x hx) (he' y hy), map_mul, map_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (CosetRepresentative₃ T W (b x) (e x)), ← sc_comm]
    simp only [mul_assoc]
  · have e1 : a g = 1 := Units.ext (by rw [ha g hg, h1]; simp)
    have e2 : b g = 0 := by simp [b, h1]
    have e3 : e g = 1 := by simp [e, h1]
    simp [e1, e2, e3, CosetRepresentative₃, OneOrElement, powZModVal_zero]
  · have r1 : map (residue (Ol l)) (sc (TeichmullerLiftIntegralClosure l (a g))) = sc (Units.map (residue (Ol l)).toMonoidHom (TeichmullerLiftIntegralClosure l (a g))) := sc_map _ _
    have r2 := res_Ps rT vW h2' (b g) (he' g hg)
    have a1 := a0 g hg
    have ja : residue (Ol l) (TeichmullerLiftIntegralClosure l (a g) : Ol l) = zmodCastToCharField l ((t g).val 0 0) := by rw [residue_teichmullerLiftIntegralClosure, ha g hg]
    refine Units.ext ?_
    ext i j
    show (map (residue (Ol l)) (sc (TeichmullerLiftIntegralClosure l (a g)) * CosetRepresentative₃ T W (b g) (e g))).val i j = zmodCastToCharField l ((t g).val i j)
    rw [map_mul, r1, sc_val, r2]
    show residue (Ol l) (TeichmullerLiftIntegralClosure l (a g) : Ol l) * _ = _
    rw [ja]
    have j1 : zmodCastToCharField l ((t g).val 0 0) * zmodCastToCharField l (b g) = zmodCastToCharField l ((t g).val 0 1) := by
      rw [← map_mul]; congr 1; simp only [b]; field_simp
    have j2 : zmodCastToCharField l ((t g).val 0 0) * zmodCastToCharField l (e g) = zmodCastToCharField l ((t g).val 1 1) := by
      rw [← map_mul]; congr 1; simp only [e]; field_simp
    fin_cases i <;> fin_cases j
    · simp
    · simpa using j1
    · simp [h0 g hg]
    · simpa using j2
  · dsimp only
    have u1 : (TeichmullerLiftIntegralClosure l (a g) : Ol l) ^ (l - 1) = 1 := by rw [← Units.val_pow_eq_pow_val, Tu_pow_sub_one_eq_one]; rfl
    have d1 := det_Ps dT vW (b g) (e g)
    rw [sc_det]
    generalize l - 1 = m at u1 ⊢
    generalize (CosetRepresentative₃ T W (b g) (e g)).val.det = d at d1 ⊢
    generalize (TeichmullerLiftIntegralClosure l (a g) : Ol l) = u at u1 ⊢
    calc (u ^ 2 * d) ^ (2 * m) = (u ^ m) ^ 4 * (d ^ 2) ^ m := by ring
      _ = 1 := by rw [u1, d1]; simp

theorem rep_of {H : Subgroup G} {σ : Rep 2 (Ol l)} (h : IsOpenKernelHom H σ) : IsRep H σ := by
  obtain ⟨hh, N, fd, hN⟩ := h
  refine ⟨hh, fun g₀ hg₀ => ?_⟩
  have hW : IsOpen {g : G | g₀⁻¹ * g ∈ Gal N} := (isOpen_Gal N).preimage (continuous_const.mul continuous_id)
  have ev : (fun g => ((gen σ g).val : Matrix (Fin 2) (Fin 2) (Ql l))) =ᶠ[nhdsWithin g₀ H] fun _ => (gen σ g₀).val := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hW.mem_nhds (show g₀⁻¹ * g₀ ∈ Gal N by simp [one_mem])),
      self_mem_nhdsWithin] with g h1 h2
    have h3 : g₀⁻¹ * g ∈ H := mul_mem (inv_mem hg₀) h2
    have e : σ g = σ g₀ := by
      have := hh g₀ hg₀ _ h3
      rwa [mul_inv_cancel_left, hN _ ⟨h3, h1⟩, mul_one] at this
    simp only [gen, e]
  exact continuousWithinAt_const.congr_of_eventuallyEq ev rfl

theorem eq_one_of_pow_eq_one_of_residue_eq_one {x : Ol l} {n : ℕ} (hn : ¬ l ∣ n) (h : x ^ n = 1) (e : residue (Ol l) x = 1) : x = 1 := by
  have g := geom_sum_mul x n
  rw [h, sub_self, mul_eq_zero] at g
  rcases g with g | g
  · have := congrArg (residue (Ol l)) g
    simp [map_sum, e] at this
    exact absurd ((CharP.cast_eq_zero_iff (kl l) l n).1 this) hn
  · exact sub_eq_zero.1 g

theorem reduction_conj₂ (C : GL (Fin 2) (Ol l)) (σ : Rep 2 (Ol l)) (g : G) :
    red (cj C σ) g = map (residue (Ol l)) C * red σ g * (map (residue (Ol l)) C)⁻¹ := by
  simp [red, cj, map_mul, map_inv]

theorem lift_GL (D : GL (Fin 2) (kl l)) : ∃ C : GL (Fin 2) (Ol l), map (residue (Ol l)) C = D := by
  have s := residue_surjective (R := Ol l)
  choose f hf using fun x => s x
  let M : Matrix (Fin 2) (Fin 2) (Ol l) := D.val.map f
  have e : M.map (residue (Ol l)) = D.val := by ext i j; exact hf _
  have d : IsUnit M.det := (residue_ne_zero_iff_isUnit _).1 (by
    have : residue (Ol l) M.det = D.val.det := by rw [← e]; exact (residue (Ol l)).map_det M
    rw [this]
    exact (Matrix.isUnits_det_units D).ne_zero)
  exact ⟨((Matrix.isUnit_iff_isUnit_det M).2 d).unit, Units.ext e⟩

theorem Pnt_cj_of_pow_eq_one_on_Ine {w : G → ℤ_[l]ˣ} {F : Fld} {P : Ideal Zb} {ρb : Rep 2 (kl l)} (h : ResidualLocalData w F P ρb) (hP : (l : Zb) ∉ P)
    {σ₀ : Rep 2 (Ol l)} (C : GL (Fin 2) (Ol l)) (hr : IsRep (loc F P) σ₀) (hred : ∀ g ∈ loc F P, red (cj C σ₀) g = ρb g)
    {e n : ℕ} (e0 : 0 < e) (he : ∀ g ∈ Ine P ⊓ Gal F, σ₀ g ^ e = 1) (hn : ¬ l ∣ n)
    (hd : ∀ g ∈ Ine P ⊓ Gal F, (σ₀ g).val.det ^ n = 1) : IsPotCrystallineLocalLift w F P ρb (cj C σ₀) := by
  have hA : TameTaylorWilesSystems.Away l F P := ⟨h.fF, h.max, hP⟩
  have lp : l.Prime := Fact.out
  have hIH : ∀ g ∈ Ine P ⊓ Gal F, g ∈ loc F P := fun g hg => ⟨Ideal.inertia_le_stabilizer P hg.1, hg.2⟩
  refine ⟨⟨isRep_conjRep₂ hr C, hred⟩, fun g hg => ?_, fun c => absurd c hP, fun _ => ⟨e, e0, fun g hg => ?_⟩⟩
  · have dcj : (cj C σ₀ g).val.det = (σ₀ g).val.det := by
      show (C * σ₀ g * C⁻¹).val.det = _
      rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_comm C.val.det, mul_assoc, ← Matrix.det_mul,
        ← Units.val_mul, mul_inv_cancel]
      simp
    have hw : zO l (w g : ℤ_[l]) ^ (l - 1) = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, h.tch.ord g (hIH g hg)]; simp
    have rd : residue (Ol l) (σ₀ g).val.det = (ρb g).val.det := by
      rw [← hred g (hIH g hg), ← dcj]; exact (residue (Ol l)).map_det _
    have nl : ¬ l ∣ (l - 1) * n := fun c => by
      rcases (Nat.Prime.dvd_mul lp).1 c with c | c
      · have := Nat.le_of_dvd (by have := lp.two_le; omega) c
        have := lp.pos
        omega
      · exact hn c
    have hx : zO l (w g : ℤ_[l]) * (σ₀ g).val.det = 1 := by
      refine eq_one_of_pow_eq_one_of_residue_eq_one nl ?_ ?_
      · rw [mul_pow, pow_mul, hw, one_pow, one_mul, mul_comm, pow_mul, hd g hg, one_pow]
      · have e1 : eZ w g = PadicInt.toZMod (w g : ℤ_[l]) := by
          rw [eZ, Kb.eb_eq_one_of_Away_of_mem_Ine hA hg, one_mul]
        have e2 := h.det g (hIH g hg)
        rw [map_mul, f_eq, rd, ← e1]
        rwa [← map_natCast (zmodCastToCharField l), ZMod.natCast_zmod_val] at e2
    have e3 := congrArg (fun x : Ol l => (x : Ql l)) hx
    have e4 : (gen (cj C σ₀) g).val.det = (((σ₀ g).val.det : Ol l) : Ql l) := by
      rw [← dcj]; exact ((algebraMap (Ol l) (Ql l)).map_det _).symm
    rw [e4, eQ, LocalLiftingRing.B.cyclotomicChar_eq_one_of_mem_inertia h.max hP hg.1, one_mul]
    exact e3
  · show (C * σ₀ g * C⁻¹) ^ e = 1
    rw [conj_pow, he g hg]; simp

end TotallyRealModularity.H.v
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing Matrix.GeneralLinearGroup
open TotallyRealModularity.H.v
open EllipticTateModule.BigImagePersistence (zmodCastToCharField)
open EllipticTateModule (IsOpenKernelHom)
noncomputable section
namespace TotallyRealModularity.H
variable {l : ℕ} [Fact l.Prime]

theorem v.eb_sq_eq_one_of_Away {F : Fld} {P : Ideal Zb} (hA : TameTaylorWilesSystems.Away l F P) (hq : (GaloisComparison.qq F P : ZMod l) ^ 2 = 1) :
    ∀ g ∈ loc F P, eb l g ^ 2 = 1 := by
  intro g hg
  have := hA.1
  have := hA.2.1
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob F P
  have fc : FiniteDimensional ℚ (cyc l) := AutomorphyLiftingStatement.fd_cyc (Fact.out : l.Prime).pos
  obtain ⟨a, σ, u, hσ, -, hu, e⟩ := (LocalLiftingRing.unr F P φ hA.1 hA.2.1 hφ).1 (cyc l) fc g hg
  have e1 : eb l φ = (GaloisComparison.qq F P : ZMod l) := AutomorphyLiftingStatement.modCyclotomicCharacter_frob hA.2.1 hA.2.2 hφ
  have hb : ∀ x, eb l x = (modCyclotomicCharacter l x : ZMod l) := fun _ => rfl
  have e2 : eb l g = eb l σ * eb l φ ^ a * eb l u := by
    rw [e]; simp only [hb, map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val]
  have e3 : eb l u = 1 := by rw [hb, modCyclotomicCharacter_one hu]; rfl
  rw [e2, Kb.eb_eq_one_of_Away_of_mem_Ine hA hσ, e3, e1, one_mul, mul_one, ← pow_mul, mul_comm, pow_mul, hq, one_pow]

theorem v.generalLinear_map_primeField_injective : Function.Injective (map (zmodCastToCharField l) : GL (Fin 2) (ZMod l) →* GL (Fin 2) (kl l)) := fun a b h => Units.ext (by
  ext i j
  exact (zmodCastToCharField l).injective (congrArg (fun s : GL (Fin 2) (kl l) => s.val i j) h))

theorem v.lift_bot (s : GL (Fin 2) (kl l)) (h : G.entriesInPrimeField l s) : ∃ t, map (zmodCastToCharField l) t = s := by
  have e : ∀ i j, ∃ y : ZMod l, zmodCastToCharField l y = s.val i j := fun i j =>
    (bot_le : (⊥ : Subfield (kl l)) ≤ (zmodCastToCharField l).fieldRange) (h i j)
  choose f hf using e
  have hm : (Matrix.of f).map (zmodCastToCharField l) = s.val := by ext i j; exact hf i j
  have d : (Matrix.of f).det ≠ 0 := fun z => by
    have : (s.val).det = 0 := by rw [← hm, ← RingHom.mapMatrix_apply, ← RingHom.map_det, z, map_zero]
    exact (Matrix.isUnits_det_units s).ne_zero this
  exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ d, Units.ext hm⟩

theorem localPointTameImplication_holds : LocalPointTameImplication := by
  intro hMin hDich _ l _ w F P ρb h hP ⟨Y, hY⟩ hT
  have hA : TameTaylorWilesSystems.Away l F P := ⟨h.fF, h.max, hP⟩
  have l5 := h.five
  have h2 : l ≠ 2 := by omega
  have lp : l.Prime := Fact.out
  have hIH : ∀ g ∈ Ine P ⊓ Gal F, g ∈ loc F P := fun g hg => ⟨Ideal.inertia_le_stabilizer P hg.1, hg.2⟩
  have ex : ∀ g, ∃ x : GL (Fin 2) (ZMod l), g ∈ loc F P → map (zmodCastToCharField l) x = Y⁻¹ * ρb g * Y := fun g => by
    by_cases c : g ∈ loc F P
    · obtain ⟨x, hx⟩ := v.lift_bot _ (hY g c)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨1, fun c' => absurd c' c⟩
  choose s hs using ex
  have hz : IsOpenKernelHom (loc F P) s := by
    obtain ⟨hh, N, fN, hN⟩ := h.fz
    refine ⟨fun x hx y hy => v.generalLinear_map_primeField_injective ?_, N, fN, fun g hg => v.generalLinear_map_primeField_injective ?_⟩
    · rw [map_mul, hs _ (mul_mem hx hy), hs x hx, hs y hy, hh x hx y hy]; group
    · rw [hs g hg.1, hN g hg, map_one]; simp
  have caseA : (∃ e : ℕ, ¬ l ∣ e ∧ ∀ g ∈ Ine P ⊓ Gal F, s g ^ e = 1) → ∃ σ, IsPotCrystallineLocalLift w F P ρb σ := by
    rintro ⟨e, hle, he⟩
    have e0 : 0 < e := Nat.pos_of_ne_zero fun z => hle (z ▸ dvd_zero l)
    let E : Cf l := ⊥
    have fd : FiniteDimensional ℚ_[l] E := inferInstance
    have hov : Over E (loc F P) (push (zmodCastToCharField l) s) :=
      ⟨IsHom.push _ hz.1, TameTaylorWilesSystems.TameRingComponents.smooth_push_of_smooth _ (Kb.smooth_of_openKernel hz), fun g _ a b => ⟨((s g).val a b).val, by
        rw [map_natCast, ← map_natCast (zmodCastToCharField l), ZMod.natCast_zmod_val]; rfl⟩⟩
    have hpow : ∀ g ∈ Ine P ⊓ Gal F, push (zmodCastToCharField l) s g ^ e = 1 := fun g hg => by
      have := congrArg (map (zmodCastToCharField l)) (he g hg)
      simpa [push] using this
    obtain ⟨σ, hσ, hσe⟩ := hMin l 2 e E F P _ (alg.self E fd) hA fd hle hov hpow
    let j : (alg.self E fd).R →ₐ[OE E] Ql l := Algebra.ofId (OE E) (Ql l)
    obtain ⟨⟨σ₀, hp⟩, hL⟩ := (alg.ptInt l E (alg.self E fd) j fd).2.2 2 (loc F P) _ σ hσ
    have hm := hL σ₀ hp
    have ge : ∀ g ∈ Ine P ⊓ Gal F, σ₀ g ^ e = 1 := fun g hg => by
      have e1 : map (algebraMap (Ol l) (Ql l)) (σ₀ g ^ e) = 1 := by
        rw [map_pow]
        have e2 : map (algebraMap (Ol l) (Ql l)) (σ₀ g) = gen σ₀ g := rfl
        rw [e2, ← hp g (hIH g hg), push, ← map_pow, hσe g hg, map_one]
      refine Units.ext ?_
      ext a b
      have e3 := congrArg (fun u : GL (Fin 2) (Ql l) => u.val a b) e1
      have e4 : (1 : GL (Fin 2) (Ql l)).val a b = (((1 : GL (Fin 2) (Ol l)).val a b : Ol l) : Ql l) := by
        by_cases c : a = b <;> simp [c]
      exact e3.trans e4
    obtain ⟨C, hC⟩ := lift_GL Y
    refine ⟨_, Pnt_cj_of_pow_eq_one_on_Ine h hP C hm.1 (fun g hg => ?_) e0 ge hle fun g hg => ?_⟩
    · rw [v.reduction_conj₂, hm.2 g hg, hC, push, hs g hg]; group
    · rw [← Matrix.det_pow, ← Units.val_pow_eq_pow_val, ge g hg]; simp
  by_cases c : ∃ e : ℕ, ¬ l ∣ e ∧ ∀ g ∈ Ine P ⊓ Gal F, s g ^ e = 1
  · exact caseA c
  rcases hDich l F P s l5 hA hz with c' | ⟨X, tri, -⟩
  · exact caseA c'
  have hq : (GaloisComparison.qq F P : ZMod l) ^ 2 = 1 := by
    rcases hT with ⟨e, hle, he⟩ | hq
    · refine absurd ⟨e, hle, fun g hg => v.generalLinear_map_primeField_injective ?_⟩ c
      have e1 : Y⁻¹ * ρb g * Y = Y⁻¹ * ρb g * (Y⁻¹)⁻¹ := by simp
      rw [map_pow, hs g (hIH g hg), e1, conj_pow, he g hg]; simp
    · exact hq
  have ht := NebentypusAwayFromL.openKernel_conj X hz
  obtain ⟨σ₀, a1, a2, a3, a4⟩ := borel₂ h2 ht.1 (fun g hg => (tri g hg).1) fun g hg => by
    have e1 := (tri g hg).2
    have e2 := v.eb_sq_eq_one_of_Away hA hq g hg
    show (X * s g * X⁻¹).val 1 1 ^ 2 = (X * s g * X⁻¹).val 0 0 ^ 2
    rw [← e1, mul_pow, e2, one_mul]
  have fz₀ : IsOpenKernelHom (loc F P) σ₀ := by
    obtain ⟨N, fN, hN⟩ := ht.2
    exact ⟨a1, N, fN, fun g hg => a2 g hg.1 (hN g hg)⟩
  obtain ⟨C, hC⟩ := lift_GL (Y * (map (zmodCastToCharField l) X)⁻¹)
  have c0 : 0 < Nat.card (GL (Fin 2) (ZMod l)) := Nat.card_pos
  refine ⟨_, Pnt_cj_of_pow_eq_one_on_Ine h hP C (rep_of fz₀) (fun g hg => ?_) c0 (fun g hg => ?_) (n := 2 * (l - 1)) ?_ fun g hg => a4 g (hIH g hg)⟩
  · rw [v.reduction_conj₂, a3 g hg, hC]
    show Y * (map (zmodCastToCharField l) X)⁻¹ * map (zmodCastToCharField l) (X * s g * X⁻¹) * (Y * (map (zmodCastToCharField l) X)⁻¹)⁻¹ = ρb g
    rw [map_mul, map_mul, map_inv, hs g hg]; group
  · rw [← a1.pow (hIH g hg)]
    refine a2 _ (pow_mem (hIH g hg) _) ?_
    rw [ht.1.pow (hIH g hg)]
    exact pow_card_eq_one'
  · intro d
    rcases (Nat.Prime.dvd_mul lp).1 d with d | d
    · exact h2 ((Nat.prime_dvd_prime_iff_eq lp Nat.prime_two).1 d)
    · have := Nat.le_of_dvd (by omega) d
      omega

theorem famWOf : FamWOf := v.famWOf

end TotallyRealModularity.H
end
end
section
namespace TotallyRealModularity.H
def SerreOf : Prop := LiftG2 6 G.entriesInPrimeField → PtI → ReducibleLocalLiftExists → PtV → G.FontaineMazurOddWeight 6 G.entriesInPrimeField → SerreNebentypus.T.NebentypusFormOfModel → WeightTwoIffInfinitesimalCharacter → NumberFieldModelExists → SerreAny
end TotallyRealModularity.H
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
open PolarisedDeformation (Lim Pt van V One tn)
open PolarisedDeformation.mk1 (cs tensor_cj_left isLift_tensor lift_iff cont_conj₂ aM lim_of pt_eq)
open Matrix.GeneralLinearGroup (map)
noncomputable section
namespace TotallyRealModularity.H.t
variable {l n : ℕ} [Fact l.Prime] {E : Cf l}

lemma isUnit_of_residue_ne_zero {o : OE E} (h : rs E o ≠ 0) : IsUnit o := by
  by_contra z
  have hm : o ∈ maximalIdeal (OE E) := by simpa using z
  exact h (res_eq_zero.2 (mem_lam.1 hm))

lemma ex_gl (M₀ : GL (Fin n) (kl l)) (h : ∀ i j, ∃ o : OE E, rs E o = M₀.val i j) :
    ∃ X : GL (Fin n) (OE E), map (rs E) X = M₀ := by
  choose a ha using h
  let M : Matrix (Fin n) (Fin n) (OE E) := a
  have hM : (rs E).mapMatrix M = M₀.val := by
    ext i j; exact ha i j
  have u : IsUnit M.det := by
    refine isUnit_of_residue_ne_zero ?_
    have d : rs E M.det = M₀.val.det := by rw [RingHom.map_det, hM]
    rw [d]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 M₀.isUnit).ne_zero
  exact ⟨((Matrix.isUnit_iff_isUnit_det M).2 u).unit, Units.ext hM⟩

lemma rX (C : CompleteNoetherianLocalAlgebra E) (X : GL (Fin n) (OE E)) : map (LocalLiftingRing.A.rr C) (map (aM C.R) X) = map (rs E) X := by
  apply Units.ext
  ext i j
  exact LocalLiftingRing.A.residueMap_algebraMap₃ C _

theorem closureCondition_conj {A : CompleteNoetherianLocalAlgebra E} {H : Subgroup G} {ρb ρ₂ : Rep n (kl l)} {r : Rep n A.R} {S S' : Rep n (Ol l) → Prop}
    (X : GL (Fin n) (OE E)) (h : Lim H ρb A r S) (e : ∀ g ∈ H, ρ₂ g = map (rs E) X * ρb g * (map (rs E) X)⁻¹)
    (hS : ∀ τ τ', S τ → (∀ g ∈ H, τ' g = map (coefficientRingInclusion₂ E) X * τ g * (map (coefficientRingInclusion₂ E) X)⁻¹) → S' τ') :
    Lim H ρ₂ A (cj (map (aM A.R) X) r) S' := by
  obtain ⟨B, σ, u, γ, Z, lB, hγ, cl, hv, hZ⟩ := h
  obtain ⟨a, b, d⟩ := (lift_iff B).1 lB
  refine ⟨B, cj (map (aM B.R) X) σ, u, map (aM A.R) X * γ * (map (aM A.R) X)⁻¹, Z,
    (lift_iff B).2 ⟨fun x hx y hy => ?_, cont_conj₂ _ b, fun g hg => ?_⟩, ?_, fun g hg => ?_, hv, fun y hy σ' p => ?_⟩
  · simp only [cj, a x hx y hy]; group
  · simp only [cj, map_mul, map_inv, rX, d g hg, e g hg]
  · refine PolarisedDeformation.th1.one_iff.2 ?_
    simp only [map_mul, map_inv, rX, PolarisedDeformation.th1.one_iff.1 hγ]
    group
  · have e1 : map (u : B.R →+* A.R) (map (aM B.R) X) = map (aM A.R) X := by
      apply Units.ext
      ext i j
      exact u.commutes _
    have := cl g hg
    rw [PolarisedDeformation.th1.push_conjRep, e1]
    simp only [cj] at this ⊢
    rw [this]
    group
  · have e2 : map (y : B.R →+* Ql l) (map (aM B.R) X) = map (algebraMap (Ol l) (Ql l)) (map (coefficientRingInclusion₂ E) X) := by
      apply Units.ext
      ext i j
      exact y.commutes _
    refine hS (cj (map (coefficientRingInclusion₂ E) X)⁻¹ σ') σ' (hZ y hy _ fun g hg => ?_) fun g hg => ?_
    · have := p g hg
      rw [PolarisedDeformation.th1.push_conjRep, e2] at this
      simp only [cj, gen, map_mul, map_inv, inv_inv] at this ⊢
      rw [← this]
      group
    · simp only [cj]; group

theorem closureConditionsTensorRestrict_of_sim (hS : PolarisedDeformation.K.Sim) : ClosureConditionsTensorRestrict := by
  intro l c _ E k K P s ρb A r x W W' R' X fE kK fK hP hl hs lr rW pW dW eW hL hLim hR
  have Kt := BreuilKisin.deformationRing_hypotheses_holds
  have hP' : (s • P).IsMaximal := LocalLiftingRing.smul_max s hP
  have hl' : (l : Zb) ∈ s • P := PolarisedDeformation.mh1.nat_mem_smul.2 hl
  have t : LocalLiftingRing.At l K (s • P) := ⟨fK, hP', hl'⟩
  have hc : ∀ g ∈ loc K (s • P), s⁻¹ * g * s ∈ loc k P := fun g hg => TotallyRealModularity.DecompositionGroupFamilies.conj_mem kK hs hg
  have hH : loc K (s • P) ≤ Gal k := inf_le_right.trans (Gal_anti kK)
  have HK : loc K (s • P) ≤ Gal K := inf_le_right
  obtain ⟨a, b, d⟩ := (lift_iff A).1 lr
  have hb : IsHom (Gal k) ρb := fun g hg h hh => by
    rw [← d _ (mul_mem hg hh), ← d g hg, ← d h hh, a g hg h hh, map_mul]
  obtain ⟨X₀, hX⟩ := ex_gl (E := E) (ρb s) fun i j => let ⟨o, _, ho⟩ := lr.red s hs i j; ⟨o, ho⟩
  obtain ⟨W₂, lW₂, en⟩ := PolarisedDeformation.mk1.exists_lift_of_entries_mem fE (H := Gal K) (W := W') (ρb := red W') ⟨rW, fun _ _ => rfl⟩
    (fun g _ i j => by rw [show (gen W' g).val i j = ((W' g).val i j : Ql l) from rfl, ← eW g i j]; exact ((W g).val i j).2.1)
  have e2 : ∀ g ∈ Gal K, W₂ g = W g := fun g hg => Units.ext (Matrix.ext fun i j => Subtype.ext ((en g hg i j).trans (eW g i j).symm))
  have toW : ∀ g, map (coefficientRingInclusion₂ E) (W g) = W' g := fun g => Units.ext (Matrix.ext fun i j => Subtype.ext (eW g i j))
  have lW : IsLift E (loc K (s • P)) (red W') (maximalIdeal (OE E)) W := by
    refine ⟨fun g hg h hh => ?_, fun N => ?_, fun g hg => ?_⟩
    · rw [← e2 _ (HK (mul_mem hg hh)), ← e2 _ (HK hg), ← e2 _ (HK hh)]
      exact lW₂.hom g (HK hg) h (HK hh)
    · obtain ⟨U, hU, h⟩ := lW₂.cont N
      exact ⟨U, hU, fun g hg hg' => by rw [← e2 _ (HK hg')]; exact h g hg (HK hg')⟩
    · rw [← e2 _ (HK hg)]
      exact lW₂.red g (HK hg)
  have lWA : IsLift E (loc K (s • P)) (red W') (maximalIdeal A.R) (push (aM A.R) W) :=
    LocalLiftingRing.A.lift_push (f := Algebra.ofId _ _) lW fun o ho => A.lam o (mem_lam.1 ho)
  have lrH : IsLift E (loc K (s • P)) ρb (maximalIdeal A.R) r :=
    ⟨fun g hg h hh => lr.hom g (hH hg) h (hH hh), fun N => by
      obtain ⟨U, hU, h⟩ := lr.cont N
      exact ⟨U, hU, fun g hg hg' => h g hg (hH hg')⟩, fun g hg => lr.red g (hH hg)⟩
  have ltn := ((lift_iff A).1 (isLift_tensor lrH lWA)).2.2
  obtain ⟨k', le', fk', cr⟩ := pW
  obtain ⟨h', dh⟩ := dW
  have rW' : IsRep (loc K (s • P)) W' := rW.mono HK
  have sW : simB PadicHodge.D c l K (s • P) W' W' := Kt.of_conn t le' fk' (.refl rW' ⟨dh, cr⟩)
  obtain ⟨B, σ, u, γ, Z, lB, hγ, cl, hv, hZ⟩ := hLim
  have L1 := lim_of (S := fun τ => simB PadicHodge.D (2 * c) l K (s • P) τ R') hs hH hc lB lr lW hγ hX hb cl hv
    fun y hy σ' p => by
      obtain ⟨τy, pτ⟩ := ((Kt.a.ptInt l E _ y fE).2.2 2 _ _ _ lB).1
      have pe := pt_eq hc (fun g _ => toW g) p pτ
      have s1 := hZ y hy τy pτ
      have s2 := Kt.connects_transport_of_structure s fK hc s1
      have s4 := (hS l 2 c K (s • P) _ _ t s2.2.2.1 rW').2.2.2.1 _ _ s2 sW
      have s5 := Kt.trans hl' s4 hR
      exact Kt.res fK le_rfl ⟨_, fun g hg => (pe g hg).trans (tensor_cj_left (map (coefficientRingInclusion₂ E) X₀) (cs s τy) W' g)⟩ (.refl _ _) s5
  refine closureCondition_conj X L1 (fun g hg => ?_) fun τ τ' h e => Kt.res fK le_rfl ⟨_, e⟩ (.refl _ _) h
  have := ((lift_iff A).1 hL).2.2 g (HK hg)
  rw [← this]
  simp only [cj, map_mul, map_inv, rX, ltn g hg]
end TotallyRealModularity.H.t
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing Ideal PerfectRingCohomology PerfectRingCohomology.CrystallineLiftingDimension

namespace TotallyRealModularity.H
theorem dimP : PotCrystallineLiftingRingDimension := fun n l _ k k' P E ρb R ρ h I S kk fd' q 𝔮 m => by
  have nl := BreuilKisin.PointClosedness.p_notMem q m
  have fin := (finite_minimalPrimes_of_isNoetherianRing _ I).subset (Set.sdiff_subset (t := {𝔮}))
  obtain ⟨r, r1, r2⟩ : ∃ r ∈ fin.toFinset.inf id, r ∉ 𝔮 := SetLike.not_le_iff_exists.1 fun c => by
    obtain ⟨𝔭, a, b⟩ := m.1.1.inf_le'.1 c
    rw [Set.Finite.mem_toFinset] at a
    exact a.2 (le_antisymm b (m.2 a.1.1 b))
  obtain ⟨y, y1, y2⟩ := (dens l E R S.fd).1 𝔮 m.1.1 nl r r2
  obtain ⟨σ, hσ⟩ := ((ptInt l E R y S.fd).2.2 n _ ρb ρ S.univ.1).1
  obtain ⟨z, rfl⟩ := BreuilKisin.PointClosedness.exists_finiteExtensionPoint_pt_eq S.at' S.fd S.univ y
  have g := goodLoc l k P Fact.out S.at'.1 S.at'.2.1
  obtain ⟨R₁, ρ₁, u⟩ := univEx l n z.F _ ρb z.fd g (S.univ.1.over.mono z.le)
  obtain ⟨ψ, h1, h2, h3⟩ := A.alg.ext z.le S.fd g.1 S.univ R₁.complete R₁.lam u.1
  obtain ⟨I₁, q₁, s, -⟩ := BreuilKisin.kisin_potentially_crystalline_lifting_rings n l k P z.F ρb R₁ ρ₁ h S.at'.1 S.at'.2.1 S.at'.2.2 z.fd
    (S.large.mono z.le) u k' kk fd'
  have pt : ∀ (x : R₁.R →ₐ[OE z.F] Ql l) τ, IsPt (loc k P) ρ₁ (x : R₁.R →+* Ql l) τ →
      IsPt (loc k P) ρ (resPt z.le ψ h1 x : R.R →+* Ql l) τ := fun x τ p g hg => by
    rw [← p g hg, push, push, ← h3 g hg]; ext i j; rfl
  obtain ⟨x, x1, x2⟩ := A.alg.pt_in z.fd u (A.alg.pt_lift S.fd S.univ.1 hσ) fun g hg i j => by
    rw [← hσ g hg]; exact (z.x _).2.1
  have e := A.alg.pt_uniq S.fd g.1 S.univ (pt x σ x1) hσ fun _ _ => rfl
  have x3 : I₁ ≤ RingHom.ker x := (q₁.pts x σ x1).2 ((q.pts _ σ hσ).1 (m.1.2.trans y1))
  have := RingHom.ker_isPrime x
  obtain ⟨P₁, m₁, p1⟩ := exists_minimalPrimes_le x3
  have dd := (PolarisedDeformation.C.tanDim l _ R₁ I₁ x _ z.fd x3).2.2.1 x2 s
    (d.tanGe ⟨S.at', z.fd, S.large.mono z.le, u⟩ kk fd' q₁ x3) P₁ m₁ p1
  have := m₁.1.1
  have i1 : I ≤ P₁.comap ψ := fun a ha => m₁.1.2 (A.alg.quot_mem z.fd q₁ fun x' hx' => by
    obtain ⟨τ, p⟩ := ((ptInt l _ R₁ x' z.fd).2.2 n _ ρb ρ₁ u.1).1
    exact (q.pts _ τ (pt x' τ p)).2 ((q₁.pts x' τ p).1 hx') ha)
  obtain ⟨𝔭, m', p2⟩ := exists_minimalPrimes_le i1
  obtain rfl : 𝔭 = 𝔮 := by_contra fun c => y2 (by
    rw [← e]
    exact p1 (p2 (Finset.inf_le (f := id) (fin.mem_toFinset.2 ⟨m', c⟩) r1)))
  refine dd.trans (le_trans ?_ (PolarisedDeformation.ca1.quotientKrullDim_antitone p2))
  let := (quotientMap P₁ ψ le_rfl).toAlgebra
  have : Algebra.IsIntegral (R.R ⧸ P₁.comap ψ) (R₁.R ⧸ P₁) :=
    ⟨(finite_universal_baseChange z.le z.fd u ψ h1 h2 h3).to_isIntegral.quotient⟩
  exact PolarisedDeformation.ca1.dim_int
end TotallyRealModularity.H
end
