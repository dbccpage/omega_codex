import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.UnipotentDimension
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.CMFieldStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryEveryRank.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.PowerSeriesQuotients
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.X
open AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
export AutomorphyLiftingStatement (Iso)
def LiftW : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (π : Cusp K (Fin n))
  (r R : Rep n (Ol l)) (h : HodgeTateWeightFamily l), 1 < n → ¬ l ∣ 2 * n → Fd K → IsUnitaryConjSelfDual π → π.IsRegularAlgebraic → IsAttachedHalfExponent π ι (hf n) r → IsPolarisedLift K R r → HasFiniteInertiaImageAwayFromEll K R →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ K P R ∧ PadicHodge.D.dR n l K P R h ∧ Regular n P h) →
  ∃ π₁ : Cusp K (Fin n), IsUnitaryConjSelfDual π₁ ∧ π₁.IsRegularAlgebraic ∧ InfinityTypeMatchesHodgeTate ι π₁ h ∧ IsAttachedHalfExponent π₁ ι (hf n) R
def LiftWF : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] [IsCMField K] (ι : Ql l ≃+* ℂ) (π : Cusp K (Fin n))
  (r R : Rep n (Ol l)) (h : HodgeTateWeightFamily l), 1 < n → ¬ l ∣ 2 * n → IsUnitaryConjSelfDual π → π.IsRegularAlgebraic → IsAttachedHalfExponent π ι (hf n) r → IsPolarisedLift K R r → HasFiniteInertiaImageAwayFromEll K R →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ K P R ∧ PadicHodge.D.dR n l K P R h ∧ Regular n P h) →
  ∃ π₁ : Cusp K (Fin n), IsUnitaryConjSelfDual π₁ ∧ π₁.IsRegularAlgebraic ∧ InfinityTypeMatchesHodgeTate ι π₁ h ∧ IsAttachedHalfExponent π₁ ι (hf n) R
def LiftM : Prop := ∀ n : ℕ, ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ)
  (π : Cusp K (Fin n)) (r R : Rep n (Ol l)) (h : HodgeTateWeightFamily l), C < l → 1 < n → Fd K →
  n * n < (Gal (cyc l)).relIndex (Gal K) → IsUnitaryConjSelfDual π → π.IsRegularAlgebraic → IsAttachedHalfExponent π ι (hf n) r → IsPolarisedLift K R r →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ K P R ∧ PadicHodge.D.dR n l K P R h ∧ Regular n P h) →
  ∃ π₁ : Cusp K (Fin n), IsUnitaryConjSelfDual π₁ ∧ π₁.IsRegularAlgebraic ∧ InfinityTypeMatchesHodgeTate ι π₁ h ∧ IsAttachedHalfExponent π₁ ι (hf n) R
def LiftMF : Prop := ∀ n : ℕ, ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] [IsCMField K] (ι : Ql l ≃+* ℂ)
  (π : Cusp K (Fin n)) (r R : Rep n (Ol l)) (h : HodgeTateWeightFamily l), C < l → 1 < n →
  n * n < (Gal (cyc l)).relIndex (Gal K) → IsUnitaryConjSelfDual π → π.IsRegularAlgebraic → IsAttachedHalfExponent π ι (hf n) r → IsPolarisedLift K R r →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ K P R ∧ PadicHodge.D.dR n l K P R h ∧ Regular n P h) →
  ∃ π₁ : Cusp K (Fin n), IsUnitaryConjSelfDual π₁ ∧ π₁.IsRegularAlgebraic ∧ InfinityTypeMatchesHodgeTate ι π₁ h ∧ IsAttachedHalfExponent π₁ ι (hf n) R
variable {l : ℕ} [Fact l.Prime]
def IsConjugateSymmetricWeights (K : Fld) (f : ℤ) (w : HodgeTateWeightFamily l) : Prop := ∀ τ : Qb →+* Ql l, (∀ g ∈ Gal K, w (τ.comp (g : Qb →+* Qb)) = w τ) ∧
  ∀ s ∈ Gal (kp K), s ∉ Gal K → w (τ.comp (s : Qb →+* Qb)) = (w τ).map (f - ·)
def wD (ι : Ql l ≃+* ℂ) (e : ℕ) (w : HodgeTateWeightFamily l) (φ : Qb →+* ℂ) : Multiset ℂ :=
  (w (ι.symm.toRingHom.comp φ)).map fun x : ℤ => ((e - x : ℤ) : ℂ)
def WtEx : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K : Fld) (R : Rep n (Ol l)) (h : HodgeTateWeightFamily l), 0 < n → CM (kp K) K →
  IsRep (Gal K) R → Irr (Gal K) (gen R) → Pol (kp K) K (eps l) (gen R) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.dR n l K P R h) → IsConjugateSymmetricWeights K (n - 1 : ℕ) h
structure AuxiliaryInducedCharacterData {c : ℕ} (L M Mt L₂ : Fld) [NumberField M] (σ : Fin c → G) (ι : Ql l ≃+* ℂ) (e : ℕ)
    (w : HodgeTateWeightFamily l) (D : Set (Ideal Zb)) (θ : G → (Ol l)ˣ) (W : Rep c (Ol l)) (χ : Cusp M (Fin 1)) :
    Prop where
  conjSelfDual₂ : IsUnitaryConjSelfDual χ
  att : PolarisedDeformation.IsAttachedIntegerExponent χ ι e (c1 θ)
  ind : TensorProductLifting.IsInd L M σ θ W
  rep : IsRep (Gal L) W
  pol : IsPolarisedOnTraces₂ (2 * e) (kp L) L (eps l) (gen W)
  polM : IsPolarisedOnTraces₂ (2 * e) (kp M) M (eps l) (gen (c1 θ))
  inf : ∃ b : (Qb →+* ℂ) → ℂ, ∀ φ, χ.inf (rsC M φ) = {b φ} ∧
    (Finset.univ.val.map fun j => b (φ.comp (σ j : Qb →+* Qb))) =
      wD ι e w φ
  auxiliary_property : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → IsUnlinkedPrincipalSeries χ P {fun g => ι ((θ g : Ol l) : Ql l)}
  out : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Sph χ P ∧ Ine P ⊓ Gal L ≤ Gal Mt ∧
    ((l : Zb) ∉ P → Unram L P W)
  wild : ∀ P ∈ D, Wild L M Mt L₂ σ θ P
  ell : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc L P ≤ Gal Mt ∧ PadicHodge.D.cris c l L P W ∧
    PadicHodge.D.dR c l L P W w
def AbelianExtensionSplitOverPrimes : Prop := ∀ (l c : ℕ) [Fact l.Prime] (K X : Fld) (B : Finset ℕ), 0 < c → Fd K → FiniteDimensional ℚ X →
  GalOver (kp K) X → ∃ (D : Set (Ideal Zb)) (M : Fld) (σ : Fin c → G), IsSplitPlaceSetAwayFromEll l K D ∧ D.Nonempty ∧
    (∀ P ∈ D, Off B P ∧ (c : Zb) ∉ P ∧ Dec P ≤ Gal (K ⊔ X) ∧ ∀ j, ∃ g ∈ Ine P, (σ j)⁻¹ * g ∈ Gal M) ∧
    LinearlyDisjointFromGalois K M X ∧ HarrisFieldsEveryRank c K M M K σ ∧ (∀ P : Ideal Zb, P.IsMaximal → ((l : Zb) ∈ P ∨ ¬ Off B P) → loc K P ≤ Gal M) ∧
    ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Ine P ⊓ Gal K ≤ Gal M
def ExistsAuxiliaryInducedCharacter : Prop := ∀ (l c e : ℕ) [Fact l.Prime] (b₀ : Bool) (K X : Fld) (ι : Ql l ≃+* ℂ)
  (Z : Set (Ideal Zb)) (T : Finset (Ideal Zb)) (w : Bool → HodgeTateWeightFamily l)
  (v : Bool → Ideal Zb → Fin c → (Qb →+* Ql l) → ℤ)
  (ψ : Bool → Ideal Zb → Fin c → G → (Ol l)ˣ), 0 < c → IsSplitPlaceSetAwayFromEll l K Z → (∀ b, IsConjugateSymmetricWeights K (2 * e) (w b)) → ¬ l ∣ c → Fd K →
  FiniteDimensional ℚ X → GalOver (kp K) X → GreenbergWilesCohomology.Reps (kp K) T →
  (∀ P : Ideal Zb, P.IsMaximal → ((l : Zb) ∈ P ↔ ¬ GreenbergWilesCohomology.Out (kp K) T P)) →
  (∀ P ∈ T, Spl K P) →
  (∀ b, ∀ P ∈ T, ∀ τ, Induces τ P → (Finset.univ.val.map fun j => v b P j τ) = w b τ) →
  (∀ b, ∀ P ∈ T, ∀ j, IsRep (loc K P) (c1 (ψ b P j)) ∧ PadicHodge.D.cris 1 l K P (c1 (ψ b P j)) ∧
    (PadicHodge.D.dR 1 l K P (c1 (ψ b P j)) fun τ => {v b P j τ}) ∧
    ∀ g ∈ Ine P ⊓ Gal K, red (c1 (ψ b P j)) g = red (c1 (ψ true P j)) g) →
  ∃ (L M : Fld) (_ : NumberField M) (σ : Fin c → G) (θ : Bool → G → (Ol l)ˣ)
    (W : Bool → Rep c (Ol l)) (χ : Bool → Cusp M (Fin 1)), FieldTower₃ K L ∧ LinearlyDisjointFromGalois (kp K) (kp L) X ∧
    LinearlyDisjointFromGalois K L X ∧ LinearlyDisjointFromGalois K M X ∧ HarrisFieldsEveryRank _ L M M L σ ∧
    (∀ P ∈ Z, Ine P ⊓ Gal K ≤ Gal L ∧ loc L P ≤ Gal M ∧ ∀ b, ∀ g ∈ loc L P, red (W b) g = 1) ∧
    (b₀ = false → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc K P ≤ Gal L) ∧
    (b₀ = true → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ b, ∀ g ∈ loc L P, red (W b) g = 1) ∧
    (∀ g ∈ Gal L, red (W false) g = red (W true) g) ∧ ∀ b, AuxiliaryInducedCharacterData L M M L σ ι e (w b) ∅ (θ b) (W b) (χ b) ∧
      Irr (Gal L ⊓ Gal X) (red (W b)) ∧
      (∃ U : Subgroup (GL (Fin c) (kl l)), Finite U ∧ ¬ l ∣ Nat.card U ∧ ∀ g ∈ Gal L, red (W b) g ∈ U) ∧
      ∀ P ∈ T, ∀ s ∈ Gal K, ∃ (α : Fin c → G → (Ol l)ˣ)
        (π : Equiv.Perm (Fin c)), (∀ g ∈ loc L (s • P), W b g = TensorProductLifting.dg α g) ∧
        ∀ j, ∀ g ∈ Ine (s • P) ⊓ Gal L, α j g = ψ b P (π j) (s⁻¹ * g * s)
def HarrisFillerPairAnyWeight : Prop := ∀ (l m e' : ℕ) [Fact l.Prime] (hB : Bool → HodgeTateWeightFamily l) (Φ Z : Set (Ideal Zb)) (K : Fld) (ι : Ql l ≃+* ℂ)
  (rB : Bool → Rep m (Ol l)), 0 < m → IsSplitPlaceSetAwayFromEll l K Z → IsPlaceCMType l K Φ → ¬ l ∣ m →
  (∀ b, IsConjugateSymmetricWeights K (m - 1 : ℕ) (hB b)) → Fd K → (∀ b, IsRep (Gal K) (rB b)) →
  (∀ b, ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris m l K P (rB b) ∧
    PadicHodge.D.dR m l K P (rB b) (hB b)) → (∀ b, Big K (red (rB b))) →
  ∃ (L M : Fld) (_ : NumberField M) (σ : Fin m → G) (θ : Bool → G → (Ol l)ˣ)
    (W : Bool → Rep m (Ol l)) (χ : Bool → Cusp M (Fin 1)) (T₁ : Finset (Ideal Zb)),
    FieldTower₃ K L ∧ LinearlyDisjointFromGalois K L (cyc l) ∧ HarrisFieldsEveryRank _ L M M L σ ∧
    (∀ P ∈ Z, Ine P ⊓ Gal K ≤ Gal L ∧ loc L P ≤ Gal M ∧ ∀ b, ∀ g ∈ loc L P, red (W b) g = 1) ∧ (∀ g ∈ Gal L, red (W false) g = red (W true) g) ∧
    (∀ b, AuxiliaryInducedCharacterData L M M L σ ι e' (fun τ => (hB b τ).map (· + sw Φ τ 0 (2 * e' - (m - 1 : ℕ)))) ∅ (θ b) (W b) (χ b) ∧ Irr (Gal M) (red (rB b)) ∧
      ∀ b', Big L (red (tn (rB b) (W b')))) ∧
    GreenbergWilesCohomology.Reps (kp L) T₁ ∧ (∀ P ∈ T₁, (l : Zb) ∈ P) ∧
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ P' ∈ T₁, Same (kp L) P' P) ∧
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl L P) ∧
    ∀ Q ∈ T₁, simB PadicHodge.D (m * m) l L Q (tn (rB false) (W true)) (tn (rB true) (W false))
def AbelianAutomorphicInductionAnyWeight : Prop := ∀ (l n c e' : ℕ) [Fact l.Prime] (L M : Fld) [NumberField L] [NumberField M] σ ι w θ
  (W : Rep c (Ol l)) χ (A : Cusp L (Fin n)) (ρ : Rep n (Ol l)), HarrisFieldsEveryRank c L M M L σ →
  AuxiliaryInducedCharacterData L M M L σ ι e' w ∅ θ W χ → 0 < n → IsUnitaryConjSelfDual A → A.IsRegularAlgebraic → IsAttachedHalfExponent A ι (hf n) ρ → n + 2 * e' = n * c →
  (∀ φ, (multisetSumset (A.inf (rsC L φ)) (wD ι e' w φ)).Nodup) → Irr (Gal M) (gen ρ) →
  ∃ B : Cusp L (Fin (n * c)), IsUnitaryConjSelfDual B ∧ B.IsRegularAlgebraic ∧ (∀ φ, B.inf (rsC L φ) = multisetSumset (A.inf (rsC L φ)) (wD ι e' w φ)) ∧
    IsAttachedHalfExponent B ι (hf (n * c)) (tn ρ W) ∧ ∀ P : Ideal Zb, P.IsMaximal → (Sph A P → Sph B P) ∧
      (loc L P ≤ Gal M → ∀ s (β : Fin s → ℕ), HasParahoricFixedVector A P β → HasParahoricFixedVector B P fun j => c * β j)
def UninductionAnyWeight : Prop := ∀ (l n c e' : ℕ) [Fact l.Prime] (L M : Fld) [NumberField L] [NumberField M] σ ι w θ
  (W : Rep c (Ol l)) χ (B : Cusp L (Fin (n * c))) (ρ : Rep n (Ol l)), HarrisFieldsEveryRank c L M M L σ →
  AuxiliaryInducedCharacterData L M M L σ ι e' w ∅ θ W χ → 0 < n → n + 2 * e' = n * c → IsUnitaryConjSelfDual B → B.IsRegularAlgebraic → IsAttachedHalfExponent B ι (hf (n * c)) (tn ρ W) →
  IsRep (Gal L) ρ → UnrAe L ρ → Irr (Gal M) (gen ρ) →
  ∃ Ψ : Cusp M (Fin n), IsUnitaryConjSelfDual Ψ ∧ Ψ.IsRegularAlgebraic ∧ IsAttachedHalfExponent Ψ ι (hf n) ρ ∧ ∀ φ : Qb →+* ℂ,
    multisetSumset (Ψ.inf (rsC M φ)) (wD ι e' w φ) = B.inf (rsC L φ)
def ExactWeightsOddStep : Prop := ∀ (l n s : ℕ) (a : ℤ) [Fact l.Prime] (K : Fld) [NumberField K] ι (π : Cusp K (Fin n))
  (r : Rep n (Ol l)), l ≠ 2 → Odd s → ¬ l ∣ s → 2 * a = (n - 1) * (1 - s) → IsDefiniteUnitaryBaseField l (n * s) K → Rg π → HasArithmeticProgressionWeights π s →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Sph π P) → IsAttachedHalfExponent π ι (hf n) r → Big K (red r) →
  ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
    PadicHodge.D.cris n l K P r ∧ PadicHodge.D.dR n l K P r fun _ => (Multiset.range n).map fun j : ℕ => a + s * j
def TyT : Prop := ∀ (l n c : ℕ) [Fact l.Prime] (K L : Fld) (Y : TameTypeData l n) (ρb : Rep n (kl l)), 0 < c → Fd K → FieldTower₃ K L →
  Y.Ok K ∅ ρb → (∀ P ∈ Y.U K, Ine P ⊓ Gal K ≤ Gal L) → ∃ Y' : TameTypeData l (n * c), Y'.U L = Y.U K ∧
    (∀ (r : Rep n (Ol l)) (W : Rep c (Ol l)), IsRep (Gal K) r → Iso (Gal K) (red r) ρb → IsRep (Gal L) W →
      (∀ P ∈ Y.U K, Unram L P W ∧ ∀ g ∈ loc L P, red W g = 1) →
      Y'.Ok L ∅ (red (tn r W)) ∧ (ExY Y r → ExY Y' (tn r W))) ∧
    ∀ P' ∈ Y'.T, ∃ P ∈ Y.T, ∃ g ∈ Gal K, P' = g • P ∧ ∃ e : Fin (Y'.s P') ≃ Fin (Y.s P),
      ∀ j, Y'.n P' j = c * Y.n P (e j)
structure Sw {n : ℕ} (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (s : ℕ) (h : HodgeTateWeightFamily l) (π : Cusp K (Fin n))
    (r R : Rep n (Ol l)) (U : Set (Ideal Zb)) : Prop where
  nd : ¬ l ∣ 2 * n
  odd : Odd s
  ns : ¬ l ∣ s
  bf : IsDefiniteUnitaryBaseField l (n * n) K
  bs : IsDefiniteUnitaryBaseField l (n * s) K
  rg : Rg π
  ap : HasArithmeticProgressionWeights π s
  att : IsAttachedHalfExponent π ι (hf n) r
  sph : ∀ P : Ideal Zb, P.IsMaximal → P ∉ U → Sph π P
  dv : IsSplitPlaceSetAwayFromEll l K U
  tgt : Tgt K R r U
  big : Big K (red R)
  ht : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris n l K P R ∧ PadicHodge.D.dR n l K P R h ∧ Regular n P h
  weightSubLt : ∀ τ, ∀ x ∈ h τ, ∀ y ∈ h τ, x - y < s
def SwO {n : ℕ} (K : Fld) (ι : Ql l ≃+* ℂ) (h : HodgeTateWeightFamily l) (R : Rep n (Ol l)) : Prop :=
  ∃ (M : Fld) (_ : NumberField M) (A : Cusp M (Fin n)), FieldTower₃ K M ∧ Irr (Gal M) (red R) ∧ IsUnitaryConjSelfDual A ∧ A.IsRegularAlgebraic ∧
    InfinityTypeMatchesHodgeTate ι A h ∧ IsAttachedHalfExponent A ι (hf n) R
def HsW : Prop := ∀ (l n s : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι h (π : Cusp K (Fin n))
  (r R : Rep n (Ol l)), Sw K ι s h π r R ∅ → SwO K ι h R
def HsU : Prop := ∀ n : ℕ, ∃ C : ℕ, ∀ (l s : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι h (π : Cusp K (Fin n))
  (r R : Rep n (Ol l)) (Y : TameTypeData l n), C < l → n * n < (Gal (cyc l)).relIndex (Gal K) → Sw K ι s h π r R (Y.U K) →
  Y.Ok K ∅ (red r) → (∀ P ∈ Y.T, HasParahoricFixedVector π P (Y.n P)) → ExY Y r → ExY Y R → SwO K ι h R
end AutomorphyLifting.X
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.X
open AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
def CrystallineDistinctWeightsAnyLevel : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι (π' : Cusp K (Fin a)) R'
  (D : Set (Ideal Zb)), l ≠ 2 → Rg π' → IsDefiniteUnitaryBaseField l a K → IsAttachedHalfExponent π' ι (hf a) R' → Big K (red R') → IsSplitPlaceSetAwayFromEll l K D →
  D.Nonempty → (∀ P ∈ D, ∀ g ∈ loc K P, red R' g = 1) → (∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Sph π' P) →
  ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris a l K P R' ∧ ∃ h, PadicHodge.D.dR a l K P R' h ∧ Regular a P h
def HtW : Prop := ∀ n : ℕ, ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] [IsCMField K] (ι : Ql l ≃+* ℂ)
  (π : Cusp K (Fin n)) (r : Rep n (Ol l)) (wt : (K →+* ℂ) → Fin n → ℤ), 1 < n → ¬ l ∣ 2 * n → IsUnitaryConjSelfDual π → π.Wt wt →
  IsAttachedHalfExponent π ι (hf n) r → Big K (red r) → (HasFiniteInertiaImageAwayFromEll K r ∨ (C < l ∧ n * n < (Gal (cyc l)).relIndex (Gal K))) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Sph π P) → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
    PadicHodge.D.cris n l K P r ∧ PadicHodge.D.dR n l K P r fun j => Finset.univ.val.map fun i : Fin n =>
      wt (ι.toRingHom.comp (j.comp (algebraMap K Qb))) i + (n - 1 - i.val : ℕ)
end AutomorphyLifting.X
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace AutomorphyLifting.X.RegularTypeLocalLiftingData
open AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
open PolarisedDeformation.th3
variable {l : ℕ} [Fact l.Prime] {a : ℕ}

theorem representatives_union {K : Fld} {Y : TameTypeData l a} {ρb : Rep a (kl l)} {T₁ : Finset (Ideal Zb)} (hY : Y.Ok K ∅ ρb)
    (hT : GreenbergWilesCohomology.Reps (kp K) T₁) (hl : ∀ P ∈ T₁, (l : Zb) ∈ P) : GreenbergWilesCohomology.Reps (kp K) (T₁ ∪ Y.T) := by
  have x : ∀ P ∈ T₁, ∀ Q ∈ Y.T, ¬ Same (kp K) P Q := fun P hP Q hQ s =>
    hY.dv.ne Q (T_U hQ) (Same.nat s (hl P hP))
  refine ⟨fun P hP => ?_, fun P hP Q hQ s => ?_⟩
  · rcases Finset.mem_union.1 hP with h | h
    exacts [hT.1 P h, hY.reps.1 P h]
  · rcases Finset.mem_union.1 hP with h | h <;> rcases Finset.mem_union.1 hQ with h' | h'
    · exact hT.2 P h Q h' s
    · exact (x P h Q h' s).elim
    · exact (x Q h' P h (Same.symm s)).elim
    · exact hY.reps.2 P h Q h' s

theorem covers_union {K : Fld} {Y : TameTypeData l a} {ρb : Rep a (kl l)} {T₁ : Finset (Ideal Zb)} (hY : Y.Ok K ∅ ρb)
    (hl : ∀ P ∈ T₁, (l : Zb) ∈ P)
    (hc : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ P' ∈ T₁, Same (kp K) P' P) :
    Cov l K (T₁ ∪ Y.T) (Y.U K) := fun P hP => by
  constructor
  · intro ho
    refine ⟨fun hU => hU fun Q hQ => ho Q (Finset.mem_union_right _ hQ), fun hlP => ?_⟩
    obtain ⟨P', h', s⟩ := hc P hP hlP
    exact ho P' (Finset.mem_union_left _ h') s
  · rintro ⟨h1, h2⟩ Q hQ s
    rcases Finset.mem_union.1 hQ with h | h
    · exact h2 (Same.nat s (hl Q h))
    · exact h1 fun ho => ho Q h s

theorem exists_coefficientField_forall_adequate_large {K : Fld} {R' : Rep a (Ol l)} {U : Set (Ideal Zb)} (fd : Fd K) (h1 : 1 < a) (h2 : l ≠ 2)
    (rep : IsRep (Gal K) R') (pol : Pol (kp K) K (eps l) (gen R'))
    (unr : ∀ P : Ideal Zb, P.IsMaximal → P ∉ U → (l : Zb) ∉ P → Unram K P R')
    (hB : Big K (red R')) (hU : IsSplitPlaceSetAwayFromEll l K U) (hell : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl K P)
    {T : Finset (Ideal Zb)} (hT : GreenbergWilesCohomology.Reps (kp K) T) (hC : Cov l K T U)
    (hTm : ∀ P ∈ T, P.IsMaximal ∧ (P ∈ U ∨ (l : Zb) ∈ P)) (hne : T.Nonempty) (E₀ : Cf l)
    (h₀ : FiniteDimensional ℚ_[l] E₀) :
    ∃ E₁ : Cf l, E₀ ≤ E₁ ∧ FiniteDimensional ℚ_[l] E₁ ∧ ∀ E : Cf l, E₁ ≤ E →
      FiniteDimensional ℚ_[l] E → RankTwoModularityLifting.LI.Res (kp K) K T E (red R') ∧ IsAdequateWithEigenvalues K E (red R') ∧
      (∀ P ∈ T, (l : Zb) ∈ P → Large E K P) := by
  classical
  have fdK : FiniteDimensional ℚ K := fd.1.fd
  have hom := rep.1.red
  have sm := th2.sm_red_of_isRep rep
  have img := th2.fin_img fdK hom sm
  let s : Set (kl l) := ⋃ M ∈ red R' '' (Gal K : Set G),
    (Set.range (fun p : Fin a × Fin a => M.val p.1 p.2) ∪ {z | M.val.charpoly.IsRoot z})
  have hs : s.Finite := img.biUnion fun M _ => (Set.finite_range _).union
    (Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic _).ne_zero)
  obtain ⟨E₁, le, fE, lar, sub⟩ := th2.exE E₀ h₀ ((T.filter fun P => (l : Zb) ∈ P).image fun P => (K, P))
    (by intro p hp; obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 hp; exact fdK) s hs
  refine ⟨E₁, le, fE, fun E hE fE' => ?_⟩
  have mem : ∀ z ∈ s, z ∈ (rs E).range := fun z h => residue_range_mono_coeff hE (RingHom.mem_range.2 (sub h))
  have ent : ∀ g ∈ Gal K, ∀ i j, (red R' g).val i j ∈ (rs E).range := fun g hg i j =>
    mem _ (Set.mem_iUnion₂.2 ⟨red R' g, ⟨g, hg, rfl⟩, Or.inl ⟨(i, j), rfl⟩⟩)
  have eig : ∀ g ∈ Gal K, ∀ α, (red R' g).val.charpoly.IsRoot α → α ∈ (rs E).range :=
    fun g hg α hα => mem _ (Set.mem_iUnion₂.2 ⟨red R' g, ⟨g, hg, rfl⟩, Or.inr hα⟩)
  refine ⟨⟨fd.1, (by omega), h2, fE', hT, hne, fun P hP hO => ((hC P hP).1 hO).2,
    fun P hP => ?_, ⟨hom, sm, ent⟩, th2.pol_red E pol, fun P hP hO _ g hg => ?_, hB.1⟩,
    ⟨hB.2.1, eig, hB.2.2⟩, fun P hP hl j hj x hx => hE (lar (K, P) (Finset.mem_image_of_mem _
      (Finset.mem_filter.2 ⟨hP, hl⟩)) j hj x hx)⟩
  · rcases (hTm P hP).2 with h | h
    · exact hU.spl P h
    · exact hell P (hTm P hP).1 h
  · have := unr P hP ((hC P hP).1 hO).1 ((hC P hP).1 hO).2 g hg
    simp [red, this]

theorem galois_polarisation_and_unramified_of_Kn (hG : E.GaloisRepresentationExistsEveryRank) {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ} {wt} {π' : Cusp K (Fin a)}
    {R' : Rep a (Ol l)} {Y : TameTypeData l a} (hk : IsParahoricFormOfWeight K ι wt π' R' Y) : Pol (kp K) K (eps l) (gen R') ∧
    ∀ P : Ideal Zb, P.IsMaximal → P ∉ Y.U K → (l : Zb) ∉ P → Unram K P R' := by
  have ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R') := AutomorphicRepresentationsGL.semisimple_of_irreducible₈ (TensorProductLifting.irr_gen (Irr.mono hk.big.1 inf_le_left))
  have c := (hG l a K ι π' (by have := hk.rg.one; omega) hk.rg.fd hk.rg.conjSelfDual₂ hk.rg.ra).2 R' hk.att ss
  exact ⟨c.1, fun P hP hU hl => ((c.2 P hP hl).1 (hk.sph P hP hU)).1⟩

theorem jordanTypeEquations_conj₂ {H : Subgroup G} {s : ℕ} {n : Fin s → ℕ} {c : Fin s → Ql l} {σ : Rep a (Ol l)}
    (γ : GL (Fin a) (Ol l)) {t : G} (ht : t ∈ H) (h : TameTaylorWilesSystems.JordanTypeEquations n c (gen σ t).val) :
    TameTaylorWilesSystems.JordanTypeEquations n c (gen (cj γ σ) t).val := by
  obtain ⟨X, hX⟩ := Iso.gen (iso_conjRep₂ (H := H) γ σ)
  rw [hX _ ht, Units.val_mul, Units.val_mul]
  exact jordanTypeEquations_conj X h

theorem exact_conj_iff {H : Subgroup G} {s : ℕ} {n : Fin s → ℕ} {σ : Rep a (Ol l)}
    (γ : GL (Fin a) (Ol l)) {t : G} (ht : t ∈ H) :
    TameTaylorWilesSystems.Exact n (gen (cj γ σ) t).val ↔ TameTaylorWilesSystems.Exact n (gen σ t).val := by
  obtain ⟨X, hX⟩ := Iso.gen (iso_conjRep₂ (H := H) γ σ)
  rw [hX _ ht, Units.val_mul, Units.val_mul]
  refine ⟨fun h => ?_, fun h => exact_conj_matrix X h⟩
  have := exact_conj_matrix X⁻¹ h
  simpa [Matrix.mul_assoc] using this

theorem exactType_conj {Y : TameTypeData l a} {R : Rep a (Ol l)} (γ : GL (Fin a) (Ol l)) (h : ExY Y R) : ExY Y (cj γ R) :=
  fun P hP => ⟨jordanTypeEquations_conj₂ (H := ⊤) γ (Subgroup.mem_top _) (h P hP).1,
    (exact_conj_iff (H := ⊤) γ (Subgroup.mem_top _)).2 (h P hP).2⟩

end AutomorphyLifting.X.RegularTypeLocalLiftingData
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace AutomorphyLifting.X.RegularTypeLocalLiftingData
open AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
open PolarisedDeformation.th3
variable {l : ℕ} [Fact l.Prime] {a : ℕ}

structure Lc {K : Fld} [NumberField K] (ι : Ql l ≃+* ℂ) (wt : (K →+* ℂ) → Fin a → ℤ) (Y : TameTypeData l a) (lo hi : ℤ)
    (P : Ideal Zb) (ρb : Rep a (kl l)) {E : Cf l} (Rv : CompleteNoetherianLocalAlgebra E) (ρv : Rep a Rv.R) (Jf Jt D : Ideal Rv.R) (g : Rv.R)
    (e : ℕ) (Ex : Pt Rv → Prop) : Prop where
  univ : IsUniv E (loc K P) ρb Rv ρv
  cut : ∀ b, Cuts (loc K P) ρb Rv ρv (LocalConditionPoints K ι wt Y lo hi b P) (if b then Jt else Jf)
  kdF : quotientKrullDim Rv (Jf ⊔ lam Rv) ≤ e
  upper_bound₂ : e ≤ a ^ 2 + if (l : Zb) ∈ P then PerfectRingCohomology.deg l K P * (a * (a - 1) / 2) else 0
  ell : (l : Zb) ∈ P → g = 1 ∧ e = a ^ 2 + PerfectRingCohomology.deg l K P * (a * (a - 1) / 2) ∧ PerfectRingCohomology.UniversalLiftingRingData K P E ρb Rv ρv ∧
    ∀ y ∈ V Rv Jt, ∃ h I, IsQuot (loc K P) Rv ρv (PadicHodge.D.S K K P h) I ∧ y ∈ V Rv I ∧
      quotientKrullDim Rv (I ⊔ lam Rv) ≤ (a ^ 2 + PerfectRingCohomology.deg l K P * (a * (a - 1) / 2) : ℕ) ∧
      ∀ 𝔭 : Ideal Rv.R, 𝔭.IsPrime → Jt ≤ 𝔭 → (l : Rv.R) ∉ 𝔭 → y ∈ V Rv 𝔭 → I ≤ 𝔭
  ty : P ∈ Y.T → IsGeometricallyIrreducibleSet Rv (V Rv Jf) ∧ Uni Rv Jt (van Rv (V Rv Jf)) e Ex D g ∧ quotientKrullDim Rv (Jt ⊔ lam Rv) ≤ e ∧
    ∀ (x : Pt Rv) σ, IsPt (loc K P) ρv (x : Rv.R →+* Ql l) σ →
      (x ∈ V Rv Jt ↔ TameTaylorWilesSystems.JordanTypeEquations (Y.n P) (fun _ => 1) (gen σ (Y.τ P)).val) ∧
      (Ex x ↔ TameTaylorWilesSystems.Exact (Y.n P) (gen σ (Y.τ P)).val)

theorem exists_localLiftingData_of_exact (hU : TameInertiaUnipotent) (hTG : TameTaylorWilesSystems.T.TameGal) (hTD : TameTaylorWilesSystems.T.TameRingSpecialFibreDimension) (hChi : TameTaylorWilesSystems.T.Chi)
    {E : Cf l} (fE : FiniteDimensional ℚ_[l] E) {K : Fld} [NumberField K] (ι : Ql l ≃+* ℂ) wt
    (lo hi : ℤ) (fK : FiniteDimensional ℚ K) {D : Set (Ideal Zb)}
    {Y : TameTypeData l a} {ρb : Rep a (kl l)} (hY : Y.Ok K D ρb) {P : Ideal Zb} (hP : P.IsMaximal)
    (hl : (l : Zb) ∉ P) (hT : P ∈ Y.T) (hla : a < l) (ov : Over E (loc K P) ρb)
    (c : Fin (Y.s P) → OE E) (hc : ∀ j, (c j : Ql l) = Y.c P j) {R₀ : Rep a (Ol l)}
    (hL : R₀ ∈ Lifts (loc K P) ρb) (h1 : TameTaylorWilesSystems.JordanTypeEquations (Y.n P) (fun _ => 1) (gen R₀ (Y.τ P)).val)
    (h2 : TameTaylorWilesSystems.Exact (Y.n P) (gen R₀ (Y.τ P)).val) :
    ∃ (Rv : CompleteNoetherianLocalAlgebra E) (ρv : Rep a Rv.R) (Jf Jt D : Ideal Rv.R) (g : Rv.R) (Ex : Pt Rv → Prop),
      Lc (K := K) ι wt Y lo hi P ρb Rv ρv Jf Jt D g (a ^ 2) Ex := by
  have Q := BreuilKisin.deformationRing_hypotheses_holds
  obtain ⟨Rv, ρv, u⟩ := Q.a.univEx l a E (loc K P) ρb fE (Q.good fK hP) ov
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob K P
  have hτ := hY.gen P hT
  have hτl : Y.τ P ∈ loc K P := LocalLiftingRing.mem_loc_of_mem_inertia_inf_gal hτ.1
  have tu := tame_univ hTG ⟨fK, hP, hl⟩ fE hτ hφ ov (hY.triv P hT) u
  have ts : TameTaylorWilesSystems.TameRingHypotheses (TameTaylorWilesSystems.residueFieldCard₃ K P) (1 : OE E) (Y.n P) Rv (ρv φ).val (ρv (Y.τ P)).val :=
    ⟨fE, hla, q_mod fK hP hl (hY.q P hT), isUnit_one, hY.sum P hT, tu⟩
  have rc : TameTaylorWilesSystems.IsRegularTameRootsOfUnity (TameTaylorWilesSystems.residueFieldCard₃ K P) c := ⟨fun j j' e => hY.inj P hT (by rw [← hc, ← hc, e]),
    fun j => ⟨Subtype.ext (by rw [SubmonoidClass.coe_pow, hc]; exact (hY.root P hT j).1),
      LocalLiftingRing.mem_lam.2 (by rw [AddSubgroupClass.coe_sub, hc, OneMemClass.coe_one]; exact (hY.root P hT j).2)⟩⟩
  set σ := (ρv (Y.τ P)).val
  set n := Y.n P
  have hm : ∀ (x : Pt Rv) σ', IsPt (loc K P) ρv (x : Rv.R →+* Ql l) σ' → σ.map x = (gen σ' (Y.τ P)).val :=
    fun x σ' hx => congrArg Units.val (hx _ hτl)
  have e1 : (fun j => ((1 : OE E) : Ql l)) = fun (_ : Fin (Y.s P)) => (1 : Ql l) := by
    funext j; exact OneMemClass.coe_one _
  have hcc : (fun j => (c j : Ql l)) = Y.c P := funext hc
  have hkc := hTD l a (Y.s P) _ E 1 n Rv _ σ ts c fun j => (rc.2 j).2
  have hk1 := hTD l a (Y.s P) _ E 1 n Rv _ σ ts (fun _ => 1) fun j => by simp
  obtain ⟨hG, -⟩ := hChi l a (Y.s P) _ E 1 n Rv _ σ ts c rc
  obtain ⟨y₀, py₀, -⟩ := (regIff Q.a l a E (loc K P) ρb Rv ρv fE (Q.good fK hP) u).1 R₀ hL
  have hy₀ : y₀ ∈ V Rv (TameTaylorWilesSystems.TypeIdealOfEigenvalues n (fun _ => 1) Rv σ) := by
    rw [mem_V_Jc_iff_jordanTypeEquations, hm y₀ R₀ py₀, e1]; exact h1
  obtain ⟨Dd, g, hUni⟩ := hU l a (Y.s P) _ E 1 n Rv _ σ ts c rc y₀ hy₀ (by rw [hm y₀ R₀ py₀]; exact h2)
  have hcut : ∀ (b : Bool) (Jb : Ideal Rv.R), (∀ (x : Pt Rv),
      TameTaylorWilesSystems.JordanTypeEquations n (if b then fun _ => 1 else Y.c P) (σ.map x) → x ∈ V Rv Jb) →
      Cuts (loc K P) ρb Rv ρv (LocalConditionPoints K ι wt Y lo hi b P) Jb := fun b Jb h σ' γ y hS _ hy =>
    h y (by rw [hm y _ hy]; exact jordanTypeEquations_conj₂ γ hτl (hS.2.1 hT))
  refine ⟨Rv, ρv, TameTaylorWilesSystems.TypeIdealOfEigenvalues n c Rv σ, TameTaylorWilesSystems.TypeIdealOfEigenvalues n (fun _ => 1) Rv σ, Dd, g, fun y => TameTaylorWilesSystems.Exact n (σ.map y),
    u, fun b => ?_, hkc, by simp [hl], fun h => (hl h).elim, fun _ => ⟨hG, hUni, hk1, fun x σ' hx => ⟨?_, ?_⟩⟩⟩
  · cases b
    · refine hcut false (TameTaylorWilesSystems.TypeIdealOfEigenvalues n c Rv σ) fun x h => ?_
      rw [mem_V_Jc_iff_jordanTypeEquations, hcc]; simpa using h
    · refine hcut true (TameTaylorWilesSystems.TypeIdealOfEigenvalues n (fun _ => 1) Rv σ) fun x h => ?_
      rw [mem_V_Jc_iff_jordanTypeEquations, e1]; simpa using h
  · rw [mem_V_Jc_iff_jordanTypeEquations, hm x σ' hx, e1]
  · rw [hm x σ' hx]

theorem exists_localLiftingData_over_ell (hB : HodgeBoxRingLocalType) {E : Cf l} (fE : FiniteDimensional ℚ_[l] E) {K : Fld} [NumberField K] (ι : Ql l ≃+* ℂ) wt
    (lo hi : ℤ) (fK : FiniteDimensional ℚ K) {Y : TameTypeData l a} {ρb : Rep a (kl l)} {P : Ideal Zb} (hP : P.IsMaximal)
    (hl : (l : Zb) ∈ P) (hT : P ∉ Y.T) (lar : Large E K P) (ov : Over E (loc K P) ρb) :
    ∃ (Rv : CompleteNoetherianLocalAlgebra E) (ρv : Rep a Rv.R) (Jf Jt D : Ideal Rv.R) (g : Rv.R) (Ex : Pt Rv → Prop),
      Lc (K := K) ι wt Y lo hi P ρb Rv ρv Jf Jt D g (a ^ 2 + PerfectRingCohomology.deg l K P * (a * (a - 1) / 2)) Ex := by
  have Q := BreuilKisin.deformationRing_hypotheses_holds
  obtain ⟨Rv, ρv, u⟩ := Q.a.univEx l a E (loc K P) ρb fE (Q.good fK hP) ov
  have St : PerfectRingCohomology.UniversalLiftingRingData K P E ρb Rv ρv := ⟨⟨fK, hP, hl⟩, fE, lar, u⟩
  obtain ⟨J, cu, kdJ, hz⟩ := hB a l K P E ρb Rv ρv lo hi St
  refine ⟨Rv, ρv, J, J, ⊥, 1, fun _ => True, u, fun b σ γ y hS hLf hy => ?_, kdJ, by simp [hl],
    fun _ => ⟨rfl, rfl, St, hz⟩, fun h => (hT h).elim⟩
  rw [ite_self]
  exact cu σ γ y (hS.1 hl) hLf hy

end AutomorphyLifting.X.RegularTypeLocalLiftingData
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace AutomorphyLifting.X.RegularTypeLocalLiftingData
open AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
open PolarisedDeformation.th3
variable {l : ℕ} [Fact l.Prime] {a : ℕ}

structure PatchedData {K : Fld} [NumberField K] (ι : Ql l ≃+* ℂ) (wt : (K →+* ℂ) → Fin a → ℤ) (R' : Rep a (Ol l)) (Y : TameTypeData l a)
    (T₁ : Finset (Ideal Zb)) (lo hi : ℤ) where
  E : Cf l
  fE : FiniteDimensional ℚ_[l] E
  d : ℕ
  M₀ : Bool → HeckeModule E (Gal K) a (Fin d → OE E)
  Rv : ↥(T₁ ∪ Y.T) → CompleteNoetherianLocalAlgebra E
  ρv : ∀ P, Rep a (Rv P).R
  Jf : ∀ P, Ideal (Rv P).R
  Jt : ∀ P, Ideal (Rv P).R
  Dd : ∀ P, Ideal (Rv P).R
  gv : ∀ P, (Rv P).R
  e : ↥(T₁ ∪ Y.T) → ℕ
  Ex : ∀ P, Pt (Rv P) → Prop
  lc : ∀ P, Lc (K := K) ι wt Y lo hi P.1 (red R') (Rv P) (ρv P) (Jf P) (Jt P) (Dd P) (gv P) (e P) (Ex P)
  g : ℕ
  h : ℕ
  R : CompleteNoetherianLocalAlgebra E
  f : ∀ P, (Rv P).R →ₐ[OE E] R.R
  x : Fin g → R.R
  φ : PS E h →ₐ[OE E] R.R
  ψ : Bool → R.R →+* Matrix (Fin d) (Fin d) (PS E h)
  cop : IsCop Rv g R f x
  sum : g + ∑ P, e P ≤ h
  mod : ∀ k, Mod R h d φ (ψ k)
  loF : loI f Jf ≤ RingHom.ker (ψ false)
  loT : loI f Jt ≤ RingHom.ker (ψ true)
  kill : ∀ (j : ∀ P, (Rv P).R), (∀ σ ∈ Lifts (Gal K) (red R'), (∀ P ∈ T₁ ∪ Y.T, LocalConditionPoints K ι wt Y lo hi true P σ) →
      ∀ (γ : ↥(T₁ ∪ Y.T) → GL (Fin a) (Ol l)) (y : ∀ P, Pt (Rv P)),
        (∀ P : ↥(T₁ ∪ Y.T), IsPt (loc K P.1) (ρv P) (y P : (Rv P).R →+* Ql l) (cj (γ P) σ)) → ∏ P, y P (j P) = 0) →
      ∏ P, f P (j P) ∈ RingHom.ker (ψ true)
  cong : ∀ r i j, ψ true r i j - ψ false r i j ∈ maximalIdealExtension E (PS E h)
  pts : ∀ σ, GPt (kp K) K (T₁ ∪ Y.T) (red R') (Fin.elim0 : Fin 0 → Ideal Zb) σ → ∃ y : Pt R,
      (∀ P : ↥(T₁ ∪ Y.T), IsPt (loc K P.1) (ρv P) (y.comp (f P) : (Rv P).R →+* Ql l) σ) ∧
      (y ∈ V R (RingHom.ker (ψ true)) ↔ ∃ z, AutomorphyLiftingStatement.Iso (Gal K) (gen σ) (gen ((M₀ true).r z)))
  kn : ∃ z, AutomorphyLiftingStatement.Iso (Gal K) (gen R') (gen ((M₀ true).r z))
  out : ∀ z, ∃ π : Cusp K (Fin a), IsUnitaryConjSelfDual π ∧ π.Wt wt ∧ IsAttachedHalfExponent π ι (hf a) ((M₀ true).r z)

theorem setup (hP : PatchingLocalProducts) (hS : IharaSystemAnyWeight) (hU : TameInertiaUnipotent) (hB : HodgeBoxRingLocalType) (hTD : TameTaylorWilesSystems.T.TameRingSpecialFibreDimension) (hChi : TameTaylorWilesSystems.T.Chi)
    (hTG : TameTaylorWilesSystems.T.TameGal) (hG : E.GaloisRepresentationExistsEveryRank) (a : ℕ) : ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K]
    (ι : Ql l ≃+* ℂ) (wt : (K →+* ℂ) → Fin a → ℤ) (π' : Cusp K (Fin a)) (R' : Rep a (Ol l)) (Y : TameTypeData l a)
    (T₁ : Finset (Ideal Zb)) (lo hi : ℤ) (R₀ : Rep a (Ol l)), C < l → IsParahoricFormOfWeight K ι wt π' R' Y → IsRepresentativesOverEll l K T₁ →
    CongruentFormsCrystallineInBox K ι wt (red R') T₁ lo hi → IsRep (Gal K) R₀ → (∀ g ∈ Gal K, red R₀ g = red R' g) → ExY Y R₀ →
    Cov l K (T₁ ∪ Y.T) (Y.U K) ∧ Nonempty (PatchedData ι wt R' Y T₁ lo hi) := by
  obtain ⟨C, hC⟩ := hS a
  refine ⟨C + a + 2, fun l _ K _ ι wt π' R' Y T₁ lo hi R₀ hl hk hRp hBx hr hred hex => ?_⟩
  have hY := hk.ok
  have hla : a < l := by omega
  have h2 : l ≠ 2 := by omega
  have fK : FiniteDimensional ℚ K := hk.rg.fd.1.fd
  obtain ⟨hT1, hT2, hT3⟩ := hRp
  have hTr := representatives_union hY hT1 hT2
  have hCov := covers_union hY hT2 hT3
  refine ⟨hCov, ?_⟩
  have hTm : ∀ P ∈ T₁ ∪ Y.T, P.IsMaximal ∧ (P ∈ Y.U K ∨ (l : Zb) ∈ P) := fun P hP =>
    ⟨hTr.1 P hP, (Finset.mem_union.1 hP).elim (fun h => .inr (hT2 P h)) fun h => .inl (T_U h)⟩
  have hne : (T₁ ∪ Y.T).Nonempty := by
    obtain ⟨P, hP, hlP⟩ := AutomorphyLiftingStatement.exists_over (Fact.out : l.Prime)
    obtain ⟨P', h', -⟩ := hT3 P hP hlP
    exact ⟨P', Finset.mem_union_left _ h'⟩
  have hBoxT : CongruentFormsCrystallineInBox K ι wt (red R') (T₁ ∪ Y.T) lo hi := fun π σ a1 a2 a3 a4 a5 P hP hlP => by
    rcases Finset.mem_union.1 hP with h | h
    · exact hBx π σ a1 a2 a3 a4 a5 P h hlP
    · exact (hY.dv.ne P (T_U h) hlP).elim
  obtain ⟨polarization_condition, hunr⟩ := galois_polarisation_and_unramified_of_Kn hG hk
  obtain ⟨E₀, fE₀, hE₀⟩ := hC l K ι wt π' R' Y (T₁ ∪ Y.T) lo hi (by omega) hk Finset.subset_union_right hCov hBoxT
  obtain ⟨E₀', hle, fE₀', hmem⟩ := exists_finiteDimensional_ge_mem E₀ fE₀ (Y.T.biUnion fun P => Finset.univ.image (Y.c P))
  obtain ⟨E, hle1, fE, hE₁⟩ := exists_coefficientField_forall_adequate_large hk.rg.fd hk.rg.one h2 hk.att.1 polarization_condition hunr hk.big hY.dv
    (fun P m h => (hk.bf.ell P m h).1) hTr hCov hTm hne E₀' fE₀'
  obtain ⟨hRes, hAdq, hLar⟩ := hE₁ E le_rfl fE
  obtain ⟨d, M₀, hSys, hKn, hOut⟩ := hE₀ E (hle.trans hle1) hRes
  have lc : ∀ P : ↥(T₁ ∪ Y.T), ∃ (Rv : CompleteNoetherianLocalAlgebra E) (ρv : Rep a Rv.R) (Jf Jt D : Ideal Rv.R) (g : Rv.R) (e : ℕ)
      (Ex : Pt Rv → Prop), Lc (K := K) ι wt Y lo hi P.1 (red R') Rv ρv Jf Jt D g e Ex := by
    rintro ⟨P, hPT⟩
    have hlK : loc K P ≤ Gal K := inf_le_right
    have ov : Over E (loc K P) (red R') := ⟨hRes.ovr.1.mono hlK, let ⟨N, f, s⟩ := hRes.ovr.2.1;
      ⟨N, f, fun g hg => s g (hlK hg)⟩, fun g hg => hRes.ovr.2.2 g (hlK hg)⟩
    by_cases hlP : (l : Zb) ∈ P
    · obtain ⟨Rv, ρv, Jf, Jt, D, g, Ex, h⟩ := exists_localLiftingData_over_ell hB fE ι wt lo hi fK (Y := Y) (hTm P hPT).1 hlP
        (fun h => hY.dv.ne P (T_U h) hlP) (hLar P hPT hlP) ov
      exact ⟨Rv, ρv, Jf, Jt, D, g, _, Ex, h⟩
    · have hYP : P ∈ Y.T := (Finset.mem_union.1 hPT).resolve_left fun h => hlP (hT2 P h)
      obtain ⟨Rv, ρv, Jf, Jt, D, g, Ex, h⟩ := exists_localLiftingData_of_exact hU hTG hTD hChi fE ι wt lo hi fK hY (hTm P hPT).1 hlP hYP hla ov
        (fun j => ⟨Y.c P j, LocalLiftingRing.mem_coefficientRing_iff.2 ⟨hle1 (hmem _ (Finset.mem_biUnion.2
          ⟨P, hYP, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)), by
            have h1 := (hY.root P hYP j).2
            calc ‖Y.c P j‖ = ‖(Y.c P j - 1) + 1‖ := by rw [sub_add_cancel]
              _ ≤ max ‖Y.c P j - 1‖ ‖(1 : Ql l)‖ := IsUltrametricDist.norm_add_le_max _ _
              _ ≤ 1 := max_le h1.le (by rw [norm_one])⟩⟩) (fun j => rfl)
        (R₀ := R₀) ⟨hr.mono inf_le_right, fun g hg => hred g hg.2⟩ (hex P hYP).1 (hex P hYP).2
      exact ⟨Rv, ρv, Jf, Jt, D, g, _, Ex, h⟩
  choose Rv ρv Jf Jt Dd gv e Ex hLc using lc
  obtain ⟨g, h, R, f, x, φ, ψ, hcop, hgh, hMod, hkill, hcong, hpt, hfin⟩ :=
    hP l a E (kp K) K (T₁ ∪ Y.T) (red R') Bool (LocalConditionPoints K ι wt Y lo hi) d M₀ Rv ρv
      (fun b P => if b then Jt P else Jf P) hRes hAdq hSys (fun P => (hLc P).univ) fun b P => (hLc P).cut b
  refine ⟨⟨E, fE, d, M₀, Rv, ρv, Jf, Jt, Dd, gv, e, Ex, hLc, g, h, R, f, x, φ, ψ, hcop,
    le_trans (Nat.add_le_add_left (sum_e fK hTr (fun P hP hl => (hk.bf.ell P (hTm P hP).1 hl).1) e
      fun P => (hLc P).upper_bound₂) g) hgh, fun k => (hMod k).1, by simpa using (hMod false).2,
    by simpa using (hMod true).2, hkill true, fun r i j => hcong true false r i j,
    fun σ hσ => ?_, hKn, hOut⟩⟩
  obtain ⟨y, h1, h2'⟩ := hpt σ hσ
  exact ⟨y, h1, h2' true⟩

end AutomorphyLifting.X.RegularTypeLocalLiftingData
end
end
