import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Statement
import Gln.Functoriality.SmallRank.GroupTheory.LarsenPink.TypeAStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SplitPrimes
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
structure HarrisFields (c : ℕ) (L M Mt L₂ : Fld) (σ : Fin c → G) : Prop where
  odd : Odd c
  fdL : Fd L
  fdM : Fd M
  le : L ≤ M
  two : (L₂ = L ∧ Mt = M) ∨ (Step 2 L L₂ ∧ Step 2 M Mt)
  twr : Relation.ReflTransGen (fun a b => ∃ d, Odd d ∧ Step d a b) L₂ Mt
  cap : Gal Mt = Gal M ⊓ Gal L₂
  mem : ∀ j, σ j ∈ Gal L₂ ∧ σ j ∈ Gal (kp L₂)
  real : ∀ j, ∀ c', GreenbergWilesCohomology.Conj c' → (σ j)⁻¹ * c' * σ j * c' ∈ Gal Mt
  rep : ∀ g ∈ Gal L, ∃! j, (σ j)⁻¹ * g ∈ Gal M
  nor : ∀ g ∈ Gal (kp L), ∀ h ∈ Gal Mt, g * h * g⁻¹ ∈ Gal Mt
  comm : ∀ a ∈ Gal L₂, ∀ b ∈ Gal L₂, a * b * a⁻¹ * b⁻¹ ∈ Gal Mt
variable {l : ℕ} [Fact l.Prime]
def Wild {c : ℕ} (L M Mt L₂ : Fld) (σ : Fin c → G) (θ : G → (Ol l)ˣ) (P : Ideal Zb) : Prop :=
  loc L P ≤ Gal L₂ ∧ (∀ j, ∃ g ∈ loc L P, (σ j)⁻¹ * g ∈ Gal M) ∧ ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ P ∧
    p.Coprime c ∧ (∀ h ∈ Ine P ⊓ Gal Mt, θ h ^ p = 1) ∧
    ∀ g ∈ loc L P, g ∉ Gal M → ∃ h ∈ Ine P ⊓ Gal Mt, θ (g * h * g⁻¹) ≠ θ h
structure Fil {c : ℕ} (L M Mt L₂ : Fld) [NumberField M] (σ : Fin c → G) (ι : Ql l ≃+* ℂ) (e : ℕ)
    (w : Fin c → ℤ) (D : Set (Ideal Zb)) (θ : G → (Ol l)ˣ) (W : Rep c (Ol l)) (χ : Cusp M (Fin 1)) :
    Prop where
  conjSelfDual₂ : IsUnitaryConjSelfDual χ
  att : IsAttachedIntegerExponent χ ι e (c1 θ)
  ind : TensorProductLifting.IsInd L M σ θ W
  rep : IsRep (Gal L) W
  pol : IsPolarisedOnTraces₂ (2 * e) (kp L) L (eps l) (gen W)
  polM : IsPolarisedOnTraces₂ (2 * e) (kp M) M (eps l) (gen (c1 θ))
  inf : ∃ b : (Qb →+* ℂ) → ℂ, ∀ φ, χ.inf (rsC M φ) = {b φ} ∧
    (Finset.univ.val.map fun j => b (φ.comp (σ j : Qb →+* Qb))) =
      Finset.univ.val.map fun j => ((e - w j : ℤ) : ℂ)
  auxiliary_property : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → IsUnlinkedPrincipalSeries χ P {fun g => ι ((θ g : Ol l) : Ql l)}
  out : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Sph χ P ∧ Ine P ⊓ Gal L ≤ Gal Mt ∧
    ((l : Zb) ∉ P → Unram L P W)
  wild : ∀ P ∈ D, Wild L M Mt L₂ σ θ P
  ell : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc L P ≤ Gal Mt ∧ PadicHodge.D.cris c l L P W ∧
    PadicHodge.D.dR c l L P W fun _ => Finset.univ.val.map w
def TyM {L : Fld} [NumberField L] {n : ℕ} (A : Cusp L (Fin n)) (l : ℕ) (Mt : Fld) (P : Ideal Zb) : Prop :=
  ∃ e ϑ, ¬ l ∣ e ∧ IsDepthZeroSupercuspidalType A P e ϑ ∧ Tm Mt P e ϑ ∧ orderOf (GaloisComparison.qq Mt P : ZMod e) = n
def PrimeOrderBound (n : ℕ) : ℕ := max (LarsenPinkRootElements.J n) (23 ^ n ^ 2)
def HasLargePrimeOrderType {K : Fld} [NumberField K] {n : ℕ} (π : Cusp K (Fin n)) (l : ℕ) (P : Ideal Zb) : Prop :=
  ∃ e ϑ, e.Prime ∧ PrimeOrderBound n < e ∧ e ≠ l ∧ IsDepthZeroSupercuspidalType π P e ϑ
def TyG {n : ℕ} (ι : Ql l ≃+* ℂ) (K : Fld) (P : Ideal Zb) (R : Rep n (Ol l)) (e : ℕ) : Prop :=
  e.Prime ∧ PrimeOrderBound n < e ∧ e ≠ l ∧ P.IsMaximal ∧ (l : Zb) ∉ P ∧ ∃ ϑ, Tm K P e ϑ ∧
    e.Coprime (GaloisComparison.qq K P) ∧ orderOf (GaloisComparison.qq K P : ZMod e) = n ∧ InT ι K P R (charPowerOrbit n (GaloisComparison.qq K P) ϑ)
def Im {n : ℕ} (K : Fld) (ρb : Rep n (kl l)) : Prop :=
  TameTaylorWilesSystems.IsBigSimpleModCentre (ρb '' (Gal K ⊓ Gal (cyc l) : Subgroup G)) ∨ (n < l ∧ UnramIn l K ∧
    ∃ Y : GL (Fin n) (kl l), (∀ g ∈ Gal K, ∃ τ, LarsenPink.Mono (Y * ρb g * Y⁻¹) τ) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ g ∈ Ine P, LarsenPink.Mono (Y * ρb g * Y⁻¹) 1)
def ImageBigOrPrimeToEll {n : ℕ} (K : Fld) (ρb : Rep n (kl l)) : Prop :=
  TameTaylorWilesSystems.IsBigSimpleModCentre (ρb '' (Gal K ⊓ Gal (cyc l) : Subgroup G)) ∨
    ∃ U : Subgroup (GL (Fin n) (kl l)), Finite U ∧ ¬ l ∣ Nat.card U ∧ ∀ g ∈ Gal K, ρb g ∈ U
def IsCrystallineWeightsInInterval {n : ℕ} (h : ℕ) (K : Fld) (P : Ideal Zb) (R : Rep n (Ol l)) : Prop :=
  PadicHodge.D.cris n l K P R ∧ ∃ (M : HodgeTateWeightFamily l) (a : ℤ), PadicHodge.D.dR n l K P R M ∧
    ∀ j, Induces j P → ∀ x ∈ M j, a ≤ x ∧ x ≤ a + h
def ImW {c : ℕ} (L : Fld) (Wb : Rep c (kl l)) : Prop := TameTaylorWilesSystems.IsAdequateSpanning (Wb '' (Gal L ⊓ Gal (cyc l) : Subgroup G)) ∧
  ∃ U : Subgroup (GL (Fin c) (kl l)), Group.IsSolvable U ∧ (∀ g ∈ Gal L, Wb g ∈ U) ∧
    (¬ l ∣ c → Finite U ∧ ¬ l ∣ Nat.card U)

namespace H
def Fill : Prop := ∀ (l m k a e : ℕ) [Fact l.Prime] (b₀ : Bool) (K X : Fld) (ι : Ql l ≃+* ℂ) (D Z : Set (Ideal Zb))
  (T : Finset (Ideal Zb)) (w : Bool → Fin (m ^ a * k) → ℤ)
  (v : Bool → Ideal Zb → Fin (m ^ a * k) → (Qb →+* Ql l) → ℤ)
  (ψ : Bool → Ideal Zb → Fin (m ^ a * k) → G → (Ol l)ˣ), m.Prime → m ≠ 2 → (k = 1 ∨ k.Prime) → Odd k →
  k ≠ m → a ≤ 2 → (l ∣ m ^ a * k → a = 1) → Fd K → FiniteDimensional ℚ X → GalOver (kp K) X → IsSplitPlaceSetAwayFromEll l K D →
  (∀ P ∈ D, GaloisComparison.qq K P ≡ 1 [MOD m]) → (∀ P ∈ D, (k : Zb) ∉ P) → D.Nonempty → IsSplitPlaceSetAwayFromEll l K Z → Disjoint D Z →
  GreenbergWilesCohomology.Reps (kp K) T → (∀ P : Ideal Zb, P.IsMaximal → ((l : Zb) ∈ P ↔ ¬ GreenbergWilesCohomology.Out (kp K) T P)) →
  (∀ P ∈ T, Spl K P) → (∀ b, (Finset.univ.val.map fun j => 2 * e - w b j) = Finset.univ.val.map (w b)) →
  (∀ b, ∀ P ∈ T, ∀ τ, Induces τ P → (Finset.univ.val.map fun j => v b P j τ) = Finset.univ.val.map (w b)) →
  (∀ b, ∀ P ∈ T, ∀ j, IsRep (loc K P) (c1 (ψ b P j)) ∧ PadicHodge.D.cris 1 l K P (c1 (ψ b P j)) ∧
    (PadicHodge.D.dR 1 l K P (c1 (ψ b P j)) fun τ => {v b P j τ}) ∧
    ∀ g ∈ Ine P ⊓ Gal K, red (c1 (ψ b P j)) g = red (c1 (ψ true P j)) g) →
  ∃ (L M Mt L₂ : Fld) (_ : NumberField M) (σ : Fin (m ^ a * k) → G) (θ : Bool → G → (Ol l)ˣ)
    (W : Bool → Rep (m ^ a * k) (Ol l)) (χ : Bool → Cusp M (Fin 1)), FieldTower₃ K L ∧ LinearlyDisjointFromGalois (kp K) (kp L) X ∧
    LinearlyDisjointFromGalois K L X ∧ LinearlyDisjointFromGalois K Mt X ∧ HarrisFields _ L M Mt L₂ σ ∧
    (∀ P : Ideal Zb, (P ∈ D ∨ (P.IsMaximal ∧ (l : Zb) ∈ P ∧ b₀ = false)) → loc K P ≤ Gal L) ∧
    (b₀ = true → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ b, ∀ g ∈ loc L P, red (W b) g = 1) ∧
    (∀ P ∈ D, ∀ g ∈ Ine P ⊓ Gal Mt, θ true g = θ false g) ∧
    (∀ P ∈ Z, Ine P ⊓ Gal K ≤ Gal L ∧ loc L P ≤ Gal Mt ∧ ∀ b, ∀ g ∈ loc L P, red (W b) g = 1) ∧ (∃ P ∈ D, ∃ g ∈ Gal (kp K), ¬ Same (kp L) P (g • P)) ∧
    (∀ P ∈ D, GaloisComparison.qq Mt P = GaloisComparison.qq K P ^ (m ^ (a - 1) * k) ∧
      (Ine P ⊓ Gal Mt).relIndex (Ine P ⊓ Gal K) = m ^ min a 1) ∧
    (∀ g ∈ Gal L, red (W false) g = red (W true) g) ∧ ∀ b, Fil L M Mt L₂ σ ι e (w b) D (θ b) (W b) (χ b) ∧
      ImW L (red (W b)) ∧ ∀ P ∈ T, ∀ s ∈ Gal K, ∃ (α : Fin (m ^ a * k) → G → (Ol l)ˣ)
        (π : Equiv.Perm (Fin (m ^ a * k))), (∀ g ∈ loc L (s • P), W b g = TensorProductLifting.dg α g) ∧
        ∀ j, ∀ g ∈ Ine (s • P) ⊓ Gal L, α j g = ψ b P (π j) (s⁻¹ * g * s)
def TensorShapeAtDivisionPlaces : Prop := ∀ (l n c e₀ : ℕ) [Fact l.Prime] (L M Mt L₂ : Fld) [NumberField M] σ ι e w D θ
  (W : Rep c (Ol l)) χ (ρ : Rep n (Ol l)) (P : Ideal Zb) ϑ, HarrisFields c L M Mt L₂ σ → Fil L M Mt L₂ σ ι e w D θ W χ →
  IsSplitPlaceSetAwayFromEll l L D → P ∈ D → IsRep (loc L P) ρ → ¬ l ∣ e₀ → Tm L P e₀ ϑ → Tm Mt P e₀ ϑ →
  e₀.Coprime (GaloisComparison.qq L P) → orderOf (GaloisComparison.qq L P : ZMod e₀) = n → orderOf (GaloisComparison.qq Mt P : ZMod e₀) = n →
  InT ι L P ρ (charPowerOrbit n (GaloisComparison.qq L P) ϑ) → Irr (loc Mt P) (red ρ) ∧ Irr (loc L P) (red (tn ρ W)) ∧
    ∃ k', Shape L k' P (red (tn ρ W)) ∧ Ine P ⊓ Gal Mt = Ine P ⊓ Gal k' ∧
      TameTaylorWilesSystems.residueFieldCard₃ k' P = GaloisComparison.qq Mt P ^ n ∧ ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ P ∧
        ∀ g ∈ Ine P ⊓ Gal k', tn ρ W g ^ (e₀ * p) = 1
def Ind : Prop := ∀ (l n c e : ℕ) [Fact l.Prime] (L M Mt L₂ : Fld) [NumberField L] [NumberField M] σ ι e' w D θ
  (W : Rep c (Ol l)) χ (A : Cusp L (Fin n)) (ρ : Rep n (Ol l)), HarrisFields c L M Mt L₂ σ →
  Fil L M Mt L₂ σ ι e' w D θ W χ → Odd n → 1 < n → IsSplitPlaceSetAwayFromEll l L D → Two D ∅ → IsUnitaryConjSelfDual A → IsAttachedIntegerExponent A ι e ρ →
  IsPolarisedOnTraces₂ (2 * e) (kp L) L (eps l) (gen ρ) → (e + e' : ℤ) = hf (n * c) →
  (∀ φ, multisetSumset (A.inf φ) (Finset.univ.val.map fun j => ((e' - w j : ℤ) : ℂ)) = apM (n * c) 1) →
  (∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Sph A P) →
  (∀ P ∈ D, TyM A l Mt P ∧ Irr (loc Mt P) (gen ρ) ∧ Irr (loc L P) (gen (tn ρ W))) →
  ∃ B : Cusp L (Fin (n * c)), W0 B ∧ IsAttachedIntegerExponent B ι (hf (n * c)) (tn ρ W) ∧ ∀ P : Ideal Zb, P.IsMaximal →
    (P ∉ D → Sph B P) ∧ (P ∈ D → IsSupercuspidalAt₂ B P)
def InductionIwahoriLevel : Prop := ∀ (l n c e : ℕ) [Fact l.Prime] (L M Mt L₂ : Fld) [NumberField L] [NumberField M] σ ι e' w D U θ
  (W : Rep c (Ol l)) χ (A : Cusp L (Fin n)) (ρ : Rep n (Ol l)), HarrisFields c L M Mt L₂ σ →
  Fil L M Mt L₂ σ ι e' w D θ W χ → Odd n → 1 < n → IsSplitPlaceSetAwayFromEll l L D → Two D ∅ → IsUnitaryConjSelfDual A → IsAttachedIntegerExponent A ι e ρ →
  IsPolarisedOnTraces₂ (2 * e) (kp L) L (eps l) (gen ρ) → (e + e' : ℤ) = hf (n * c) →
  (∀ φ, multisetSumset (A.inf φ) (Finset.univ.val.map fun j => ((e' - w j : ℤ) : ℂ)) = apM (n * c) 1) →
  IsSplitPlaceSetAwayFromEll l L U → Disjoint D U → (∀ P ∈ U, loc L P ≤ Gal Mt ∧ HasIwahoriFixedVector A P) →
  (∀ P : Ideal Zb, P.IsMaximal → P ∉ D → P ∉ U → Sph A P) →
  (∀ P ∈ D, TyM A l Mt P ∧ Irr (loc Mt P) (gen ρ) ∧ Irr (loc L P) (gen (tn ρ W))) →
  ∃ B : Cusp L (Fin (n * c)), W0 B ∧ IsAttachedIntegerExponent B ι (hf (n * c)) (tn ρ W) ∧ ∀ P : Ideal Zb, P.IsMaximal →
    (P ∉ D → P ∉ U → Sph B P) ∧ (P ∈ D → IsSupercuspidalAt₂ B P) ∧
    (P ∈ U → ∀ s (b : Fin s → ℕ), HasParahoricFixedVector A P b → HasParahoricFixedVector B P fun j => c * b j)
def Uninducing : Prop := ∀ (l n c e : ℕ) [Fact l.Prime] (L M Mt L₂ : Fld) [NumberField L] [NumberField M] σ ι e' w D X θ
  (W : Rep c (Ol l)) χ (B B' : Cusp L (Fin (n * c))) (A' : Cusp L (Fin n)) (ρ ρ' : Rep n (Ol l)),
  HarrisFields c L M Mt L₂ σ → Fil L M Mt L₂ σ ι e' w D θ W χ → Odd n → 1 < n → IsSplitPlaceSetAwayFromEll l L D → Two D X →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl L P) → (e + e' : ℤ) = hf (n * c) →
  W0 B → Gd B → IsAttachedIntegerExponent B ι (hf (n * c)) (tn ρ W) → IsRep (Gal L) ρ → IsPolarisedOnTraces₂ (2 * e) (kp L) L (eps l) (gen ρ) →
  A'.Unitary → B'.Unitary → IsAttachedIntegerExponent A' ι e ρ' →
  (∃ W' θ' χ' w', Fil L M Mt L₂ σ ι e' w' D θ' W' χ' ∧ IsAttachedIntegerExponent B' ι (hf (n * c)) (tn ρ' W') ∧
    ∀ P ∈ D, ∀ s ∈ Gal L, ∀ g ∈ Ine (s • P) ⊓ Gal Mt, θ g = θ' g) →
  (∀ P ∈ D, TyM A' l Mt P ∧ Irr (loc Mt P) (gen ρ) ∧ Irr (loc L P) (gen (tn ρ W)) ∧ (P ∉ X → IsUnramifiedTwistAt B B' P)) →
  ∃ A : Cusp L (Fin n), Rg A ∧ IsAttachedIntegerExponent A ι e ρ ∧
    (∀ φ, multisetSumset (A.inf φ) (Finset.univ.val.map fun j => ((e' - w j : ℤ) : ℂ)) = apM (n * c) 1) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (P ∉ D → Sph B P → Sph A P) ∧
      (P ∈ D → P ∉ X → IsSupercuspidalAt₂ A P ∧ ∃ Y, IsPotentiallyPrincipalSeries A P Y) ∧ (P ∉ D → loc L P ≤ Gal Mt →
        (∀ Y, IsUnlinkedPrincipalSeries B P Y → ∃ Y', IsUnlinkedPrincipalSeries A P Y') ∧
        ∀ s (b : Fin (s + 1) → ℕ) d, HasParahoricFixedVector B P b → 0 < d → c * d ≤ b 0 → HasHookParahoricFixedVector A P d)
def ResidualImageDichotomy : Prop := ∀ (l m h : ℕ) [Fact l.Prime] (K : Fld) ι (R : Rep m (Ol l)) (P : Ideal Zb) (e : ℕ),
  m.Prime → m ≠ 2 → FiniteDimensional ℚ K → IsRep (Gal K) R → TyG ι K P R e →
  (m.factorial * (h + 1) + 1 < l → UnramIn l K →
    (∀ P' : Ideal Zb, P'.IsMaximal → (l : Zb) ∈ P' → IsCrystallineWeightsInInterval h K P' R) → Im K (red R)) ∧
  ∀ S : Finset ℕ, (∀ P' : Ideal Zb, P'.IsMaximal → Off S P' →
      ((l : Zb) ∉ P' → ∃ e' : ℕ, e'.Coprime m.factorial ∧ ∀ g ∈ Ine P' ⊓ Gal K, red R g ^ e' = 1) ∧
      ((l : Zb) ∈ P' → ∃ k' e', K ≤ k' ∧ FiniteDimensional ℚ k' ∧ IsCrystallineWeightsInInterval h k' P' R ∧
        e' = (Gal k').relIndex (Ine P') ∧ e'.Coprime m.factorial ∧ m.factorial * (e' * (h + 1)) + 1 < l)) →
    (∀ Ω : Fld, FiniteDimensional ℚ Ω → K ≤ Ω → K.relfinrank Ω ≤ m.factorial →
      (∀ P' : Ideal Zb, P'.IsMaximal → Off S P' → Ine P' ⊓ Gal K ≤ Gal Ω) → loc K P ≤ Gal Ω) →
    TameTaylorWilesSystems.IsBigSimpleModCentre (red R '' (Gal K ⊓ Gal (cyc l) : Subgroup G))
def TensorAdequacy : Prop := ∀ (l m c : ℕ) [Fact l.Prime] (L M Mt L₂ : Fld) [NumberField M] σ ι e w D θ
  (W : Rep c (Ol l)) χ (r : Rep m (Ol l)) (P : Ideal Zb) (t : ℕ), m.Prime → m ≠ 2 →
  (l = 2 → ∀ z : Qb, z ^ 2 = -1 → z ∈ L) → FiniteDimensional ℚ L → IsRep (Gal L) r → TyG ι L P r t →
  ImageBigOrPrimeToEll L (red r) → (Irr (Gal L ⊓ Gal (cyc l)) (red r) → Big L (red r)) ∧
  (HarrisFields c L M Mt L₂ σ → Fil L M Mt L₂ σ ι e w D θ W χ → ImW L (red W) → IsSplitPlaceSetAwayFromEll l L D →
    P ∈ D → TyG ι Mt P r t → (l ∣ c → TameTaylorWilesSystems.IsBigSimpleModCentre (red r '' (Gal L ⊓ Gal (cyc l) : Subgroup G))) →
    (Irr (Gal Mt ⊓ Gal (cyc l)) (red r) → Big L (red (tn r W))) ∧
    ∀ (m' t' : ℕ) (r' : Rep m' (Ol l)), m'.Prime → m' ≠ 2 → m ≠ m' →
      IsRep (Gal L) r' → TyG ι L P r' t' → TyG ι Mt P r' t' → ImageBigOrPrimeToEll L (red r') →
      (l ∣ c → TameTaylorWilesSystems.IsBigSimpleModCentre (red r' '' (Gal L ⊓ Gal (cyc l) : Subgroup G))) →
      Irr (Gal Mt ⊓ Gal (cyc l)) (red (tn r r')) → Big L (red (tn (tn r r') W)))
def IrreducibleOverCyclotomic : Prop := ∀ (l m : ℕ) [Fact l.Prime] (K : Fld) ι (r : Rep m (Ol l)) (P : Ideal Zb) (t : ℕ),
  m.Prime → m ≠ 2 → FiniteDimensional ℚ K → IsRep (Gal K) r → TyG ι K P r t → Im K (red r) →
  ImageBigOrPrimeToEll K (red r) ∧ Irr (Gal K ⊓ Gal (cyc l)) (red r) ∧ ∀ (m' t' : ℕ) (r' : Rep m' (Ol l)), m'.Prime →
    m' ≠ 2 → m ≠ m' → IsRep (Gal K) r' → TyG ι K P r' t' → Im K (red r') →
    Irr (Gal K ⊓ Gal (cyc l)) (red (tn r r'))
def ImUp : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K : Fld) (R : Rep n (Ol l)), Fd K → IsRep (Gal K) R →
  ∃ X : Fld, FiniteDimensional ℚ X ∧ GalOver ⊥ X ∧ K ≤ X ∧ (∀ g ∈ Gal X, red R g = 1) ∧ cyc l ≤ X ∧
    ∀ X' K', X ≤ X' → K ≤ K' → LinearlyDisjointFromGalois K K' X' →
      red R '' (Gal K' ⊓ Gal (cyc l) : Subgroup G) = red R '' (Gal K ⊓ Gal (cyc l) : Subgroup G) ∧
      (ImageBigOrPrimeToEll K (red R) → ImageBigOrPrimeToEll K' (red R)) ∧
      (Irr (Gal K ⊓ Gal (cyc l)) (red R) → Irr (Gal K' ⊓ Gal (cyc l)) (red R))
def FrobeniusPlaceWithCharpoly : Prop := ∀ m m' h : ℕ, ∃ C₀ : ℕ, ∀ (t t' b : ℕ) [Fact t.Prime] [Fact t'.Prime] (K N : Fld) ι ι' (S : Finset ℕ)
  (r : Fin 2 → Rep m (Ol t)) (r' : Rep m' (Ol t')) (P : Ideal Zb) (s s' : ℕ) (u u' : ℕ) (a a' : ℤ),
  m.Prime → m ≠ 2 → m'.Prime → m' ≠ 2 → t ≠ t' → C₀ < t → C₀ < t' → t ∉ S → t' ∉ S → K ≤ N → FiniteDimensional ℚ N → GalOver ⊥ N →
  (∀ P' : Ideal Zb, P'.IsMaximal → ((t : Zb) ∈ P' ∨ (t' : Zb) ∈ P') → Dec P' ≤ Gal N) →
  (∀ Ω : Fld, FiniteDimensional ℚ Ω → K ≤ Ω → K.relfinrank Ω ≤ (max m m').factorial →
    (∀ P' : Ideal Zb, P'.IsMaximal → Off S P' → Ine P' ⊓ Gal K ≤ Gal Ω) → Ω ≤ N) →
  (∀ P' : Ideal Zb, P'.IsMaximal → Off S P' → ∃ e' : ℕ, e'.Coprime (max m m').factorial ∧
    ∀ g ∈ Ine P' ⊓ Gal K, ((t : Zb) ∉ P' → ∀ i, red (r i) g ^ e' = 1) ∧
      ((t' : Zb) ∉ P' → red r' g ^ e' = 1)) →
  t ≡ 1 [MOD m] → t' ≡ 1 [MOD m'] → u.Coprime m → u'.Coprime m' →
  (∀ i, IsRep (Gal K) (r i) ∧ Im K (red (r i)) ∧ TyG ι K P (r i) s ∧
    ∀ P' : Ideal Zb, P'.IsMaximal → ((t' : Zb) ∈ P' → Unram K P' (r i)) ∧ ((t : Zb) ∈ P' →
      PadicHodge.D.cris m t K P' (r i) ∧ PadicHodge.D.dR m t K P' (r i) fun _ => (Multiset.range m).map fun j : ℕ => a + u * j)) →
  (IsRep (Gal K) r' ∧ Im K (red r') ∧ TyG ι' K P r' s' ∧
    ∀ P' : Ideal Zb, P'.IsMaximal → ((t : Zb) ∈ P' → Unram K P' r') ∧ ((t' : Zb) ∈ P' →
      PadicHodge.D.cris m' t' K P' r' ∧ PadicHodge.D.dR m' t' K P' r' fun _ => (Multiset.range m').map fun j : ℕ => a' + u' * j)) →
  u * m ≤ h → u' * m' ≤ h → (∀ B : Finset ℕ, (∀ p ∈ B, p.Prime) → ∃ (w : Ideal Zb) (q : ℕ) (φ : G),
    w.IsMaximal ∧ q.Prime ∧ q ∉ B ∧ b < q ∧ (q : Zb) ∈ w ∧ Dec w ≤ Gal N ∧ IsFrob ⊥ w φ ∧
    orderOf (q : ZMod t) = m ∧ orderOf (q : ZMod t') = m' ∧
    (∀ i, Unram K w (red (r i)) → ∃ c : kl t, (red (r i) φ).val.charpoly = X ^ m - C c) ∧
    (Unram K w (red r') → ∃ c : kl t', (red r' φ).val.charpoly = X ^ m' - C c))
end H
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
structure PrimeRankParameters (m m' k : ℕ) : Prop where
  pm : m.Prime
  pm' : m'.Prime
  pk : k.Prime
  m2 : m ≠ 2
  k2 : k ≠ 2
  lt : m < m'
  km : k ≠ m
  km' : k ≠ m'
def IsDivisionPlaceSet (l m : ℕ) (K : Fld) (D : Set (Ideal Zb)) : Prop :=
  IsSplitPlaceSetAwayFromEll l K D ∧ Two D ∅ ∧ ∀ P ∈ D, GaloisComparison.qq K P ≡ 1 [MOD 4 * m ^ 2]
section
variable {K : Fld} [NumberField K] {n : ℕ}
structure IsTypedIwahoriForm (π : Cusp K (Fin n)) (u l : ℕ) (D U : Set (Ideal Zb)) : Prop where
  rg : Rg π
  ap : HasArithmeticProgressionWeights π u
  ty : ∀ P ∈ D, HasLargePrimeOrderType π l P
  sph : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → P ∉ U → Sph π P
  iwa : ∀ P ∈ U, HasIwahoriFixedVector π P
def IsPotentiallySphericalOutside (π : Cusp K (Fin n)) (D : Set (Ideal Zb)) : Prop := ∃ N : Fld, FiniteDimensional ℚ N ∧
  GalOver ⊥ N ∧ ∀ (K' : Fld) [NumberField K'] (π' : Cusp K' (Fin n)), FieldTower₃ K K' → π'.Unitary → IsWeakBaseChangeOf π π' →
    ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → loc K' P ≤ Gal N → Sph π' P
def HaveTypesOfSameOrder {K' : Fld} [NumberField K'] (π : Cusp K (Fin n)) (π' : Cusp K' (Fin n)) (P : Ideal Zb) : Prop :=
  ∃ e ϑ ϑ', e.Prime ∧ PrimeOrderBound n < e ∧ IsDepthZeroSupercuspidalType π P e ϑ ∧ IsDepthZeroSupercuspidalType π' P e ϑ'
def PSeed (π₀ : Cusp K (Fin n)) (P : Ideal Zb) : Prop := ∀ (K' : Fld) [NumberField K'] (m' : ℕ)
  (π : Cusp K' (Fin n)) (π' : Cusp K' (Fin m')) e ϑ, FieldTower₃ K K' → loc K P ≤ Gal K' → π.Unitary → IsWeakBaseChangeOf π₀ π →
  IsUnitaryConjSelfDual π' → n.Coprime m' → e.Prime → IsDepthZeroSupercuspidalType π' P e ϑ → PT π π'
end
variable {l : ℕ} [Fact l.Prime]
def hodgeTateArithProgression (l : ℕ) [Fact l.Prime] (n u : ℕ) : HodgeTateWeightFamily l :=
  fun _ => (Multiset.range n).map fun j : ℕ => (hf n - u * hf n) + u * j
def Ims {m m' : ℕ} (c : ℕ) (K : Fld) (r : Rep m (Ol l)) (r' : Rep m' (Ol l)) : Prop :=
  ImageBigOrPrimeToEll K (red r) ∧ ImageBigOrPrimeToEll K (red r') ∧ Irr (Gal K ⊓ Gal (cyc l)) (red (tn r r')) ∧
    (l ∣ c → TameTaylorWilesSystems.IsBigSimpleModCentre (red r '' (Gal K ⊓ Gal (cyc l) : Subgroup G)) ∧
      TameTaylorWilesSystems.IsBigSimpleModCentre (red r' '' (Gal K ⊓ Gal (cyc l) : Subgroup G)))
structure ThreeTypePlaces (m m' h : ℕ) (K : Fld) (T : Finset (Ideal Zb)) (ix : Ideal Zb → Fin 3) (q t t' : Fin 3 → ℕ)
    (S : Finset ℕ) : Prop where
  reps : GreenbergWilesCohomology.Reps (kp K) T
  sur : ∀ i, ∃ P ∈ T, ix P = i
  mem : ∀ P ∈ T, (q (ix P) : Zb) ∈ P ∧ Dec P ≤ Gal K
  pr : ∀ i, (q i).Prime ∧ (t i).Prime ∧ (t' i).Prime ∧ PrimeOrderBound m < t i ∧ PrimeOrderBound m' < t' i ∧ m' < t i ∧
    q i ≡ 1 [MOD 4 * m ^ 2] ∧ m'.factorial * (t i * t' i * (h + 1)) + 1 < q i ∧ q i ∉ S
  inj : Function.Injective (Sum.elim q (Sum.elim t t'))
  small : ∀ p : ℕ, p.Prime → (p ≤ m'.factorial * (h + 1) + 1 ∨ ¬ UnramIn p K) → p ∈ S
  om : ∀ Ω : Fld, FiniteDimensional ℚ Ω → K ≤ Ω → K.relfinrank Ω ≤ m'.factorial →
    (∀ P' : Ideal Zb, P'.IsMaximal → Off S P' → Ine P' ⊓ Gal K ≤ Gal Ω) → ∀ P ∈ T, loc K P ≤ Gal Ω

namespace M
def Pbc : Prop := ∀ (l m m' : ℕ) [Fact l.Prime] (K K' : Fld) [NumberField K] [NumberField K'] ι
  (π : Cusp K (Fin m)) (π' : Cusp K (Fin m')) (π₁ : Cusp K' (Fin m)) (π₁' : Cusp K' (Fin m')) e e'
  (r : Rep m (Ol l)) (r' : Rep m' (Ol l)), Fd K → FieldTower₃ K K' → π.Unitary → π'.Unitary → π₁.Unitary →
  π₁'.Unitary → IsWeakBaseChangeOf π π₁ → IsWeakBaseChangeOf π' π₁' → IsAttachedIntegerExponent π ι e r → IsAttachedIntegerExponent π' ι e' r' → Irr (Gal K') (gen (tn r r')) →
  (∀ A, PTa π π' A → ∃ A₁, PTa π₁ π₁' A₁ ∧ IsWeakBaseChangeOf A A₁) ∧ (PT π π' →
    (∀ P, Sph π₁ P → Sph π₁' P → (Sph π P ∧ Sph π' P) ∨ IsTemperedSpherical π₁ P ∨ IsTemperedSpherical π₁' P) → PT π₁ π₁')
def Pde : Prop := ∀ (m m' u u' : ℕ) (K K' : Fld) [NumberField K] [NumberField K']
  (π : Cusp K (Fin m)) (π' : Cusp K (Fin m')) (π₁ : Cusp K' (Fin m)) (π₁' : Cusp K' (Fin m'))
  (P : Fin 2 → Ideal Zb), m.Prime → m'.Prime → m ≠ m' → FieldTower₃ K K' → Rg π → Rg π' → HasArithmeticProgressionWeights π u → HasArithmeticProgressionWeights π' u' →
  0 < u → m * u ≤ u' → π₁.Unitary → π₁'.Unitary → IsWeakBaseChangeOf π π₁ → IsWeakBaseChangeOf π' π₁' → Far (P 0) (P 1) →
  (∀ i, Spl K (P i) ∧ loc K (P i) ≤ Gal K' ∧ HasLargePrimeOrderType π 1 (P i) ∧ HasLargePrimeOrderType π' 1 (P i)) →
  (∀ A₁, PTa π₁ π₁' A₁ → (∀ P', Sph π P' → Sph π' P' → ¬ Spl K P' → Sph A₁ P') →
    ∃ A, PTa π π' A ∧ IsWeakBaseChangeOf A A₁) ∧ (PT π₁ π₁' → PT π π')
def TensorPropertyAutInvariant : Prop := ∀ (m m' u u' : ℕ) (K : Fld) [NumberField K] (π' : Cusp K (Fin m')) (P : Ideal Zb),
  m.Prime → m'.Prime → m ≠ m' → Rg π' → HasArithmeticProgressionWeights π' u' → Spl K P → HasLargePrimeOrderType π' 1 P → 0 < u → m * u ≤ u' →
  ∃ M : IntermediateField ℚ ℂ, FiniteDimensional ℚ M ∧ ∀ (x y : Cusp K (Fin m)) (σ : ℂ ≃+* ℂ),
    (∀ z ∈ M, σ z = z) → Rg x → Rg y → HasArithmeticProgressionWeights x u → HasArithmeticProgressionWeights y u → HasLargePrimeOrderType x 1 P → Act σ x y → PT x π' → PT y π'
def Htw : Prop := ∀ (l n m k a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι (π : Cusp K (Fin n))
  (r : Rep n (Ol l)) D, n.Prime → m.Prime → m ≠ 2 → m ≤ n → (k = 1 ∨ k.Prime) → Odd k → k ≠ m → k ≠ n →
  a ≤ 2 → (a = 2 → n ≠ m) → (l ∣ m ^ a * k → a = 1) → IsDivisionPlaceSet l m K D → (∀ P ∈ D, (k : Zb) ∉ P) → IsTypedIwahoriForm π (m ^ a * k) l D ∅ → IsAttachedIntegerExponent π ι (hf n) r →
  AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r) → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
    IsCrystallineWeightsInInterval (n * (m ^ a * k)) K P r ∧ ((l = 2 → ∀ z : Qb, z ^ 2 = -1 → z ∈ K) → ImageBigOrPrimeToEll K (red r) →
      Irr (Gal K ⊓ Gal (cyc l)) (red r) →
      (l ∣ m ^ a * k → TameTaylorWilesSystems.IsBigSimpleModCentre (red r '' (Gal K ⊓ Gal (cyc l) : Subgroup G))) →
      PadicHodge.D.dR n l K P r (hodgeTateArithProgression l n (m ^ a * k)))
def HarrisStepTensorProduct : Prop := ∀ (l m m' k ua ub : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι
  (πa πb : Cusp K (Fin m)) (π' : Cusp K (Fin m')) (ra rb : Rep m (Ol l)) (r' : Rep m' (Ol l)) D,
  PrimeRankParameters m m' k → ((ua = 1 ∧ ub = m * k) ∨ (ua = m * k ∧ ub = 1)) → IsDivisionPlaceSet l m K D → (∀ P ∈ D, (k : Zb) ∉ P) → IsTypedIwahoriForm πa ua l D ∅ →
  IsTypedIwahoriForm πb ub l D ∅ → IsTypedIwahoriForm π' (m ^ 2 * k) l D ∅ → IsAttachedIntegerExponent πa ι (hf m) ra → IsAttachedIntegerExponent πb ι (hf m) rb →
  IsAttachedIntegerExponent π' ι (hf m') r' → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen ra) → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen rb) → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r') →
  Iso (Gal K) (red ra) (red rb) → Ims (2 * (m * k)) K ra r' → PT πb π' → PT πa π'
def Trn : Prop := ∀ m m' k : ℕ, PrimeRankParameters m m' k → ∃ C : ℕ, ∀ (l u : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι
  (πa πb : Cusp K (Fin m)) (πa' πb' : Cusp K (Fin m')) (ra rb : Rep m (Ol l)) (ra' rb' : Rep m' (Ol l)) D U,
  (u = 1 ∨ u = m * k) → Lrg C l K → IsDivisionPlaceSet l m K D → (∀ P ∈ D, (k : Zb) ∉ P) → (∀ P ∈ D, ¬ GaloisComparison.qq K P ^ (m * m' * k) ≡ 1 [MOD l]) →
  IsSplitPlaceSetAwayFromEll l K U → Disjoint D U → IsTypedIwahoriForm πa u l D U → IsTypedIwahoriForm πb u l D ∅ → IsTypedIwahoriForm πa' (m ^ 2 * k) l D U →
  IsTypedIwahoriForm πb' (m ^ 2 * k) l D ∅ → IsAttachedIntegerExponent πa ι (hf m) ra → IsAttachedIntegerExponent πb ι (hf m) rb → IsAttachedIntegerExponent πa' ι (hf m') ra' →
  IsAttachedIntegerExponent πb' ι (hf m') rb' → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen ra) → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen rb) →
  AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen ra') → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen rb') → Iso (Gal K) (red ra) (red rb) →
  Iso (Gal K) (red ra') (red rb') → Ims 1 K ra ra' → PT πb πb' →
  ∃ (L : Fld) (_ : NumberField L) (π₁ : Cusp L (Fin m)) (π₁' : Cusp L (Fin m')) (A₁ : Cusp L (Fin (m * m'))),
    FieldTower₃ K L ∧ (∀ P ∈ D, loc K P ≤ Gal L) ∧ π₁.Unitary ∧ π₁'.Unitary ∧ IsWeakBaseChangeOf πa π₁ ∧ IsWeakBaseChangeOf πa' π₁' ∧
    PTa π₁ π₁' A₁ ∧ ∀ P hP, P ∉ D → (P ∉ U → Sph A₁ P) ∧
      AutomorphicTensorProduct.ParCl (pt L P hP).v (π₁.loc _) (π₁'.loc _) (A₁.loc _)
def Move : Prop := ∀ m m' k : ℕ, PrimeRankParameters m m' k → ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι
  (πa πb : Cusp K (Fin m)) (πa' πb' : Cusp K (Fin m')) (ra rb : Rep m (Ol l)) (ra' rb' : Rep m' (Ol l))
  D (Da Db Da' Db' : Set (Ideal Zb)), Lrg C l K → IsDivisionPlaceSet l m K D → (∀ P ∈ D, (k : Zb) ∉ P) →
  (∀ P ∈ D, ¬ GaloisComparison.qq K P ^ (m * m' * k) ≡ 1 [MOD l]) → IsSplitPlaceSetAwayFromEll l K (Da ∪ Db ∪ Da' ∪ Db') →
  Disjoint D (Da ∪ Db ∪ Da' ∪ Db') → IsTypedIwahoriForm πa 1 1 (D ∪ Da) ∅ → IsTypedIwahoriForm πb 1 1 (D ∪ Db) ∅ →
  IsTypedIwahoriForm πa' (m ^ 2 * k) 1 (D ∪ Da') ∅ → IsTypedIwahoriForm πb' (m ^ 2 * k) 1 (D ∪ Db') ∅ →
  (∀ P ∈ D, HasLargePrimeOrderType πa l P ∧ HasLargePrimeOrderType πb l P ∧ HasLargePrimeOrderType πa' l P ∧ HasLargePrimeOrderType πb' l P) →
  IsAttachedIntegerExponent πa ι (hf m) ra → IsAttachedIntegerExponent πb ι (hf m) rb → IsAttachedIntegerExponent πa' ι (hf m') ra' → IsAttachedIntegerExponent πb' ι (hf m') rb' →
  AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen ra) → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen rb) → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen ra') →
  AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen rb') → Iso (Gal K) (red ra) (red rb) → Iso (Gal K) (red ra') (red rb') →
  PT πb πb' → PT πa πa'
def Link : Prop := ∀ (l m m' k : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) T ix q t t' S
  (θ θ' : Ideal Zb → G → ℂˣ)  (x y : Cusp K (Fin m)) (π' : Cusp K (Fin m')), PrimeRankParameters m m' k → Fd K →
  ThreeTypePlaces m m' (m' * (m ^ 2 * k)) K T ix q t t' S →
  IsWeightZeroTypedForm T (fun P => t (ix P)) θ x → IsWeightZeroTypedForm T (fun P => t (ix P)) θ y → Rg π' → HasArithmeticProgressionWeights π' (m ^ 2 * k) →
  (∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out (kp K) T P → Sph π' P) →
  (∀ P ∈ T, IsDepthZeroSupercuspidalType π' P (t' (ix P)) (θ' P)) → HasCongruentHeckePolynomials ι x y → PT y π' → PT x π'
def Kw : Prop := ∀ n m k a : ℕ, ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι
  (π : Cusp K (Fin n)) (r : Rep n (Ol l)) D (w : Ideal Zb) (φ : G) (c : kl l) (θ : G → ℂˣ),
  n.Prime → m.Prime → m ≠ 2 → m ≤ n → (k = 1 ∨ k.Prime) → Odd k → k ≠ m → k ≠ n → a ≤ 2 →
  (a = 2 → n ≠ m) → Lrg C l K → IsDivisionPlaceSet l m K D → (∀ P ∈ D, (k : Zb) ∉ P) → (∀ P ∈ D, ¬ GaloisComparison.qq K P ^ (n * m * k) ≡ 1 [MOD l]) → IsTypedIwahoriForm π (m ^ a * k) l D ∅ →
  IsAttachedIntegerExponent π ι (hf n) r → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r) → ImageBigOrPrimeToEll K (red r) → Irr (Gal K ⊓ Gal (cyc l)) (red r) →
  w.IsMaximal → w ∉ D → (l : Zb) ∉ w → Dec w ≤ Gal K → IsFrob K w φ →
  orderOf (GaloisComparison.qq K w : ZMod l) = n → (red r φ).val.charpoly = X ^ n - Polynomial.C c → Tm K w l θ →
  ∃ (π'' : Cusp K (Fin n)) (r'' : Rep n (Ol l)), Rg π'' ∧ HasArithmeticProgressionWeights π'' (m ^ a * k) ∧ IsAttachedIntegerExponent π'' ι (hf n) r'' ∧
    Iso (Gal K) (red r'') (red r) ∧ IsDepthZeroSupercuspidalType π'' w l θ ∧
    (∀ P ∈ D, ∀ e ϑ, ¬ l ∣ e → IsDepthZeroSupercuspidalType π P e ϑ → IsDepthZeroSupercuspidalType π'' P e ϑ) ∧
    ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → ¬ Same (kp K) w P → Sph π'' P
def Core : Prop := ∀ (m m' k : ℕ) (K : Fld) [NumberField K] (πa πb : Cusp K (Fin m))
  (π' : Cusp K (Fin m')) D, PrimeRankParameters m m' k → IsDivisionPlaceSet 1 m K D → (∀ P ∈ D, (k : Zb) ∉ P) → IsTypedIwahoriForm πa 1 1 D ∅ → IsTypedIwahoriForm πb 1 1 D ∅ →
  IsTypedIwahoriForm π' (m ^ 2 * k) 1 D ∅ → (∃ P ∈ D, HaveTypesOfSameOrder πa πb P) → PT πb π' → PT πa π'
def Main : Prop := ∀ (m m' k : ℕ) (K₀ K : Fld) [NumberField K₀] [NumberField K] (π₀ : Cusp K₀ (Fin m))
  (τ : Cusp K (Fin m)) (τ' : Cusp K (Fin m')) D U, PrimeRankParameters m m' k → Fd K₀ → FieldTower₃ K₀ K → W0 π₀ → IsDivisionPlaceSet 1 m K D → (∀ P ∈ D, (k : Zb) ∉ P) →
  (∀ P ∈ D, loc K₀ P ≤ Gal K ∧ HasLargePrimeOrderType π₀ 1 P) → (∃ P ∈ D, PSeed π₀ P) →
  (∃ P ∈ D, HaveTypesOfSameOrder π₀ τ P) → IsPotentiallySphericalOutside π₀ D → IsSplitPlaceSetAwayFromEll 1 K U → Disjoint D U →
  IsTypedIwahoriForm τ (m * k) 1 D U → IsTypedIwahoriForm τ' (m ^ 2 * k) 1 D U →
  ∃ (A : Cusp K (Fin (m * m'))) (L : Fld) (_ : NumberField L) (π₁ : Cusp L (Fin m))
    (π₁' : Cusp L (Fin m')) (A₁ : Cusp L (Fin (m * m'))), PTa τ τ' A ∧
    (∀ P : Ideal Zb, P.IsMaximal → P ∉ D → P ∉ U → Sph A P) ∧ FieldTower₃ K L ∧
    (∀ P ∈ D, loc K P ≤ Gal L) ∧ π₁.Unitary ∧ π₁'.Unitary ∧ A₁.Unitary ∧ IsWeakBaseChangeOf τ π₁ ∧ IsWeakBaseChangeOf τ' π₁' ∧ IsWeakBaseChangeOf A A₁ ∧
    ∀ P hP, P ∉ D → AutomorphicTensorProduct.ParCl (pt L P hP).v (π₁.loc _) (π₁'.loc _) (A₁.loc _)
end M
def Seed : Prop := ∀ (m : ℕ) (K : Fld) [NumberField K] (T : Finset (Ideal Zb)) (s : Ideal Zb → ℕ)
  (θ : Ideal Zb → G → ℂˣ), m.Prime → m ≠ 2 → Fd K → GreenbergWilesCohomology.Reps (kp K) T → T.Nonempty →
  (∀ P ∈ T, Dec P ≤ Gal K ∧ (s P).Prime ∧ Tm K P (s P) (θ P) ∧ (s P).Coprime (GaloisComparison.qq K P) ∧
    orderOf (GaloisComparison.qq K P : ZMod (s P)) = m) →
  ∃ π₀ : Cusp K (Fin m), W0 π₀ ∧ (∀ P ∈ T, IsDepthZeroSupercuspidalType π₀ P (s P) (θ P) ∧ PSeed π₀ P) ∧
    IsPotentiallySphericalOutside π₀ {P | ¬ GreenbergWilesCohomology.Out (kp K) T P}

end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace PolarisedDeformation
namespace ha
def CycTot : Prop := ∀ l : ℕ, l.Prime → ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q →
  ∀ g : G, ∃ h ∈ Ine Q, h⁻¹ * g ∈ Gal (cyc l)

variable {l : ℕ} [Fact l.Prime] {n : ℕ} {K : Fld} {P : Ideal Zb}

lemma prime_dvd_residue_card (fd : FiniteDimensional ℚ K) (hP : P.IsMaximal) {p : ℕ} (hp : p.Prime)
    (hpP : (p : Zb) ∈ P) : p ∣ GaloisComparison.qq K P := by
  haveI := nf K
  haveI : (P.under (𝓞 K)).IsMaximal := Ideal.IsMaximal.under _ P
  haveI : Finite (𝓞 K ⧸ P.under (𝓞 K)) := Ideal.finiteQuotientOfFreeOfNeBot _ (under_ne_bot K P)
  letI : Field (𝓞 K ⧸ P.under (𝓞 K)) := Ideal.Quotient.field _
  letI := Fintype.ofFinite (𝓞 K ⧸ P.under (𝓞 K))
  have h0 : ((p : ℕ) : 𝓞 K ⧸ P.under (𝓞 K)) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, Ideal.under,
      Ideal.mem_comap, map_natCast]
    exact hpP
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP (𝓞 K ⧸ P.under (𝓞 K)) p := (CharP.charP_iff_prime_eq_zero hp).2 h0
  obtain ⟨k, -, hk⟩ := FiniteField.card (𝓞 K ⧸ P.under (𝓞 K)) p
  rw [GaloisComparison.qq, Nat.card_eq_fintype_card, hk]
  exact dvd_pow_self p (PNat.ne_zero k)

lemma frob_rel (fd : FiniteDimensional ℚ K) (hP : P.IsMaximal) {e : ℕ} {ϑ : G → ℂˣ}
    (T : Tm K P e ϑ) (he : e.Coprime (GaloisComparison.qq K P)) {φ : G} (hφ : IsFrob K P φ) {τ : G}
    (hτ : τ ∈ Ine P ⊓ Gal K) :
    φ * τ * φ⁻¹ ∈ Ine P ⊓ Gal K ∧ ϑ (φ * τ * φ⁻¹) = ϑ τ ^ GaloisComparison.qq K P := by
  haveI := nf K
  obtain ⟨p, hp, hpP⟩ := exists_prime_under P
  obtain ⟨hom, ⟨N, fN, hN⟩, hpow, -⟩ := T
  have φD : φ ∈ Dec P := frob_Dec hφ
  have c : φ * τ * φ⁻¹ ∈ Ine P ⊓ Gal K := by
    refine Subgroup.mem_inf.2 ⟨?_, Subgroup.mul_mem _ (Subgroup.mul_mem _ hφ.1 hτ.2) (Subgroup.inv_mem _ hφ.1)⟩
    have := mem_Ine_smul (P := P) (g := φ) (x := φ * τ * φ⁻¹)
    rw [mem_Dec.1 φD] at this
    exact this.2 (by simpa [mul_assoc] using hτ.1)
  refine ⟨c, ?_⟩
  obtain ⟨j, hj⟩ := (LocalLiftingRing.tm p P N hp hP hpP fN).1 φ (GaloisComparison.qq K P) φD hφ.2 τ hτ.1
  have tq : τ ^ GaloisComparison.qq K P ∈ (Ine P ⊓ Gal K : Subgroup G) := Subgroup.pow_mem _ hτ _
  have ω : φ * τ * φ⁻¹ * (τ ^ GaloisComparison.qq K P)⁻¹ ∈ (Ine P ⊓ Gal K : Subgroup G) :=
    Subgroup.mul_mem _ c (Subgroup.inv_mem _ tq)
  have h1 : ϑ (φ * τ * φ⁻¹ * (τ ^ GaloisComparison.qq K P)⁻¹) ^ p ^ j = 1 := by
    rw [← hom.pow ω]; exact hN _ (pow_mem ω _) hj
  have h2 := hpow _ ω
  have cop : (p ^ j).Coprime e :=
    Nat.Coprime.pow_left _ (Nat.Coprime.coprime_dvd_left (prime_dvd_residue_card fd hP hp hpP) he.symm)
  have h3 := pow_gcd_eq_one.2 ⟨h1, h2⟩
  rw [cop.gcd_eq_one, pow_one, hom _ c _ (inv_mem tq), hom.inv tq, hom.pow hτ, mul_inv_eq_one] at h3
  exact h3

lemma orb_mem {q : ℕ} {ϑ : G → ℂˣ} {χ : Fin n → G → ℂ}
    (hχ : Finset.univ.val.map χ = charPowerOrbit n q ϑ) :
    (∀ j, ∃ i, χ j = fun g => ((ϑ g ^ q ^ i : ℂˣ) : ℂ)) ∧
    ∀ i < n, ∃ j, χ j = fun g => ((ϑ g ^ q ^ i : ℂˣ) : ℂ) := by
  refine ⟨fun j => ?_, fun i hi => ?_⟩
  · have : χ j ∈ charPowerOrbit n q ϑ := hχ ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val j)
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 this
    exact ⟨i, hi.symm⟩
  · have : (fun g => ((ϑ g ^ q ^ i : ℂˣ) : ℂ)) ∈ Finset.univ.val.map χ := by
      rw [hχ]; exact Multiset.mem_map_of_mem _ (Multiset.mem_range.2 hi)
    obtain ⟨j, -, hj⟩ := Multiset.mem_map.1 this
    exact ⟨j, hj⟩

lemma red_eq_pow_of_inertial_type {ι : Ql l ≃+* ℂ} {R : Rep n (Ol l)} {q : ℕ} {ϑ : G → ℂˣ}
    (T : InT ι K P R (charPowerOrbit n q ϑ)) {a b : G} (ha : a ∈ Ine P ⊓ Gal K) (hb : b ∈ Ine P ⊓ Gal K)
    {k : ℕ} (e : ϑ a = ϑ b ^ k) : red R a = red R b ^ k := by
  obtain ⟨χ, Y, hχ, hY⟩ := T
  have mem := (orb_mem hχ).1
  have key : (Y * gen R a * Y⁻¹).val = ((Y * gen R b * Y⁻¹) ^ k).val := by
    apply Matrix.map_injective ι.injective
    show (Y * gen R a * Y⁻¹).val.map ι = ((Y * gen R b * Y⁻¹) ^ k).val.map ι
    have m1 : ∀ M : Matrix (Fin n) (Fin n) (Ql l), M.map ι = ι.toRingHom.mapMatrix M := fun _ => rfl
    rw [hY a ha, Units.val_pow_eq_pow_val, m1, map_pow, ← m1, hY b hb, Matrix.diagonal_pow]
    congr 1; funext j
    obtain ⟨i, hi⟩ := mem j
    simp only [hi, Pi.pow_apply, e]
    push_cast
    ring
  have : Y * gen R a * Y⁻¹ = Y * gen R b ^ k * Y⁻¹ := by rw [← conj_pow]; exact Units.ext key
  exact LarsenPink.gal_red_pow (by simpa using this)

lemma isRoot_charpoly_of_inertial_type {ι : Ql l ≃+* ℂ} {R : Rep n (Ol l)} {q : ℕ} {ϑ : G → ℂˣ}
    (T : InT ι K P R (charPowerOrbit n q ϑ)) {g : G} (hg : g ∈ Ine P ⊓ Gal K) {i : ℕ} (hi : i < n) :
    (gen R g).val.charpoly.IsRoot (ι.symm ((ϑ g : ℂ) ^ q ^ i)) := by
  obtain ⟨χ, Y, hχ, hY⟩ := T
  obtain ⟨j, hj⟩ := (orb_mem hχ).2 i hi
  have c1 : ((Y * gen R g * Y⁻¹).val.map ι).charpoly.IsRoot (χ j g) := by
    rw [hY g hg, Matrix.charpoly_diagonal, Polynomial.isRoot_prod]
    exact ⟨j, Finset.mem_univ _, by simp⟩
  rw [show ((Y * gen R g * Y⁻¹).val.map ι) =
    (Y * gen R g * Y⁻¹).val.map (ι.toRingHom : Ql l →+* ℂ) from rfl, Matrix.charpoly_map,
    Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj, hj] at c1
  simp only [Units.val_pow_eq_pow_val] at c1
  rw [Polynomial.IsRoot, Polynomial.eval_map,
    show ((ϑ g : ℂ) ^ q ^ i) = ι.toRingHom (ι.symm ((ϑ g : ℂ) ^ q ^ i)) by simp,
    Polynomial.eval₂_at_apply] at c1
  exact (map_eq_zero_iff (ι.toRingHom : Ql l →+* ℂ) ι.injective).1 c1

lemma red_conj_diagonal_of_inertial_type {ι : Ql l ≃+* ℂ} {R : Rep n (Ol l)} {q e : ℕ} {ϑ : G → ℂˣ}
    (T : InT ι K P R (charPowerOrbit n q ϑ)) (hn : 1 ≤ n) (he : e.Prime) (hl : l ≠ e)
    (ho : orderOf (q : ZMod e) = n) {g : G} (hg : g ∈ Ine P ⊓ Gal K) (h1 : ϑ g ^ e = 1)
    (h2 : ϑ g ≠ 1) :
    ∃ (X : GL (Fin n) (kl l)) (ζ : kl l), IsPrimitiveRoot ζ e ∧
      (X * red R g * X⁻¹).val = Matrix.diagonal fun j => ζ ^ q ^ j.val := by
  have inj : Function.Injective (algebraMap (Ol l) (Ql l)) := Subtype.val_injective
  have cp : (R g).val.charpoly.map (algebraMap (Ol l) (Ql l)) = (gen R g).val.charpoly :=
    (Matrix.charpoly_map _ _).symm
  have cr : (R g).val.charpoly.map (IsLocalRing.residue (Ol l)) = (red R g).val.charpoly :=
    (Matrix.charpoly_map _ _).symm
  have h1' : (ι.symm (ϑ g : ℂ)) ^ e = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, h1]; simp
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := Ol l) (K := Ql l)
    (IsIntegral.of_pow he.pos (h1' ▸ isIntegral_one))
  have at1 : a ^ e = 1 := inj (by rw [map_pow, ha, h1', map_one])
  have rt : ∀ j : Fin n, (red R g).val.charpoly.IsRoot (IsLocalRing.residue _ a ^ q ^ j.val) :=
    fun j => by
    have h3 : (gen R g).val.charpoly.IsRoot (algebraMap (Ol l) (Ql l) (a ^ q ^ j.val)) := by
      rw [map_pow, ha, ← map_pow]; exact isRoot_charpoly_of_inertial_type T hg j.2
    rw [← cp, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_at_apply,
      map_eq_zero_iff _ inj] at h3
    rw [← map_pow, ← cr, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_at_apply, h3,
      map_zero]
  have := Fact.mk he
  have pr : IsPrimitiveRoot (IsLocalRing.residue _ a) e := by
    rw [IsPrimitiveRoot.iff_orderOf]
    refine orderOf_eq_prime (by rw [← map_pow, at1, map_one]) fun e' => ?_
    have g1 := mul_geom_sum a e
    have a1 : a - 1 ≠ 0 := fun z => h2 (by
      have : ι.symm (ϑ g : ℂ) = 1 := by rw [← ha, sub_eq_zero.1 z]; simp
      exact Units.ext (by simpa using congrArg ι this))
    rw [at1, sub_self, mul_eq_zero, or_iff_right a1] at g1
    have g2 := congrArg (IsLocalRing.residue (Ol l)) g1
    simp only [map_sum, map_pow, e', one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, map_zero] at g2
    exact hl ((Nat.prime_dvd_prime_iff_eq Fact.out he).1 ((CharP.cast_eq_zero_iff _ l e).1 g2))
  obtain ⟨Y, hY⟩ := LarsenPink.galois_exists_conj_diagonal_of_distinct_roots hn (red R g) _
    (fun i j e => Fin.ext (LarsenPink.gal_pow_inj pr ho i.2 j.2 e he.ne_zero)) rt
  exact ⟨Y, _, pr, hY⟩

end ha
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace PolarisedDeformation
namespace ha
variable {k : Type} [Field k] {N : ℕ}

lemma diag_line {d : Fin N → k} (hd : Function.Injective d) (V : Submodule k (Fin N → k))
    (hV : ∀ v ∈ V, Matrix.diagonal d *ᵥ v ∈ V) : ∀ (n : ℕ) (v : Fin N → k),
    (Finset.univ.filter fun j => v j ≠ 0).card ≤ n → v ∈ V → ∀ i, v i ≠ 0 → Pi.single i 1 ∈ V := by
  intro n
  induction n with
  | zero =>
    intro v hc _ i hi
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hc
    exact absurd hi (hc (Finset.mem_univ i))
  | succ n ih =>
    intro v hc hv i hi
    by_cases hj : ∃ j, j ≠ i ∧ v j ≠ 0
    · obtain ⟨j, ji, vj⟩ := hj
      let w := Matrix.diagonal d *ᵥ v - d j • v
      have hw : w ∈ V := V.sub_mem (hV v hv) (V.smul_mem _ hv)
      have we : ∀ a, w a = (d a - d j) * v a := fun a => by
        simp [w, Matrix.mulVec_diagonal, sub_mul]
      refine ih w ?_ hw i (by rw [we]; exact mul_ne_zero (sub_ne_zero.2 (hd.ne ji.symm)) hi)
      have sub : (Finset.univ.filter fun a => w a ≠ 0) ⊆
          (Finset.univ.filter fun a => v a ≠ 0).erase j := fun a ha => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at ha ⊢
        rw [we] at ha
        refine ⟨fun e => ha (by rw [e, sub_self, zero_mul]), fun e => ha (by rw [e, mul_zero])⟩
      have := Finset.card_le_card sub
      rw [Finset.card_erase_of_mem (by simpa using vj)] at this
      omega
    · push Not at hj
      obtain ⟨c, hc⟩ : ∃ c, v i = c := ⟨_, rfl⟩
      have : v = c • Pi.single i 1 := funext fun a => by
        by_cases e : a = i
        · subst e; simp [hc]
        · simp [e, hj a e]
      have h2 : Pi.single i 1 = c⁻¹ • v := by
        rw [this, smul_smul, inv_mul_cancel₀ (hc ▸ hi), one_smul]
      rw [h2]; exact V.smul_mem _ hv

lemma irr_of_diag_mono {H : Subgroup G} {ρ : Rep N k} {x g : G} (hx : x ∈ H) (hg : g ∈ H)
    {d : Fin N → k} (hd : Function.Injective d) (hρx : (ρ x).val = Matrix.diagonal d)
    {σ : Equiv.Perm (Fin N)} (hσ : LarsenPink.Mono (ρ g) σ) (tr : ∀ i j, ∃ a : ℕ, (σ ^ a) j = i) :
    Irr H ρ := by
  intro V hV
  by_cases h0 : V = ⊥
  · exact Or.inl h0
  right
  obtain ⟨v, hv, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h; push Not at h; exact v0 (funext h)
  have e1 := diag_line hd V (fun w hw => hρx ▸ hV x hx w hw) _ v le_rfl hv i hi
  have e2 : ∀ a : ℕ, Pi.single ((σ ^ a) i) (1 : k) ∈ V := fun a => by
    induction a with
    | zero => simpa using e1
    | succ a ih =>
      have := hV g hg _ ih
      rw [LarsenPink.gal_mono_vec hσ] at this
      have h3 := V.smul_mem ((ρ g).val (σ ((σ ^ a) i)) ((σ ^ a) i))⁻¹ this
      rwa [smul_smul, inv_mul_cancel₀ (LarsenPink.gal_mono_col hσ _), one_smul, ← Equiv.Perm.mul_apply,
        ← pow_succ'] at h3
  rw [eq_top_iff]
  intro w _
  rw [show w = ∑ j, w j • Pi.single j (1 : k) from by
    ext a; simp [Finset.sum_apply, Pi.single_apply]]
  refine V.sum_mem fun j _ => V.smul_mem _ ?_
  obtain ⟨a, ha⟩ := tr j i
  rw [← ha]; exact e2 a

lemma irr_conj {H : Subgroup G} {ρ : Rep N k} (Y : GL (Fin N) k)
    (h : Irr H fun g => Y * ρ g * Y⁻¹) : Irr H ρ := by
  intro V hV
  let f := Matrix.toLin' Y.val
  have fi : Function.Injective f := fun a b e => by
    have := congrArg (Matrix.toLin' (Y⁻¹).val) e
    simpa [f, Matrix.mulVec_mulVec] using this
  have st : ∀ g ∈ H, ∀ v ∈ V.map f, ((Y * ρ g * Y⁻¹ : GL (Fin N) k)).val *ᵥ v ∈ V.map f := by
    rintro g hg _ ⟨v, hv, rfl⟩
    refine ⟨(ρ g).val *ᵥ v, hV g hg v hv, ?_⟩
    simp [f, Matrix.mulVec_mulVec, mul_assoc]
  rcases h _ st with e | e
  · left; exact Submodule.map_injective_of_injective fi (by rw [e, Submodule.map_bot])
  · right
    rw [← Submodule.comap_map_eq_of_injective fi V, e, Submodule.comap_top]

lemma orbit {E q : ℕ} {M : GL (Fin N) k} {σ : Equiv.Perm (Fin N)} (hM : LarsenPink.Mono M σ)
    {d : Fin N → k} (hrel : M.val * Matrix.diagonal d = Matrix.diagonal (fun j => d j ^ q) * M.val)
    (hd : ∀ j, IsPrimitiveRoot (d j) E) (hq : orderOf (q : ZMod E) = N) (hE : E ≠ 0) :
    (∀ i j, ∃ a : ℕ, (σ ^ a) j = i) ∧ Function.Injective d := by
  have s1 : ∀ j, d j = d (σ j) ^ q := fun j => by
    have := congrFun (congrFun hrel (σ j)) j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at this
    exact mul_right_cancel₀ (LarsenPink.gal_mono_col hM j) (by rw [mul_comm, this])
  have s2 : ∀ (a : ℕ) j, d ((σ ^ a) j) ^ q ^ a = d j := fun a => by
    induction a with
    | zero => intro j; simp
    | succ a ih =>
      intro j
      rw [pow_succ' σ a, Equiv.Perm.mul_apply, pow_succ' q a, pow_mul, ← s1, ih]
  have s3 : ∀ j, Set.InjOn (fun a : ℕ => (σ ^ a) j) (Set.Iio N) := fun j a ha b hb e => by
    have e' : d ((σ ^ a) j) ^ q ^ a = d ((σ ^ a) j) ^ q ^ b := by
      rw [s2]; simp only at e; rw [e, s2]
    exact LarsenPink.gal_pow_inj (hd _) hq ha hb e' hE
  have s4 : ∀ i j, ∃ a < N, (σ ^ a) j = i := fun i j => by
    have c : ((Finset.range N).image fun a : ℕ => (σ ^ a) j).card = N := by
      rw [Finset.card_image_of_injOn (fun a ha b hb e =>
        s3 j (by simpa using ha) (by simpa using hb) e), Finset.card_range]
    have u := Finset.eq_univ_of_card _ (by rw [c, Fintype.card_fin])
    have : i ∈ (Finset.range N).image fun a : ℕ => (σ ^ a) j := by rw [u]; exact Finset.mem_univ _
    obtain ⟨a, ha, h⟩ := Finset.mem_image.1 this
    exact ⟨a, Finset.mem_range.1 ha, h⟩
  refine ⟨fun i j => (s4 i j).imp fun _ h => h.2, fun i j e => ?_⟩
  obtain ⟨a, ha, rfl⟩ := s4 i j
  have h1 := s2 a j
  rw [e] at h1
  have h2 := LarsenPink.gal_pow_inj (hd j) hq ha (Fin.pos j) (by rw [pow_zero, pow_one, h1]) hE
  subst h2; simp

lemma root_eq {n : ℕ} {A : GL (Fin n) k} {X Y : GL (Fin n) k} {c d : Fin n → k}
    (hX : (X * A * X⁻¹).val = Matrix.diagonal c) (hY : (Y * A * Y⁻¹).val = Matrix.diagonal d)
    (j : Fin n) : ∃ i, d j = c i := by
  have e : (Matrix.diagonal d).charpoly = (Matrix.diagonal c).charpoly := by
    rw [← hX, ← hY]
    simp only [Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj]
  have r : (Matrix.diagonal c).charpoly.IsRoot (d j) := by
    rw [← e, Matrix.charpoly_diagonal, Polynomial.isRoot_prod]
    exact ⟨j, Finset.mem_univ _, by simp⟩
  rw [Matrix.charpoly_diagonal, Polynomial.IsRoot, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff] at r
  obtain ⟨i, -, hi⟩ := r
  exact ⟨i, sub_eq_zero.1 (by simpa using hi)⟩

end ha
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace PolarisedDeformation
namespace ha
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {K : Fld} {P : Ideal Zb}

lemma mono_inv {N : ℕ} {k : Type} [Field k] {A B : GL (Fin N) k} {τ : Equiv.Perm (Fin N)}
    (hA : LarsenPink.Mono A 1) (hB : LarsenPink.Mono B τ) (e : A * B = 1) : τ = 1 := by
  have := LarsenPink.gal_mono_mul hA hB
  rw [e, one_mul] at this
  exact LarsenPink.gal_mono_uniq this LarsenPink.gal_mono_one

lemma diag_of_mono {N : ℕ} {k : Type} [Field k] {A : GL (Fin N) k} (h : LarsenPink.Mono A 1) :
    A.val = Matrix.diagonal fun i => A.val i i := by
  ext i j
  by_cases e : i = j
  · subst e; simp
  · rw [Matrix.diagonal_apply_ne _ e]; exact h i j e

lemma mdata (fd : FiniteDimensional ℚ K) {ι : Ql l ≃+* ℂ} {r : Rep m (Ol l)}
    (hr : IsHom (Gal K) r) {e : ℕ} (he : e.Prime) (hel : l ≠ e) (hem : m < e) (hm : 1 ≤ m)
    (hP : P.IsMaximal) {ϑ : G → ℂˣ} (T : Tm K P e ϑ) (hc : e.Coprime (GaloisComparison.qq K P))
    (ho : orderOf (GaloisComparison.qq K P : ZMod e) = m) (hI : InT ι K P r (charPowerOrbit m (GaloisComparison.qq K P) ϑ))
    {x : G} (hx : x ∈ Ine P ⊓ Gal K) (hxo : orderOf (ϑ x) = e) {φ : G} (hφ : IsFrob K P φ)
    {Y : GL (Fin m) (kl l)} (hY : ∀ g ∈ Gal K, ∃ τ, LarsenPink.Mono (Y * red r g * Y⁻¹) τ) :
    ∃ (d : Fin m → kl l) (σ : Equiv.Perm (Fin m)), (Y * red r x * Y⁻¹).val = Matrix.diagonal d ∧
      (∀ j, IsPrimitiveRoot (d j) e) ∧ LarsenPink.Mono (Y * red r φ * Y⁻¹) σ ∧
      (Y * red r φ * Y⁻¹) * (Y * red r x * Y⁻¹) =
        (Y * red r x * Y⁻¹) ^ GaloisComparison.qq K P * (Y * red r φ * Y⁻¹) := by
  set q := GaloisComparison.qq K P
  have h1 : ϑ x ^ e = 1 := by rw [← hxo]; exact pow_orderOf_eq_one _
  have h2 : ϑ x ≠ 1 := fun h => he.one_lt.ne' (by rw [← hxo, h, orderOf_one])
  obtain ⟨X, ζ, hζ, hX⟩ := red_conj_diagonal_of_inertial_type hI hm he hel ho hx h1 h2
  obtain ⟨τx, hτx⟩ := hY x hx.2
  have xe : (Y * red r x * Y⁻¹) ^ e = 1 := by
    have : (X * red r x * X⁻¹) ^ e = 1 := Units.ext (by
      rw [Units.val_pow_eq_pow_val, hX, Matrix.diagonal_pow, Units.val_one, ← Matrix.diagonal_one]
      congr 1; funext j; simp only [Pi.pow_apply]
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow])
    rw [conj_pow] at this ⊢
    have : red r x ^ e = 1 := by simpa using this
    rw [this]; simp
  have τ1 : τx = 1 := by
    have := LarsenPink.gal_mono_pow hτx e
    rw [xe] at this
    exact ImprimitiveImage.perm_eq_one _ (LarsenPink.gal_mono_uniq this LarsenPink.gal_mono_one)
      (LarsenPink.gal_fact_cop he hem)
  rw [τ1] at hτx
  set d := fun i => (Y * red r x * Y⁻¹).val i i
  have hd := diag_of_mono hτx
  obtain ⟨σ, hσ⟩ := hY φ hφ.1
  refine ⟨d, σ, hd, fun j => ?_, hσ, ?_⟩
  · obtain ⟨i, hi⟩ := root_eq hX hd j
    have hi' : d j = ζ ^ q ^ i.val := hi
    rw [hi']; exact hζ.pow_of_coprime _ (Nat.Coprime.pow_left _ hc.symm)
  have := nf K
  obtain ⟨hc', ht⟩ := frob_rel fd hP T hc hφ hx
  have hp := red_eq_pow_of_inertial_type hI hc' hx ht
  have rel : red r φ * red r x = red r x ^ q * red r φ := by
    rw [← hp, hr.red _ (mul_mem hφ.1 hx.2) _ (inv_mem hφ.1), hr.red _ hφ.1 _ hx.2,
      hr.red.inv hφ.1]
    group
  rw [conj_pow]
  calc Y * red r φ * Y⁻¹ * (Y * red r x * Y⁻¹) = Y * (red r φ * red r x) * Y⁻¹ := by group
    _ = Y * red r x ^ q * Y⁻¹ * (Y * red r φ * Y⁻¹) := by rw [rel]; group

lemma rel_mat {N q : ℕ} {k : Type} [Field k] {M D : GL (Fin N) k} {d : Fin N → k}
    (hd : D.val = Matrix.diagonal d) (h : M * D = D ^ q * M) :
    M.val * Matrix.diagonal d = Matrix.diagonal (fun j => d j ^ q) * M.val := by
  have := congrArg Units.val h
  rw [Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, hd, Matrix.diagonal_pow] at this
  exact this

lemma finite_prime_to_ell_image_of_monomial (fd : FiniteDimensional ℚ K) {r : Rep m (Ol l)} (hr : IsRep (Gal K) r) (ml : m < l)
    {Y : GL (Fin m) (kl l)} (hY : ∀ g ∈ Gal K, ∃ τ, LarsenPink.Mono (Y * red r g * Y⁻¹) τ) :
    ∃ U : Subgroup (GL (Fin m) (kl l)), Finite U ∧ ¬ l ∣ Nat.card U ∧ ∀ g ∈ Gal K, red r g ∈ U := by
  let f : Gal K →* GL (Fin m) (kl l) :=
    MonoidHom.mk' (fun g => red r g) fun a b => hr.1.red _ a.2 _ b.2
  have e : (f.range : Set _) = red r '' Gal K := by ext x; simp [f]
  have fin : Finite f.range := (e ▸ TensorProductLifting.fin_img fd hr).to_subtype
  refine ⟨f.range, fin, fun hd => ?_, fun g hg => ⟨⟨g, hg⟩, rfl⟩⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := f.range) l hd
  obtain ⟨g, hg⟩ := u.2
  have hA : orderOf (red r g) = l := (congrArg orderOf hg).trans ((Subgroup.orderOf_coe u).trans hu)
  have Al : red r g ^ l = 1 := by have := pow_orderOf_eq_one (red r g); rwa [hA] at this
  obtain ⟨τ, hτ⟩ := hY g g.2
  have c1 : (Y * red r g * Y⁻¹) ^ l = 1 := by rw [conj_pow, Al]; group
  have τ1 : τ = 1 := by
    have := LarsenPink.gal_mono_pow hτ l
    rw [c1] at this
    exact ImprimitiveImage.perm_eq_one _ (LarsenPink.gal_mono_uniq this LarsenPink.gal_mono_one)
      (LarsenPink.gal_fact_cop Fact.out ml)
  rw [τ1] at hτ
  have hd := diag_of_mono hτ
  have one : Y * red r g * Y⁻¹ = 1 := by
    apply Units.ext
    rw [hd, Units.val_one, ← Matrix.diagonal_one]
    congr 1; funext i
    have h2 : ((Y * red r g * Y⁻¹) ^ l).val i i = (1 : GL (Fin m) (kl l)).val i i := by rw [c1]
    rw [Units.val_pow_eq_pow_val, hd, Matrix.diagonal_pow, Matrix.diagonal_apply_eq,
      Units.val_one, Matrix.one_apply_eq] at h2
    have h2' : (Y * red r g * Y⁻¹).val i i ^ l = 1 := h2
    have h3 : ((Y * red r g * Y⁻¹).val i i - 1) ^ l = 0 := by rw [sub_pow_char, h2', one_pow, sub_self]
    exact sub_eq_zero.1 (pow_eq_zero_iff (Fact.out : l.Prime).ne_zero |>.1 h3)
  have : red r g = 1 := by
    have := congrArg (fun M => Y⁻¹ * M * Y) one
    simpa [mul_assoc] using this
  rw [this, orderOf_one] at hA
  exact (Fact.out : l.Prime).one_lt.ne hA

lemma exists_inertia_inv_mul_mem_gal_cyc (hC : CycTot) (hun : UnramIn l K) {φ : G} (hφ : φ ∈ Gal K) :
    ∃ Q h, Q.IsMaximal ∧ (l : Zb) ∈ Q ∧ h ∈ Ine Q ∧ h ∈ Gal K ∧
      h⁻¹ * φ ∈ (Gal K ⊓ Gal (cyc l) : Subgroup G) := by
  obtain ⟨Q, hQ, hlQ⟩ := AutomorphyLiftingStatement.exists_over (Fact.out : l.Prime)
  obtain ⟨h, hh, hc⟩ := hC l Fact.out Q hQ hlQ φ
  have hK : h ∈ Gal K := hun Q hQ hlQ hh
  exact ⟨Q, h, hQ, hlQ, hh, hK, Subgroup.mem_inf.2 ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ hK) hφ, hc⟩⟩

lemma x_cyc (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) {x : G} (hx : x ∈ Ine P) : x ∈ Gal (cyc l) := by
  have := hP
  obtain ⟨p, hp, hpP⟩ := exists_prime_under P
  exact unram_cyc hp Fact.out (fun e => hl (by rw [← e]; exact hpP)) P hP hpP hx

end ha
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace PolarisedDeformation
namespace ha
variable {k : Type} [Field k] {m m' : ℕ}

def ee (m m' : ℕ) : Fin m × Fin m' ≃ Fin (m * m') := finProdFinEquiv

lemma kroneckerGLUnequalRank_val (A : GL (Fin m) k) (B : GL (Fin m') k) (i j : Fin (m * m')) :
    (TameTaylorWilesSystems.kroneckerGLUnequalRank A B).val i j = A.val ((ee m m').symm i).1 ((ee m m').symm j).1 *
      B.val ((ee m m').symm i).2 ((ee m m').symm j).2 := rfl

lemma kroneckerGLUnequalRank_mul (A A' : GL (Fin m) k) (B B' : GL (Fin m') k) :
    TameTaylorWilesSystems.kroneckerGLUnequalRank (A * A') (B * B') = TameTaylorWilesSystems.kroneckerGLUnequalRank A B * TameTaylorWilesSystems.kroneckerGLUnequalRank A' B' := by
  have : Matrix.GeneralLinearGroup.kronecker (A * A') (B * B') =
      Matrix.GeneralLinearGroup.kronecker A B * Matrix.GeneralLinearGroup.kronecker A' B' :=
    Units.ext (by simp [Matrix.GeneralLinearGroup.kronecker, Matrix.mul_kronecker_mul])
  simp only [TameTaylorWilesSystems.kroneckerGLUnequalRank, this, map_mul]

lemma kroneckerGLUnequalRank_one : TameTaylorWilesSystems.kroneckerGLUnequalRank (1 : GL (Fin m) k) (1 : GL (Fin m') k) = 1 := by
  have : Matrix.GeneralLinearGroup.kronecker (1 : GL (Fin m) k) (1 : GL (Fin m') k) = 1 :=
    Units.ext (by simp [Matrix.GeneralLinearGroup.kronecker, Matrix.one_kronecker_one])
  simp only [TameTaylorWilesSystems.kroneckerGLUnequalRank, this, map_one]

lemma kroneckerGLUnequalRank_inv (A : GL (Fin m) k) (B : GL (Fin m') k) : TameTaylorWilesSystems.kroneckerGLUnequalRank A⁻¹ B⁻¹ = (TameTaylorWilesSystems.kroneckerGLUnequalRank A B)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← kroneckerGLUnequalRank_mul, inv_mul_cancel, inv_mul_cancel, kroneckerGLUnequalRank_one])

lemma kroneckerGLUnequalRank_conj (Y A : GL (Fin m) k) (Y' B : GL (Fin m') k) :
    TameTaylorWilesSystems.kroneckerGLUnequalRank Y Y' * TameTaylorWilesSystems.kroneckerGLUnequalRank A B * (TameTaylorWilesSystems.kroneckerGLUnequalRank Y Y')⁻¹ = TameTaylorWilesSystems.kroneckerGLUnequalRank (Y * A * Y⁻¹) (Y' * B * Y'⁻¹) := by
  rw [← kroneckerGLUnequalRank_inv, ← kroneckerGLUnequalRank_mul, ← kroneckerGLUnequalRank_mul]

lemma kroneckerGLUnequalRank_pow (A : GL (Fin m) k) (B : GL (Fin m') k) (n : ℕ) :
    TameTaylorWilesSystems.kroneckerGLUnequalRank (A ^ n) (B ^ n) = TameTaylorWilesSystems.kroneckerGLUnequalRank A B ^ n := by
  induction n with
  | zero => simpa using kroneckerGLUnequalRank_one
  | succ n ih => rw [pow_succ, pow_succ, pow_succ, kroneckerGLUnequalRank_mul, ih]

def ps (σ : Equiv.Perm (Fin m)) (σ' : Equiv.Perm (Fin m')) : Equiv.Perm (Fin (m * m')) :=
  (ee m m').symm.trans ((σ.prodCongr σ').trans (ee m m'))

lemma monomial_kroneckerGLUnequalRank {A : GL (Fin m) k} {B : GL (Fin m') k} {σ σ'} (hA : LarsenPink.Mono A σ)
    (hB : LarsenPink.Mono B σ') : LarsenPink.Mono (TameTaylorWilesSystems.kroneckerGLUnequalRank A B) (ps σ σ') := fun i j e => by
  rw [kroneckerGLUnequalRank_val]
  by_cases h1 : ((ee m m').symm i).1 = σ ((ee m m').symm j).1
  · have h2 : ((ee m m').symm i).2 ≠ σ' ((ee m m').symm j).2 := fun h2 => e
      ((ee m m').symm.injective (by
        rw [ps, Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
        exact Prod.ext h1 h2))
    rw [hB _ _ h2, mul_zero]
  · rw [hA _ _ h1, zero_mul]

lemma kroneckerGLUnequalRank_diagonal {A : GL (Fin m) k} {B : GL (Fin m') k} {c : Fin m → k} {c' : Fin m' → k}
    (hA : A.val = Matrix.diagonal c) (hB : B.val = Matrix.diagonal c') :
    (TameTaylorWilesSystems.kroneckerGLUnequalRank A B).val = Matrix.diagonal fun i => c ((ee m m').symm i).1 * c' ((ee m m').symm i).2 := by
  ext i j
  rw [kroneckerGLUnequalRank_val, hA, hB]
  by_cases e : i = j
  · subst e; simp
  · rw [Matrix.diagonal_apply_ne _ e]
    have : (ee m m').symm i ≠ (ee m m').symm j := fun h => e ((ee m m').symm.injective h)
    by_cases h1 : ((ee m m').symm i).1 = ((ee m m').symm j).1
    · have h2 : ((ee m m').symm i).2 ≠ ((ee m m').symm j).2 := fun h2 => this (Prod.ext h1 h2)
      rw [Matrix.diagonal_apply_ne _ h2, mul_zero]
    · rw [Matrix.diagonal_apply_ne _ h1, zero_mul]

lemma red_tensor_eq_kroneckerGLUnequalRank {l : ℕ} [Fact l.Prime] (r : Rep m (Ol l)) (r' : Rep m' (Ol l)) (g : G) :
    red (tn r r') g = TameTaylorWilesSystems.kroneckerGLUnequalRank (red r g) (red r' g) := by
  ext i j
  simp only [red, tn, TameTaylorWilesSystems.kroneckerGLUnequalRank]
  change IsLocalRing.residue (Ol l) ((Matrix.kronecker (r g).val (r' g).val) _ _) =
    (Matrix.kronecker (Matrix.GeneralLinearGroup.map (IsLocalRing.residue (Ol l)) (r g)).val
      (Matrix.GeneralLinearGroup.map (IsLocalRing.residue (Ol l)) (r' g)).val) _ _
  simp [Matrix.kronecker_apply]

end ha
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace PolarisedDeformation
namespace ha
variable {k : Type} [Field k]

lemma prim_mul {c c' : k} {e e' : ℕ} (hc : IsPrimitiveRoot c e) (hc' : IsPrimitiveRoot c' e')
    (co : e.Coprime e') : IsPrimitiveRoot (c * c') (e * e') := by
  rw [IsPrimitiveRoot.iff_orderOf] at hc hc' ⊢
  rw [(Commute.all c c').orderOf_mul_eq_mul_orderOf_of_coprime (by rwa [hc, hc']), hc, hc']

lemma ord_mul {q e e' m m' : ℕ} (co : e.Coprime e') (ho : orderOf (q : ZMod e) = m)
    (ho' : orderOf (q : ZMod e') = m') (cm : m.Coprime m') : orderOf (q : ZMod (e * e')) = m * m' := by
  have := orderOf_injective (ZMod.chineseRemainder co).toMonoidHom
    (ZMod.chineseRemainder co).injective (q : ZMod (e * e'))
  rw [← this]
  have e1 : (ZMod.chineseRemainder co).toMonoidHom (q : ZMod (e * e')) = ((q : ZMod e), (q : ZMod e')) := by
    change (ZMod.chineseRemainder co) (q : ZMod (e * e')) = _
    rw [map_natCast]; rfl
  rw [e1, Prod.orderOf, ho, ho', cm.lcm_eq_mul]

lemma not_center {N : ℕ} {X g : GL (Fin N) k} {c : Fin N → k}
    (hX : (X * g * X⁻¹).val = Matrix.diagonal c) {i j : Fin N} (hc : c i ≠ c j) :
    g ∉ Subgroup.center (GL (Fin N) k) := fun hz => by
  have e : X * g * X⁻¹ = g := by
    rw [Subgroup.mem_center_iff.1 hz X]; group
  obtain ⟨a, ha⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1 hz
  rw [e, ← ha] at hX
  have h1 := congrFun (congrFun hX i) i
  have h2 := congrFun (congrFun hX j) j
  simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq] at h1 h2
  exact hc (h1.symm.trans h2)

lemma irr_reindex {N N' : ℕ} {H : Subgroup G} {ρ : Rep N k} {ρ' : Rep N' k} (s : Fin N ≃ Fin N')
    (hs : ∀ g i j, (ρ g).val i j = (ρ' g).val (s i) (s j)) (h : Irr H ρ') : Irr H ρ := by
  intro V hV
  let f := LinearEquiv.funCongrLeft k k s.symm
  have key : ∀ g (v : Fin N → k), (ρ' g).val *ᵥ f v = f ((ρ g).val *ᵥ v) := fun g v => by
    ext i'
    simp only [f, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Matrix.mulVec,
      dotProduct]
    rw [← Equiv.sum_comp s]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hs, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  have st : ∀ g ∈ H, ∀ w ∈ V.map (f : (Fin N → k) →ₗ[k] (Fin N' → k)),
      (ρ' g).val *ᵥ w ∈ V.map (f : (Fin N → k) →ₗ[k] (Fin N' → k)) := by
    rintro g hg _ ⟨v, hv, rfl⟩
    exact ⟨_, hV g hg v hv, (key g v).symm⟩
  rcases h _ st with e | e
  · left
    exact Submodule.map_injective_of_injective f.injective (by rw [e, Submodule.map_bot])
  · right
    rw [← Submodule.comap_map_eq_of_injective f.injective V, e, Submodule.comap_top]

lemma irr_swap {m m' : ℕ} {H : Subgroup G} {A : Rep m k} {B : Rep m' k}
    (h : Irr H fun g => TameTaylorWilesSystems.kroneckerGLUnequalRank (B g) (A g)) : Irr H fun g => TameTaylorWilesSystems.kroneckerGLUnequalRank (A g) (B g) :=
  irr_reindex ((ee m m').symm.trans ((Equiv.prodComm _ _).trans (ee m' m))) (fun g i j => by
    simp only [kroneckerGLUnequalRank_val, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodComm_apply,
      Prod.fst_swap, Prod.snd_swap]
    ring) h

end ha
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace PolarisedDeformation
namespace ha
variable {k : Type} [Field k] {n c : ℕ}

def blk (j : Fin c) (v : Fin (n * c) → k) : Fin (n * c) → k :=
  fun x => if ((ee n c).symm x).2 = j then v x else 0
def emb (j : Fin c) (u : Fin n → k) : Fin (n * c) → k :=
  fun x => if ((ee n c).symm x).2 = j then u ((ee n c).symm x).1 else 0

def embL (j : Fin c) : (Fin n → k) →ₗ[k] (Fin (n * c) → k) where
  toFun := emb j
  map_add' u u' := funext fun x => by
    simp only [emb, Pi.add_apply]; split_ifs <;> simp
  map_smul' a u := funext fun x => by
    simp only [emb, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

lemma sum_blk (v : Fin (n * c) → k) : v = ∑ j, blk j v := funext fun x => by
  rw [Finset.sum_apply]; simp [blk]

lemma blk_emb (j : Fin c) (v : Fin (n * c) → k) : blk j v = emb j (fun a => v (ee n c (a, j))) :=
  funext fun x => by
    unfold blk emb
    split_ifs with h
    · congr 1; rw [← h, Prod.mk.eta, Equiv.apply_symm_apply]
    · rfl

lemma kroneckerGLUnequalRank_mulVec (A : GL (Fin n) k) (B : GL (Fin c) k) (v : Fin (n * c) → k) (x : Fin (n * c)) :
    ((TameTaylorWilesSystems.kroneckerGLUnequalRank A B).val *ᵥ v) x = ∑ a, ∑ b, A.val ((ee n c).symm x).1 a *
      (B.val ((ee n c).symm x).2 b * v (ee n c (a, b))) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp (ee n c), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [kroneckerGLUnequalRank_val, Equiv.symm_apply_apply]; ring

lemma mv_emb {A : GL (Fin n) k} {B : GL (Fin c) k} {i j : Fin c}
    (hB : ∀ i', i' ≠ i → B.val i' j = 0) (u : Fin n → k) :
    (TameTaylorWilesSystems.kroneckerGLUnequalRank A B).val *ᵥ emb j u = B.val i j • emb i (A.val *ᵥ u) := funext fun x => by
  rw [kroneckerGLUnequalRank_mulVec]
  have inner : ∀ a, ∑ b, B.val ((ee n c).symm x).2 b * emb j u (ee n c (a, b)) =
      B.val ((ee n c).symm x).2 j * u a := fun a => by
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [emb, Equiv.symm_apply_apply, hb]) (by simp)]
    simp [emb, Equiv.symm_apply_apply]
  simp only [← Finset.mul_sum, inner]
  simp only [Pi.smul_apply, smul_eq_mul, emb]
  split_ifs with h
  · rw [h, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  · rw [hB _ h]; simp

lemma mv_sep {A : GL (Fin n) k} {B : GL (Fin c) k} (hA : A = 1)
    (hB : ∀ a b, a ≠ b → B.val a b = 0) (v : Fin (n * c) → k) (x : Fin (n * c)) :
    ((TameTaylorWilesSystems.kroneckerGLUnequalRank A B).val *ᵥ v) x = B.val ((ee n c).symm x).2 ((ee n c).symm x).2 * v x := by
  rw [kroneckerGLUnequalRank_mulVec, hA]
  rw [Finset.sum_eq_single ((ee n c).symm x).1 (fun a _ h => by
    rw [Units.val_one, Matrix.one_apply_ne (Ne.symm h)]; simp) (by simp)]
  rw [Finset.sum_eq_single ((ee n c).symm x).2 (fun b _ h => by rw [hB _ _ (Ne.symm h)]; simp)
    (by simp)]
  rw [Units.val_one, Matrix.one_apply_eq, one_mul, Prod.mk.eta, Equiv.apply_symm_apply]

lemma col_ne {B : GL (Fin c) k} {i j : Fin c} (hB : ∀ i', i' ≠ i → B.val i' j = 0) :
    B.val i j ≠ 0 := fun h0 =>
  (Matrix.isUnits_det_units B).ne_zero (Matrix.det_eq_zero_of_column_eq_zero j fun i' => by
    by_cases e : i' = i
    · rw [e, h0]
    · exact hB i' e)

end ha
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace PolarisedDeformation
namespace ha
variable {k : Type} [Field k] {n c : ℕ}

theorem irr_ind {H H₁ : Subgroup G} {ρ : Rep n k} {W : Rep c k} (hW : Irr H W)
    (hcol : ∀ g ∈ H, ∀ j, ∃ i, ∀ i', i' ≠ i → (W g).val i' j = 0) (h1 : H₁ ≤ H)
    (hd : ∀ h ∈ H₁, ∀ i j, i ≠ j → (W h).val i j = 0) (hρ : Irr H₁ ρ)
    (hsep : ∀ i j, i ≠ j → ∃ h ∈ H, ρ h = 1 ∧ (∀ a b, a ≠ b → (W h).val a b = 0) ∧
      (W h).val i i ≠ (W h).val j j) :
    Irr H fun g => TameTaylorWilesSystems.kroneckerGLUnequalRank (ρ g) (W g) := by
  intro V hV
  have hV' : ∀ g ∈ H, ∀ v ∈ V, (TameTaylorWilesSystems.kroneckerGLUnequalRank (ρ g) (W g)).val *ᵥ v ∈ V := hV
  have s1 : ∀ (N : ℕ) (v : Fin (n * c) → k), (Finset.univ.filter fun j => blk j v ≠ 0).card ≤ N →
      v ∈ V → ∀ j, blk j v ∈ V := by
    intro N
    induction N with
    | zero =>
      intro v hc _ j
      rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hc
      have := hc (Finset.mem_univ j); push Not at this; rw [this]; exact V.zero_mem
    | succ N ih =>
      intro v hc hv j
      by_cases hj : blk j v = 0
      · rw [hj]; exact V.zero_mem
      by_cases ex : ∃ j', j' ≠ j ∧ blk j' v ≠ 0
      · obtain ⟨j', jj, hj'⟩ := ex
        obtain ⟨h, hH, hρ1, hdg, hne⟩ := hsep j j' (Ne.symm jj)
        set a := fun b => (W h).val b b
        let w := (TameTaylorWilesSystems.kroneckerGLUnequalRank (ρ h) (W h)).val *ᵥ v - a j' • v
        have hw : w ∈ V := V.sub_mem (hV' h hH v hv) (V.smul_mem _ hv)
        have bw : ∀ b, blk b w = (a b - a j') • blk b v := fun b => funext fun x => by
          simp only [blk, w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mv_sep hρ1 hdg]
          split_ifs with e
          · rw [e]; ring
          · simp
        have sub : (Finset.univ.filter fun b => blk b w ≠ 0) ⊆
            (Finset.univ.filter fun b => blk b v ≠ 0).erase j' := fun b hb => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hb ⊢
          rw [bw] at hb
          exact ⟨fun e => hb (by rw [e, sub_self, zero_smul]), fun e => hb (by rw [e, smul_zero])⟩
        have := Finset.card_le_card sub
        rw [Finset.card_erase_of_mem (by simpa using hj')] at this
        have h2 := ih w (by omega) hw j
        rw [bw] at h2
        have h3 := V.smul_mem (a j - a j')⁻¹ h2
        rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne), one_smul] at h3
      · push Not at ex
        have : blk j v = v := by
          conv_rhs => rw [sum_blk v]
          rw [Finset.sum_eq_single j (fun b _ hb => ex b hb) (by simp)]
        rw [this]; exact hv
  have s1' : ∀ v ∈ V, ∀ j, blk j v ∈ V := fun v hv => s1 _ v le_rfl hv
  let S : Fin c → Submodule k (Fin n → k) := fun j => V.comap (embL j)
  have cne : ∀ g ∈ H, ∀ j, ∃ i, (∀ i', i' ≠ i → (W g).val i' j = 0) ∧ (W g).val i j ≠ 0 :=
    fun g hg j => by
      obtain ⟨i, hi⟩ := hcol g hg j
      exact ⟨i, hi, col_ne hi⟩
  have mv : ∀ g ∈ H, ∀ j u, ∃ i, (W g).val i j ≠ 0 ∧ (TameTaylorWilesSystems.kroneckerGLUnequalRank (ρ g) (W g)).val *ᵥ emb j u =
      (W g).val i j • emb i ((ρ g).val *ᵥ u) := fun g hg j u => by
    obtain ⟨i, hi, hn⟩ := cne g hg j
    exact ⟨i, hn, mv_emb hi u⟩
  have s2 : ∀ j, S j = ⊥ ∨ S j = ⊤ := fun j => hρ (S j) fun h hh u hu => by
    have hu' : emb j u ∈ V := hu
    show emb j ((ρ h).val *ᵥ u) ∈ V
    obtain ⟨i, hn, e⟩ := mv h (h1 hh) j u
    obtain rfl : i = j := by by_contra hij; exact hn (hd h hh i j hij)
    have := V.smul_mem ((W h).val i i)⁻¹ (hV' h (h1 hh) _ hu')
    rwa [e, smul_smul, inv_mul_cancel₀ hn, one_smul] at this
  have tr : ∀ g ∈ H, ∀ j, S j = ⊤ → ∀ i, (W g).val i j ≠ 0 → S i = ⊤ := fun g hg j hj i hi => by
    obtain ⟨i₀, hi₀, hn⟩ := cne g hg j
    obtain rfl : i = i₀ := by by_contra e; exact hi (hi₀ i e)
    rw [eq_top_iff]; intro u _
    show emb i u ∈ V
    have hu : ((ρ g)⁻¹.val *ᵥ u) ∈ S j := by rw [hj]; trivial
    have hu' : emb j ((ρ g)⁻¹.val *ᵥ u) ∈ V := hu
    have := V.smul_mem ((W g).val i j)⁻¹ (hV' g hg _ hu')
    rwa [mv_emb hi₀, smul_smul, inv_mul_cancel₀ hn, one_smul, Matrix.mulVec_mulVec, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, Matrix.one_mulVec] at this
  let U : Submodule k (Fin c → k) :=
    { carrier := {w | ∀ j, S j ≠ ⊤ → w j = 0}
      add_mem' := fun {a b} ha hb j hj => by simp [ha j hj, hb j hj]
      zero_mem' := fun j _ => rfl
      smul_mem' := fun a w hw j hj => by simp [hw j hj] }
  have hU : ∀ g ∈ H, ∀ w ∈ U, (W g).val *ᵥ w ∈ U := fun g hg w hw i' hi' => by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : S j = ⊤
    · by_cases e : (W g).val i' j = 0
      · rw [e, zero_mul]
      · exact absurd (tr g hg j hj i' e) hi'
    · rw [hw j hj, mul_zero]
  rcases hW U hU with e | e
  · left
    have none : ∀ j, S j = ⊥ := fun j => (s2 j).resolve_right fun hj => by
      have : Pi.single j (1 : k) ∈ U := fun j' hj' => by
        by_cases jj : j' = j
        · subst jj; exact absurd hj hj'
        · simp [jj]
      rw [e, Submodule.mem_bot] at this
      simpa using congrFun this j
    rw [eq_bot_iff]; intro v hv
    rw [Submodule.mem_bot, sum_blk v]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hb := s1' v hv j
    rw [blk_emb] at hb ⊢
    have : (fun a => v (ee n c (a, j))) ∈ S j := hb
    rw [none j, Submodule.mem_bot] at this
    rw [this]; funext x; simp [emb]
  · right
    have all : ∀ j, S j = ⊤ := fun j => by
      by_contra hj
      have : Pi.single j (1 : k) ∈ U := by rw [e]; trivial
      simpa using this j hj
    rw [eq_top_iff]; intro v _
    rw [sum_blk v]
    refine V.sum_mem fun j _ => ?_
    rw [blk_emb]
    have : (fun a => v (ee n c (a, j))) ∈ S j := by rw [all j]; trivial
    exact this

end ha
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace PolarisedDeformation
namespace ha
variable {l : ℕ} [Fact l.Prime]

lemma irr_of_sub {m : ℕ} {A : Type} [Field A] {H H' : Subgroup G} {r : Rep m A}
    (h : r '' (H : Set G) ⊆ r '' (H' : Set G)) (hi : Irr H r) : Irr H' r := fun V hV =>
  hi V fun g hg v hv => by
    obtain ⟨g', hg', e⟩ := h ⟨g, hg, rfl⟩
    rw [← e]; exact hV g' hg' v hv
end ha

theorem H.imUp : H.ImUp := by
  intro l n _ K R hK hR
  have fK : FiniteDimensional ℚ K := hK.1.fd
  obtain ⟨N, hN, hNk⟩ := exists_ker' fK hR
  have := fd_cyc (n := l) (Fact.out : l.Prime).pos
  have f1 : FiniteDimensional ℚ ↥(N ⊔ cyc l) := IntermediateField.finiteDimensional_sup _ _
  obtain ⟨X, fX, le, nml, -⟩ := exists_normal' f1
  have sub : ∀ g ∈ Gal X, g ∈ Gal K ∧ red R g = 1 := fun g hg =>
    (hNk g).1 (Gal_anti (le_sup_left.trans le) hg)
  refine ⟨X, fX, ⟨bot_le, fun g _ h hh => nml g h hh⟩,
    fun x hx => mem_of_fixed fun g hg => mem_Gal.1 (sub g hg).1 x hx,
    fun g hg => (sub g hg).2, le_sup_right.trans le, fun X' K' hX hKK hd => ?_⟩
  have e : red R '' (Gal K' ⊓ Gal (cyc l) : Subgroup G) =
      red R '' (Gal K ⊓ Gal (cyc l) : Subgroup G) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨g, hg, rfl⟩
      exact ⟨g, Subgroup.mem_inf.2 ⟨Gal_anti hKK (Subgroup.mem_inf.1 hg).1,
        (Subgroup.mem_inf.1 hg).2⟩, rfl⟩
    · rintro _ ⟨g, hg, rfl⟩
      obtain ⟨hg1, hg2⟩ := Subgroup.mem_inf.1 hg
      obtain ⟨h, hh, hx⟩ := hd g hg1
      have hx' := sub _ (Gal_anti hX hx)
      have hc : h⁻¹ * g ∈ Gal (cyc l) := Gal_anti (le_sup_right.trans le) (Gal_anti hX hx)
      refine ⟨h, Subgroup.mem_inf.2 ⟨hh, ?_⟩, ?_⟩
      · have := mul_mem hg2 (inv_mem hc)
        simpa [mul_assoc] using this
      · have hK' : h ∈ Gal K := Gal_anti hKK hh
        rw [← mul_one (red R h), ← hx'.2, ← hR.1.red _ hK' _ hx'.1]
        simp
  refine ⟨e, ?_, ha.irr_of_sub e.ge⟩
  rintro (b | ⟨U, a, b, c⟩)
  · exact Or.inl (e ▸ b)
  · exact Or.inr ⟨U, a, b, fun g hg => c g (Gal_anti hKK hg)⟩

end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
namespace da
def Nsp (K K' : Fld) (P : Ideal Zb) : Prop := ∀ g ∈ Gal K, ∃ h ∈ loc K P, g⁻¹ * h ∈ Gal K'
def SupercuspidalAtNonSplitPlace {K' : Fld} [NumberField K'] {n : ℕ} (K : Fld) (A : Cusp K' (Fin n)) (χ : Cusp K' (Fin 1)) (t : G → ℂ)
    (P : Ideal Zb) : Prop := Nsp K K' P ∧ IsSupercuspidalAt₂ A P ∧ IsUnlinkedPrincipalSeries χ P {t} ∧ ∃ X, IsPotentiallyPrincipalSeries A P X ∧ ∀ g ∈ loc K P, g ∉ Gal K' →
  ∃ ξ ∈ X, ∀ ξ' ∈ X, ∃ h ∈ Ine P ⊓ Gal K', ξ h * t (g⁻¹ * h * g) ≠ ξ' h * t h
def AiT : Prop := ∀ (n c : ℕ) (K K' : Fld) [NumberField K] [NumberField K'] (σ : Fin c → G) (A₀ : Cusp K (Fin n))
  (A : Cusp K' (Fin n)) (χ : Cusp K' (Fin 1)), Fd K → FieldTower₃ K K' → (∀ g ∈ Gal K, ∀ h ∈ Gal K', g * h * g⁻¹ ∈ Gal K') →
  (∀ j, σ j ∈ Gal K) → (∀ g ∈ Gal K, ∃! j, (σ j)⁻¹ * g ∈ Gal K') → A₀.Unitary → A.Unitary → χ.Unitary → IsWeakBaseChangeOf A₀ A →
  (∃ P t, SupercuspidalAtNonSplitPlace K A χ t P) →
  ∃ B : Cusp K (Fin (n * c)), B.Unitary ∧ (IsUnitaryConjSelfDual A → IsUnitaryConjSelfDual χ → IsUnitaryConjSelfDual B) ∧
    (∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (e' : ℤ) (θ : G → (Ol l)ˣ) (W : Rep c (Ol l)), IsAttachedIntegerExponent χ ι e' (c1 θ) →
      TensorProductLifting.IsInd K K' σ θ W → IsRep (Gal K) W → (∀ π : Cusp K (Fin c), IsAttachedIntegerExponent π ι e' W → IsWeakTensorProduct₃ A₀ π B) ∧
      ∀ e ρ, IsAttachedIntegerExponent A₀ ι e ρ → IsAttachedIntegerExponent B ι (e + e') (tn ρ W)) ∧
    (∀ φ : Qb →+* ℂ, B.inf (rsC K φ) = ∑ j, multisetSumset (A₀.inf (rsC K φ)) (χ.inf (rsC K' (φ.comp (σ j : Qb →+* Qb))))) ∧
    (∀ P : Ideal Zb, P.IsMaximal →
      (Ine P ⊓ Gal K ≤ Gal K' → (∀ g ∈ Gal K, Sph A (g • P) ∧ Sph χ (g • P)) → Sph B P) ∧
      (loc K P ≤ Gal K' → ∀ s (β : Fin s → ℕ), HasParahoricFixedVector A₀ P β → (∀ g ∈ Gal K, Sph χ (g • P)) →
        HasParahoricFixedVector B P fun j => c * β j) ∧ (∀ t, SupercuspidalAtNonSplitPlace K A χ t P → IsSupercuspidalAt₂ B P) ∧
      (Sph B P → Sph A₀ P → Ine P ⊓ Gal K ≤ Gal K' ∧ ∀ g ∈ Gal K, Sph χ (g • P))) ∧
    ∃ (h : K ≤ K') (hB : 0 < n * c) (B' : AutomorphicTensorProduct.Isob K'), AutomorphicTensorProduct.Unit B' ∧ AutomorphicTensorProduct.WBC h {AutomorphicTensorProduct.cf B hB} B' ∧
      ∀ (P : Ideal Zb) t Y, IsHom (Gal K') t → (Nsp K K' P ∧ IsUnlinkedPrincipalSeries χ P {fun g => ((t g : ℂˣ) : ℂ)} ∨
        ∀ g ∈ Gal K, IsUnlinkedPrincipalSeries χ (g • P) {fun g => ((t g : ℂˣ) : ℂ)}) → IsUnlinkedPrincipalSeries A P Y →
        IsUnlinkedPrincipalSeriesIsobaric B' P (∑ j, Y.map fun ξ g => ξ g * ((t ((σ j)⁻¹ * g * σ j) : ℂˣ) : ℂ))
end da
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
namespace hi
def SeedIn : Prop := ∀ (m : ℕ) (K : Fld) [NumberField K] (T : Finset (Ideal Zb)) (s : Ideal Zb → ℕ)
  (θ : Ideal Zb → G → ℂˣ), m.Prime → m ≠ 2 → Fd K → GreenbergWilesCohomology.Reps (kp K) T → T.Nonempty →
  (∀ P ∈ T, Dec P ≤ Gal K ∧ (s P).Prime ∧ Tm K P (s P) (θ P) ∧ (s P).Coprime (GaloisComparison.qq K P) ∧
    orderOf (GaloisComparison.qq K P : ZMod (s P)) = m) →
  ∃ (M₀ : Fld) (σ : Fin m → G) (l₀ : ℕ) (_ : Fact l₀.Prime) (ι₀ : Ql l₀ ≃+* ℂ) (θ₀ : G → (Ol l₀)ˣ)
    (w : (Qb →+* Ql l₀) → ℤ), Step m K M₀ ∧ (∀ j, σ j ∈ Gal K) ∧ (∀ g ∈ Gal K, ∃! j, (σ j)⁻¹ * g ∈ Gal M₀) ∧
    IsRep (Gal M₀) (c1 θ₀) ∧
    (∀ s' ∈ Gal (kp M₀), s' ∉ Gal M₀ → ∀ g ∈ Gal M₀,
      eps l₀ g ^ (2 * hf m) * (((θ₀ g : Ol l₀) : Ql l₀) * ((θ₀ (s' * g * s'⁻¹) : Ol l₀) : Ql l₀)) = 1) ∧
    (∀ P : Ideal Zb, P.IsMaximal → (l₀ : Zb) ∈ P → loc K P ≤ Gal M₀ ∧ PadicHodge.D.cris 1 l₀ M₀ P (c1 θ₀) ∧
      PadicHodge.D.dR 1 l₀ M₀ P (c1 θ₀) fun j => {w j}) ∧
    (∀ φ : Qb →+* ℂ, (Finset.univ.val.map fun j =>
      ((hf m - w (ι₀.symm.toRingHom.comp (φ.comp (σ j : Qb →+* Qb))) : ℤ) : ℂ)) = apM m 1) ∧
    ∀ P ∈ T, da.Nsp K M₀ P ∧ Ine P ⊓ Gal K ≤ Gal M₀ ∧ (l₀ : Zb) ∉ P ∧ (∃ φ, IsFrob K P φ ∧ φ ∉ Gal M₀) ∧
      (∀ h ∈ Ine P ⊓ Gal M₀, θ₀ h ^ s P = 1) ∧
      (∀ g ∈ loc K P, g ∉ Gal M₀ → ∃ h ∈ Ine P ⊓ Gal M₀, θ₀ (g⁻¹ * h * g) ≠ θ₀ h) ∧
      Multiset.Rel (fun ξ ξ' => ∀ g ∈ Ine P ⊓ Gal K, ξ g = ξ' g)
        (Finset.univ.val.map fun j g => ι₀ ((θ₀ ((σ j)⁻¹ * g * σ j) : Ol l₀) : Ql l₀))
        (charPowerOrbit m (GaloisComparison.qq K P) (θ P))
end hi
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
namespace hi
def CoprimeCyclicCuspidalBaseChange : Prop := ∀ (n d : ℕ) (K K' : Fld) [NumberField K] [NumberField K'] (π : Cusp K (Fin n)),
  0 < n → Step d K K' → n.Coprime d → π.Unitary → ∃ π' : Cusp K' (Fin n), π'.Unitary ∧ IsWeakBaseChangeOf π π'
def KillI : Prop := ∀ (n : ℕ) (K : Fld) [NumberField K] (π : Cusp K (Fin n)) (U : Set (Ideal Zb))
  (B : Finset ℕ), Fd K → π.Unitary → (∀ P ∈ U, ¬ Off B P) →
  (∀ P ∈ U, ∃ (K₁ : Fld) (_ : NumberField K₁) (h : K ≤ K₁) (hn : 0 < n) (A₁ : AutomorphicTensorProduct.Isob K₁) (X : Multiset (G → ℂ)),
    FieldTower₃ K K₁ ∧ AutomorphicTensorProduct.Unit A₁ ∧ AutomorphicTensorProduct.WBC h {AutomorphicTensorProduct.cf π hn} A₁ ∧ IsUnlinkedPrincipalSeriesIsobaric A₁ P X) →
  ∃ N : Fld, FiniteDimensional ℚ N ∧ GalOver ⊥ N ∧ ∀ (K' : Fld) [NumberField K'] (π' : Cusp K' (Fin n)),
    FieldTower₃ K K' → π'.Unitary → IsWeakBaseChangeOf π π' → ∀ P ∈ U, loc K' P ≤ Gal N → Sph π' P
end hi
end PolarisedDeformation
end
end
section
open scoped Classical
noncomputable section
namespace PolarisedDeformation
open CharactersWithLocalConditions AutomorphyLiftingStatement
open AutomorphicRepresentationsGL (Cusp Fixes)
namespace kb
variable {K : Fld} [NumberField K] {n : ℕ}

theorem fixes_mono {H : Type} [Group H] {ρ : AutomorphicComparison.Rp H} {J J' : Subgroup H} (h : J ≤ J') :
    Fixes ρ J' → Fixes ρ J := fun ⟨y, hy, f⟩ => ⟨y, hy, fun k hk => f k (h hk)⟩

theorem iwahori_le_integralGL₃ (v : AutomorphicTensorProduct.Pl K) : AutomorphicRepresentationsGL.Iw v n ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin n) :=
  (Subgroup.closure_le _).2 fun _ hg => hg.1

theorem iwahori_le_parahoric₃ (v : AutomorphicTensorProduct.Pl K) (β : SymplecticTransfer.Blocks n) : AutomorphicRepresentationsGL.Iw v n ≤ AutomorphicTensorProduct.Par v β :=
  Subgroup.closure_mono fun _ hg => ⟨hg.1, fun a b h => hg.2 a b (β.mono.reflect_lt h)⟩

theorem par_mono (v : AutomorphicTensorProduct.Pl K) {β β' : SymplecticTransfer.Blocks n}
    (h : ∀ a b, β.blk b < β.blk a → β'.blk b < β'.blk a) : AutomorphicTensorProduct.Par v β' ≤ AutomorphicTensorProduct.Par v β :=
  Subgroup.closure_mono fun _ hg => ⟨hg.1, fun a b hab => hg.2 a b (h a b hab)⟩

theorem iwa_of_sph₂ {π : Cusp K (Fin n)} {P : Ideal Zb} : Sph π P → HasIwahoriFixedVector π P :=
  fun ⟨hP, h⟩ => ⟨hP, fixes_mono (iwahori_le_integralGL₃ _) h⟩

theorem iwa_of_parF {π : Cusp K (Fin n)} {P : Ideal Zb} {s : ℕ} {b : Fin s → ℕ} : HasParahoricFixedVector π P b → HasIwahoriFixedVector π P :=
  fun ⟨hP, β, _, _, h⟩ => ⟨hP, fixes_mono (iwahori_le_parahoric₃ _ β) h⟩

theorem blk_zero (β : SymplecticTransfer.Blocks n) (a : Fin n) : (β.blk a : ℕ) = 0 ↔ (a : ℕ) < AutomorphicTensorProduct.sz β 0 := by
  constructor
  · intro h
    have : Finset.Iic a ⊆ Finset.univ.filter fun b => (β.blk b : ℕ) = 0 := fun b hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := β.mono (Finset.mem_Iic.1 hb)
      rw [Fin.le_iff_val_le_val] at this; omega
    have := Finset.card_le_card this
    rw [Fin.card_Iic] at this
    unfold AutomorphicTensorProduct.sz; omega
  · intro h
    by_contra hne
    have : (Finset.univ.filter fun b => (β.blk b : ℕ) = 0) ⊆ Finset.Iio a := fun b hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine Finset.mem_Iio.2 (lt_of_not_ge fun hab => hne ?_)
      have := β.mono hab
      rw [Fin.le_iff_val_le_val] at this; omega
    have := Finset.card_le_card this
    rw [Fin.card_Iio] at this
    unfold AutomorphicTensorProduct.sz at h; omega

theorem sz_le (β : SymplecticTransfer.Blocks n) (i : ℕ) : AutomorphicTensorProduct.sz β i ≤ n :=
  (Finset.card_le_univ _).trans (by simp)

def hk (n d : ℕ) (h0 : 0 < d) (h1 : d ≤ n) : SymplecticTransfer.Blocks n where
  r := n - d + 1
  blk a := ⟨if (a : ℕ) < d then 0 else a - d + 1, by split_ifs <;> omega⟩
  mono a b hab := by
    rw [Fin.le_iff_val_le_val] at hab ⊢
    dsimp only
    split_ifs <;> omega
  surj i := by
    by_cases hi : (i : ℕ) = 0
    · exact ⟨⟨0, by omega⟩, Fin.ext (by simp [h0, hi])⟩
    · refine ⟨⟨i + d - 1, by omega⟩, Fin.ext ?_⟩
      simp only
      split_ifs <;> omega

theorem hook_hk (n d : ℕ) (h0 : 0 < d) (h1 : d ≤ n) : AutomorphicTensorProduct.Hook (hk n d h0 h1) d := by
  refine ⟨?_, fun i hi => ?_⟩
  · unfold AutomorphicTensorProduct.sz
    have : (Finset.univ.filter fun a : Fin n => ((hk n d h0 h1).blk a : ℕ) = 0) =
        (Finset.range d).attachFin fun m hm => by have := Finset.mem_range.1 hm; omega := by
      ext a
      by_cases h : (a : ℕ) < d <;> simp [hk, h] <;> omega
    rw [this, Finset.card_attachFin, Finset.card_range]
  · unfold AutomorphicTensorProduct.sz
    refine Finset.card_le_one.2 fun a ha b hb => Fin.ext ?_
    have ha' := (Finset.mem_filter.1 ha).2
    have hb' := (Finset.mem_filter.1 hb).2
    simp only [hk] at ha' hb'
    split_ifs at ha' hb' <;> omega

theorem hasIwahoriFixedVector_of_hook {π : Cusp K (Fin n)} {P : Ideal Zb} {d : ℕ} : HasHookParahoricFixedVector π P d → HasIwahoriFixedVector π P :=
  fun ⟨hP, β, _, h⟩ => ⟨hP, fixes_mono (iwahori_le_parahoric₃ _ β) h⟩

theorem hasHookParahoricFixedVector_of_le {π : Cusp K (Fin n)} {P : Ideal Zb} {d : ℕ} (h : HasHookParahoricFixedVector π P d) {d' : ℕ} (h0 : 0 < d')
    (h1 : d' ≤ d) : HasHookParahoricFixedVector π P d' := by
  obtain ⟨hP, β, ⟨hd, -⟩, hf⟩ := h
  have dn : d ≤ n := hd ▸ sz_le β 0
  refine ⟨hP, hk n d' h0 (h1.trans dn), hook_hk n d' h0 (h1.trans dn), fixes_mono (par_mono _ fun a b hab => ?_) hf⟩
  have ba := β.mono.reflect_lt hab
  have a0 : ¬ (a : ℕ) < d := fun h => by
    have := (blk_zero β a).2 (hd ▸ h)
    rw [Fin.lt_def] at hab; omega
  rw [Fin.lt_def] at ba ⊢
  simp only [hk]
  split_ifs <;> omega

theorem univ_map_eq (u : ℕ) (f : Fin n → ℂ) (hf : ∀ i : Fin n, f i = (u : ℂ) * ((i : ℂ) - ((n : ℂ) - 1) / 2)) :
    Finset.univ.val.map f = apM n u := by
  have : f = (fun i : ℕ => (u : ℂ) * ((i : ℂ) - ((n : ℂ) - 1) / 2)) ∘ Fin.val := funext hf
  rw [this, ← Multiset.map_map, apM]
  congr 1
  have e := congrArg Finset.val (Fin.map_valEmbedding_univ (n := n))
  rw [Finset.map_val] at e
  rw [← Finset.range_val, ← Nat.Iio_eq_range, ← e]
  rfl

theorem weight_zero_iff_arith_progression_one (π : Cusp K (Fin n)) : π.Wt 0 ↔ HasArithmeticProgressionWeights π 1 := by
  have key : ∀ τ, (Finset.univ.val.map fun i : Fin n =>
      -((((0 : (K →+* ℂ) → Fin n → ℤ) τ i : ℤ) : ℂ) + AutomorphicRepresentationsGL.rhoB n i)) = apM n 1 :=
    fun τ => univ_map_eq 1 _ fun i => by simp [AutomorphicRepresentationsGL.rhoB]
  exact ⟨fun h τ => (h τ).2.trans (key τ), fun h τ => ⟨fun _ _ _ => le_rfl, (h τ).trans (key τ).symm⟩⟩

theorem regular_algebraic_of_arith_progression (π : Cusp K (Fin n)) {u : ℕ} (hu : 0 < u) (ho : Odd n) (h : HasArithmeticProgressionWeights π u) : π.IsRegularAlgebraic := by
  obtain ⟨m, rfl⟩ := ho
  refine ⟨fun _ i => (1 - u : ℤ) * ((i : ℤ) - m), fun τ => ⟨fun a b hab => ?_,
    (h τ).trans (univ_map_eq u _ fun i => ?_).symm⟩⟩
  · have : (a : ℤ) ≤ b := by exact_mod_cast hab
    have : (1 : ℤ) ≤ u := by exact_mod_cast hu
    dsimp only; nlinarith
  · simp only [AutomorphicRepresentationsGL.rhoB]; push_cast; ring

end kb
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
namespace hu
def UMt : Prop := ∀ (l n c e : ℕ) [Fact l.Prime] (L M Mt L₂ : Fld) [NumberField L] [NumberField M]
  [NumberField Mt] σ ι e' w D X θ (W : Rep c (Ol l)) χ (B B' : Cusp L (Fin (n * c))) (A' : Cusp L (Fin n))
  (ρ ρ' : Rep n (Ol l)),
  HarrisFields c L M Mt L₂ σ → Fil L M Mt L₂ σ ι e' w D θ W χ → Odd n → 1 < n → IsSplitPlaceSetAwayFromEll l L D → Two D X →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl L P) → (e + e' : ℤ) = hf (n * c) →
  W0 B → Gd B → IsAttachedIntegerExponent B ι (hf (n * c)) (tn ρ W) → IsRep (Gal L) ρ → IsPolarisedOnTraces₂ (2 * e) (kp L) L (eps l) (gen ρ) →
  A'.Unitary → B'.Unitary → IsAttachedIntegerExponent A' ι e ρ' →
  (∃ W' θ' χ' w', Fil L M Mt L₂ σ ι e' w' D θ' W' χ' ∧ IsAttachedIntegerExponent B' ι (hf (n * c)) (tn ρ' W') ∧
    ∀ P ∈ D, ∀ s ∈ Gal L, ∀ g ∈ Ine (s • P) ⊓ Gal Mt, θ g = θ' g) →
  (∀ P ∈ D, TyM A' l Mt P ∧ Irr (loc Mt P) (gen ρ) ∧ Irr (loc L P) (gen (tn ρ W)) ∧ (P ∉ X → IsUnramifiedTwistAt B B' P)) →
  ∃ Ψ : Cusp Mt (Fin n), Rg Ψ ∧ IsAttachedIntegerExponent Ψ ι e ρ ∧
    (∀ φ : Qb →+* ℂ, multisetSumset (Ψ.inf (rsC Mt φ)) (Finset.univ.val.map fun j => ((e' - w j : ℤ) : ℂ)) =
      B.inf (rsC L φ)) ∧
    (∀ P ∈ D, P ∉ X → IsSupercuspidalAt₂ Ψ P) ∧
    (∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Sph B P → Sph Ψ P) ∧
    (∀ P : Ideal Zb, P.IsMaximal → P ∉ D → loc L P ≤ Gal Mt →
      (∀ Y, IsUnlinkedPrincipalSeries B P Y → ∃ Y', IsUnlinkedPrincipalSeries Ψ P Y') ∧
      ∀ s (b : Fin (s + 1) → ℕ) d, HasParahoricFixedVector B P b → 0 < d → c * d ≤ b 0 → HasHookParahoricFixedVector Ψ P d) ∧
    ∀ A : Cusp L (Fin n), A.Unitary → IsAttachedIntegerExponent A ι e ρ → ∀ P ∈ D, P ∉ X → ∃ Y, IsPotentiallyPrincipalSeries A P Y
end hu
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace PolarisedDeformation
namespace hu

theorem nf {K : Fld} (h : Fd K) : NumberField K :=
  @NumberField.mk _ _ inferInstance h.1.fd

theorem totally_real_subfield_mono {K K' : Fld} (h : K ≤ K') : kp K ≤ kp K' := inf_le_inf_right _ h

theorem conj_ex : ∃ c : G, GreenbergWilesCohomology.Conj c := by
  obtain ⟨φ⟩ : Nonempty (Qb →+* ℂ) := ⟨(IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj φ
  exact ⟨c, φ, hc⟩

theorem conj_mem {K : Fld} {c : G} (hc : GreenbergWilesCohomology.Conj c) : c ∈ Gal (kp K) :=
  mem_Gal.2 fun _ hx => (IntermediateField.mem_fixedField_iff _ _).1
    (IntermediateField.mem_inf.1 hx).2 c (Subgroup.subset_closure hc)

theorem cm_key {L K : Fld} (hL : Fd L) (hK : Fd K) (h : L ≤ K) : Gal (kp K) ⊓ Gal L ≤ Gal K := by
  intro g hg
  obtain ⟨g1, g2⟩ := Subgroup.mem_inf.1 hg
  by_contra gn
  obtain ⟨c, hc⟩ := conj_ex
  have := hK.1.two g g1 c (conj_mem hc) gn (hK.1.cx c hc)
  have m := Gal_anti h this
  exact hL.1.cx c hc (by simpa using mul_mem (inv_mem g2) m)

theorem loc_anti {K K' : Fld} (h : K ≤ K') (P : Ideal Zb) : loc K' P ≤ loc K P :=
  inf_le_inf_left _ (Gal_anti h)

theorem spl_mono {L K : Fld} (hL : Fd L) (hK : Fd K) (h : L ≤ K) {P : Ideal Zb} (hs : Spl L P) :
    Spl K P := by
  intro g hg
  exact cm_key hL hK h ⟨hg.2, hs (loc_anti (totally_real_subfield_mono h) P hg)⟩

theorem isPolarisedOnTraces_mono {L K : Fld} (hL : Fd L) (hK : Fd K) (h : L ≤ K) {c n : ℕ} {A : Type} [CommRing A]
    {e : G → A} {r : Rep n A} (hp : IsPolarisedOnTraces₂ c (kp L) L e r) : IsPolarisedOnTraces₂ c (kp K) K e r := by
  intro s hs sn g hg
  refine hp s (Gal_anti (totally_real_subfield_mono h) hs) (fun m => sn (cm_key hL hK h ⟨hs, m⟩)) g (Gal_anti h hg)

theorem isRep_mono {l m : ℕ} [Fact l.Prime] {H H' : Subgroup G} (h : H' ≤ H) {ρ : Rep m (Ol l)}
    (hr : IsRep H ρ) : IsRep H' ρ :=
  ⟨fun a ha b hb => hr.1 a (h ha) b (h hb), hr.2.mono fun _ hx => h hx⟩

theorem irr_mono {A : Type} [Field A] {m : ℕ} {H H' : Subgroup G} (h : H ≤ H') {r : Rep m A}
    (hr : Irr H r) : Irr H' r :=
  fun V hV => hr V fun g hg => hV g (h hg)

theorem step_le {d : ℕ} {K K' : Fld} (h : Step d K K') : K ≤ K' := h.2.2.2.1

theorem le_of_fieldTower₂ {K K' : Fld} (h : FieldTower₃ K K') : K ≤ K' := by
  induction h with
  | refl => exact le_rfl
  | tail _ s ih => exact ih.trans (step_le s.choose_spec)

end hu
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
namespace hi
def SphericalDescent : Prop := ∀ (n d : ℕ) (K K' : Fld) [NumberField K] [NumberField K'] (π : Cusp K (Fin n))
  (π' : Cusp K' (Fin n)) (P : Ideal Zb), Step d K K' → π.Unitary → π'.Unitary → IsWeakBaseChangeOf π π' →
  Ine P ⊓ Gal K ≤ Gal K' → Sph π' P → Sph π P
end hi
end PolarisedDeformation
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)

namespace PolarisedDeformation.ka

def J0 : Prop := ∀ (l n d e : ℕ) [Fact l.Prime] (K K' : Fld) [NumberField K] [NumberField K'] (ι : Ql l ≃+* ℂ)
  (π' : Cusp K' (Fin n)) (R : Rep n (Ol l)) (P₁ : Ideal Zb) (s : G) (σ : K' ≃+* K') (η : AutomorphicRepresentationsGL.Hecke K)
  (a : Cusp K (Fin n)), Step d K K' → AutomorphicRepresentationsGL.CycExt K K' d s σ η → Rg π' →
  (π'.Wt 0 ∨ ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl K P) → IsRep (Gal K) R →
  IsPolarisedOnTraces₂ (2 * e) (kp K) K (eps l) (gen R) → Irr (Gal K') (gen R) → IsAttachedIntegerExponent π' ι e R → Spl K P₁ → IsSupercuspidalAt₂ π' P₁ →
  (l : Zb) ∉ P₁ → (∀ P : Ideal Zb, P.IsMaximal → Spl K P ∨ Sph π' P) → a.Unitary → IsWeakBaseChangeOf a π' →
  ∃ k : ℤ, IsUnitaryConjSelfDual (a.tw (η.pow k))

end PolarisedDeformation.ka
end
