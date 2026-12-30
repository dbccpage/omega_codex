import Gln.AnabelianGeometry.Foundations.Statements.KummerTheory.LocalCharacters
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TripodFamily.Statement
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.LocalizedPolynomialRing

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums StableImageTrace

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p]
abbrev G2 : Type := Matrix.GeneralLinearGroup (Fin 2) (EllAdicAlgClosure l)
def DigitBinomialProduct (f A C : ℕ) : Polynomial (ZMod p) := ∏ i ∈ Finset.range f, BinomialProductPolynomial p (A / p ^ i % p) (C / p ^ i % p) ^ p ^ i
def IsHighExponentPair (N x₁ x₂ : ℕ) : Prop := 0 < x₁ ∧ x₁ < N ∧ 0 < x₂ ∧ x₂ < N ∧ ∀ f e j : ℕ, 1 ≤ f → N ∣ p ^ f - 1 →
  DigitBinomialProduct p f ((p ^ f - 1) / N * x₁) ((p ^ f - 1) / N * x₂) = Polynomial.X ^ e → ¬ p ^ f - 1 ∣ e * l ^ j
def ZerosHavePrimePowerOrder (Y : Cv K) (y : HE.Cl K) : Prop := ∀ w : ValuationSubring (HE.Cl K), w.valuation y < 1 → ∃ t e, IsUniformiserOfSubfield Y.F.toSubfield w t ∧ w.valuation y = w.valuation t ^ l ^ (e : ℕ)
def ForallTeichmullerPlaceData (P : ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (_ : 𝒪 →+* kF (K := K) p)
    (_ : kF (K := K) p →*₀ EllAdicAlgClosure l), Prop) : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (r₀ : 𝒪 →+* kF (K := K) p) (θ : kF (K := K) p →*₀ EllAdicAlgClosure l), IsLocalHom r₀ →
  (∀ c, ∃ x : 𝒪, (x : EllAdicAlgClosure l) = θ c ∧ r₀ x = c) → P p l K 𝒪 r₀ θ
def ExistsResidueMapAndLift : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∃ (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (r₀ : 𝒪 →+* kF (K := K) p) (θ : kF (K := K) p →*₀ EllAdicAlgClosure l), IsLocalHom r₀ ∧
  ∀ c, ∃ x : 𝒪, (x : EllAdicAlgClosure l) = θ c ∧ r₀ x = c
open Classical in
def tr {X : Cv K} (W : X.G →* G2 l) (g : HE.GK K) : EllAdicAlgClosure l := if h : g ∈ X.G then (W ⟨g, h⟩).val.trace else 0
open Classical in
def dt {X : Cv K} (W : X.G →* G2 l) (g : HE.GK K) : EllAdicAlgClosure l := if h : g ∈ X.G then (W ⟨g, h⟩).val.det else 0
def TripodSystemKummerElement : Prop := ForallTeichmullerPlaceData fun p l _ _ K _ _ 𝒪 r₀ θ => ∀ (Y : Cv K) a b x₁ x₂ y ρ α, Y.IsAdmissibleCurve p a → IsNonconstantExceptionalUnit p Y y → l ^ b ∣ p ^ a - 1 → 0 < x₁ → x₁ < l ^ b → 0 < x₂ → x₂ < l ^ b →
  Rx p l Y y θ (l ^ b) x₁ x₂ ρ → α ^ (p ^ a - 1) * (DigitBinomialProduct p a ((p ^ a - 1) / l ^ b * x₁) ((p ^ a - 1) / l ^ b * x₂)).eval₂ (ZMod.castHom (dvd_refl p) (HE.Cl K)) y = 1 →
  IsUnitRootKummerElement p l 𝒪 r₀ Y a (tr l ρ) α ∧ ∃ δ : Y.G →* (kF (K := K) p)ˣ, ∀ (g : Y.G) (n : ℕ), (∀ c ∈ HE.kSet (K := K) p, g.1 c = c ^ p ^ n) →
    dt l ρ g.1 = (p : EllAdicAlgClosure l) ^ n * θ (δ g) ∧ δ g ^ l ^ b = 1
def Nor : Prop := ForallTeichmullerPlaceData fun p l _ _ K _ _ 𝒪 _ θ => ∀ (Y : Cv K) a b x₁ x₂ y (ρ : Fin 2 → (Y.G →* G2 l)), Y.IsAdmissibleCurve p a → IsNonconstantExceptionalUnit p Y y → ZerosHavePrimePowerOrder l Y y → l ^ b ∣ p ^ a - 1 →
  IsHighExponentPair p l (l ^ b) x₁ x₂ → (∀ i : Fin 2, Rx p l Y y θ (l ^ b) (p ^ (i : ℕ) * x₁ % l ^ b) (p ^ (i : ℕ) * x₂ % l ^ b) (ρ i)) →
  ∃ (Y' : Cv K) (a' : ℕ) (ρ' : Fin 2 → (Y'.G →* G2 l)), Y'.IsAdmissibleCurve p a' ∧ Y.F ≤ Y'.F ∧ GeometricProLKernelSet p l Y ⊆ GeometricProLKernelSet p l Y' ∧
    (∀ i, Rp p l Y' (ρ' i) ∧ ∀ g ∈ Y'.G, tr l (ρ' i) g = tr l (ρ i) g) ∧ (∃ w g, Gd Y'.F Y'.S w ∧ g ∈ Y'.G ∧ HE.Fr p g w a' ∧ 𝒪.valuation (tr l (ρ 0) g) < 1) ∧
    ∀ w g n i, Gd Y'.F Y'.S w → ¬ Gd Y.F Y.S w → g ∈ Y'.G → HE.Fr p g w n → IsAlgebraic ℚ (tr l (ρ i) g) ∧ 𝒪.valuation (tr l (ρ i) g) < 1
def IsNormUpToTorsion (Y : Cv K) (d : HE.GK K → EllAdicAlgClosure l) : Prop := ∃ m : ℕ, 1 ≤ m ∧ ∀ g ∈ Y.G, ∀ n : ℕ, (∀ c ∈ HE.kSet (K := K) p, g c = c ^ p ^ n) → d g ^ m = (p : EllAdicAlgClosure l) ^ (n * m)
def R3 : Prop := ForallTeichmullerPlaceData fun p l _ _ K _ _ 𝒪 r₀ _ => ∀ (Y : Cv K) a (ρ : Y.G →* G2 l) a' α, Y.IsAdmissibleCurve p a → Rp p l Y ρ → IsNormUpToTorsion p l Y (dt l ρ) → IsUnitRootKummerElement p l 𝒪 r₀ Y a' (tr l ρ) α →
  (∃ g ∈ Y.G, ∃ w n, HE.Fr p g w n ∧ 𝒪.valuation (tr l ρ g) < 1) → ∀ U : Subgroup Y.G, IsOpen (U : Set Y.G) → ∀ v : Fin 2 → EllAdicAlgClosure l, v ≠ 0 →
    ∃ g ∈ U, g.1 ∈ HE.barPart (K := K) p ⊤ ∧ ∀ c : EllAdicAlgClosure l, (ρ g).val.mulVec v ≠ c • v
variable (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (r₀ : 𝒪 →+* kF (K := K) p) (θ : kF (K := K) p →*₀ EllAdicAlgClosure l) {s : ℕ}
def RepresentationFamilyFiniteSet : Prop := ForallTeichmullerPlaceData fun p l _ _ K _ _ 𝒪 r₀ _ => ∀ (X : Cv K) a s (V : Fin s → (X.G →* G2 l)) (T : Finset (EllAdicAlgClosure l)), X.IsAdmissibleCurve p a → (∀ x ∈ T, IsAlgebraic ℚ x) →
  (∀ i, Rp p l X (V i) ∧ IsNormUpToTorsion p l X (dt l (V i)) ∧ ∀ v : Fin 2 → EllAdicAlgClosure l, v ≠ 0 → ∃ g : X.G, g.1 ∈ HE.barPart (K := K) p ⊤ ∧ ∀ c : EllAdicAlgClosure l, (V i g).val.mulVec v ≠ c • v) →
  ∃ E a₁ Fd em, (∀ x ∈ T, x ∈ Fd) ∧ OutM p l E a₁ X.F X.S (fun i g => tr l (V i) g.1) (fun i g => dt l (V i) g.1) 𝒪 r₀ Fd em ∧ ∀ i w g g' n n',
    Gd X.F X.S w → g ∈ X.G → g' ∈ X.G → HE.Fr p g w n → HE.Fr p g' w n' → 𝒪.valuation (tr l (V i) g) = 1 → 𝒪.valuation (tr l (V i) g') = 1
def hs {R : Type} [CommRing R] (t d : R) : ℕ → R
  | 0 => 1
  | 1 => t
  | k + 2 => t * hs t d (k + 1) - d * hs t d k
def od (X : Cv K) (t : Fin s → HE.GK K → EllAdicAlgClosure l) : Cv K :=
  ⟨X.F, X.S ∪ {v | ∃ i w g n, w.comap (algebraMap X.F (HE.Cl K)) = v ∧ g ∈ X.G ∧ HE.Fr p g w n ∧ 𝒪.valuation (t i g) ≠ 1}⟩
def IsTwistedLSeries (X : Cv K) (a : ℕ) (t d : Fin s → HE.GK K → EllAdicAlgClosure l) (τ : X.G →* (kF (K := K) p)ˣ) (k : Fin s → ℕ) (Λ : PowerSeries (EllAdicAlgClosure l)) : Prop :=
  ∀ dg g, AreDegreesAndFrobeniusElements p X a dg g → HasLogDerivativePowerSums Λ fun n => ∑ᶠ v ∈ {v : X.I | dg v ∣ n}, (dg v : EllAdicAlgClosure l) * θ (τ (g v ^ (n / dg v))) *
    ∏ i, hs (t i (g v ^ (n / dg v)).1) (d i (g v ^ (n / dg v)).1) (k i)
def HasScaledIntegralCoefficients (a i : ℕ) (Λ : PowerSeries (EllAdicAlgClosure l)) : Prop := ∀ n, PowerSeries.coeff n Λ * ((p : EllAdicAlgClosure l) ^ a) ^ i / ((p : EllAdicAlgClosure l) ^ a) ^ n ∈ 𝒪
def IsOpenKernelTowerCharacter (X : Cv K) (Fd : Subfield (EllAdicAlgClosure l)) (W : Fin s → (X.G →* G2 l)) (τ : X.G →* (kF (K := K) p)ˣ) : Prop := IsOpen (τ.ker : Set X.G) ∧
  (∀ g : X.G, (g.1 ∈ GeometricProLKernelSet p l X → τ g = 1) ∧ θ (τ g) ∈ Fd) ∧ ∀ i, Rp p l X (W i) ∧ IsNormUpToTorsion p l X (dt l (W i)) ∧ ∀ w g n, Gd X.F X.S w → g ∈ X.G → HE.Fr p g w n →
    tr l (W i) g ∈ 𝒪 ∧ tr l (W i) g ∈ Fd ∧ dt l (W i) g / (p : EllAdicAlgClosure l) ^ n ∈ Fd
def CorrespondenceLSeriesComparison : Prop := ForallTeichmullerPlaceData fun p l _ _ K _ _ 𝒪 _ θ => ∀ (X Y : Cv K) a C s (V : Fin s → (X.G →* G2 l)) (ρ : Fin s → (Y.G →* G2 l)) τX τY k, X.IsAdmissibleCurve p a → Y.IsAdmissibleCurve p a →
  Cor p l X Y C → IsOpenKernelTowerCharacter p l 𝒪 θ X ⊤ V τX → IsOpenKernelTowerCharacter p l 𝒪 θ Y ⊤ ρ τY → (∀ (g : X.G) (g' : Y.G), (g.1, g'.1) ∈ C → τX g = τY g' ∧ ∀ i, V i g = ρ i g') →
  ∃ ΛY D, IsTwistedLSeries p l θ X a (fun i => tr l (V i)) (fun i => dt l (V i)) τX k (ΛY * D) ∧ IsTwistedLSeries p l θ Y a (fun i => tr l (ρ i)) (fun i => dt l (ρ i)) τY k ΛY ∧
    (∃ i, HasScaledIntegralCoefficients p l 𝒪 a i ΛY ∧ HasScaledIntegralCoefficients p l 𝒪 a i D) ∧ ∀ (Z : Cv K) i, Z.IsAdmissibleCurve p a → X.F ≤ Z.F → (∀ w, Gd Z.F Z.S w → Gd X.F X.S w) → (∀ g : X.G, g.1 ∈ Z.G → τX g = 1) →
      (∀ Λ, IsTwistedLSeries p l θ Z a (fun i => tr l (V i)) (fun i => dt l (V i)) 1 k Λ → HasScaledIntegralCoefficients p l 𝒪 a i Λ) → HasScaledIntegralCoefficients p l 𝒪 a i D
def OrdinaryEulerProductStatement : Prop := ForallTeichmullerPlaceData fun p l _ _ K _ _ 𝒪 r₀ θ => ∀ (X : Cv K) a s (V : Fin s → (X.G →* G2 l)) τ E a₁ Fd em dg g (u : (od p l 𝒪 X fun i => tr l (V i)).I → Fin s → RamifiedWittVector p E (kF (K := K) p)), X.IsAdmissibleCurve p a → Eis p E → IsEmbeddingOverResidueMap p l E a₁ 𝒪 r₀ Fd em →
  IsOpenKernelTowerCharacter p l 𝒪 θ X Fd V τ → (od p l 𝒪 X fun i => tr l (V i)).S.Finite → AreDegreesAndFrobeniusElements p (od p l 𝒪 X fun i => tr l (V i)) a dg g →
  (∀ v i, IsUnit (u v i) ∧ u v i ^ 2 - em (tr l (V i) (g v).1) * u v i + em (dt l (V i) (g v).1) = 0) → ∃ k₀ : ℕ, ∀ k Λ, (∀ i, k₀ ≤ k i) →
    IsTwistedLSeries p l θ X a (fun i => tr l (V i)) (fun i => dt l (V i)) τ k Λ → (∀ n, PowerSeries.coeff n Λ ∈ 𝒪 ∧ PowerSeries.coeff n Λ ∈ Fd) ∧
    ∃ R : PowerSeries (RamifiedWittVector p E (kF (K := K) p)), (∀ n, ((p : RamifiedWittVector p E _) ^ a) ^ n ∣ PowerSeries.coeff n R) ∧
      (PowerSeries.mk fun n => em (PowerSeries.coeff n Λ)) = EulerProductSeries dg (fun v => tc p E (τ (g v) : kF (K := K) p) * ∏ i, u v i ^ k i) * R
def IsWittValueOver (E : Polynomial ℤ) {A : FrobeniusPsiRing} (ι : A.Γ →+* RamifiedWittVector p E (HE.Cl K)) (y : HE.Cl K) (x : A.Γ) (z : kF (K := K) p) (v : RamifiedWittVector p E (kF (K := K) p)) : Prop :=
  ∃ (w : ValuationSubring (HE.Cl K)) (rs : w →+* kF (K := K) p) (xw : RamifiedWittVector p E w), w.valuation (y - (z : HE.Cl K)) < 1 ∧
    (∀ c : w, w.valuation ((c : HE.Cl K) - (rs c : HE.Cl K)) < 1) ∧ wm p E w.subtype xw = ι x ∧ wm p E rs xw = v
def Mx (E : Polynomial ℤ) (a : ℕ) {A : FrobeniusPsiRing} (ι : A.Γ →+* RamifiedWittVector p E (HE.Cl K)) (y : HE.Cl K) (Y : Finset (kF (K := K) p)) (C r s : ℕ)
    (σ : ℕ → RamifiedWittVector p E (kF (K := K) p)) : Prop := ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (wt : J → ℕ) (B : Matrix J J A.Γ)
  (Bz : kF (K := K) p → Matrix J J (RamifiedWittVector p E (kF (K := K) p))), (∀ t, {j | wt j ≤ t}.ncard ≤ r * (t + 1) ^ s) ∧ (∀ j j', IsOverconvergentRational p E a ι y Y C (B j j') ∧
    A.π ^ wt j' ∣ B j j' ∧ ∀ z, z ≠ 0 → z ∉ Y → IsWittValueOver p E ι y (B j j') z (Bz z j j')) ∧ ∀ n, 1 ≤ n →
    σ n = ∑ᶠ z ∈ {z : kF (K := K) p | z ^ (p ^ (a * n) - 1) = 1 ∧ z ∉ Y}, (((List.range n).map fun i => (Bz z).map (fr p E _ (a * i))).prod).trace
def WittFrameBasisStatement : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ E (a C r s : ℕ) F (y : HE.Cl K) A ι Y, Eis p E → IsPBasis₂ p F y → IsWittFrame p E F y a A ι → (∀ c ∈ Y, c ^ (p ^ a - 1) = 1) →
  ∃ i₁ : ℕ, ∀ σ Λ, Mx p E a ι y Y C r s σ → HasLogDerivativePowerSums Λ σ → ∀ n, ((p : RamifiedWittVector p E (kF (K := K) p)) ^ a) ^ (n - i₁) ∣ PowerSeries.coeff n Λ
def WittFrameFamilyStatement : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ E (a C r s : ℕ) (Z : Cv K) y A ι Y (m : Fin r → A.Γ) (β : Fin s → Fin 2 → Fin 2 → Fin r → A.Γ)
  (τ δ : Fin s → Z.G → RamifiedWittVector p E (kF (K := K) p)) dg g, Eis p E → Z.IsAdmissibleCurve p a → IsPBasis₂ p Z.F.toSubfield y → IsWittFrame p E Z.F.toSubfield y a A ι → IsFiniteEtaleModel p E a ι y Y C m →
  (∀ i u v t, IsOverconvergentRational p E a ι y Y C (β i u v t)) → (∀ w, Gd Z.F Z.S w ↔ Off p y Y w) → (∀ w i, Off p y Y w → HasTracesAndDeterminantsAt p E a ι Z.F
    (!![1, 0; 0, 0] + A.π • Matrix.of fun u v => ∑ t, β i u v t * m t) w (τ i) (δ i)) → AreDegreesAndFrobeniusElements p Z a dg g → ∃ C' : ℕ, ∀ k : Fin s → ℕ, Mx p E a ι y Y C' r s
      fun n => ∑ᶠ v ∈ {v : Z.I | dg v ∣ n}, (dg v : RamifiedWittVector p E _) * ∏ i, hs (τ i (g v ^ (n / dg v))) (δ i (g v ^ (n / dg v))) (k i)
def FZ : Prop := ForallWittCurveData fun p l _ _ K _ _ 𝒪 _ _ _ X _ _ t d => (∀ i w g n, Gd X.F X.S w → g ∈ X.G → HE.Fr p g w n → d i g ∈ 𝒪) →
  ∀ F₁ : IntermediateField K (HE.Cl K), FiniteDimensional K F₁ → ∃ a₀ : ℕ, 1 ≤ a₀ ∧ ∀ a, 1 ≤ a → a₀ ∣ a →
  ∃ (Z : Cv K) (i₁ : ℕ), Z.IsAdmissibleCurve p a ∧ X.F ⊔ F₁ ≤ Z.F ∧ (∀ w, Gd Z.F Z.S w → Gd X.F X.S w) ∧ ∀ θ k Λ, IsTwistedLSeries p l θ Z a t d 1 k Λ →
    (∀ n, PowerSeries.coeff n Λ ∈ 𝒪) → HasScaledIntegralCoefficients p l 𝒪 a i₁ Λ
def IsHighSystemFamily (X Y : Cv K) (C : Subgroup (HE.GK K × HE.GK K)) (a b : ℕ) (y : Fin s → HE.Cl K) (x₁ x₂ : Fin s → ℕ) (ρ : Fin s → (Y.G →* G2 l))
    (V : Fin s → (X.G →* G2 l)) : Prop := X.IsAdmissibleCurve p a ∧ Y.IsAdmissibleCurve p a ∧ Cor p l X Y C ∧ l ^ b ∣ p ^ a - 1 ∧ ∀ i, IsNonconstantExceptionalUnit p Y (y i) ∧ ZerosHavePrimePowerOrder l Y (y i) ∧
  IsHighExponentPair p l (l ^ b) (x₁ i) (x₂ i) ∧ Rx p l Y (y i) θ (l ^ b) (x₁ i) (x₂ i) (ρ i) ∧ ∀ (g : X.G) (g' : Y.G), (g.1, g'.1) ∈ C → V i g = ρ i g'
def HighFamilyPullbackProperties : Prop := ForallTeichmullerPlaceData fun p l _ _ K _ _ 𝒪 _ θ => ∀ (X Y : Cv K) C a b s y x₁ x₂ ρ V, IsHighSystemFamily (s := s) p l θ X Y C a b y x₁ x₂ ρ V → ∀ i, Rp p l X (V i) ∧
  IsNormUpToTorsion p l X (dt l (V i)) ∧ (∀ v : Fin 2 → EllAdicAlgClosure l, v ≠ 0 → ∃ g : X.G, g.1 ∈ HE.barPart (K := K) p ⊤ ∧ ∀ c : EllAdicAlgClosure l, (V i g).val.mulVec v ≠ c • v) ∧
    ∃ w g n, Gd X.F X.S w ∧ g ∈ X.G ∧ HE.Fr p g w n ∧ 𝒪.valuation (tr l (V i) g) = 1
def FrobeniusTwistKummerComparison : Prop := ForallTeichmullerPlaceData fun p l _ _ K _ _ 𝒪 r₀ θ => ∀ (X Y : Cv K) C a b y x₁ x₂ ρ V a' α₁ α₂, IsHighSystemFamily p l θ X Y C a b ![y, y] ![x₁, p * x₁ % l ^ b] ![x₂, p * x₂ % l ^ b] ρ V →
  IsUnitRootKummerElement p l 𝒪 r₀ X a' (tr l (V 0)) α₁ → IsUnitRootKummerElement p l 𝒪 r₀ X a' (tr l (V 1)) α₂ → ∀ g ∈ GeometricProLKernelSet p l X, g ((α₁ ^ p / α₂) ^ 2) = (α₁ ^ p / α₂) ^ 2
def UniformFiniteSetInvariance : Prop := ForallTeichmullerPlaceData fun p l _ _ K _ _ 𝒪 r₀ θ => ∀ X₀ : Cv K, FiniteDimensional K X₀.F → X₀.S.Finite → ∃ S₁ : Set (ValuationSubring X₀.F), S₁.Finite ∧ X₀.S ⊆ S₁ ∧
  ∀ (Y₀ X Y : Cv K) C₀ C a b y x₁ x₂ ρ V, Cor p l X₀ Y₀ C₀ → C ≤ C₀ → IsConstantFieldExtension₃ p X₀ a X → IsConstantFieldExtension₃ p Y₀ a Y → y ∈ Y₀.F → IsHighSystemFamily p l θ X Y C a b ![y] ![x₁] ![x₂] ρ V →
    (∃ a' α, IsUnitRootKummerElement p l 𝒪 r₀ X a' (tr l (V 0)) α) ∧ ∀ a' α, IsUnitRootKummerElement p l 𝒪 r₀ X a' (tr l (V 0)) α →
      (∀ g ∈ GeometricProLKernelSet p l X₀, (∀ f, l ^ b ∣ p ^ f - 1 → g (α ^ (2 * (p ^ f - 1))) = α ^ (2 * (p ^ f - 1))) ∧ ∀ γ ∈ X₀.G, g ((γ α / α) ^ 2) = (γ α / α) ^ 2) ∧
      ∀ w, Gd X₀.F S₁ w → ∀ i ∈ X₀.G, HE.InertAt i w → i (α ^ 2) = α ^ 2
def TripodSmallImage : Prop := ForallTeichmullerPlaceData fun p l _ _ K _ _ 𝒪 r₀ θ => ∀ (X Y : Cv K) C a b s y x₁ x₂ ρ V (τX : X.G →* (kF (K := K) p)ˣ) (τY : Y.G →* (kF (K := K) p)ˣ) (κ : Fin s → ℕ),
  IsHighSystemFamily p l θ X Y C a b y x₁ x₂ ρ V → IsOpen (τY.ker : Set Y.G) → (∀ g : Y.G, g.1 ∈ GeometricProLKernelSet p l Y → τY g = 1) → (∀ (g : X.G) (g' : Y.G), (g.1, g'.1) ∈ C → τX g = τY g') →
  ∃ (E : Polynomial ℤ) (a₀ : ℕ), Eis p E ∧ 1 ≤ a₀ ∧ ∀ a' X' Y' dX gX dY gY cX cY, a₀ ∣ a' → IsConstantFieldExtension₃ p X a' X' → IsConstantFieldExtension₃ p Y a' Y' → AreDegreesAndFrobeniusElements p (od p l 𝒪 X' fun i => tr l (V i)) a' dX gX →
    AreDegreesAndFrobeniusElements p (od p l 𝒪 Y' fun i => tr l (ρ i)) a' dY gY → (∀ v h (x : Fin s → 𝒪), (∀ i, (x i : EllAdicAlgClosure l) = tr l (V i) (gX v).1) → cX v = (τX ⟨(gX v).1, h⟩ : kF (K := K) p) * ∏ i, r₀ (x i) ^ κ i) →
    (∀ v h (x : Fin s → 𝒪), (∀ i, (x i : EllAdicAlgClosure l) = tr l (ρ i) (gY v).1) → cY v = (τY ⟨(gY v).1, h⟩ : kF (K := K) p) * ∏ i, r₀ (x i) ^ κ i) →
    ∃ D i, EulerProductSeries dX (tc p E ∘ cX) = EulerProductSeries dY (tc p E ∘ cY) * D ∧ ∀ n, ((p : RamifiedWittVector p E (kF (K := K) p)) ^ a') ^ (n - i) ∣ PowerSeries.coeff n D
def AbOf : Prop := AB2M → RepresentationFamilyFiniteSet
def LSeriesComparisonReduction : Prop := DivisibilityAlongTwoMaps → CorrespondenceConstructions → SymmetricPowerMatrixExists → GaussLemmaValuationSubring → CorrespondenceLSeriesComparison
def NOOf : Prop := R1 → TripodSystemKummerElement → RepresentationFamilyFiniteSet → CuspCoinvariantsGiveZero → CuspRamifiedFiniteCharacter → SymmetricPowerMatrixExists → CorrespondenceLSeriesComparison → OrdinaryEulerProductStatement → H7 → Nor
def TripodSmallImageFirstReduction : Prop := KummerElementUnitRootCharacter → KummerElementPairStatement → ExistsLocalCoordinate → WittFrameBasisStatement → WittFrameFamilyStatement → FZ
def TripodSmallImageSecondReduction : Prop := Nor → R1 → TripodSystemKummerElement → R3 → RepresentationFamilyFiniteSet → CorrespondenceLSeriesComparison → HighFamilyPullbackProperties
def KummerComparisonReduction : Prop := Nor → TripodSystemKummerElement → R3 → RepresentationFamilyFiniteSet → H6 → CuspRamifiedFiniteCharacter → KummerElementUnitRootCharacter → KummerElementPairStatement → CorrespondenceLSeriesComparison → OrdinaryEulerProductStatement → PowersToFiniteLevelCharacters → EulerProductAndPowerSums.H4 → H7 → LC → FrobeniusTwistKummerComparison
def UniformInvarianceOfOrderCongruence : Prop := R1 → HighFamilyPullbackProperties → RepresentationFamilyFiniteSet → KummerElementUnitRootCharacter → KummerElementPairStatement → FrobeniusTwistKummerComparison → LocalCharacterFiniteSetBound → OrderCongruenceOnOrbits → UniformFiniteSetInvariance
def TripodSmallImageReduction : Prop := HighFamilyPullbackProperties → TripodSystemKummerElement → RepresentationFamilyFiniteSet → KummerElementUnitRootCharacter → CorrespondenceLSeriesComparison → OrdinaryEulerProductStatement → FZ → EulerProductBoundPassesToLimit → TripodSmallImage

end AffineCurveCorrespondences
end G
end PadicSections
