import Gln.ArtinConjecture.GaloisFields.Statements.ZetaTower.OneLevel
import Gln.ArtinConjecture.GaloisFields.Statements.ZetaTower.ExactLocalFactors
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Statement
set_option autoImplicit false
open NumberField Filter Topology ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra Polynomial
open scoped Classical
noncomputable section
namespace ArtinGalois.ZZ
open ArtinGalois.Z
section
variable {p : ℕ} [Fact p.Prime] {B : Base p} {L : LimitField p} {A : Type} [CommRing A] (X : Family B L A)
def IsPushforwardZetaMeasure {G : Type} [CommGroup G] [TopologicalSpace G] (star : Bool) (S T : Set (Place p)) (η : L.toSubgroup →ₜ* ℤ_[p]ˣ)
    (γ : L.toSubgroup →ₜ* G) (Θ : Iwasawa A G) : Prop :=
  ∀ x ∈ X.pts, ∀ (U : OpenSubgroup G) (c : G ⧸ U.toSubgroup), ∃ S' T' f', IsSetSeq S S' ∧ IsSetSeq T T' ∧
    IsFnSeq (fun g => if (γ g : G ⧸ U.toSubgroup) = c then ofZp p (η g) else 0) f' ∧
    (∀ᶠ m in NatHyperfilter, IsFn (X.π x m).G (S' m) (f' m)) ∧
    HasLim (fun m => B.katzThetaMeasure star (X.π x m) (S' m) (T' m) (f' m)) (x ((Iwasawa.proj U Θ).coeff c))
def IsMod (B : Base p) (L : LimitField p) (star : Bool) (S T : Set (Place p)) : Prop := IsLevel L S ∧ IsStable L T ∧ T ⊆ S ∧
  ∀ v : ℕ → QPlace, (∀ m, (v m).char = p) → (Place.ofSeq p v ∈ T ↔ ∀ᶠ m in NatHyperfilter, v m ∈ B.P star)
end
def ForallFamiliesOverLimitField (P : ∀ (p : ℕ) [Fact p.Prime] (B : Base p) (L : LimitField p) (A : Type) [CommRing A], Family B L A → Prop) : Prop :=
  ForallPadicBases fun p _ B => OneFormMeasureTheorem B → ∀ (L : LimitField p) (A : Type) [CommRing A] (X : Family B L A), P p B L A X
def LocEx : Prop := ForallPadicBases fun p _ B => ∀ (π : Form) (v : QPlace), π.G ≤ B.E → v.char ≠ p →
  (∀ χ π', π.IsTwist B.ι χ π' → (∀ (n : Type) (γ : n → GQ → ℂ_[p]), π.IsSumAt B.ι v γ → π'.IsSumAt B.ι v fun i => γ i * χ) ∧
    ((∀ i ∈ π.G, i ∈ v.I → χ i = 1) → π.Unr v → π'.Unr v)) ∧
  (π.Unr v → ∃ a : Multiset ℂ, a.card = π.N ∧ 0 ∉ a ∧ π.euler (π.pl v) = ofRoots a ∧
    (∀ π', IsDual π π' → π'.Unr v ∧ π'.euler (π'.pl v) = ofRoots (a.map (·⁻¹))) ∧
    (∀ ω, IsCC B.ι π ω → (∀ i ∈ π.G, i ∈ v.I → ω i = 1) ∧ ∀ φ, IsFrob π.G v φ → ω φ = B.ι a.prod) ∧
    (∀ c, π.Polarised c → c ∉ π.G → π.pl (c • v) = π.pl v → (∀ i ∈ v.I, c * i ∉ π.G) → c * c ∈ π.G →
      a.map (·⁻¹) = a ∧ a.prod = 1) ∧
    ((∀ z ∈ a, ‖B.ι z‖ = 1) → ∃ γ : Fin π.N → GQ → ℂ_[p], π.IsSumAt B.ι v γ ∧ ∀ j, ∀ i ∈ π.G, i ∈ v.I → γ j i = 1))
def LocExN : Prop := Lent → Link → LocWell → AvatarLocalAgreement → TwEx → LocEx
def MeasEx : Prop := FamilySequenceLimitLemma → ForallFamiliesOverLimitField fun p _ B L A _ X => ∀ star S T (η : L.toSubgroup →ₜ* ℤ_[p]ˣ) (G : Type) [CommGroup G] [TopologicalSpace G]
  (γ : L.toSubgroup →ₜ* G), IsMod B L star S T → X.HasMeasuresAt S → UnrOut S η → UnrOut S γ →
  (∃! Θ : Iwasawa A G, IsPushforwardZetaMeasure X star S T η γ Θ) ∧
  (T ⊆ pPlaces p → ∀ Θ, IsPushforwardZetaMeasure X star S T η γ Θ ↔ X.IsMeas star S η γ Θ)
def Z9b : Prop := FamilySequenceLimitLemma → CriticalFormLemma → LocWell → ForallFamiliesOverLimitField fun p _ _ L _ _ X => ∀ S w, IsLevel L S → w ∈ S → w ∉ pPlaces p →
  X.EulerAt (w.prime L) → X.HasMeasuresAt S → X.HasMeasuresAt (S \ w.prime L)
def Tame : Prop := LocalCorrespondence.LLC → LocWell → TwEx → ForallPadicBases fun p _ B => ∀ (K : IntermediateField ℚ Qb) [NumberField K] (v : QPlace) (τ φ : GQ),
  K.fixingSubgroup ≤ B.E → v.char ≠ p → τ ∈ v.I ⊓ K.fixingSubgroup → IsFrob K.fixingSubgroup v φ →
  (∀ (χ : GQ → ℂ_[p]) n, IsChar (v.D ⊓ K.fixingSubgroup) Set.univ χ → (∀ g ∈ v.I ⊓ K.fixingSubgroup, χ g ^ p ^ n = 1) →
    χ τ = 1 → ∀ g ∈ v.I ⊓ K.fixingSubgroup, χ g = 1) →
  ∃ (g : ℂ_[p][X]) (d : GQ) (c : ℂ_[p]), (∀ i, g.coeff i ∈ WittSubring p) ∧ g.eval 1 = -1 ∧ d ∈ v.D ⊓ K.fixingSubgroup ∧ c ∈ WittSubring p ∧
    ‖c‖ = 1 ∧ ∀ (π : Form) (γ : Fin π.N → GQ → ℂ_[p]) (n : ℕ), π.G = K.fixingSubgroup → π.IsSumAt B.ι v γ →
      (∀ i, ∀ x ∈ v.I ⊓ π.G, γ i x ^ p ^ n = 1) →
      π.H B.ι v = ∏ i with γ i τ = 1, (1 - C (γ i φ) * X) ∧ ∃ (e : ℂ) (Hd : ℂ[X]) (m : ℤ),
        B.ι e = ∏ i, γ i d * c * g.eval (γ i τ) ∧
        Hd.map B.ι = ∏ i with γ i τ = 1, (C ((Ideal.absNorm (π.pl v).asIdeal : ℂ_[p])⁻¹) - C (γ i φ) * X) ∧
        ∃ r : ℝ, ∀ s : ℂ, r < s.re → let y := ((LocalCorrespondence.lf (π.pl v)).q : ℂ) ^ (-s)
          π.gamma (π.pl v) s * Hd.eval y = e * y ^ m * (π.euler (π.pl v)).eval y
def Z9c : Prop := LocalCorrespondence.LLC → LocEx → FamilySequenceLimitLemma → FamilySequenceLimitCorollary → CriticalFormLemma → HeckePolynomialsCoprime → Tame → LocWell → TwEx → LamEx → Dens → MeasEx → ForallFamiliesOverLimitField fun p _ B L A _ X =>
  ∀ star S T w (η : L.toSubgroup →ₜ* ℤ_[p]ˣ) (Θ Θ' : Iwasawa A (Cl L.toSubgroup S)), IsMod B L star S T → X.S₀ ⊆ S → X.HasMeasuresAt S → w ∈ S → w ∉ T →
  w.IsDeep L → (w ∈ X.S₀ → X.Toral w) → UnrOut (pPlaces p) η →
  IsPushforwardZetaMeasure X star S T η (toCl _ S) Θ → IsPushforwardZetaMeasure X star S (T ∪ w.prime L) η (toCl _ S) Θ' → Associated Θ' Θ
def G_flip {p : ℕ} [Fact p.Prime] (B : Base p) : Prop :=
  ∀ (L : LimitField p) (A : Type) [CommRing A] (X : Family B L A) c (hc : X.Polarised c), X.HasMeasures →
    ∀ star η, IsCentral c η → ∀ S (hS : ∀ w, c • w ∈ S → w ∈ S), IsLevel L S → X.S₀ ⊆ S →
    (∀ w ∈ S, w ∉ pPlaces p → w.IsDeep L) →
    Associated (X.meas star S η (toCl L S))
      (Iwasawa.push A (Cl.conj (K := L.toSubgroup) (L := L.toSubgroup) c hc.conj_mem hS)⁻¹ (X.meas star S η (toCl L S)))
def G_sign {p : ℕ} [Fact p.Prime] (B : Base p) : Prop :=
  ∀ (L : LimitField p) (A : Type) [CommRing A] (X : Family B L A) c, X.Polarised c → X.HasMeasures →
    ∀ star η, IsCentral c η → ∀ S, (∀ w, c • w ∈ S → w ∈ S) → IsLevel L S → X.S₀ ⊆ S →
    ∀ (j : ℕ) (v : Fin j → Place p), IsReps L {w ∈ S | Inert L c w} v → (∀ i, (v i).IsDeep L) → Odd (numComplexPlaces L c + j) →
    ∀ (G : Type) [CommGroup G] [TopologicalSpace G] (γ : Cl L.toSubgroup S →ₜ* G),
      (∀ g ∈ L, γ (cl L S (c * g * c⁻¹)) = (γ (cl L S g))⁻¹) → Iwasawa.push A γ (X.meas star S η (toCl L S)) = 0
def Z9d : Prop := LocalCorrespondence.LLC → LocEx → FamilySequenceLimitLemma → FamilySequenceLimitCorollary → LocWell → TwEx → LamEx → Dens → MeasEx → Z9c → CriticalFormLemma → HeckePolynomialsCoprime → Tame →
  ForallPadicBases fun _ _ B => OneFormMeasureTheorem B → UnramifiedFactorProperty B → G_flip B
def Z9e : Prop := LocEx → FamilySequenceLimitLemma → LocWell → TwEx → MeasEx → ForallPadicBases fun _ _ B => OneFormMeasureTheorem B → ModulusCharacterProperty B → G_sign B
def KatzThetaPropertiesOfInterpolation : Prop := FamilySequenceLimitLemma → CriticalFormLemma → LocWell → Z9b → ForallPadicBases fun _ _ B => OneFormMeasureTheorem B → G_flip B → G_sign B → KatzThetaProperties B
end ArtinGalois.ZZ
