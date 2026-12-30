import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.RankOneKatzMeasure.Lemmas
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.StandardData
set_option autoImplicit false

noncomputable section
namespace ArtinAllFieldsProofs.C
open ArtinSoluble ArtinSoluble.Z ArtinSoluble.C Filter Iwasawa System MatRep IsLocalRing

def Holds {p : ℕ} [Fact p.Prime] (B : Base p) (star : Bool) (E : ImagQuad p) (W : Type) [CommRing W] [Algebra ℤ_[p] W]
    (x : W →+* Ultra ℂ_[p]) (K : LimitField p) (π : ℕ → Form) (S : Set (Place p)) : Prop :=
  ∀ (R : Type) [CommRing R] [CA.IsCNL R] [Algebra W R] [IsLocalHom (algebraMap W R)] (χ : K.toSubgroup →* Rˣ),
    (MatRep.ofChar χ).IsRep R S → (∀ g, (χ g : R) ^ 2 - 1 ∈ maximalIdeal R) →
    (∃ ω : K.toSubgroup →ₜ* ℤ_[p]ˣ, (∀ g, ω g ^ 2 = 1) ∧
      ∀ g, (χ g : R) - algebraMap W R (algebraMap ℤ_[p] W (ω g)) ∈ maximalIdeal R) ∧
    ∀ ω : K.toSubgroup →ₜ* ℤ_[p]ˣ, (∀ g, ω g ^ 2 = 1) →
      (∀ g, (χ g : R) - algebraMap W R (algebraMap ℤ_[p] W (ω g)) ∈ maximalIdeal R) →
      ∃ θ : Iwasawa W (Cl K.toSubgroup S), B.IsMeas star π S x (fun g => ofZp p (ω g)) (toCl K.toSubgroup S) θ ∧
        (∃ f : Iwasawa W (Cl K.toSubgroup S) →ₐ[W] R,
          ∀ g, f (of W (toCl _ S g)) * algebraMap W R (algebraMap ℤ_[p] W (ω g)) = χ g) ∧
        ∀ f : Iwasawa W (Cl K.toSubgroup S) →ₐ[W] R,
          (∀ g, f (of W (toCl _ S g)) * algebraMap W R (algebraMap ℤ_[p] W (ω g)) = χ g) →
          Associated (f θ) ((MatRep.ofChar χ).SelmerDeterminant R E S)

def ThetaXiComparison {p : ℕ} [Fact p.Prime] (B : Base p) : Prop :=
  ∀ (star : Bool) (E : ImagQuad p), Fits B star E →
  ∀ (W : Type) [CommRing W] [CA.IsCNL W] [PComplete p W] [Algebra ℤ_[p] W] (x : W →+* Ultra ℂ_[p]), IsCoeff x →
  ∀ K : LimitField p, K ≤ E.E → (∀ g ∈ K, (p : ℤ_[p]) ∣ eps p g - 1) →
  ∀ π : ℕ → Form, IsFieldSeq K.toSubgroup (fun m => (π m).G) → (∀ᶠ m in NatHyperfilter, (π m).IsPadicAvatar B.ι 1) →
  ∀ S, IsLevel K S → Holds B star E W x K π S

def ThetaXiFixedCoefficients {p : ℕ} [Fact p.Prime] (B : Base p) : Prop :=
  ∀ (star : Bool) (E : ImagQuad p), Fits B star E →
  ∀ (W : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [CA.IsCNL W] [PComplete p W] [Algebra ℤ_[p] W]
    (y : W →+* ℂ_[p]), Function.Injective y → (∀ a : WittSubring p, (a : ℂ_[p]) ∈ y.range) → (∀ a, IsIntegral (WittSubring p) (y a)) →
  let x : W →+* Ultra ℂ_[p] := (algebraMap ℂ_[p] (Ultra ℂ_[p])).comp y
  ∀ K : LimitField p, IsFixedField K.toSubgroup → K ≤ E.E → (∀ g ∈ K, (p : ℤ_[p]) ∣ eps p g - 1) →
  ∀ π : ℕ → Form, IsFieldSeq K.toSubgroup (fun m => (π m).G) → (∀ᶠ m in NatHyperfilter, (π m).IsPadicAvatar B.ι 1) →
  ∀ S, IsLevel K S → (∀ w ∈ S, w.IsFixed) → Holds B star E W x K π S

def Spec : Prop := ∀ {p : ℕ} [Fact p.Prime] (B : Base p), KatzTypeMainConjecture B → ThetaXiComparison B

def FixedZ : Prop := ∀ {p : ℕ} [Fact p.Prime] (B : Base p), RankOneKatzMeasure B → KatzTypeMainConjecture B → ThetaXiFixedCoefficients B

def Main : Prop := ∀ {p : ℕ} [Fact p.Prime] (B : Base p), B.IsStd → ThetaXiComparison B ∧ ThetaXiFixedCoefficients B

end ArtinAllFieldsProofs.C
