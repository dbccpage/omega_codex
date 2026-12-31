import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasure.Lemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter
open scoped Classical
namespace ArtinAllFieldsProofs.Z.U

def HeadProfinite : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (S : Set (FinitePlaceType K)),
    CompactSpace (Gal K S) ∧ T2Space (Gal K S) ∧ TotallyDisconnectedSpace (Gal K S)

def HeadVal : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G H : Type) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [TotallyDisconnectedSpace H] (χ : G →* ℂ_[p]ˣ), Cont χ →
    (∀ θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G, HasVal θ χ (val θ χ)) ∧
    (∀ θ θ' : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G, val (θ * θ') χ = val θ χ * val θ' χ) ∧
    (∀ θ θ' : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G, val (θ + θ') χ = val θ χ + val θ' χ) ∧
    (∀ θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G, val (-θ) χ = -val θ χ) ∧
    val (1 : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) χ = 1 ∧
    (∀ g, val (ArtinSoluble.Iwasawa.of (ArtinSoluble.Z.K.Witt p) g) χ = χ g) ∧
    (∀ (φ : H →ₜ* G) (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) H), val (ArtinSoluble.Iwasawa.push (ArtinSoluble.Z.K.Witt p) φ θ) χ = val θ (χ.comp φ.toMonoidHom))

def HeadDense : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (lam : G →* ℂ_[p]ˣ), Cont lam → ∀ θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G,
    (∀ ε : G →* ℂ_[p]ˣ, Cont ε → (∃ n : ℕ, 0 < n ∧ ∀ g, ε g ^ n = 1) → val θ (lam * ε) = 0) → θ = 0

def k12 (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ) (K : Type) [Field K] [NumberField K] [Algebra E K]
    (σ : K →+* ℂ) : ℤ := if σ ∈ Φ E ιE K then 12 else -12

def HeadHecke : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ), Module.finrank ℚ E = 2 → IsTotallyComplex E →
    ∃ ω : (FiniteAdeles₆ E)ˣ →* ℂˣ, IsLocallyConstant (fun y => (ω y : ℂ)) ∧
      (∀ y : (FiniteAdeles₆ E)ˣ, (∀ w, Valued.v (y.val w) = 1) → ω y = 1) ∧
      ∀ a : Eˣ, (ω (Units.map (algebraMap E (FiniteAdeles₆ E)).toMonoidHom a) : ℂ) =
        (ComplexEmbedding.conjugate ιE a / ιE a) ^ 12

def HeadLambda : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ), Std ι E ιE →
    ∀ (K : Type) [Field K] [NumberField K] [Algebra E K] (S : Set (FinitePlaceType K)), IsLevel ι E ιE K S →
      ∃ lam : Gal K S →* ℂ_[p]ˣ, Cont lam ∧ ∀ ε : Gal K S →* ℂ_[p]ˣ, Cont ε → (∃ n : ℕ, 0 < n ∧ ∀ g, ε g ^ n = 1) →
        IsCrit ι E ιE (lam * ε) (k12 E ιE K)

def HeadDetermined : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ), Std ι E ιE →
    ∀ (K : Type) [Field K] [NumberField K] [Algebra E K] (S : Set (FinitePlaceType K)), IsLevel ι E ιE K S →
      ∀ Θ Θ' : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) (Gal K S),
        (∀ χ k, Cont χ → IsCrit ι E ιE χ k → val Θ χ = val Θ' χ) → Θ = Θ'

def HeadDeterminedJoin : Prop := HeadProfinite → HeadVal → HeadDense → HeadHecke → HeadLambda → HeadDetermined

def HeadUniqueJoin : Prop := HeadDetermined → HeadUnique

end ArtinAllFieldsProofs.Z.U
