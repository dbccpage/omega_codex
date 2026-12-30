import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.Statement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Polynomial Filter
open scoped Classical
namespace ArtinAllFieldsProofs.Z.G
open ArtinSoluble ArtinSoluble.Z

variable {p : ℕ} [Fact p.Prime]

def levelOf (K : IntermediateField ℚ Qb) [NumberField K] (S : Set QPlace) : Set (FinitePlaceType K) :=
  {w | ∃ v ∈ S, v.ideal.under (𝓞 K) = w.asIdeal}

abbrev algOf (B : Base p) {K : IntermediateField ℚ Qb} (h : fieldE B ≤ K) : Algebra (fieldE B) K :=
  (IntermediateField.inclusion h).toRingHom.toAlgebra

section integ
variable {G : Type} [CommGroup G] [TopologicalSpace G]

def HasInt (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) (f : G → ℂ_[p]) (v : ℂ_[p]) : Prop :=
  ∀ (n : ℕ) (U : OpenSubgroup G), (∀ g, ∀ u ∈ U, ‖f (g * u) - f g‖ ≤ (p : ℝ)⁻¹ ^ n) →
    ‖(ArtinSoluble.Iwasawa.proj U θ).coeff.sum (fun g a => (a : ℂ_[p]) * f g.out) - v‖ ≤ (p : ℝ)⁻¹ ^ n

def integ (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) (f : G → ℂ_[p]) : ℂ_[p] := Classical.epsilon (HasInt θ f)

end integ

def pull {K : IntermediateField ℚ Qb} [NumberField K] {S : Set (FinitePlaceType K)}
    (rec : ArtinAllFieldsProofs.Z.Gal K S ≃* (K.fixingSubgroup ⧸ galKer K S)) (f : GQ → ℂ_[p]) (g : ArtinAllFieldsProofs.Z.Gal K S) : ℂ_[p] :=
  f ((rec g).out : GQ)

structure CriticalValueSituation (B : Base p) (π π' : Form) (S : Set QPlace) (χ' : GQ → ℂ_[p])
    (rec : ArtinAllFieldsProofs.Z.Gal π'.K (levelOf π'.K S) ≃* (π'.K.fixingSubgroup ⧸ galKer π'.K (levelOf π'.K S)))
    (χ : ArtinAllFieldsProofs.Z.Gal π'.K (levelOf π'.K S) →* ℂ_[p]ˣ) : Prop where
  period : B.Ω = periodOf B.ι B.E (B.type false) 1
  triv : IsTriv π
  le : π.G ≤ B.E
  modulus : B.IsModulus false π.G S (B.P false)
  isRec : IsRec π'.K (levelOf π'.K S) rec
  char : IsChar π.G S χ'
  twist : π.IsTwist B.ι χ' π'
  critical : π'.Critical (B.type false)
  read : ∀ g, (χ g : ℂ_[p]) = pull rec χ' g

def ExtensionOfBaseTotallyComplex : Prop := ∀ (B : Base p) (K : IntermediateField ℚ Qb) [NumberField K],
  K.fixingSubgroup ≤ B.E → fieldE B ≤ K ∧ IsTotallyComplex K

def ModulusIsLevel : Prop := ∀ (B : Base p) [NumberField (fieldE B)] (K : IntermediateField ℚ Qb) [NumberField K]
  (h : fieldE B ≤ K) (S : Set QPlace), B.IsModulus false K.fixingSubgroup S (B.P false) →
    letI := algOf B h
    ArtinAllFieldsProofs.Z.IsLevel B.ι (fieldE B) (embE B) K (levelOf K S)

def AdelicCharOfGaloisChar : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] (S : Set QPlace)
  (rec : ArtinAllFieldsProofs.Z.Gal K (levelOf K S) ≃* (K.fixingSubgroup ⧸ galKer K (levelOf K S))), IsRec K (levelOf K S) rec →
    ∀ χ' : GQ → ℂ_[p], IsChar K.fixingSubgroup S χ' →
      ∃ χ : ArtinAllFieldsProofs.Z.Gal K (levelOf K S) →* ℂ_[p]ˣ, ArtinAllFieldsProofs.Z.Cont χ ∧ ∀ g, (χ g : ℂ_[p]) = pull rec χ' g

def CharIntegralEqValue : Prop := ∀ (K : Type) [Field K] [NumberField K] (S : Set (FinitePlaceType K))
  (Θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) (ArtinAllFieldsProofs.Z.Gal K S)) (χ : ArtinAllFieldsProofs.Z.Gal K S →* ℂ_[p]ˣ), ArtinAllFieldsProofs.Z.Cont χ →
    integ Θ (fun g => (χ g : ℂ_[p])) = ArtinAllFieldsProofs.Z.val Θ χ

def MeasureGivesBoundedForm : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] (S : Set QPlace)
  (rec : ArtinAllFieldsProofs.Z.Gal K (levelOf K S) ≃* (K.fixingSubgroup ⧸ galKer K (levelOf K S))), IsRec K (levelOf K S) rec →
    ∀ Θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) (ArtinAllFieldsProofs.Z.Gal K (levelOf K S)), ∃ θ : (GQ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p],
      (∀ f, IsFn K.fixingSubgroup S f → θ f = integ Θ (pull rec f)) ∧
      ∀ f, IsFn K.fixingSubgroup S f → ∀ r : ℝ, (∀ g ∈ K.fixingSubgroup, ‖f g‖ ≤ r) → ‖θ f‖ ≤ r

def CriticalWeightsAgree : Prop := ∀ (B : Base p) (π π' : Form) (S : Set QPlace) χ' rec χ, CriticalValueSituation B π π' S χ' rec χ →
  ∀ [NumberField (fieldE B)] (h : fieldE B ≤ π'.K),
    letI := algOf B h
    ∃ k, ArtinAllFieldsProofs.Z.IsCrit B.ι (fieldE B) (embE B) χ k ∧
      π'.Per B.ι (B.type false) (fun _ => B.Ω) = ArtinAllFieldsProofs.Z.Per B.ι (fieldE B) (embE B) (K := π'.K) k

def EulerFactorsAgree : Prop := ∀ (B : Base p) (π π' : Form) (S : Set QPlace) χ' rec χ, CriticalValueSituation B π π' S χ' rec χ →
  ∀ᶠ s in ArtinAllFieldsProofs.Z.far, HasProd (fun w : {w // w ∉ π'.pl '' S} =>
    ((π'.euler w.1).eval (((LocalCorrespondence.lf w.1).q : ℂ) ^ (-s)))⁻¹) (ArtinAllFieldsProofs.Z.PartialLFunction₂ B.ι (levelOf π'.K S) χ s)

def GammaFactorsAgree : Prop := ∀ (B : Base p) (π π' : Form) (S : Set QPlace) χ' rec χ, CriticalValueSituation B π π' S χ' rec χ →
  ∀ k, ArtinAllFieldsProofs.Z.IsAlg B.ι χ k → ∀ v ∈ B.P false, ∀ᶠ s in ArtinAllFieldsProofs.Z.far,
    π'.gamma (π'.pl v) s = ArtinAllFieldsProofs.Z.gamma (π'.pl v) (ArtinAllFieldsProofs.Z.smoothCharacterAt B.ι (levelOf π'.K S) χ k (π'.pl v)) s

def CriticalValuesAgree : Prop := ∀ (B : Base p) (π π' : Form) (S : Set QPlace) χ' rec χ, CriticalValueSituation B π π' S χ' rec χ →
  ∀ [NumberField (fieldE B)] (h : fieldE B ≤ π'.K) k,
    letI := algOf B h
    ArtinAllFieldsProofs.Z.IsCrit B.ι (fieldE B) (embE B) χ k →
    π'.Per B.ι (B.type false) (fun _ => B.Ω) = ArtinAllFieldsProofs.Z.Per B.ι (fieldE B) (embE B) (K := π'.K) k →
    ∀ F : ℂ → ℂ, Differentiable ℂ F →
      (∀ᶠ s in ArtinAllFieldsProofs.Z.far, F s = ArtinAllFieldsProofs.Z.bracket B.ι (fieldE B) (embE B) (levelOf π'.K S) χ k s) →
      π'.IsBracket S (B.P false) F ∧
        π'.Val B.ι (B.type false) (fun _ => B.Ω) S (B.P false) = ArtinAllFieldsProofs.Z.Per B.ι (fieldE B) (embE B) (K := π'.K) k * B.ι (F 0)

def TrivExists : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K], ∃ π : Form, IsTriv π ∧ π.K = K

def KatzMeasureTransport : Prop := ∀ (B : Base p), B.IsStd → GlobalClassFieldTheory → ∀ (π : Form) (S : Set QPlace), IsTriv π → π.G ≤ B.E →
  B.IsModulus false π.G S (B.P false) → ∀ [NumberField (fieldE B)] (h : fieldE B ≤ π.K),
    letI := algOf B h
    ∀ rec, IsRec π.K (levelOf π.K S) rec → ∀ Θ, ArtinAllFieldsProofs.Z.IsKatz B.ι (fieldE B) (embE B) (levelOf π.K S) Θ →
      ∀ θ : (GQ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], (∀ f, IsFn π.G S f → θ f = integ Θ (pull rec f)) →
        B.IsKatz false π S (B.P false) θ

def CriticalCharFromTwist : Prop := ∀ (B : Base p), B.IsStd → ∀ (π : Form) (S : Set QPlace), IsTriv π → π.G ≤ B.E →
  B.IsModulus false π.G S (B.P false) → ∀ [NumberField (fieldE B)] (h : fieldE B ≤ π.K),
    letI := algOf B h
    ∀ rec, IsRec π.K (levelOf π.K S) rec → ∀ χ, ArtinAllFieldsProofs.Z.Cont χ → ∀ k, ArtinAllFieldsProofs.Z.IsCrit B.ι (fieldE B) (embE B) χ k →
      ∃ χ' π', IsChar π.G S χ' ∧ (∀ g, (χ g : ℂ_[p]) = pull rec χ' g) ∧ π.IsTwist B.ι χ' π' ∧
        π'.Critical (B.type false)

def CriticalCharsDetermine : Prop := ∀ (B : Base p), B.IsStd → ∀ (π : Form) (S : Set QPlace), IsTriv π → π.G ≤ B.E →
  B.IsModulus false π.G S (B.P false) → ∀ [NumberField (fieldE B)] (h : fieldE B ≤ π.K),
    letI := algOf B h
    ∀ rec, IsRec π.K (levelOf π.K S) rec → ∀ θ θ' : (GQ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p],
      (∀ f, IsFn π.G S f → ∀ r : ℝ, (∀ g ∈ π.G, ‖f g‖ ≤ r) → ‖θ f‖ ≤ r) →
      (∀ f, IsFn π.G S f → ∀ r : ℝ, (∀ g ∈ π.G, ‖f g‖ ≤ r) → ‖θ' f‖ ≤ r) →
      (∀ χ' χ, IsChar π.G S χ' → (∀ g, (χ g : ℂ_[p]) = pull rec χ' g) →
        (∃ k, ArtinAllFieldsProofs.Z.IsCrit B.ι (fieldE B) (embE B) χ k) → θ χ' = θ' χ') →
      ∀ f, IsFn π.G S f → θ f = θ' f

def IntPush : Prop := ∀ (K : Type) [Field K] [NumberField K] (S S' : Set (FinitePlaceType K))
  (φ : ArtinAllFieldsProofs.Z.Gal K S' →ₜ* ArtinAllFieldsProofs.Z.Gal K S) (Θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) (ArtinAllFieldsProofs.Z.Gal K S')) (F : ArtinAllFieldsProofs.Z.Gal K S → ℂ_[p]),
    Continuous F → integ (ArtinSoluble.Iwasawa.push (ArtinSoluble.Z.K.Witt p) φ Θ) F = integ Θ (F ∘ φ)

def IntDirac : Prop := ∀ (K : Type) [Field K] [NumberField K] (S : Set (FinitePlaceType K))
  (Θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) (ArtinAllFieldsProofs.Z.Gal K S)) (g : ArtinAllFieldsProofs.Z.Gal K S) (F : ArtinAllFieldsProofs.Z.Gal K S → ℂ_[p]), Continuous F →
    integ ((1 - ArtinSoluble.Iwasawa.of (ArtinSoluble.Z.K.Witt p) g) * Θ) F = integ Θ F - integ Θ (fun x => F (g * x))

def SExist : Prop := ∀ (B : Base p), B.IsStd → GlobalClassFieldTheory → ArtinAllFieldsProofs.Z.Target → ∀ (π : Form) S, IsTriv π → π.G ≤ B.E →
  B.IsModulus false π.G S (B.P false) → ∃ θ, B.IsKatz false π S (B.P false) θ

def SUnique : Prop := ∀ (B : Base p), B.IsStd → GlobalClassFieldTheory → ArtinAllFieldsProofs.Z.Target → ∀ (π : Form) S, IsTriv π → π.G ≤ B.E →
  B.IsModulus false π.G S (B.P false) → ∀ θ, B.IsKatz false π S (B.P false) θ → ∀ f, IsFn π.G S f →
    θ f = B.katz false π S f

def SIntegral : Prop := ∀ (B : Base p), B.IsStd → GlobalClassFieldTheory → ArtinAllFieldsProofs.Z.Target → ∀ (π : Form) S, IsTriv π → π.G ≤ B.E →
  B.IsModulus false π.G S (B.P false) → ∀ f, IsFn π.G S f → (∀ g ∈ π.G, f g ∈ WittSubring p) → B.katz false π S f ∈ WittSubring p

def NormCompatibilityStatement : Prop := ∀ (B : Base p), B.IsStd → GlobalClassFieldTheory → ArtinAllFieldsProofs.Z.Target → ∀ (π : Form) S, IsTriv π → π.G ≤ B.E →
  B.IsModulus false π.G S (B.P false) → ∀ v ∉ S, ∀ φ, IsFrob π.G v φ → ∀ f, IsFn π.G S f →
    B.katz false π (S ∪ primeOf π.G v) f =
      ∑ i ∈ Finset.range (π.N + 1), (π.H B.ι v).coeff i * B.katz false π S fun g => f (φ ^ i * g)

def SArtin : Prop := ∀ (B : Base p), B.IsStd → GlobalClassFieldTheory → ArtinAllFieldsProofs.Z.Target → ∀ (G G₁ : Subgroup GQ), G ≤ B.E →
  G₁ ≤ G → ∃ u : ℂ_[p], u ^ 4 = 1 ∧
    ∀ (π π₁ : Form) S χ, IsTriv π → IsTriv π₁ → π.G = G → π₁.G = G₁ → B.IsModulus false G S (B.P false) →
      IsChar G S χ → π.IsBC π₁ → ∀ (I : Type) [Fintype I] (α : I → GQ → ℂ_[p]), Fintype.card I = G₁.relIndex G →
        (∀ i, IsChar G S (α i) ∧ ∀ g ∈ G₁, α i g = 1) → (∀ i j, i ≠ j → ∃ g ∈ G, α i g ≠ α j g) →
        B.katz false π₁ S χ = u ^ π.N * ∏ i, B.katz false π S (χ * α i)

theorem bridge_of (hE : SExist (p := p)) (hU : SUnique (p := p)) (hI : SIntegral (p := p)) (hN : NormCompatibilityStatement (p := p))
    (hA : SArtin (p := p)) (B : Base p) (hB : B.IsStd) (hC : GlobalClassFieldTheory) (hT : ArtinAllFieldsProofs.Z.Target) : KatzMeasureTheorem B where
  isKatz π S h1 h2 h3 := Classical.epsilon_spec (hE B hB hC hT π S h1 h2 h3)
  unique π S h1 h2 h3 := hU B hB hC hT π S h1 h2 h3
  integral π S h1 h2 h3 := hI B hB hC hT π S h1 h2 h3
  norm π S h1 h2 h3 := hN B hB hC hT π S h1 h2 h3
  artin G G₁ h1 h2 := hA B hB hC hT G G₁ h1 h2

theorem bridge_holds (hE : SExist (p := p)) (hU : SUnique (p := p)) (hI : SIntegral (p := p)) (hN : NormCompatibilityStatement (p := p))
    (hA : SArtin (p := p)) : Bridge (p := p) := fun B hB hC hT => bridge_of hE hU hI hN hA B hB hC hT

def CriticalValuesReduction : Prop := EulerFactorsAgree (p := p) → GammaFactorsAgree (p := p) → CriticalValuesAgree (p := p)
def KatzMeasureReduction : Prop := ExtensionOfBaseTotallyComplex (p := p) → ModulusIsLevel (p := p) → AdelicCharOfGaloisChar (p := p) → CharIntegralEqValue (p := p) → CriticalWeightsAgree (p := p) →
  CriticalValuesAgree (p := p) → KatzMeasureTransport (p := p)
def KatzMeasureExists : Prop := BaseIsNumberField (p := p) → StdOfBase (p := p) → ExtensionOfBaseTotallyComplex (p := p) → ModulusIsLevel (p := p) →
  MeasureGivesBoundedForm (p := p) → KatzMeasureTransport (p := p) → SExist (p := p)
def KatzMeasureUnique : Prop := SExist (p := p) → BaseIsNumberField (p := p) → ExtensionOfBaseTotallyComplex (p := p) → CriticalCharFromTwist (p := p) → CriticalCharsDetermine (p := p) →
  SUnique (p := p)
def KatzMeasureIntegral : Prop := SExist (p := p) → SUnique (p := p) → BaseIsNumberField (p := p) → ExtensionOfBaseTotallyComplex (p := p) → ModulusIsLevel (p := p) →
  MeasureGivesBoundedForm (p := p) → KatzMeasureTransport (p := p) → SIntegral (p := p)
def KatzMeasureNormRelation : Prop := SExist (p := p) → SUnique (p := p) → BaseIsNumberField (p := p) → StdOfBase (p := p) → ExtensionOfBaseTotallyComplex (p := p) →
  ModulusIsLevel (p := p) → MeasureGivesBoundedForm (p := p) → KatzMeasureTransport (p := p) → IntPush (p := p) → IntDirac (p := p) → NormCompatibilityStatement (p := p)
def KatzMeasureArtinFormalism : Prop := SExist (p := p) → SUnique (p := p) → BaseIsNumberField (p := p) → StdOfBase (p := p) → ExtensionOfBaseTotallyComplex (p := p) →
  ModulusIsLevel (p := p) → AdelicCharOfGaloisChar (p := p) → CharIntegralEqValue (p := p) → MeasureGivesBoundedForm (p := p) → KatzMeasureTransport (p := p) → SArtin (p := p)

theorem bridge_join (n1 : BaseIsNumberField (p := p)) (n2 : StdOfBase (p := p)) (n3 : ExtensionOfBaseTotallyComplex (p := p)) (n4 : ModulusIsLevel (p := p))
    (n5 : AdelicCharOfGaloisChar (p := p)) (n6 : CharIntegralEqValue (p := p)) (n7 : MeasureGivesBoundedForm (p := p)) (n8 : CriticalWeightsAgree (p := p))
    (n9 : EulerFactorsAgree (p := p)) (n10 : GammaFactorsAgree (p := p)) (n11 : CriticalCharFromTwist (p := p)) (n12 : CriticalCharsDetermine (p := p))
    (n13 : IntPush (p := p)) (n14 : IntDirac (p := p)) (c1 : CriticalValuesReduction (p := p)) (c2 : KatzMeasureReduction (p := p))
    (c3 : KatzMeasureExists (p := p)) (c4 : KatzMeasureUnique (p := p)) (c5 : KatzMeasureNormRelation (p := p)) (c6 : KatzMeasureArtinFormalism (p := p))
    (c7 : KatzMeasureIntegral (p := p)) :
    Bridge (p := p) :=
  have v := c1 n9 n10
  have k := c2 n3 n4 n5 n6 n8 v
  have e := c3 n1 n2 n3 n4 n7 k
  have u := c4 e n1 n3 n11 n12
  bridge_holds e u (c7 e u n1 n3 n4 n7 k) (c5 e u n1 n2 n3 n4 n7 k n13 n14) (c6 e u n1 n2 n3 n4 n5 n6 n7 k)

end ArtinAllFieldsProofs.Z.G
