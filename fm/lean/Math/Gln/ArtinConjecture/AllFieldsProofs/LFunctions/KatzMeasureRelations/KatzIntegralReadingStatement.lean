import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AdelicComparison
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Polynomial Filter
open scoped Classical
namespace ArtinAllFieldsProofs.Z.G
open ArtinSoluble ArtinSoluble.Z

variable {p : ℕ} [Fact p.Prime]

def HeadKatzRead : Prop := SUnique (p := p) → MeasureGivesBoundedForm (p := p) → KatzMeasureTransport (p := p) →
  ∀ (B : Base p), B.IsStd → GlobalClassFieldTheory → ArtinAllFieldsProofs.Z.Target → ∀ (π : Form) (S : Set QPlace), IsTriv π → π.G ≤ B.E →
  B.IsModulus false π.G S (B.P false) → ∀ [NumberField (fieldE B)] (h : fieldE B ≤ π.K),
    letI := algOf B h
    ∀ rec, IsRec π.K (levelOf π.K S) rec → ∀ Θ, ArtinAllFieldsProofs.Z.IsKatz B.ι (fieldE B) (embE B) (levelOf π.K S) Θ →
      ∀ f, IsFn π.G S f → B.katz false π S f = integ Θ (pull rec f)

end ArtinAllFieldsProofs.Z.G
