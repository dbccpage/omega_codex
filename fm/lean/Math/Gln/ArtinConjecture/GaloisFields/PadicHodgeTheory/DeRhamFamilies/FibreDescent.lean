import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DualNumberPoints.Assembly
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.Hypotheses
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter
open scoped TensorProduct
namespace ArtinGalois.IwasawaControlTateDuality
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open ArtinGalois.DeRhamFamilies ArtinGalois.DualNumberPointsTangent ArtinGalois.DeRhamExtensionStatements ArtinGalois.TriangularDeRhamStatements ArtinGalois.DualNumberDeRhamStep ArtinGalois.DualNumberFamilyDerivative

def NoEpsForm {U : Type} [AddCommGroup U] [Module (Qp p) U] (H : Subgroup (Γ p))
    (ρ : Γ p → Module.End (Qp p) U) : Prop :=
  ∀ φ : Module.Dual (Qp p) U, (∀ g ∈ H, ∀ u, φ (ρ g u) = (epsL g : Qp p) * φ u) → φ = 0

section Coch
variable {U : Type} [AddCommGroup U] [Module (Qp p) U]

def Z2 (H : Subgroup (Γ p)) (ρ : Γ p → Module.End (Qp p) U) : Set (Γ p → Γ p → U) :=
  {c | (∀ a ∈ H, ∀ b ∈ H, ∀ d ∈ H, ρ a (c b d) - c (a * b) d + c a (b * d) - c a b = 0) ∧
    ∀ φ : Module.Dual (Qp p) U,
      ContinuousOn (fun x : Γ p × Γ p => φ (c x.1 x.2)) ((H : Set (Γ p)) ×ˢ (H : Set (Γ p)))}

def d1 (ρ : Γ p → Module.End (Qp p) U) (b : Γ p → U) : Γ p → Γ p → U :=
  fun x y => ρ x (b y) - b (x * y) + b x

def HasCoordinatesInField {d : ℕ} (E : IntermediateField ℚ_[p] (Qp p)) (bs : Module.Basis (Fin d) (Qp p) U) (v : U) : Prop :=
  ∀ i, bs.repr v i ∈ E

def RatRep {d : ℕ} (H : Subgroup (Γ p)) (E : IntermediateField ℚ_[p] (Qp p)) (bs : Module.Basis (Fin d) (Qp p) U)
    (ρ : Γ p → Module.End (Qp p) U) : Prop :=
  ∀ g ∈ H, ∀ i j, LinearMap.toMatrix bs bs (ρ g) i j ∈ E

def H2VanE {d : ℕ} (H : Subgroup (Γ p)) (ρ : Γ p → Module.End (Qp p) U) (bs : Module.Basis (Fin d) (Qp p) U)
    (E : IntermediateField ℚ_[p] (Qp p)) : Prop :=
  ∀ c ∈ Z2 H ρ, (∀ x ∈ H, ∀ y ∈ H, HasCoordinatesInField E bs (c x y)) →
    ∃ b : Γ p → U, (∀ x ∈ H, HasCoordinatesInField E bs (b x)) ∧ (∀ φ : Module.Dual (Qp p) U, ContinuousOn (fun x => φ (b x)) H) ∧
      ∀ x ∈ H, ∀ y ∈ H, c x y = d1 ρ b x y
end Coch

def Desc : Prop :=
  ∀ (f : ℕ) (σ : Type) [Fintype σ] (L : Layer p f σ) (U : Type) [AddCommGroup U] [Module (Qp p) U]
    [FiniteDimensional (Qp p) U] (ρ : Γ p → Module.End (Qp p) U) (χ : Chars p σ) (d : ℕ)
    (bs : Module.Basis (Fin d) (Qp p) U), 0 < f → IsRep L.H ρ →
    ∀ c ∈ Z1 L.H (twist ρ (L.μ χ)), ∃ E : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] E ∧
      RatRep L.H E bs (twist ρ (L.μ χ)) ∧ ∀ g ∈ L.H, HasCoordinatesInField E bs (c g)

def H2E : Prop :=
  ∀ (f : ℕ) (σ : Type) [Fintype σ] (L : Layer p f σ) (U : Type) [AddCommGroup U] [Module (Qp p) U]
    [FiniteDimensional (Qp p) U] (ρ : Γ p → Module.End (Qp p) U) (χ : Chars p σ) (d : ℕ)
    (bs : Module.Basis (Fin d) (Qp p) U) (E : IntermediateField ℚ_[p] (Qp p)), FiniteDimensional ℚ_[p] E →
    0 < f → IsRep L.H ρ → RatRep L.H E bs (twist ρ (L.μ χ)) → NoEpsForm L.H (twist ρ (L.μ χ)) →
      H2VanE L.H (twist ρ (L.μ χ)) bs E

def IwasawaControl : Prop :=
  ∀ (f : ℕ) (σ : Type) [Fintype σ] (L : Layer p f σ) (U : Type) [AddCommGroup U] [Module (Qp p) U]
    [FiniteDimensional (Qp p) U] (ρ : Γ p → Module.End (Qp p) U) (χ : Chars p σ) (d : ℕ)
    (bs : Module.Basis (Fin d) (Qp p) U) (E : IntermediateField ℚ_[p] (Qp p)), FiniteDimensional ℚ_[p] E →
    0 < f → IsRep L.H ρ → RatRep L.H E bs (twist ρ (L.μ χ)) → H2VanE L.H (twist ρ (L.μ χ)) bs E →
      ∀ c ∈ Z1 L.H (twist ρ (L.μ χ)), (∀ g ∈ L.H, HasCoordinatesInField E bs (c g)) → ∃ c' : Chars p σ → Γ p → U,
        IsFamily L.H (L.π L.w₀) (twist ρ L.μ₀) c' ∧ c - c' χ ∈ B1 L.H (twist ρ (L.μ χ))

def TateEuler : Prop :=
  ∀ (H : Subgroup (Γ p)) (U : Type) [AddCommGroup U] [Module (Qp p) U] [FiniteDimensional (Qp p) U]
    (ρ : Γ p → Module.End (Qp p) U), IsOpen (H : Set (Γ p)) → IsRep H ρ →
    Module.finrank (Qp p) (ArtinGalois.TateSenFontaineInputs.H1 H ρ) = H.index * Module.finrank (Qp p) U +
      Module.finrank (Qp p) (ArtinGalois.TateSenFontaineInputs.galoisInvariantsSpan₂ H ρ) + Module.finrank (Qp p) (ArtinGalois.TateSenFontaineInputs.galoisInvariantsSpan₂ H (ArtinGalois.TateSenFontaineInputs.tateDualRep ρ))

def TateDualityNondegenerate : Prop :=
  ∀ (H : Subgroup (Γ p)) (U : Type) [AddCommGroup U] [Module (Qp p) U] [FiniteDimensional (Qp p) U]
    (ρ : Γ p → Module.End (Qp p) U), IsOpen (H : Set (Γ p)) → IsRep H ρ →
    ∀ c ∈ Z1 H ρ, (∀ c' ∈ Z1 H (ArtinGalois.TateSenFontaineInputs.tateDualRep ρ), ArtinGalois.TateSenFontaineInputs.IsContinuousTwoCoboundary₂ H (ArtinGalois.TateSenFontaineInputs.cup ρ c c')) → c ∈ B1 H ρ

def DualNumberBaseChangeInjective : Prop :=
  ∀ (f : ℕ) (σ : Type) [Fintype σ] (L : Layer p f σ) (U : Type) [AddCommGroup U] [Module (Qp p) U]
    [FiniteDimensional (Qp p) U] (ρ : Γ p → Module.End (Qp p) U) (n : ℕ) (η : Fin n → Γ p → (Qp p)ˣ)
    (χ : Chars p σ) (lam : σ → Qp p), IsRep L.H ρ → Tri L.H ρ η →
    (∀ i, ∃ g ∈ L.H, (η i * L.μ χ) g ≠ epsL g) →
    ∀ (k : ℕ) (cs : Fin k → Chars p σ → Γ p → U) (cs' : Fin k → Γ p → U) (s s' : Fin k → Qp p),
      (∀ j, IsFamily L.H (L.π L.w₀) (twist ρ L.μ₀) (cs j)) → (∀ j, DerFamE L.H lam (cs j) χ (cs' j)) →
      (fun g => (∑ j, s j • cs j χ g, ∑ j, (s' j • cs j χ g + s j • cs' j g))) ∈
        B1 L.H (dn ρ (L.μ χ) (lamHom (L.π L.w₀) lam)) →
      ∃ (m : ℕ) (ns : Fin m → Chars p σ → Γ p → U) (h : Fin k → Fin m → MvPowerSeries σ (Qp p)),
        (∀ l, IsFamily L.H (L.π L.w₀) (twist ρ L.μ₀) (ns l)) ∧
        (∀ j l, Bdd (h j l) ∧ ∃ E : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] E ∧ ∀ m, h j l m ∈ E) ∧
        (∀ j χ', cs j χ' - ∑ l, ev (h j l) χ' • ns l χ' ∈ B1 L.H (twist ρ (L.μ χ'))) ∧
        (∀ l, ∑ j, s j * ev (h j l) χ = 0) ∧
        ∀ l, ∑ j, (s' j * ev (h j l) χ + s j * ev (logDirectionalDerivative lam (h j l)) χ) = 0

def SerLeib : Prop :=
  ∀ (σ : Type) [Fintype σ] (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] [CompleteSpace C]
    (m : ℕ) (h : Fin m → MvPowerSeries σ (Qp p)) (a : Fin m → MvPowerSeries σ C) (r : ℝ) (lam : σ → Qp p)
    (χ : Chars p σ), 0 < r → r < 1 →
    (∀ l, Bdd (h l) ∧ ∃ E : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] E ∧ ∀ m, h l m ∈ E) →
    (∀ l, ConvOn r (a l)) → χ ∈ ball r →
    ∃ b : MvPowerSeries σ C, ConvOn r b ∧
      (∀ χ' : Chars p σ, χ' ∈ ball r → ev b χ' = ∑ l, algebraMap (Qp p) C (ev (h l) χ') * ev (a l) χ') ∧
      ev (logDirectionalDerivative (fun i => algebraMap (Qp p) C (lam i)) b) χ =
        ∑ l, (algebraMap (Qp p) C (ev (logDirectionalDerivative lam (h l)) χ) * ev (a l) χ +
          algebraMap (Qp p) C (ev (h l) χ) * ev (logDirectionalDerivative (fun i => algebraMap (Qp p) C (lam i)) (a l)) χ)
end
end ArtinGalois.IwasawaControlTateDuality

namespace ArtinGalois.PadicHodgeTateDualityStatements
def FibreDescentAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.IwasawaControlTateDuality.Desc q _
def SecondCohomologyAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.IwasawaControlTateDuality.H2E q _
def IwasawaControlAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.IwasawaControlTateDuality.IwasawaControl q _
def TateEulerC : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.IwasawaControlTateDuality.TateEuler q _
def TateDualityNondegenerateAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.IwasawaControlTateDuality.TateDualityNondegenerate q _
def BCRelC : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.IwasawaControlTateDuality.DualNumberBaseChangeInjective q _
def SerLeibC : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.IwasawaControlTateDuality.SerLeib q _
def FamilyFibreOfControl : Prop := FibreDescentAllPrimes → SecondCohomologyAllPrimes → IwasawaControlAllPrimes → FamFibreC
def TateEulerDualityOfParts : Prop := TateEulerC → TateDualityNondegenerateAllPrimes → TateEulerCharacteristicDualityAllPrimes
def KillsCoboundariesOfLeibniz : Prop := BCRelC → SerLeibC → KillsDualCoboundariesTriAllPrimes
end ArtinGalois.PadicHodgeTateDualityStatements
