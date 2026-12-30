import Gln.ArtinConjecture.GaloisFields.LFunctions.Doubling.ClosedLocalStatements
set_option autoImplicit false
open MeasureTheory Matrix Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.TDbl
open LocalCorrespondence ArtinGalois.AutZ
variable {x : LF} {n : ℕ}

def ConvBd3 : Prop := ∀ (D : Ms x) (σ τ : Irr x n) (B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ) (μ : Measure (x.G n)) (c : x.Kˣ)
  (χ : x.Kˣ →* ℂˣ) (φ φ' : (Fin n → Fin n → x.K) → ℂ) (a : σ.V) (b : τ.V) (θ e : ℝ),
  0 < n → μ.IsHaarMeasure → IsInvariantPairing σ τ B → Continuous χ → θ < 1 / 2 → SphBdT2 D θ (fun g => B (σ.π g a) b) →
  IsMatrixSchwartz φ → IsMatrixSchwartz φ' → (∀ t, ‖(χ t : ℂ)‖ = ‖(t : x.K)‖ ^ e) →
  ((n : ℝ) / 2 - (1 / 2 - max θ 0) < e →
    Integrable (fun g => φ g.val * (χ (GeneralLinearGroup.det g) : ℂ) * B (σ.π g a) b) μ) ∧
  (e = n / 2 → Integrable (LocalDoublingIntegrand c χ φ (godementJacquetFourier D φ') fun g => B (σ.π g a) b) (μ.prod μ))

def ConvBd3All : Prop := ∀ (x : LF) (n : ℕ), @ConvBd3 x n
def DblConvJ3 : Prop := ∀ (x : LF) (n : ℕ), @CoefBd2 x n → @ConvBd3 x n → @DblConv2 x n
def LocalDoublingFactorizationContOfConv : Prop := ∀ (x : LF) (n : ℕ), @LocalDoublingUnfolding x n → @CoefBd2 x n → @ConvBd3 x n → GodementJacquetLocal → @LocalDoublingFactorizationCont x n
def UnramifiedZetaValueOfConvergence : Prop := ∀ (x : LF) (n : ℕ), GodementJacquetUnramified → @CoefBd2 x n → @ConvBd3 x n → @UnramifiedSplitZetaIntegral x n

end ArtinGalois.TDbl
