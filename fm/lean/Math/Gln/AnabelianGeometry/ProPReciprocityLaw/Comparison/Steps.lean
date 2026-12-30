import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.FibreSteps
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Steps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison
open Matrix MumfordTateTateForms.LG Family

variable {K₀ : IntermediateField ℚ ℂ} {n g p : ℕ} [Fact p.Prime]

def frame (Φ : Raw K₀ n g) (ι : ℂ ≃+* ℂ_[p]) (z y y' : Fin n → ℂ) : Mx g ℂ :=
  (LevelRing.Jm Φ (ι : ℂ →+* ℂ_[p]) z (ι ∘ Φ.y y') * (LevelRing.Jm Φ (ι : ℂ →+* ℂ_[p]) z (ι ∘ Φ.y y))⁻¹).map ι.symm *
    Φ.per y

variable (p)

def BerthelotOgus : Prop :=
  ∀ K₀ n g (Φ : Raw K₀ n g) (ι : ℂ ≃+* ℂ_[p]) r z Z (τ : ℂ ≃+* ℂ) (y y' : Fin n → ℂ) (γ : Mx g ℤ_[p])
    (φ φ' : Mx g ℤ), IsGoodFibre Φ (ι : ℂ →+* ℂ_[p]) r z Z → (∃ C, Φ.Slow (ι : ℂ →+* ℂ_[p]) C z) →
    InDisc Φ (ι : ℂ →+* ℂ_[p]) z y → InDisc Φ (ι : ℂ →+* ℂ_[p]) z y' →
    (∀ β β', IsAlgebraic ℚ_[p] (ι (null (Z y) β / null (Z y) β'))) → Count.IsInertial ι τ →
    IsTateMatrix τ (Z y) (Z y') γ → IsHom (Z y) (Z y) φ → IsHom (Z y') (Z y') φ' →
    φ'.map (Int.cast : ℤ → ℤ_[p]) * γ = γ * φ.map (Int.cast : ℤ → ℤ_[p]) →
    frame Φ ι z y y' * φ.map (Int.cast : ℤ → ℂ) = deRham Φ y' φ' * frame Φ ι z y y'

def Fontaine : Prop :=
  ∀ K₀ n g (Φ : Raw K₀ n g) (ι : ℂ ≃+* ℂ_[p]) r z Z (τ : ℂ ≃+* ℂ) (e : ℕ) (y : Fin n → ℂ)
    (w : ℕ → Fin n → ℂ), IsGoodFibre Φ (ι : ℂ →+* ℂ_[p]) r z Z → (∃ C, Φ.Slow (ι : ℂ →+* ℂ_[p]) C z) →
    InDisc Φ (ι : ℂ →+* ℂ_[p]) z y → (∀ β β', IsAlgebraic ℚ_[p] (ι (null (Z y) β / null (Z y) β'))) →
    Count.IsInertial ι τ →
    (∀ i ≤ e, InDisc Φ (ι : ℂ →+* ℂ_[p]) z (w i) ∧ IsConjugate (τ ^ i) (Z y) (Z (w i))) →
    Count.Compares ι (Z y) τ e fun i => frame Φ ι z y (w i)

end MainClauses.AnabelianReciprocity.ProP.Comparison
