import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.WhittakerFunctional
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence

def HasConductorExponent {y : LocalCorrespondence.LF} (ϖ : y.Kˣ) (f : ℕ) (ω : y.Kˣ →* ℂˣ) : Prop := 1 ≤ f ∧
  (∀ z : y.Kˣ, ArtinGalois.EllipticPrimeRank.Congr y ϖ f (z : y.K) → ω z = 1) ∧
  ∃ z : y.Kˣ, ‖(z : y.K)‖ = 1 ∧ ArtinGalois.EllipticPrimeRank.Congr y ϖ (f - 1) (z : y.K) ∧ ω z ≠ 1
def ballOne {y : LocalCorrespondence.LF} (ϖ : y.Kˣ) (f : ℕ) (b : Fin 1 → y.K) : ℂ := if ArtinGalois.EllipticPrimeRank.Congr y ϖ f (b 0) then 1 else 0

def WeilCharacterSmooth : Prop := ∀ (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a εf rr →
  ∀ (y : LocalCorrespondence.LF) (χ : LocalCorrespondence.WD y 1) (ϖ : y.Kˣ), RamanujanSelberg.Unif y.v ϖ →
    ∃ f : ℕ, ∀ w : y.W, ArtinGalois.EllipticPrimeRank.Congr y ϖ f (a y w : y.K) → LocalCorrespondence.LF.deg w = 0 → χ.ρ w = 1
def CondExSt : Prop := ∀ (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a εf rr →
  ∀ (y : LocalCorrespondence.LF) (χ : LocalCorrespondence.WD y 1) (ϖ : y.Kˣ), RamanujanSelberg.Unif y.v ϖ → IsRamifiedWeilCharacter χ →
    ∃ f : ℕ, 1 ≤ f ∧ (∀ w : y.W, ArtinGalois.EllipticPrimeRank.Congr y ϖ f (a y w : y.K) → LocalCorrespondence.LF.deg w = 0 → χ.ρ w = 1) ∧
      ∃ w : y.W, ArtinGalois.EllipticPrimeRank.Congr y ϖ (f - 1) (a y w : y.K) ∧ LocalCorrespondence.LF.deg w = 0 ∧ χ.ρ w ≠ 1
def TateRamSt : Prop := ∀ (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a εf rr →
  ∀ (y : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms y) (χ : LocalCorrespondence.WD y 1) (Φ : y.W) (ϖ : y.Kˣ) (f : ℕ), RamanujanSelberg.Unif y.v ϖ → PsiUnr D.ψ →
    LocalCorrespondence.LF.deg Φ = -1 → 1 ≤ f → (∀ w : y.W, ArtinGalois.EllipticPrimeRank.Congr y ϖ f (a y w : y.K) → LocalCorrespondence.LF.deg w = 0 → χ.ρ w = 1) →
    (∃ w : y.W, ArtinGalois.EllipticPrimeRank.Congr y ϖ (f - 1) (a y w : y.K) ∧ LocalCorrespondence.LF.deg w = 0 ∧ χ.ρ w ≠ 1) →
    ∃ c : ℂ, c ≠ 0 ∧ ∀ s : ℂ, χ.eps εf Φ D.ψ s = c * ((y.q : ℂ) ^ (-s)) ^ f
def GL1RepSt : Prop := ∀ (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a εf rr → ∀ (y : LocalCorrespondence.LF) (χ : LocalCorrespondence.WD y 1),
  ∃ (σ : LocalCorrespondence.Irr y 1) (ω : y.Kˣ →* ℂˣ), (∀ w, (χ.ρ w).det = ω (a y w)) ∧
    ∀ g v, σ.π g v = (ω (Matrix.GeneralLinearGroup.det g) : ℂ) • v
def ZetaOneSt : Prop := ∀ (y : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms y) (σ τ : LocalCorrespondence.Irr y 1) (ω : y.Kˣ →* ℂˣ) (ϖ : y.Kˣ) (f : ℕ),
  RamanujanSelberg.Unif y.v ϖ → 1 ≤ f → (∀ g v, σ.π g v = (ω (Matrix.GeneralLinearGroup.det g) : ℂ) • v) → (∀ g v, τ.π g v = v) →
  (∀ z : y.Kˣ, ArtinGalois.EllipticPrimeRank.Congr y ϖ f (z : y.K) → ω z = 1) →
  ∃ C : ℂ, C ≠ 0 ∧ ∀ W ∈ σ.Wh D.ψ, ∀ W' ∈ τ.Wh D.ψ⁻¹, ∀ s : ℂ, LocalCorrespondence.RankinSelbergIntegralEqualRank D W W' (ballOne ϖ f) s = C * W 1 * W' 1
def HatBallSt : Prop := ∀ (y : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms y) (ϖ : y.Kˣ) (f : ℕ), RamanujanSelberg.Unif y.v ϖ → PsiUnr D.ψ →
  ∃ C : ℂ, C ≠ 0 ∧ ∀ b : Fin 1 → y.K,
    LocalCorrespondence.hat D (ballOne ϖ f) b = if ‖b 0‖ ≤ ‖(ϖ : y.K) ^ f‖⁻¹ then C * (D.ψ (b 0) : ℂ) else 0
def GaussShellSt : Prop := ∀ (y : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms y) (ω : y.Kˣ →* ℂˣ) (f : ℕ), PsiUnr D.ψ → HasConductorExponent D.ϖ f ω →
  (∀ m : ℤ, 1 - (f : ℤ) ≤ m → ∫ k : RamanujanSelberg.KO y.v 1, ((ω (D.ϖ ^ m * Matrix.GeneralLinearGroup.det k.1) : ℂ))⁻¹ *
      (D.ψ (((D.ϖ ^ m : y.Kˣ) : y.K) * k.1.val 0 0) : ℂ) ∂D.dk 1 = 0) ∧
  ∫ k : RamanujanSelberg.KO y.v 1, ((ω (D.ϖ ^ (-(f : ℤ)) * Matrix.GeneralLinearGroup.det k.1) : ℂ))⁻¹ *
      (D.ψ (((D.ϖ ^ (-(f : ℤ)) : y.Kˣ) : y.K) * k.1.val 0 0) : ℂ) ∂D.dk 1 ≠ 0
def ZetaDualSt : Prop := ∀ (y : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms y) (σ τ : LocalCorrespondence.Irr y 1) (ω : y.Kˣ →* ℂˣ) (ϖ : y.Kˣ) (f : ℕ),
  RamanujanSelberg.Unif y.v ϖ → PsiUnr D.ψ → HasConductorExponent ϖ f ω → (∀ g v, σ.π g v = (ω (Matrix.GeneralLinearGroup.det g) : ℂ) • v) →
  (∀ g v, τ.π g v = v) → ∃ C : ℂ, C ≠ 0 ∧ ∀ W ∈ σ.Wh D.ψ, ∀ W' ∈ τ.Wh D.ψ⁻¹, ∀ s : ℂ,
    LocalCorrespondence.RankinSelbergIntegralEqualRank D (LocalCorrespondence.tilde W) (LocalCorrespondence.tilde W') (LocalCorrespondence.hat D (ballOne ϖ f)) s = C * W 1 * W' 1 * ((y.q : ℂ) ^ s) ^ f

def WeilCharacterSmoothClaim : Prop := WeilCharacterSmooth
def E6CondEx : Prop := WeilCharacterSmooth → CondExSt
def GL1RepOfSmoothCharacter : Prop := WeilCharacterSmooth → GL1RepSt
def E6ZetaOne : Prop := ZetaOneSt
def E6HatBall : Prop := HatBallSt
def E6Gauss : Prop := GaussShellSt
def E6ZetaDual : Prop := HatBallSt → GaussShellSt → ZetaDualSt
def E6TateRam : Prop := GL1RepSt → ZetaOneSt → ZetaDualSt → TateRamSt
def E6CharJoin : Prop := CondExSt → TateRamSt → CharCondSt
end ArtinGalois.EllipticWhittakerLocal
