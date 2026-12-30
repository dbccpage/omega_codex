import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.MonomialIntegrals
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence

def InUnipotentCenterConjCompact {x : LocalCorrespondence.LF} {n : ℕ} (t : x.G n) (g : Matrix (Fin n) (Fin n) x.K) : Prop :=
  ∃ (u : x.G n) (z : x.Kˣ) (k : Matrix (Fin n) (Fin n) x.K), IsUpperUnitriangularLocal u ∧ IsIntegralUnitDet k ∧
    g = u.val * ((z : x.K) • (t.val * k * (t⁻¹).val))
def IsDiagonalWithRatio {x : LocalCorrespondence.LF} {n : ℕ} (e : ℕ) (t : x.G n) : Prop :=
  ∃ d : Fin n → x.Kˣ, t.val = Matrix.diagonal (fun i => (d i : x.K)) ∧
    ∀ (i : Fin n) (hi : i.val + 1 < n), ‖((d i : x.K) / (d ⟨i.val + 1, hi⟩ : x.K))‖ = (x.q : ℝ) ^ e

def ExplicitWhittakerVector : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n e : ℕ) (ϖ : x.Kˣ) (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ)
  (β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) (L : Lam x n) (σ : LocalCorrespondence.Irr x n) (T : σ.V →ₗ[ℂ] (x.G n → L.V)),
  2 ≤ n → 2 ≤ e → RamanujanSelberg.Unif x.v ϖ → ψ₀ ≠ 1 → Irreducible β.charpoly → L.Has e ϖ ψ₀ β → PsiUnr D.ψ →
  Function.Injective T → Set.range T = cIndSet L → (∀ g a h, T (σ.π g a) h = T a (h * g)) →
  ∃ (t : x.G n) (Λ₁ : σ.V →ₗ[ℂ] ℂ) (v₁ : σ.V), IsDiagonalWithRatio e t ∧ IsWhittakerFunctional D.ψ σ Λ₁ ∧ Λ₁ v₁ = 1 ∧
    (∀ h, T v₁ h ≠ 0 → ∃ k ∈ CenterMulIntegralPoints x n, h = k * t⁻¹) ∧
    (∀ (X : Matrix (Fin n) (Fin n) x.K) (g : x.G n), (∀ i j, ‖X i j‖ ≤ 1) →
      g.val = t.val * (1 + ((ϖ : x.K) ^ e) • X) * (t⁻¹).val → σ.π g v₁ = v₁) ∧
    (∀ (v : σ.V) (g : x.G n), Λ₁ (σ.π g v) ≠ 0 → ∃ u : x.G n, IsUpperUnitriangularLocal u ∧ T v (t⁻¹ * u * g) ≠ 0) ∧
    ∀ a : x.G 1, LocalCorrespondence.ev (fun g => Λ₁ (σ.π g v₁)) (upperLeftBlockEmbed n a.val) =
      if ‖(a.val 0 0 : x.K) - 1‖ ≤ ‖(ϖ : x.K) ^ e‖ then 1 else 0
def SharpSt : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n e : ℕ) (ϖ : x.Kˣ) (L : Lam x n) (σ : LocalCorrespondence.Irr x n)
  (T : σ.V →ₗ[ℂ] (x.G n → L.V)) (t : x.G n) (Λ₁ : σ.V →ₗ[ℂ] ℂ) (v₁ : σ.V),
  2 ≤ n → 2 ≤ e → RamanujanSelberg.Unif x.v ϖ → PsiUnr D.ψ → IsDiagonalWithRatio e t → IsWhittakerFunctional D.ψ σ Λ₁ →
  Function.Injective T → Set.range T = cIndSet L → (∀ g a h, T (σ.π g a) h = T a (h * g)) →
  (∀ h, T v₁ h ≠ 0 → ∃ k ∈ CenterMulIntegralPoints x n, h = k * t⁻¹) →
  (∀ (X : Matrix (Fin n) (Fin n) x.K) (g : x.G n), (∀ i j, ‖X i j‖ ≤ 1) →
    g.val = t.val * (1 + ((ϖ : x.K) ^ e) • X) * (t⁻¹).val → σ.π g v₁ = v₁) →
  ∃ (vs : σ.V) (c : ℂ), c ≠ 0 ∧ (∀ h, T vs h ≠ 0 → ∃ k ∈ CenterMulIntegralPoints x n, h = k * t⁻¹) ∧
    ∀ a : x.G 1, LocalCorrespondence.ev (fun g => Λ₁ (σ.π g v₁)) (upperLeftBlockEmbed n a.val) =
      c * absDetCpow a ((n : ℂ) - 2) * WhittakerUnipotentIntegral D n 1 (n - 1) (fun g => LocalCorrespondence.ev (fun h => Λ₁ (σ.π h vs)) (g.val * upperLeftBlockEmbed n a.val))
def ShellZSt : Prop := ∀ (x : LocalCorrespondence.LF) (n e : ℕ) (t : x.G n) (a : x.G 1), 2 ≤ n → IsDiagonalWithRatio e t →
  InUnipotentCenterConjCompact t (blockShiftPermMatrix n 1 * upperLeftBlockEmbed n a.val) → ‖(a.val 0 0 : x.K)‖ = (x.q : ℝ) ^ (-((e * n : ℕ) : ℤ))

def ExplicitWhittakerOfMackey : Prop := MackeyDiagonalEigenvector → ExplicitWhittakerVector
def E5Sharp : Prop := WhittakerOrbitalStep → SharpSt
def E5ShellZ : Prop := ShellZSt
def ZetaIntegralsOfSingleShell : Prop := EllipticIsCompactInduction → ExplicitWhittakerVector → SharpSt → ShellZSt → RankinSelbergFunctionalEquationOddRank → FacSt → LocalCorrespondence.LocalDataNonempty → GelfandKazhdanSupercuspidalGeneric → EllipticLevelIsSupercuspidal → EllipticWhittakerZetaIntegrals
def EpsilonConductorOfNormalisedFactors : Prop := RankinSelbergFunctionalEquationOddRank → FacSt → LocalCorrespondence.LocalDataNonempty → GelfandKazhdanSupercuspidalGeneric → EllipticLevelIsSupercuspidal → EllipticWhittakerZetaIntegrals → EllipticEpsilonConductor
end ArtinGalois.EllipticWhittakerLocal
