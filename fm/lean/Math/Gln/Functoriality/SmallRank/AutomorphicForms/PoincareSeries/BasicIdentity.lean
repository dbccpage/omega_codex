import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.Majorant
import Gln.Functoriality.SmallRank.Analysis.ExponentialPolynomials.Statement
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace CellEstimates
section
variable {F : Type} [Field F] [NumberField F] {S : Finset (FinitePrime F)} {n : ℕ} {𝓛 P : Type}
  [TopologicalSpace P]

def lastUnitVector (F : Type) [Field F] (n : ℕ) : Fin n → F := fun i => if i.1 + 1 = n then 1 else 0
def eT (F : Type) [Field F] (n T : ℕ) : Fin n → F := fun i => lastUnitVector F n i / T
def basicIdentityLeftTerm (aA : 𝓛 → (Fin n → F) → 𝓞 F → (Fin n → F) → ℂ) (cA : 𝓛 → ℕ → (Fin n → F) → P → ℂ)
    (T : ℕ) (p : P) (Ly : 𝓛 × (Fin n → F)) : ℂ := aA Ly.1 (eT F n T) 1 Ly.2 * cA Ly.1 T Ly.2 p
def basicIdentityRightTerm (fr : Frames S n 𝓛) (ψ : Psi S) (γ₀ : ℂ) (μ : 𝓛 → (Fin n → F) → ℂ)
    (cB : 𝓛 → ℕ → (Fin n → F) → P → ℂ) (T : ℕ) (p : P) (Ly : InvertibleFrameVectorIndex fr) : ℂ :=
  γ₀ * gauss ψ ((fr.c Ly.1)⁻¹ * fr.c' Ly.1) (eT F n T) 1 Ly.2 *
    (μ Ly.1 Ly.2 * (finiteAbsOutside S (fr.c Ly.1).det ^ (-(1 / 2) : ℝ) : ℝ) *
      cB Ly.1 T (-(fr.c Ly.1 *ᵥ Ly.2)) p)
def framedSummand (fr : Frames S n 𝓛) (aA : 𝓛 → (Fin n → F) → 𝓞 F → (Fin n → F) → ℂ)
    (cB : 𝓛 → ℕ → (Fin n → F) → P → ℂ) (T : ℕ) (p : P) (Ly : InvertibleFrameVectorIndex fr) : ℂ :=
  aA Ly.1 (eT F n T) 1 Ly.2 * cB Ly.1 T Ly.2 p
def rho (F : Type) [Field F] [NumberField F] (n : ℕ) (ω : ℕ → ℂ) (T : ℕ) : ℂ :=
  ((((T : ℝ) ^ Module.finrank ℚ F) ^ (n * (1 + n / 2) : ℝ) : ℝ) : ℂ) * (ω T)⁻¹
def FrameCharacterIdentityBound (fr : Frames S n 𝓛) (b₀ : ℝ) (ω : ℕ → ℂ) (cA : 𝓛 → ℕ → (Fin n → F) → P → ℂ) : Prop :=
  ∀ T, IsPrimeToExceptionalSet S T → ω T ≠ 0 ∧ ‖ω T‖ ≤ ((T : ℝ) ^ Module.finrank ℚ F) ^ (n * b₀) ∧
    ‖ω T‖⁻¹ ≤ ((T : ℝ) ^ Module.finrank ℚ F) ^ (n * b₀) ∧
    ∀ r p, cA fr.X T (fun i => r i / T) p = rho F n ω T * cA fr.X 1 r p
end

def BasicIdentityTermBound : Prop :=
  ∀ (n d : ℕ) (b : ℝ), 1 ≤ n → 0 ≤ b → ∃ C : ℝ, ∀ ς : ℝ, C + 1 < ς → ∀ b₀ : ℝ, 0 ≤ b₀ →
    ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S : Finset (FinitePrime F)),
      Module.finrank ℚ F = d → ∀ (𝓛 P : Type) [TopologicalSpace P] (fr : Frames S n 𝓛)
      (pa : Params F n P) (ψ : Psi S) (aA : 𝓛 → (Fin n → F) → 𝓞 F → (Fin n → F) → ℂ)
      (cA cB : 𝓛 → ℕ → (Fin n → F) → P → ℂ) (ω : ℕ → ℂ) (γ₀ : ℂ) (μ : 𝓛 → (Fin n → F) → ℂ),
      ψ.Good → FrameIndicatorProperties fr aA → Lemma42 fr pa 1 ς b cA → Lemma42 fr pa (-1) ς b cB →
      FrameCharacterIdentityBound fr b₀ ω cA → (∀ L y, ‖μ L y‖ = 1) →
      ∀ Λ : ℝ, ∃ K : ℝ, ∀ T p, IsPrimeToExceptionalSet S T → gnorm (pa.g p) ≤ Λ →
        (Summable fun Ly => ‖basicIdentityLeftTerm aA cA T p Ly‖) ∧
        (Summable fun Ly => ‖basicIdentityRightTerm fr ψ γ₀ μ cB T p Ly‖) ∧
        (Summable fun Ly => ‖framedSummand fr aA cB T p Ly‖) ∧
        ‖∑' Ly, basicIdentityLeftTerm aA cA T p Ly - rho F n ω T * cA fr.X 1 (lastUnitVector F n) p‖ ≤
          K * (pa.u p ^ ς * ((T : ℝ) ^ d) ^ (C - 2 * ς)) ∧
        ‖∑' Ly, basicIdentityRightTerm fr ψ γ₀ μ cB T p Ly‖ ≤ K * (pa.u p ^ (-ς) * ((T : ℝ) ^ d) ^ C) ∧
        ‖∑' Ly, framedSummand fr aA cB T p Ly‖ ≤ K * (pa.u p ^ (-ς) * ((T : ℝ) ^ d) ^ C) ∧
        ‖cA fr.X 1 (lastUnitVector F n) p‖ ≤ K * pa.u p ^ ς

def BasicIdentityDerivedBounds : Prop :=
  ∀ (n d : ℕ) (b₁ : ℝ), 1 ≤ n → 0 ≤ b₁ → ∃ C b : ℝ, ∀ ς : ℝ, C + 1 < ς → ∀ κ' : ℝ, ς + b ≤ κ' →
    ∀ b₀ : ℝ, 0 ≤ b₀ → b₀ ≤ 1 + n / 2 →
    ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S : Finset (FinitePrime F)),
      Module.finrank ℚ F = d → ∀ (𝓛 P : Type) [TopologicalSpace P] (fr : Frames S n 𝓛)
      (pa : Params F n P) (ψ : Psi S) (aA : 𝓛 → (Fin n → F) → 𝓞 F → (Fin n → F) → ℂ)
      (sA sB : Series F n 𝓛 P) (ω : ℕ → ℂ) (γ₀ : ℂ) (μ : 𝓛 → (Fin n → F) → ℂ)
      (g₀ : ArchimedeanComponent₃ F n) (q : ℝ → P),
      ψ.Good → FrameIndicatorProperties fr aA → sA.Bounds fr pa b₁ κ' → sB.Bounds fr pa b₁ κ' →
      FrameCharacterIdentityBound fr b₀ ω (sA.coef S pa 1 ς) → (∀ L y, ‖μ L y‖ = 1) →
      (∀ u > 0, pa.g (q u) = g₀ ∧ pa.u (q u) = u) →
      (∀ T p, IsPrimeToExceptionalSet S T → ∑' Ly, basicIdentityLeftTerm aA (sA.coef S pa 1 ς) T p Ly =
        ∑' Ly, basicIdentityRightTerm fr ψ γ₀ μ (sB.coef S pa (-1) ς) T p Ly) →
      ExpPolynomialsAndLatticeHeights.ThreeGrowthBounds (ι := {T // IsPrimeToExceptionalSet S T}) (fun T => (T.1 : ℝ) ^ d)
        (fun T u => ∑' Ly, basicIdentityLeftTerm aA (sA.coef S pa 1 ς) T.1 (q u) Ly)
        (fun T u => ∑' Ly, basicIdentityRightTerm fr ψ γ₀ μ (sB.coef S pa (-1) ς) T.1 (q u) Ly)
        (fun T => rho F n ω T.1) (fun u => sA.coef S pa 1 ς fr.X 1 (lastUnitVector F n) (q u)) C ς

theorem BasicIdentity.tsum_termA_eq_tsum_termB {F : Type} [Field F] [NumberField F] {S : Finset (FinitePrime F)} {n : ℕ}
    {𝓛 P : Type} [TopologicalSpace P] {fr : Frames S n 𝓛} {ψ : Psi S} {b₀ : ℝ}
    {aA : 𝓛 → (Fin n → F) → 𝓞 F → (Fin n → F) → ℂ} {cA cB : 𝓛 → ℕ → (Fin n → F) → P → ℂ}
    (h : BasicIdentity fr ψ b₀ aA cA cB) : ∃ γ₀ μ, (∀ L y, ‖μ L y‖ = 1) ∧ ∀ T p, IsPrimeToExceptionalSet S T →
      ∑' Ly, basicIdentityLeftTerm aA cA T p Ly = ∑' Ly, basicIdentityRightTerm fr ψ γ₀ μ cB T p Ly := by
  obtain ⟨⟨γ₀, μ, h1, h2⟩, -⟩ := h
  exact ⟨γ₀, μ, h1, fun T p hT => h2 T _ 1 p hT
    ⟨one_ne_zero, fun v _ h => v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)⟩⟩
end CellEstimates
