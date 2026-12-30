import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.IteratedIntegrals.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.HolomorphicVectors
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.UniversalCharacter
noncomputable section
namespace ArtinSoluble.L.BerkovichSpaces.IteratedIntegrals
open Loc Blk Chars
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Loc.Model 𝔈 K} (Λ : Legs F)
  {J V : Type} [Fintype J] [DecidableEq J] [NormedAddCommGroup V] [NormedSpace ℂ_[p] V]

def HasVectors (Fr : Frame K) (ε : J → Chars Kˣ ℂ_[p]) (m : ℤ) (n : ℕ) (v : Chars Kˣ ℂ_[p] → (J → Emb p K) → (J → Kˣ) → V) : Prop :=
  ∀ U : Set (Chars Kˣ ℂ_[p]), Affinoid U → ∃ L : ℝ, 1 ≤ L ∧
  ∀ (𝒜 : Type) [NormedCommRing 𝒜] [NormedAlgebra (PadicAlgCl p) 𝒜] [NormOneClass 𝒜] [IsUltrametricDist 𝒜] [CompleteSpace 𝒜]
    [NormedAlgebra ℂ_[p] 𝒜] [IsScalarTower (PadicAlgCl p) ℂ_[p] 𝒜] (b : J → Kˣ →ₜ* 𝒜ˣ) (c : 𝒜 →L[ℂ_[p]] ℂ_[p]),
    (∀ j (u : Kˣ), ‖(u : K)‖ = 1 → (b j u : 𝒜) = algebraMap ℂ_[p] 𝒜 (ε j u * algHom (fun _ => m) u)) →
    (∀ k f, L ^ (∑ j, (k j).natAbs) * ‖c ((∏ j, (b j (uniformiserPowers Λ k j) : 𝒜)) * f)‖ ≤ ‖f‖) →
  ∀ (R : Fn p 𝒜 (monomials Kˣ ℂ_[p]) U) (η : J → Kˣ →ₜ* R.Rˣ) (u : ∀ j, R.IsUniversalCharacter₂ (η j) (twist (b j) (.id _)))
    (x : R.R →+* ℂ_[p]) (hx : Continuous x), IsLin p x →
    (∀ e : J → ℕ, e ≠ 0 → ∑ j, e j ≤ 2 ^ Fintype.card J → AvoidsH2Collisions (push x hx (∏ j, η j ^ e j))) →
  ∀ w : ∀ j, H (η j), ∃ (g : R.R) (t : Chars Kˣ ℂ_[p] → 𝒜 →L[ℂ_[p]] V), x g ≠ 0 ∧ Approx U t ∧
    ∀ χ (h : χ ∈ U), Good n m χ → ∃ a : J → Emb p K → 𝒜, (∀ j, (u j χ h).map (w j) = ∑ σ, a j σ • Fr.exp _ σ) ∧ ∀ f,
      HasSum (fun k : J → ℤ => ∑ σ : J → Emb p K,
        c ((∏ j, (twist (b j) (.id _) χ (uniformiserPowers Λ (-k) j) : 𝒜)) * (f * (R.ev χ g * ∏ j, a j (σ j)))) • v (χ * algHom fun _ => m) σ (uniformiserPowers Λ k)) (t χ f)
end ArtinSoluble.L.BerkovichSpaces.IteratedIntegrals
