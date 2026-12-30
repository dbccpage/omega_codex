import Gln.Functoriality.SmallRank.Statements.SerreFontaineMazur.OrdinaryWeightTwo
open NumberField IsDedekindDomain Filter
noncomputable section
namespace TotallyRealModularity
def OrdinaryCompatibleSystemModular : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (M : Type) [Field M] [NumberField M]
  (N : Type) [Field N] [NumberField N] (a : HeightOneSpectrum (𝓞 F) → 𝓞 M) (S : Finset (HeightOneSpectrum (𝓞 F))) (b : ℕ),
  (∀ v ∉ S, ∀ (σ : M →+* ℂ) (α : ℂ), α ^ 2 - σ (a v) * α + q v = 0 → ‖α‖ = √(q v)) →
  (¬ ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra F K), Module.finrank F K = 2 ∧
    {v | (v.asIdeal.map (algebraMap (𝓞 F) (𝓞 K))).IsPrime ∧ a v ≠ 0}.Finite) →
  (∀ (l : ℕ) [Fact l.Prime] (lam : M →+* ℚ_[l]), b < l → Splits N l → ∃ ρ : Γ F →* GL (Fin 2) ℚ_[l], Continuous ρ ∧
    (∀ σ : Γ F, (ρ σ).val.det = ((cyclotomicCharacter (AlgebraicClosure F) l σ.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l])) ∧
    (∀ v ∉ S, (l : 𝓞 F) ∉ v.asIdeal → ∀ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure F) v, (ρ Φ.σ).val.trace = lam (a v) ∧
      ∀ σ : Γ F, (∀ x : 𝓞 (AlgebraicClosure F), σ • x - x ∈ Φ.P) → ρ σ = 1) ∧
    Ordinary l ρ (fun z => ¬ ‖z - 1‖ < 1)) →
  ∀ σ : M →+* ℂ, ∃ φ : GT.G F → ℂ, IsForm φ ∧ ∀ᶠ v in cofinite, IsSphericalHeckeEigenvector φ v (σ (a v))
end TotallyRealModularity
