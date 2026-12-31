import Gln.Functoriality.SmallRank.Statements.CMFields.OrdinaryFontaineMazur
open NumberField IsDedekindDomain Filter Polynomial
noncomputable section
namespace ModularityOverCMFields
def ModularityLiftingWithoutRamanujan : Prop := ∃ C : ℕ, ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] (p : ℕ) [Fact p.Prime]
  (ρ : TotallyRealModularity.Γ K →* GL (Fin 2) (PadicAlgCl p)) (r : TotallyRealModularity.Γ K →* GL (Fin 2) (ZMod p)) (ι : PadicAlgCl p ≃+* ℂ) (f' : RamanujanSelberg.Form K),
  C < p → TotallyRealModularity.Splits K p → Continuous ρ →
  (∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ∀ P : Ideal (𝓞 (AlgebraicClosure K)), P.IsPrime →
    P.LiesOver v.asIdeal → ∀ σ : TotallyRealModularity.Γ K, (∀ x : 𝓞 (AlgebraicClosure K), σ • x - x ∈ P) → ρ σ = 1) →
  (∀ σ : TotallyRealModularity.Γ K, (ρ σ).val.det = algebraMap ℚ_[p] (PadicAlgCl p)
    ((cyclotomicCharacter (AlgebraicClosure K) p σ.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p])) →
  TotallyRealModularity.Ordinary p ρ (fun z => ¬ ‖z - 1‖ < 1) →
  TotallyRealModularity.Large r → Generic r → (∀ σ : TotallyRealModularity.Γ K, ‖(ρ σ).val.trace - ((r σ).val.trace.val : PadicAlgCl p)‖ < 1) →
  IsWeightZeroGL2 f' → (∀ v : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ v.asIdeal → ∃ c, HasEig f' v c) →
  (∀ᶠ v in cofinite, ∃ c : ℂ, HasEig f' v c ∧ ∀ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure K) v,
    ‖ι.symm c - ((r Φ.σ).val.trace.val : PadicAlgCl p)‖ < 1) →
  ∃ f : RamanujanSelberg.Form K, IsWeightZeroGL2 f ∧
    ∀ᶠ v in cofinite, ∀ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure K) v, HasEig f v (ι (ρ Φ.σ).val.trace)
def FontaineMazurWithoutRamanujan : Prop := ∃ C : ℕ, ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] (p : ℕ) [Fact p.Prime]
  (ρ : TotallyRealModularity.Γ K →* GL (Fin 2) (PadicAlgCl p)) (r : TotallyRealModularity.Γ K →* GL (Fin 2) (ZMod p)) (ι : PadicAlgCl p ≃+* ℂ),
  C < p → TotallyRealModularity.Splits K p → Continuous ρ →
  (∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ∀ P : Ideal (𝓞 (AlgebraicClosure K)), P.IsPrime →
    P.LiesOver v.asIdeal → ∀ σ : TotallyRealModularity.Γ K, (∀ x : 𝓞 (AlgebraicClosure K), σ • x - x ∈ P) → ρ σ = 1) →
  (∀ σ : TotallyRealModularity.Γ K, (ρ σ).val.det = algebraMap ℚ_[p] (PadicAlgCl p)
    ((cyclotomicCharacter (AlgebraicClosure K) p σ.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p])) →
  TotallyRealModularity.Ordinary p ρ (fun z => ¬ ‖z - 1‖ < 1) →
  TotallyRealModularity.Large r → Generic' r → (∀ σ : TotallyRealModularity.Γ K, ‖(ρ σ).val.trace - ((r σ).val.trace.val : PadicAlgCl p)‖ < 1) →
  ∃ f : RamanujanSelberg.Form K, IsWeightZeroGL2 f ∧
    ∀ᶠ v in cofinite, ∀ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure K) v, HasEig f v (ι (ρ Φ.σ).val.trace)
end ModularityOverCMFields
