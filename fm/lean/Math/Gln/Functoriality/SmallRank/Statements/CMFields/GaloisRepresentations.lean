import Gln.Functoriality.SmallRank.Statements.CMFields.OrdinaryModularityLifting
import Gln.Functoriality.SmallRank.Statements.SerreFontaineMazur.SerreFiniteFlat
open NumberField IsDedekindDomain Filter
noncomputable section
namespace ModularityOverCMFields
def GaloisRepWeightZeroCMField : Prop := ∃ C : ℕ, ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] (p : ℕ) [Fact p.Prime]
  (r : TotallyRealModularity.Γ K →* GL (Fin 2) (ZMod p)) (ι : PadicAlgCl p ≃+* ℂ) (f : RamanujanSelberg.Form K), C < p → TotallyRealModularity.Splits K p →
  TotallyRealModularity.Large r → Generic r → (∀ (σ : TotallyRealModularity.Γ K) (ζ : AlgebraicClosure K), ζ ^ p = 1 → σ ζ = ζ ^ (r σ).val.det.val) →
  (∀ P : Ideal (𝓞 (AlgebraicClosure K)), P.IsMaximal → (p : 𝓞 (AlgebraicClosure K)) ∈ P → TotallyRealModularity.IsPeuRamifieeOnInertia r P ∨ TotallyRealModularity.HasLevelTwoFundamentalCharacters r P) →
  IsWeightZeroGL2 f → (∀ v : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ v.asIdeal → ∃ c, HasEig f v c) →
  (∀ᶠ v in cofinite, ∃ c : ℂ, HasEig f v c ∧ ∀ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure K) v,
    ‖ι.symm c - ((r Φ.σ).val.trace.val : PadicAlgCl p)‖ < 1) →
  ∃ ρ : TotallyRealModularity.Γ K →* GL (Fin 2) (PadicAlgCl p), Continuous ρ ∧
    (∀ σ : TotallyRealModularity.Γ K, (ρ σ).val.det = algebraMap ℚ_[p] (PadicAlgCl p)
      ((cyclotomicCharacter (AlgebraicClosure K) p σ.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p])) ∧
    (∀ σ : TotallyRealModularity.Γ K, ‖(ρ σ).val.trace - ((r σ).val.trace.val : PadicAlgCl p)‖ < 1) ∧
    ∀ᶠ v in cofinite, ∀ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure K) v,
      (∀ σ : TotallyRealModularity.Γ K, (∀ x : 𝓞 (AlgebraicClosure K), σ • x - x ∈ Φ.P) → ρ σ = 1) ∧ HasEig f v (ι (ρ Φ.σ).val.trace)
end ModularityOverCMFields
