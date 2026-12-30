import Gln.Functoriality.SmallRank.Statements.CMFields.GaloisRepresentations
import Gln.Functoriality.SmallRank.Statements.CMFields.WithoutRamanujanBound
import Gln.Functoriality.SmallRank.Statements.CMFields.UnramifiedFontaineMazur
open NumberField IsDedekindDomain Filter
noncomputable section
namespace ModularityOverCMFields
def WithoutGenericity.FontaineMazurCrystallineCMNoGenericity : Prop := ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (F : DworkFamily.St.Fld) [NumberField F] [IsCMField F]
  (ι : DworkFamily.St.Ql p ≃+* ℂ) (r : DworkFamily.St.AbsGaloisRat → GL (Fin 2) (AutomorphyLifting.LiftingStatements.LadicAlgClValuationRing p)), C < p → WithoutGenericity.UnramifiedIn p F → WithoutGenericity.IsCrystallineWeightsZeroOne F r →
  TotallyRealModularity.G.FontaineMazurStatements.HasLargeImageOverPrimeField F (AutomorphyLifting.LiftingStatements.red r) → TotallyRealModularity.G.FontaineMazurStatements.Modular 1 F ι (AutomorphyLifting.LiftingStatements.gen r)
def FontaineMazurOrdinaryCMNoGenericity : Prop := ∃ C : ℕ, ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] (p : ℕ) [Fact p.Prime]
  (ρ : TotallyRealModularity.Γ K →* GL (Fin 2) (PadicAlgCl p)) (r : TotallyRealModularity.Γ K →* GL (Fin 2) (ZMod p)) (ι : PadicAlgCl p ≃+* ℂ),
  C < p → TotallyRealModularity.Splits K p → Continuous ρ →
  (∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ∀ P : Ideal (𝓞 (AlgebraicClosure K)), P.IsPrime →
    P.LiesOver v.asIdeal → ∀ σ : TotallyRealModularity.Γ K, (∀ x : 𝓞 (AlgebraicClosure K), σ • x - x ∈ P) → ρ σ = 1) →
  (∀ σ : TotallyRealModularity.Γ K, (ρ σ).val.det = algebraMap ℚ_[p] (PadicAlgCl p)
    ((cyclotomicCharacter (AlgebraicClosure K) p σ.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p])) →
  TotallyRealModularity.Ordinary p ρ (fun z => ¬ ‖z - 1‖ < 1) →
  TotallyRealModularity.Large r → (∀ σ : TotallyRealModularity.Γ K, ‖(ρ σ).val.trace - ((r σ).val.trace.val : PadicAlgCl p)‖ < 1) →
  ∃ f : RamanujanSelberg.Form K, IsWeightZeroGL2 f ∧
    ∀ᶠ v in cofinite, ∀ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure K) v, HasEig f v (ι (ρ Φ.σ).val.trace)
def ModularityLiftingOrdinaryNoGenericity : Prop := ∃ C : ℕ, ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] (p : ℕ) [Fact p.Prime]
  (ρ : TotallyRealModularity.Γ K →* GL (Fin 2) (PadicAlgCl p)) (r : TotallyRealModularity.Γ K →* GL (Fin 2) (ZMod p)) (ι : PadicAlgCl p ≃+* ℂ) (f' : RamanujanSelberg.Form K),
  C < p → TotallyRealModularity.Splits K p → Continuous ρ →
  (∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ∀ P : Ideal (𝓞 (AlgebraicClosure K)), P.IsPrime →
    P.LiesOver v.asIdeal → ∀ σ : TotallyRealModularity.Γ K, (∀ x : 𝓞 (AlgebraicClosure K), σ • x - x ∈ P) → ρ σ = 1) →
  (∀ σ : TotallyRealModularity.Γ K, (ρ σ).val.det = algebraMap ℚ_[p] (PadicAlgCl p)
    ((cyclotomicCharacter (AlgebraicClosure K) p σ.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p])) →
  TotallyRealModularity.Ordinary p ρ (fun z => ¬ ‖z - 1‖ < 1) →
  TotallyRealModularity.Large r → (∀ σ : TotallyRealModularity.Γ K, ‖(ρ σ).val.trace - ((r σ).val.trace.val : PadicAlgCl p)‖ < 1) →
  IsWeightZeroGL2 f' → (∀ v : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ v.asIdeal → ∃ c, HasEig f' v c) →
  (∀ᶠ v in cofinite, ∃ c : ℂ, HasEig f' v c ∧ ∀ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure K) v,
    ‖ι.symm c - ((r Φ.σ).val.trace.val : PadicAlgCl p)‖ < 1) →
  ∃ f : RamanujanSelberg.Form K, IsWeightZeroGL2 f ∧
    ∀ᶠ v in cofinite, ∀ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure K) v, HasEig f v (ι (ρ Φ.σ).val.trace)
def WeightZeroGaloisRepCM : Prop := ∃ C : ℕ, ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] (p : ℕ) [Fact p.Prime]
  (r : TotallyRealModularity.Γ K →* GL (Fin 2) (ZMod p)) (ι : PadicAlgCl p ≃+* ℂ) (f : RamanujanSelberg.Form K), C < p → TotallyRealModularity.Splits K p →
  TotallyRealModularity.Large r → (∀ (σ : TotallyRealModularity.Γ K) (ζ : AlgebraicClosure K), ζ ^ p = 1 → σ ζ = ζ ^ (r σ).val.det.val) →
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
