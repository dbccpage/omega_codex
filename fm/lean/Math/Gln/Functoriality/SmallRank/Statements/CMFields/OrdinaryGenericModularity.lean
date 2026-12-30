import Mathlib
import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
import Gln.Functoriality.SmallRank.Statements.SerreFontaineMazur.OrdinaryWeightTwo
open NumberField IsDedekindDomain Filter
noncomputable section
namespace OrdinaryModularityCMField
variable {K : Type} [Field K] [NumberField K]
def FrobEig {p : ℕ} [Fact p.Prime] (r : TotallyRealModularity.Γ K →* GL (Fin 2) (ZMod p)) (v : HeightOneSpectrum (𝓞 K))
    (α β : AlgebraicClosure (ZMod p)) : Prop := ∃ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure K) v,
  α + β = algebraMap (ZMod p) _ (r Φ.σ).val.trace ∧ α * β = algebraMap (ZMod p) _ (r Φ.σ).val.det
def UnramOver {p : ℕ} (r : TotallyRealModularity.Γ K →* GL (Fin 2) (ZMod p)) (q : ℕ) : Prop :=
  ∀ P : Ideal (𝓞 (AlgebraicClosure K)), P.IsMaximal → (q : 𝓞 (AlgebraicClosure K)) ∈ P →
    ∀ σ : TotallyRealModularity.Γ K, (∀ x : 𝓞 (AlgebraicClosure K), σ • x - x ∈ P) → r σ = 1
def DecGeneric {p : ℕ} [Fact p.Prime] (r : TotallyRealModularity.Γ K →* GL (Fin 2) (ZMod p)) : Prop :=
  ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ TotallyRealModularity.Splits K q ∧ (q : ZMod p) ^ 12 ≠ 1 ∧ UnramOver r q ∧
    ∀ v v' : HeightOneSpectrum (𝓞 K), (q : 𝓞 K) ∈ v.asIdeal → (q : 𝓞 K) ∈ v'.asIdeal →
      ∀ α β α' β', FrobEig r v α β → FrobEig r v' α' β' → α ≠ β ∧ α ≠ q * β ∧
        α * α' ≠ q ^ 2 * β * β' ∧ α * α' ≠ q ^ 4 * β * β'
def Eig {n : ℕ} (φ : RamanujanSelberg.G K n → ℂ) (v : HeightOneSpectrum (𝓞 K)) (c : ℂ) : Prop :=
  ∃ a b : ℂ, RamanujanSelberg.Sat v φ {a, b} ∧ a * b = 1 ∧ c = √(RamanujanSelberg.q v) * (a + b)
def Weight0 (f : RamanujanSelberg.Form K) : Prop := ∀ τ : K →+* ℂ, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ {1 / 2, -1 / 2}
def Main : Prop := ∃ C : ℕ, ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] (p : ℕ) [Fact p.Prime]
  (ρ : TotallyRealModularity.Γ K →* GL (Fin 2) (PadicAlgCl p)) (r : TotallyRealModularity.Γ K →* GL (Fin 2) (ZMod p)) (ι : PadicAlgCl p ≃+* ℂ),
  C < p → TotallyRealModularity.Splits K p → Continuous ρ →
  (∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ∀ P : Ideal (𝓞 (AlgebraicClosure K)), P.IsPrime →
    P.LiesOver v.asIdeal → ∀ σ : TotallyRealModularity.Γ K, (∀ x : 𝓞 (AlgebraicClosure K), σ • x - x ∈ P) → ρ σ = 1) →
  (∀ σ : TotallyRealModularity.Γ K, (ρ σ).val.det = algebraMap ℚ_[p] (PadicAlgCl p)
    ((cyclotomicCharacter (AlgebraicClosure K) p σ.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p])) →
  TotallyRealModularity.Ordinary p ρ (fun z => ¬ ‖z - 1‖ < 1) → TotallyRealModularity.Large r → DecGeneric r →
  (∀ σ : TotallyRealModularity.Γ K, ‖(ρ σ).val.trace - ((r σ).val.trace.val : PadicAlgCl p)‖ < 1) →
  ∃ f : RamanujanSelberg.Form K, f.n = 2 ∧ Weight0 f ∧ (∀ v : HeightOneSpectrum (𝓞 K), IsOpen {k | ∀ g, f.φ (g * RamanujanSelberg.finitePlaceEmbedding v k) = f.φ g}) ∧
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ∀ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure K) v, Eig f.φ v (ι (ρ Φ.σ).val.trace)
end OrdinaryModularityCMField
