import Gln.Functoriality.SmallRank.Statements.CMFields.OrdinaryModularityLifting
open NumberField IsDedekindDomain Filter Polynomial
noncomputable section
namespace ModularityOverCMFields
def Generic' {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] (r : TotallyRealModularity.Γ K →* GL (Fin 2) (ZMod p)) : Prop :=
  ∃ q : ℕ, q.Prime ∧ TotallyRealModularity.Splits K q ∧ (q : ZMod p) ≠ 0 ∧ (q : ZMod p) ^ 12 ≠ 1 ∧
    ∀ (v v' : HeightOneSpectrum (𝓞 K)), (q : 𝓞 K) ∈ v.asIdeal → (q : 𝓞 K) ∈ v'.asIdeal →
    ∀ (Φ : ArtinSatoTate.FrobAt (AlgebraicClosure K) v) (Φ' : ArtinSatoTate.FrobAt (AlgebraicClosure K) v'),
    (∀ σ : TotallyRealModularity.Γ K, (∀ x : 𝓞 (AlgebraicClosure K), σ • x - x ∈ Φ.P) → r σ = 1) ∧
    ∀ α β α' β' : AlgebraicClosure (ZMod p),
      (r Φ.σ).val.charpoly.map (algebraMap _ _) = (X - C α) * (X - C β) →
      (r Φ'.σ).val.charpoly.map (algebraMap _ _) = (X - C α') * (X - C β') →
      α ≠ β ∧ α ≠ q * β ∧ α * α' ≠ (q : AlgebraicClosure (ZMod p)) ^ 2 * (β * β') ∧
        α * α' ≠ (q : AlgebraicClosure (ZMod p)) ^ 4 * (β * β')
def FontaineMazurOrdinaryCMField : Prop := ∃ C : ℕ, ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] (p : ℕ) [Fact p.Prime]
  (ρ : TotallyRealModularity.Γ K →* GL (Fin 2) (PadicAlgCl p)) (r : TotallyRealModularity.Γ K →* GL (Fin 2) (ZMod p)) (ι : PadicAlgCl p ≃+* ℂ),
  C < p → TotallyRealModularity.Splits K p → Continuous ρ →
  (∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ∀ P : Ideal (𝓞 (AlgebraicClosure K)), P.IsPrime →
    P.LiesOver v.asIdeal → ∀ σ : TotallyRealModularity.Γ K, (∀ x : 𝓞 (AlgebraicClosure K), σ • x - x ∈ P) → ρ σ = 1) →
  (∀ σ : TotallyRealModularity.Γ K, (ρ σ).val.det = algebraMap ℚ_[p] (PadicAlgCl p)
    ((cyclotomicCharacter (AlgebraicClosure K) p σ.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p])) →
  TotallyRealModularity.Ordinary p ρ (fun z => ¬ ‖z - 1‖ < 1) →
  (∃ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ∀ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure K) v,
    ∃ t : ℝ, ι (ρ Φ.σ).val.trace = t ∧ t ^ 2 ≤ 4 * TotallyRealModularity.q v) →
  TotallyRealModularity.Large r → Generic' r → (∀ σ : TotallyRealModularity.Γ K, ‖(ρ σ).val.trace - ((r σ).val.trace.val : PadicAlgCl p)‖ < 1) →
  ∃ f : RamanujanSelberg.Form K, IsWeightZeroGL2 f ∧
    ∀ᶠ v in cofinite, ∀ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure K) v, HasEig f v (ι (ρ Φ.σ).val.trace)
end ModularityOverCMFields
