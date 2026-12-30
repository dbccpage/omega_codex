import Gln.Functoriality.SmallRank.Statements.SerreConjecture.AlgebraicClosureUnrestricted
open NumberField IsDedekindDomain Filter
noncomputable section
namespace TotallyRealModularity
def IsTameInertiaOrNormPlusMinusOne {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime] (r : Γ F →* GL (Fin 2) (PadicAlgClResidueField₂ p))
    (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  (∃ e, ¬ p ∣ e ∧ ∀ P : Ideal (𝓞 (AlgebraicClosure F)), P.IsPrime → P.LiesOver v.asIdeal →
    ∀ σ : Γ F, Inert P σ → r σ ^ e = 1) ∨ (q v : ZMod p) ^ 2 = 1
def SerreBarAny : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (p : ℕ) [Fact p.Prime]
  (r : Γ F →* GL (Fin 2) (PadicAlgClResidueField₂ p)) (ι : PadicAlgCl p ≃+* ℂ), 24 < p → IsContinuousWithLargeImage r → TotOdd r →
  (∀ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∉ v.asIdeal → IsTameInertiaOrNormPlusMinusOne r v) →
  ∃ φ : GT.G F → ℂ, IsWeightTwoCuspFormWithCharacter φ ∧ ∀ᶠ v in cofinite, ∃ c : PadicAlgClValuationRing p, IsSphericalHeckeEigenvector φ v (ι c) ∧
    ∀ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure F) v, IsLocalRing.residue (PadicAlgClValuationRing p) c = (r Φ.σ).val.trace
end TotallyRealModularity
