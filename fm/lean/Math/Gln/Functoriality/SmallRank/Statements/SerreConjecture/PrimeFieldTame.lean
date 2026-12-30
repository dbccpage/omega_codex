import Gln.Functoriality.SmallRank.Statements.SerreFontaineMazur.OddDeterminant
open NumberField IsDedekindDomain Filter
noncomputable section
namespace TotallyRealModularity
def TameAt {F : Type} [Field F] [NumberField F] {p : ℕ} (r : Γ F →* GL (Fin 2) (ZMod p))
    (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  (∃ e, ¬ p ∣ e ∧ ∀ P : Ideal (𝓞 (AlgebraicClosure F)), P.IsPrime → P.LiesOver v.asIdeal →
    ∀ σ : Γ F, Inert P σ → r σ ^ e = 1) ∨ (q v : ZMod p) ^ 2 = 1
def SerreAny : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (p : ℕ) [Fact p.Prime]
  (r : Γ F →* GL (Fin 2) (ZMod p)) (ι : PadicAlgCl p ≃+* ℂ), 7 ≤ p → Large r → TotOdd r →
  (∀ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∉ v.asIdeal → TameAt r v) →
  ∃ φ : GT.G F → ℂ, IsWeightTwoCuspFormWithCharacter φ ∧ ∀ᶠ v in cofinite, ∃ c : ℂ, IsSphericalHeckeEigenvector φ v c ∧
    ∀ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure F) v, ‖ι.symm c - ((r Φ.σ).val.trace.val : PadicAlgCl p)‖ < 1
end TotallyRealModularity
