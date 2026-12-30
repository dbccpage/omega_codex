import Gln.AutomorphicForms.GeneralLinear.RankinSelbergFunctionalEquation.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.AdditiveExponents
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.LevelCuts GeneralLinearForms.LevelFunctionalEquation

def ex (L : List CharacterEntry) : Multiset ℂ := (L : Multiset CharacterEntry).map Prod.snd
def GammaFactorIdentityDeterminesExponents : Prop := ∀ (R T : Multiset CharacterEntry) (z : ℂ → ℂ) (b : ℂ), IsFiniteExponentialSum z → (∀ s : ℂ, GaussianGammaProductRight ℝ R s * GaussianGammaProductLeft ℝ T s * z (1 - s) = exp (b * s) * (GaussianGammaProductLeft ℝ R s * GaussianGammaProductRight ℝ T s)) → R.map Prod.snd = T.map Prod.snd
def ExponentsOfRelatedForms : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (f g : Form k) L L' τ, IsArchimedeanParameterList volume A f L → IsArchimedeanParameterList volume A g L' → (Same f g → ex (L' τ) = ex (L τ)) ∧
  ((∀ᶠ v in cofinite, ∃ a, Sat v f.φ a ∧ Sat v g.φ (a.map conj)) → ex (L' τ) = (ex (L τ)).map conj)
def St_pad : Prop := OnA fun k _ _ _ _ A S _ => ∀ (f : Form k) a (j : ℕ), Par f S a → ∃ L β, ∃ Φ : G k (f.n + j) → ℂ, IsArchimedeanParameterList volume A f L ∧ HasLocalGodementJacquetData A S (fun u => a u + Multiset.replicate j 1) β Φ ∧
  ∀ τ, (β τ).length = f.n + j ∧ ex (β τ) = ex (L τ) + Multiset.replicate j 0
def FormPairStatement : Prop := OnA fun k _ _ _ _ A S M => ∀ (f g : Form k) a b (N : ℕ), f.n ≤ g.n → Par f S a → Par g S b → DeepCharacters.IsPlacesOverModulus N S → (∀ v ∈ S, pv v M.val = N) → IsSmallLevelAtPlaces S g.n M → ∃ L L', ∃ (β : (k →+* ℂ) → List CharacterEntry) (j₀ : ℕ),
  IsArchimedeanParameterList volume A f L ∧ IsArchimedeanParameterList volume A g L' ∧ (∀ τ, ex (β τ) = ex (L τ) + Multiset.replicate (g.n + 1 - f.n) 0) ∧ ∀ j ≥ j₀, ∀ χ : DirichletCharacter ℂ (N ^ (2 * j)), DeepCharacters.Dch N j χ →
    RSx S (fun u => ten (a u + Multiset.replicate (g.n + 1 - f.n) 1) (tw b (DeepCharacters.dc χ) u)) (∑ τ, ArchimedeanWhittaker.entrySums (β τ) (L' τ))
def Add (X : ∀ {ι : Type} [Fintype ι], (ι → Multiset ℂ) → (ι → Multiset ℂ) → Prop) : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (c d : Form k) (W : RealIsobaricSum k) Lc Ld
  (L : Fin W.r → (k →+* ℂ) → List CharacterEntry), (∀ n τ, (gA A τ : G k n →* GL (Fin n) ℝ) = gr τ) → IsWeakProduct c d W → IsArchimedeanParameterList volume A c Lc → IsArchimedeanParameterList volume A d Ld → (∀ i, IsArchimedeanParameterList volume A (W.f i) (L i)) →
  X (fun τ => ∑ i, (ex (L i τ)).map (· + (W.x i : ℂ))) fun τ => (ex (Lc τ)).bind fun z => (ex (Ld τ)).map (z + ·)
def St_all : Prop := Add fun a b => ∑ τ, a τ = ∑ τ, b τ
def St_add : Prop := Add fun a b => a = b
def WeakProductExponentsAdd : Prop := ExponentsAdd

end GeneralLinearForms.AdditiveExponents
