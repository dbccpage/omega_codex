import Gln.Functoriality.Statements.Statements.Cuspidality.ArtinMackeyStatements
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality
def SubfieldAdmissible : Prop := Ext fun F L _ _ _ _ _ => IsTotallyReal L ∨ IsCMField L → SolubleTowers.Admissible F
def AbsoluteGaloisCharacterReciprocity : Prop := All fun L _ _ => ∀ χ : Gal(AlgebraicClosure L/L) →* ℂˣ, Continuous χ →
  ∃ c, IsUnitaryHeckeCharacter₂ c ∧ ∀ᶠ w : Pl L in cofinite, (∃ σ : Gal(AlgebraicClosure L/L), NonSolubleDescent.IsFrobeniusOverPlace₂ w σ) ∧ ∀ σ, NonSolubleDescent.IsFrobeniusOverPlace₂ w σ → c w = χ σ
def PrimeRankNonCuspidalBaseChange : Prop := Ext fun F L _ _ _ _ _ => IsGalois F L → IsTotallyReal L ∨ IsCMField L →
  ∀ (f : Form F) a, Par f a → f.n.Prime → ¬ IsCuspidalFamily (bc L a) → ∃ (K : IntermediateField F L) (μ : Form K) (e : ℕ)
    (θ : Gal(AlgebraicClosure L/K) →* GL (Fin e) ℂ) (χ : Gal(AlgebraicClosure L/L) →* ℂˣ),
    μ.n = 1 ∧ NonSolubleDescent.Over χ θ ∧ NonSolubleDescent.IsLift μ θ f
def PrimeRankInducedBaseChange : Prop := Ext fun F L _ _ _ _ _ => IsGalois F L → IsTotallyReal L ∨ IsCMField L →
  ∀ (f : Form F) a, Par f a → f.n.Prime → ∀ (K : IntermediateField F L) (μ : Form K) (e : ℕ)
    (θ : Gal(AlgebraicClosure L/K) →* GL (Fin e) ℂ) (χ : Gal(AlgebraicClosure L/L) →* ℂˣ),
    μ.n = 1 → NonSolubleDescent.Over χ θ → NonSolubleDescent.IsLift μ θ f → ¬ IsCuspidalFamily (bc L a)
def RankOneAlmostUnramified : Prop := All fun F _ _ => ∀ μ : Form F, μ.n = 1 → ∃ c : Pl F → ℂ, Par μ (sing c)
end TransferCuspidality
