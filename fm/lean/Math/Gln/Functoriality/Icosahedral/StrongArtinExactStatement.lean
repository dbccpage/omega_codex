import Gln.Functoriality.SmallRank.Statements.Functoriality.MainTheorems
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace IcosahedralArtin.StrongArtinStatements
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc TotallyRealAndCMFunctoriality
def ExactAt {F : Fld} [NumberField F] {N : ℕ} (ρ : Gal F →* Mat N ℂ) (π : UC F) : Prop := π.1.1 = N ∧
  (∀ v, ∃ V : WeilDeligneRep₂ F (ptV F v).P ℂ N, V.N = 0 ∧ (∀ w (g : Gal F), (g : G) = w.1 → V.ρ w = ρ g) ∧ (cuspidalLocalParameters π).fin v = V.par) ∧
  (∀ (w : RP F) (c : Gal F), IsConjAt F w.1 c → ∃ a b : ℕ, a + b = N ∧ (ρ c).trace = (a : ℂ) - b ∧
    (cuspidalLocalParameters π).re w = Multiset.replicate a (.inl (false, 0), 0) + Multiset.replicate b (.inl (true, 0), 0)) ∧
  ∀ w : CP F, (cuspidalLocalParameters π).co w = Multiset.replicate N (0, 0)
def OverAdm (H : ∀ (F : Fld) (N : ℕ), (Gal F →* Mat N ℂ) → Prop) : Prop :=
  ∀ (F₀ F L : Fld) [NumberField F₀] [IsTotallyReal F₀] [NumberField F], F₀ ≤ F → F ≤ L → SolStep F₀ L →
    ∀ (N : ℕ) (ρ : Gal F →* Mat N ℂ), Continuous ρ → Irred ρ → H F N ρ → ∃ π : UC F, ExactAt ρ π
def StrongArtinRankTwoExact : Prop := OverAdm fun _ N _ => N = 2
def StrongArtinA5Exact : Prop := OverAdm fun F _ ρ => ∃ p : Gal F →* alternatingGroup (Fin 5), Function.Surjective p ∧
  ∀ g, p g = 1 ↔ ∃ c : ℂ, ρ g = c • 1
end IcosahedralArtin.StrongArtinStatements
