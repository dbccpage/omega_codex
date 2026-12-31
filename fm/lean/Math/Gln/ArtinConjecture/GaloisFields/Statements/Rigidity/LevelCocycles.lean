import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.LimitStep

set_option autoImplicit false

open scoped Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes ArtinGalois.BNodes3 ArtinGalois.BNodes33 ArtinGaloisProofs.RigidityModEta ArtinGaloisProofs.RigidityLimitStep
open Filter
noncomputable section
namespace ArtinGaloisProofs.LevelCocyclesUnramified

def PinLevQ : Prop := Data fun p _ _ _ _ _ _ _ _ _ d9 _ S d11 Q _ A _ _ _ ρ ρ' η _ Y =>
  (∀ i : d11.gs, ρ' (fun n => (Q n).τ i) = Y * ρ (fun n => (Q n).τ i) * th (ultralimitQuadraticCharacter S.δ fun n => (Q n).τ i) Y⁻¹) →
  ∀ j : ℕ, ∃ (X : Type) (_ : AddCommGroup X) (_ : Finite X) (a : G → X → X) (z : ℕ → G → X),
    C1S d9.F (fun P => (p : Zb) ∈ P) a ∧ (∃ k : ℕ, ∀ x : X, p ^ k • x = 0) ∧ (∀ x, a 1 x = x) ∧
    (∀ g ∈ Gal d9.F, a g 0 = 0) ∧
    (∀ᶠ n in (hyperfilter ℕ : Filter ℕ), Z1 (Gal d9.F) a (z n) ∧ C1S d9.F ((Q n).S p d9.F) (z n) ∧
      (∀ g ∉ Gal d9.F, z n g = 0) ∧ (∀ i, z n ((Q n).τ i) = 0) ∧
      ∀ i, ∀ u ∈ Ine ((Q n).P i) ⊓ Gal d9.F, ∀ x, a u x = x) ∧
    ∀ g ∈ EventuallyGaloisSequences d9.F, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      (∀ᶠ m in (hyperfilter ℕ : Filter ℕ), z m (g m) = z m (g n)) →
      ∀ a b, ∃ e : S.E, ‖(e : Ql p)‖ ≤ ((p : ℝ) ^ j)⁻¹ ∧
        TwistedConjugationDifference S.δ Y ρ ρ' g a b - TwistedConjugationDifference S.δ Y ρ ρ' (fun _ => g n) a b = η * algebraMap S.E A e

def UnramifiedOfKillsTameGenerators : Prop := ∀ (p : ℕ) (F : Fld) (ι : Type) (Q : FrobeniusTameData ι) (X : Type) [AddCommGroup X] (a : G → X → X) (z : G → X),
  (∀ i, TameGen p F (Q.P i) (Q.τ i)) → (∃ k : ℕ, ∀ x : X, p ^ k • x = 0) → (∀ x, a 1 x = x) →
  (∀ g ∈ Gal F, a g 0 = 0) → (∀ i, ∀ u ∈ Ine (Q.P i) ⊓ Gal F, ∀ x, a u x = x) →
  Z1 (Gal F) a z → C1S F (Q.S p F) z → (∀ i, z (Q.τ i) = 0) → C1S F (fun P => (p : Zb) ∈ P) z

def PinningOfUnramifiedLevel : Prop := UnramifiedOfKillsTameGenerators → PinLevQ → SoclePartAgreesAtLevel

end ArtinGaloisProofs.LevelCocyclesUnramified
