import Gln.Functoriality.Icosahedral.QuinticInduction
import Gln.Functoriality.Icosahedral.StrongArtinA5Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.MatrixAveraging
open NumberField Filter Matrix
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace IcosahedralArtin.A
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open SolubleTowers (HasFiniteLevel₅ Chf MatchesAlmostEverywhere₂)
open TotallyRealFunctoriality (IsTotallyRealOrCM₂)
def Cov (Q : Type) [Group Q] (Γ₀ : Subgroup (GL (Fin 2) ℂ)) (p₀ : Γ₀ →* Q) : Prop := Function.Surjective p₀ ∧
  (∀ c : ℂˣ, GeneralLinearGroup.scalar (Fin 2) c ∈ Γ₀) ∧ ∀ g : Γ₀, p₀ g = 1 ↔ ∃ c : ℂ, g.1.val = c • 1
def A5EmbedsInPGL2 : Prop := Nonempty (Ico (alternatingGroup (Fin 5))) ∧ ∃ Γ₀ p₀, Cov (alternatingGroup (Fin 5)) Γ₀ p₀
def Chi : Prop := ∀ (E E' : Fld) [NumberField E] [NumberField E'] s σ η (C : CycExt E E' 2 s σ η) (ε : Gal E →* ℂˣ), HasFiniteLevel₅ ε → (∀ g, ε g ^ 2 = 1) →
  ∃ χ : Gal E' →* ℂˣ, HasFiniteLevel₅ χ ∧ ∀ (x y : Gal E') (x' : Gal E), (y : G) = s * x * s⁻¹ → (x' : G) = x → χ y = ε x' * χ x
def Trf : Prop := ∀ (Γ Q : Type) [Group Γ] [Group Q] [Finite Q] (I : Ico Q) (Γ₀ : Subgroup (GL (Fin 2) ℂ)) (p₀ : Γ₀ →* Q) (p : Γ →* Q)
  (χ : I.H2.comap p →* ℂˣ) (s : Γ), Cov Q Γ₀ p₀ → Function.Surjective p → p s ∈ I.H4 → p s ∉ I.H2 →
  (∀ x y : I.H2.comap p, (y : Γ) = s * x * s⁻¹ → (χ y : ℂ) = (if p x = 1 then 1 else -1) * χ x) →
  ∃ ρ : Γ →* Γ₀, (∀ g, p₀ (ρ g) = p g) ∧ ∀ M : Subgroup Γ, M.Normal → M ≤ p.ker → (∀ x : I.H2.comap p, (x : Γ) ∈ M → χ x = 1) →
    ∀ g ∈ M, ρ g = 1
def TateLiftingIcosahedral : Prop := ∀ (k : Fld) [NumberField k] (Q : Type) [Group Q] [Finite Q] (Γ₀ : Subgroup (GL (Fin 2) ℂ)) (p₀ : Γ₀ →* Q) (p : Gal k →* Q),
  Nonempty (Ico Q) → Cov Q Γ₀ p₀ → Function.Surjective p → HasFiniteLevel₅ p →
  ∃ ρ : Gal k →* Mat 2 ℂ, HasFiniteLevel₅ ρ ∧ ∀ g, p g = 1 ↔ ∃ c : ℂ, ρ g = c • 1
def Gen (Γ : Type) [Group Γ] (M : Subgroup Γ) : Subring (Γ → ℂ) := Subring.closure
  {f | (∃ χ : Γ →* ℂˣ, (∀ g ∈ M, χ g = 1) ∧ f = fun g => (χ g : ℂ)) ∨
    ∃ ρ : Γ →* Mat 2 ℂ, Irred ρ ∧ (∀ g ∈ M, ρ g = 1) ∧ f = fun g => (ρ g).trace}
def CentralCharacterExtends : Prop := ∀ (Γ Q : Type) [Group Γ] [Group Q] [Finite Q] (ρ : Γ →* Mat 2 ℂ) (p : Γ →* Q) (ω₀ ω : p.ker →* ℂˣ) (M : Subgroup Γ),
  Function.Surjective p → Nonempty (Ico Q) → (∀ g, p g = 1 ↔ ∃ c : ℂ, ρ g = c • 1) → (∀ z : p.ker, ρ z = (ω₀ z : ℂ) • 1) →
  M.Normal → M ≤ p.ker → (∀ z : p.ker, (z : Γ) ∈ M → ω z = 1 ∧ ω₀ z = 1) → (∀ (z : p.ker) (g : Γ), g * z * g⁻¹ * (z : Γ)⁻¹ ∈ M) →
  ∃ (j : ℕ) (lam : Γ →* ℂˣ), j ≤ 1 ∧ (∀ g ∈ M, lam g = 1) ∧ ∀ z : p.ker, ω z = ω₀ z ^ j * lam z
def IrreducibleCharactersInRing : Prop := ∀ (Γ Q : Type) [Group Γ] [Group Q] [Finite Q] (N : ℕ) (ρ : Γ →* Mat 2 ℂ) (r : Γ →* Mat N ℂ) (p : Γ →* Q),
  Function.Surjective p → Nonempty (Ico Q) → (∀ g, p g = 1 ↔ ∃ c : ℂ, ρ g = c • 1) → (∀ g, p g = 1 → ∃ c : ℂ, r g = c • 1) → Irred r →
  (ρ.ker ⊓ r.ker).FiniteIndex → (fun g => (r g).trace) ∈ Gen Γ (ρ.ker ⊓ r.ker)
def ArtinCharactersAutomorphic : Prop := ∀ (F : Fld) [NumberField F] (N : ℕ) (r : Gal F →* Mat N ℂ) (M : Subgroup (Gal F)), IsTotallyRealOrCM₂ F → HasFiniteLevel₅ r → Irred r →
  (∃ L : Fld, FiniteDimensional ℚ L ∧ ∀ g : Gal F, (g : G) ∈ Gal L → g ∈ M) → (fun g => (r g).trace) ∈ Gen (Gal F) M →
  ∃ π : CF F, MatchesAlmostEverywhere₂ {π} (WeilDeligneTheory.ch r) ∧ ∀ φ, isobaricInfinitesimalCharacter {π} φ = Multiset.replicate N 0
def TChi : Prop := BaseChangeInputs → SolubleTowers.IdeleClassUnitaryCharacterExtension → CyclicBaseChange.C.ArthurClozel₂ (fun _ => True) → Chi
def TTateI : Prop := BaseChangeInputs → Chi → Trf → TateLiftingIcosahedral
def A5EmbedsInPGL2Theorem : Prop := Klein → A5EmbedsInPGL2
def IrreducibleCharactersInRingTheorem : Prop := CentralCharacterExtends → IrreducibleCharactersInRing
def ArtinAutomorphyReduction : Prop := BaseChangeInputs → SolubleTowers.VirtualIrreducibleCuspidal → SolubleTowers.VAg → SolubleTowers.InfCharTensorAdmissible → SolubleTowers.ArtinInfinityTypeOfMatching → SolubleTowers.N.StrongArtinAdmissible → InfinitesimalCharacterZero₂ → All2 → ArtinCharactersAutomorphic
def ProjectiveImageA5Theorem : Prop := BaseChangeInputs → SolubleTowers.ContragredientTransport → SolubleTowers.ModelsInAlgClosure → A5EmbedsInPGL2 → TateLiftingIcosahedral → IrreducibleCharactersInRing → ArtinCharactersAutomorphic → StrongArtinStatements.StrongArtinA5
end IcosahedralArtin.A
