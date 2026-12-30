import Gln.Functoriality.SmallRank.AutomorphicForms.WeightCongruences.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.IntermediateStatements
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open AutomorphicComparison (Rp GLv)
open WeilDeligneTheory (Mat)
set_option linter.unusedVariables false
noncomputable section
namespace UnitarySimilitudeShimura.Cl
def Soft4' : Prop := UnitaryBaseChange.ForAllDivisionAlgebraData fun E _ _ _ B _ _ _ _ _ N C S A =>
  ∀ (l : UnitaryBaseChange.HighestWeightDatum A) (π' : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)), UnitaryBaseChange.ConstA (C := C) l π' → ∀ w ∈ S,
  ∀ σ : Rp (GLv (Fin N) w), AutomorphicRepresentationsGL.SC σ → ∀ (d : ℕ) (r : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ →* Mat d ℂ), SimpleTraceFormula.IsIrreducibleSmoothDivisionRep r →
    SimpleTraceFormula.JLs (v := w) (fun g => (r g).trace) σ →
  ∀ j' : (Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ), j' ≠ 0 → (∀ y, j' y ∈ π') →
    (∀ g ∈ DefiniteUnitaryGroup.LocalReducedNormUnitSet B N C w, ∀ y, j' (r (prG C w g) *ᵥ y) = act UnitaryBaseChange.t1 g (j' y)) →
  ∃ σ' : Rp (GLv (Fin N) w), UnitaryBaseChange.LocalJacquetLanglandsComponent π' w σ' ∧ DefiniteUnitaryGroup.IsUnramifiedTwist σ' σ

def tw {Γ κ : Type} [Group Γ] [Fintype κ] [DecidableEq κ] (τ : Γ →* Matrix κ κ ℂ) :
    (Γ → κ → ℂ) ≃ₗ[ℂ] (Γ → κ → ℂ) where
  toFun F h := τ h⁻¹ *ᵥ F h
  invFun F h := τ h *ᵥ F h
  map_add' F F' := by ext h; simp [Matrix.mulVec_add]
  map_smul' c F := by ext h; simp [Matrix.mulVec_smul]
  left_inv F := by funext h; simp [← map_mul]
  right_inv F := by funext h; simp [← map_mul]
theorem tw_act {Γ κ : Type} [Group Γ] [Fintype κ] [DecidableEq κ] (τ : Γ →* Matrix κ κ ℂ) (g : Γ) (F : Γ → κ → ℂ) :
    tw τ (act UnitaryBaseChange.t1 g F) = act τ g (tw τ F) := by
  funext h
  change τ h⁻¹ *ᵥ ((1 : Matrix κ κ ℂ) *ᵥ F (h * g)) = τ g *ᵥ (τ (h * g)⁻¹ *ᵥ F (h * g))
  simp [← map_mul]

def Tw : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (B : Type) [DivisionRing B] [Algebra E B]
  [StarRing B] [StarModule E B] [FiniteDimensional E B] (N : ℕ) (C : AdConj E) (S : Finset (Pl E))
  (_ : Frame N B C S) (A : UnitaryTraceComparison.Arch N (E := E) B) (a : UnitaryBaseChange.HighestWeightDatum A) (τ : FiniteAdelicUnitaryGroup₄ B C →* Matrix a.κ a.κ ℂ),
  (∀ γ, τ (jG B C γ) = a.ρ γ) → (UnitaryBaseChange.AlgebraicAutomorphicForms C a).map (tw τ).toLinearMap = SmoothAlgebraicForms (RationalPoints B C) τ ∧
    ∀ π, UnitaryBaseChange.ConstA a π ↔ Const (RationalPoints B C) τ (π.map (tw τ).toLinearMap)

def W0 : Prop := UnitaryBaseChange.UnitaryBasicFacts → Soft4' → UnitaryBaseChange.ForAllDivisionAlgebraData fun E _ _ _ B _ _ _ _ _ N C S _ =>
  SmoothAlgebraicForms (RationalPoints B C) (tr1 _) ≤ sSup {ρ | Const (RationalPoints B C) (tr1 _) ρ} ∧
  ∀ ρ, Const (RationalPoints B C) (tr1 _) ρ → ∀ w ∈ S,
  ∀ σ : Rp (GLv (Fin N) w), AutomorphicRepresentationsGL.SC σ → ∀ (d : ℕ) (r : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ →* Mat d ℂ), SimpleTraceFormula.IsIrreducibleSmoothDivisionRep r →
    SimpleTraceFormula.JLs (v := w) (fun g => (r g).trace) σ →
  ∀ j' : (Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ), j' ≠ 0 → (∀ y, j' y ∈ ρ) →
    (∀ g ∈ DefiniteUnitaryGroup.LocalReducedNormUnitSet B N C w, ∀ y, j' (r (prG C w g) *ᵥ y) = act (tr1 _) g (j' y)) →
  ∃ σ' : Rp (GLv (Fin N) w), UnitaryBaseChange.LocalJacquetLanglandsComponent ρ w σ'

def Scal : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (B : Type) [DivisionRing B] [Algebra E B]
  [StarRing B] [StarModule E B] [FiniteDimensional E B] (N : ℕ) (C : AdConj E) (S : Finset (Pl E))
  (_ : Frame N B C S) (w : Pl E) (ψ : Spl B N w) (j : ℕ), conjPlace E w ≠ w → ∃ J : Finset (FiniteAdelicUnitaryGroup₄ B C),
  (∀ a ∈ J, a ∈ LocalUnitarySubgroup₂ B C w ∧ splitPlaceProjection C ψ a ∈ HeckeDoubleCoset₂ w N j) ∧
  (∀ g ∈ LocalUnitarySubgroup₂ B C w, splitPlaceProjection C ψ g ∈ HeckeDoubleCoset₂ w N j → ∃! a, a ∈ J ∧ a⁻¹ * g ∈ Kw C ψ) ∧
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (τ : FiniteAdelicUnitaryGroup₄ B C →* Matrix κ κ ℂ) π, Const (RationalPoints B C) τ π →
    ∃ t : ℂ, ∀ y ∈ π, (∀ u ∈ Kw C ψ, act τ u y = y) → ∑ a ∈ J, act τ a y = t • y
end UnitarySimilitudeShimura.Cl
