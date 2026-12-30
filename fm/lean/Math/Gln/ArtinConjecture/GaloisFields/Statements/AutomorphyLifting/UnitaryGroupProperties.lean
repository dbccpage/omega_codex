import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroups.IntegralForms
import Gln.Functoriality.SmallRank.Assembly.TensorProduct.CoreHypotheses
set_option autoImplicit false
set_option linter.unusedVariables false
open scoped Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange
open DefiniteUnitaryGroup (FiniteAdelicUnitaryGroup₄ LocalUnitarySubgroup₂ prG Datum Frame Hyp Comp HasNonzeroFixedVector act IsUnramifiedTwist splitPlaceProjection)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryTraceFormula (PrincipalCongruenceSubgroup₆)
open AutomorphyLiftingStatement (Ql conjPlace)
open LocalLiftingRing (Cf OE)
open ArtinGalois.UnitaryFormCount
noncomputable section
namespace ArtinGalois.DC
section defs
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AutomorphyLiftingStatement.AdConj k} {S : Finset (Pl k)}

def TrivialAtConjugatePair₂ (C : AutomorphyLiftingStatement.AdConj k) (w : Pl k) : Subgroup (FiniteAdelicUnitaryGroup₄ B C) := (prG C w).ker ⊓ (prG C (conjPlace k w)).ker

def jw (F : Frame N B C S) (w : Pl k) (hw : w ∉ S) : GLv (Fin N) w →* FiniteAdelicUnitaryGroup₄ B C :=
  if h : conjPlace k w ≠ w then
    (Classical.choose ((DefiniteUnitaryGroup.tFacts N k B C S F).iota w h)).comp
      (Units.map (F.ψ w hw).symm.toRingEquiv.toRingHom.toMonoidHom)
  else 1

def LocalHeckeSum (F : Frame N B C S) (w : Pl k) (hw : w ∉ S) (J : Finset (GLv (Fin N) w)) {X : Type} [AddCommMonoid X]
    (f : FiniteAdelicUnitaryGroup₄ B C → X) : FiniteAdelicUnitaryGroup₄ B C → X := fun x => ∑ c ∈ J, f (x * jw F w hw c)
end defs

def SplitPlaceEmbeddingProperties : Prop := ForallHyperspecialFrames fun k _ _ B _ _ _ _ _ N C S _ F l => ∀ (w : Pl k) (hw : w ∉ S), conjPlace k w ≠ w →
  (∀ x, splitPlaceProjection C (F.ψ w hw) (jw F w hw x) = x) ∧ (∀ x, jw F w hw x ∈ LocalUnitarySubgroup₂ B C w) ∧
  (∀ x, jw F w hw x ∈ F.K ↔ x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N)) ∧
  (∀ g, ∃ h ∈ TrivialAtConjugatePair₂ C w, g = jw F w hw (splitPlaceProjection C (F.ψ w hw) g) * h) ∧
  (∀ x, ∀ h ∈ TrivialAtConjugatePair₂ C w, jw F w hw x * h = h * jw F w hw x) ∧
  (∀ g ∈ F.K, ∀ h ∈ TrivialAtConjugatePair₂ C w, g = jw F w hw (splitPlaceProjection C (F.ψ w hw) g) * h → h ∈ F.K) ∧
  (∀ g ∈ TrivialAtConjugatePair₂ C w, splitPlaceProjection C (F.ψ w hw) g = 1) ∧
  ∀ δ ∈ DefiniteUnitaryGroup.RationalPoints B C, prG C w δ = 1 → δ = 1

def LocalTypeProperties : Prop := ForallHyperspecialFrames fun k _ _ B _ _ _ _ _ N C S _ F l => ∀ (π₀ : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ))
  (σ₀ : ∀ w : Pl k, Rp (GLv (Fin N) w)), Cst F l π₀ σ₀ → (∀ w ∉ S, conjPlace k w ≠ w → (σ₀ w).Sph) →
  ∃ (d : ℕ) (Λ : FiniteAdelicUnitaryGroup₄ B C →* WeilDeligneTheory.Mat d ℂ), (∀ g, (∀ w ∈ S, prG C w g = 1) → Λ g = 1) ∧
    IsOpen {u : F.K | Λ u = 1} ∧ (Λ '' (F.K : Set (FiniteAdelicUnitaryGroup₄ B C))).Finite ∧
    (∃ φ₀ : (Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ), φ₀ ≠ 0 ∧ (∀ v, φ₀ v ∈ π₀) ∧
      ∀ u ∈ F.K, ∀ v, act t1 u (φ₀ v) = φ₀ (Λ u *ᵥ v)) ∧
    ∀ π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ), ConstA l π → ∀ φ : (Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ), φ ≠ 0 →
      (∀ v, φ v ∈ π) → (∀ u ∈ F.K, (∀ w ∉ S, prG C w u = 1) → ∀ v, act t1 u (φ v) = φ (Λ u *ᵥ v)) →
      ∀ w ∈ S, ∃ σ' : Rp (GLv (Fin N) w), LocalJacquetLanglandsComponent π w σ' ∧ IsUnramifiedTwist σ' (σ₀ w)

def HeckeP : Prop := ForallHyperspecialFrames fun k _ _ B _ _ _ _ _ N C S _ F l => ∀ π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ), ConstA l π →
  ∀ (w : Pl k) (hw : w ∉ S), conjPlace k w ≠ w → (∃ σ : Rp (GLv (Fin N) w), Comp t1 π (F.ψ w hw) σ) ∧
    ∀ σ : Rp (GLv (Fin N) w), Comp t1 π (F.ψ w hw) σ →
    ((∃ F₀ ∈ π, F₀ ≠ 0 ∧ ∀ u ∈ F.K ⊓ LocalUnitarySubgroup₂ B C w, act t1 u F₀ = F₀) → σ.Sph ∧ (AutomorphicTensorProduct.sat σ).card = N ∧
      ∀ F₀ ∈ π, (∀ u ∈ F.K ⊓ LocalUnitarySubgroup₂ B C w, act t1 u F₀ = F₀) → ∀ i ≤ N, ∀ J : Finset (GLv (Fin N) w),
        (DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) (UnitaryTraceFormula.tk w N i) J → LocalHeckeSum F w hw J F₀ = UnitaryTraceFormula.ev w N i (AutomorphicTensorProduct.sat σ) • F₀) ∧
        (DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) (UnitaryTraceFormula.tk w N i)⁻¹ J →
          LocalHeckeSum F w hw J F₀ = UnitaryTraceFormula.ev w N i ((AutomorphicTensorProduct.sat σ).map (·⁻¹)) • F₀))

def TypedFormsSpannedByConstituents : Prop := ForallHyperspecialFrames fun k _ _ B _ _ _ _ _ N C S _ F l => ∀ (d : ℕ) (Λ : FiniteAdelicUnitaryGroup₄ B C →* WeilDeligneTheory.Mat d ℂ),
  IsOpen {u : F.K | Λ u = 1} → ∀ (w₁ : Pl k) (h₁ : w₁ ∉ S) (m : ℕ) (θ : GLv (Fin N) w₁ → ℂ),
  (∀ g ∈ PrincipalCongruenceSubgroup₆ w₁ N m, ∀ h ∈ PrincipalCongruenceSubgroup₆ w₁ N m, θ (g * h) = θ g * θ h) → (∃ m', ∀ g ∈ PrincipalCongruenceSubgroup₆ w₁ N m', θ g = 1) →
  LevelEquivariantHom F l Λ h₁ m θ (AlgebraicAutomorphicForms C l) ⊆
    Submodule.span ℂ (⋃ π ∈ {π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ) | ConstA l π}, LevelEquivariantHom F l Λ h₁ m θ π)

def PadicCoefficientSystem : Prop := ForallHyperspecialFrames fun k _ _ B _ _ _ _ _ N C S _ F l => ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (b κ f : ℕ)
  (w₀ : Pl k) (h₀ : w₀ ∉ S), N = 2 * b + 1 → 0 < κ → (∀ τ j, l.a τ j = ((κ : ℤ) - 1) * ((b : ℤ) - j.val)) →
  (∀ w : Pl k, (p : RingOfIntegers k) ∈ w.asIdeal → conjPlace k w ≠ w ∧ w ∉ S) →
  (p : RingOfIntegers k) ∈ w₀.asIdeal → (p : RingOfIntegers k) ∉ w₀.asIdeal ^ 2 → (SymplecticTransfer.qv w₀ : ℝ) = p ^ f →
  ∃ (E : Cf p) (dξ : ℕ) (ξ : FiniteAdelicUnitaryGroup₄ B C →* Matrix (Fin dξ) (Fin dξ) (Ql p)) (e : Fin dξ ≃ l.κ) (Y : GL l.κ ℂ),
    FiniteDimensional ℚ_[p] E ∧
    (∀ γ : unitary B, Y.val * Matrix.reindex e e ((ξ (DefiniteUnitaryGroup.jG B C γ)).map ι) = l.ρ γ * Y.val) ∧
    (∀ g, (∀ w : Pl k, (p : RingOfIntegers k) ∈ w.asIdeal → prG C w g = 1) → ξ g = 1) ∧
    (∀ u ∈ F.K, ∀ r s, ξ u r s ∈ OE E) ∧
    ∀ i ≤ N, ∀ x ∈ SymplecticTransfer.IntegralGLSubgroup w₀ (Fin N), ∀ y ∈ SymplecticTransfer.IntegralGLSubgroup w₀ (Fin N), ∀ r s,
      (p : Ql p) ^ (f * ((κ - 1) * i * (N - i) / 2)) * ξ (jw F w₀ h₀ (x * (UnitaryTraceFormula.tk w₀ N i)⁻¹ * y)) r s ∈ OE E

def CoefficientsOfWeylLattice : Prop := WeylLat → PadicCoefficientSystem
def DefiniteCountOfBasicFacts : Prop := UnitaryBasicFacts → AbsCount → ConstituentContribution → PadicCoefficientSystem → SplitPlaceEmbeddingProperties → LocalTypeProperties → HeckeP → TypedFormsSpannedByConstituents → DCount
end ArtinGalois.DC
