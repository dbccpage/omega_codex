import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.UnitaryGroupProperties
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
open ArtinGalois.UnitaryFormCount ArtinGalois.DC
noncomputable section
namespace ArtinGalois.DC
def Core : Prop := ForallHyperspecialFrames fun k _ _ B _ _ _ _ _ N C S _ F l => ∀ (p b κ f : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ)
  (w₀ w₁ : Pl k) π₀ σ₀,
  N = 2 * b + 1 → 0 < κ → (∀ τ j, l.a τ j = ((κ : ℤ) - 1) * ((b : ℤ) - j.val)) →
  (∀ w : Pl k, (p : RingOfIntegers k) ∈ w.asIdeal → conjPlace k w ≠ w ∧ w ∉ S) →
  (p : RingOfIntegers k) ∈ w₀.asIdeal → (p : RingOfIntegers k) ∉ w₀.asIdeal ^ 2 → (SymplecticTransfer.qv w₀ : ℝ) = p ^ f →
  (p : RingOfIntegers k) ∈ w₁.asIdeal → w₀ ≠ w₁ → w₀ ≠ conjPlace k w₁ → (∀ g ∈ PrincipalCongruenceSubgroup₆ w₁ N 1, IsOfFinOrder g → g = 1) →
  Cst F l π₀ σ₀ → (∀ w ∉ S, conjPlace k w ≠ w → (σ₀ w).Sph) →
  ∃ (d : ℕ) (Λ : FiniteAdelicUnitaryGroup₄ B C →* WeilDeligneTheory.Mat d ℂ) (h₁ : w₁ ∉ S), (∀ g, (∀ w ∈ S, prG C w g = 1) → Λ g = 1) ∧
  ∀ (m m' : ℕ) (θ : GLv (Fin N) w₁ → ℂ), 1 ≤ m → m ≤ m' →
  (∀ g ∈ PrincipalCongruenceSubgroup₆ w₁ N m, ∀ h ∈ PrincipalCongruenceSubgroup₆ w₁ N m, θ (g * h) = θ g * θ h) → (∀ g ∈ PrincipalCongruenceSubgroup₆ w₁ N m', θ g = 1) →
  ∃ (r : ℕ) (π : Fin r → Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)) (σ : Fin r → ∀ w : Pl k, Rp (GLv (Fin N) w)), iSupIndep π ∧
    (∀ y, Cst F l (π y) (σ y) ∧ (∀ w ∈ S, IsUnramifiedTwist (σ y w) (σ₀ w)) ∧
      (∀ w ∉ S, conjPlace k w ≠ w → w ≠ w₁ → w ≠ conjPlace k w₁ → (σ y w).Sph ∧ ((p : RingOfIntegers k) ∉ w.asIdeal →
        ∀ i, ‖ι.symm ((AutomorphicTensorProduct.sat (σ y w)).esymm i - (AutomorphicTensorProduct.sat (σ₀ w)).esymm i)‖ < 1)) ∧
      ∀ i ≤ N, ‖(p : Ql p) ^ (f * (κ * i * (N - i) / 2)) *
        ι.symm (((AutomorphicTensorProduct.sat (σ y w₀)).map (·⁻¹)).esymm i - ((AutomorphicTensorProduct.sat (σ₀ w₀)).map (·⁻¹)).esymm i)‖ < 1) ∧
    (PrincipalCongruenceSubgroup₆ w₁ N m).relIndex (PrincipalCongruenceSubgroup₆ w₁ N 1) ≤ ∑ y, Module.finrank ℂ (Submodule.span ℂ (LevelEquivariantHom F l Λ h₁ m θ (π y)))


section defs
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AutomorphyLiftingStatement.AdConj k} {S : Finset (Pl k)}

def rp (w : Pl k) (g : GLv (Fin N) w) : Finset (GLv (Fin N) w) :=
  if h : ∃ J, DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) g J then h.choose else ∅

def tg (w₀ w : Pl k) (i : ℕ) : GLv (Fin N) w := if w = w₀ then (UnitaryTraceFormula.tk w N i)⁻¹ else UnitaryTraceFormula.tk w N i

def Top (F : Frame N B C S) (w₀ : Pl k) (b : Pl k × ℕ) {V X : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup X] [Module ℂ X] (φ : V →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → X)) : V → (FiniteAdelicUnitaryGroup₄ B C → X) := fun v =>
  if hw : b.1 ∉ S then LocalHeckeSum F b.1 hw (rp b.1 (tg w₀ b.1 b.2)) (φ v) else φ v

def ev0 (w₀ : Pl k) (σ₀ : ∀ w : Pl k, Rp (GLv (Fin N) w)) (b : Pl k × ℕ) : ℂ :=
  if b.1 = w₀ then UnitaryTraceFormula.ev b.1 N b.2 ((AutomorphicTensorProduct.sat (σ₀ b.1)).map (·⁻¹)) else UnitaryTraceFormula.ev b.1 N b.2 (AutomorphicTensorProduct.sat (σ₀ b.1))

def nv (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (κ f : ℕ) (w₀ : Pl k) (b : Pl k × ℕ) (c : ℂ) : Ql p :=
  if b.1 = w₀ then (p : Ql p) ^ (f * ((κ - 1) * b.2 * (N - b.2) / 2)) * ι.symm c else ι.symm c

def IsAdmissibleHeckeIndex (p : ℕ) (w₀ w₁ : Pl k) (b : Pl k × ℕ) : Prop := b.1 ∉ S ∧ conjPlace k b.1 ≠ b.1 ∧ b.1 ≠ w₁ ∧ b.1 ≠ conjPlace k w₁ ∧
  b.2 ≤ N ∧ ((p : RingOfIntegers k) ∉ b.1.asIdeal ∨ b.1 = w₀)
end defs

def Ctx (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B] [StarRing B]
    [StarModule k B] [FiniteDimensional k B] (N : ℕ) (C : AutomorphyLiftingStatement.AdConj k) (S : Finset (Pl k)) (A : UnitaryTraceComparison.Arch N (E := k) B)
    (F : Frame N B C S) (l : HighestWeightDatum A) (p b κ f : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (w₀ w₁ : Pl k)
    (π₀ : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)) (σ₀ : ∀ w : Pl k, Rp (GLv (Fin N) w)) (d : ℕ) (Λ : FiniteAdelicUnitaryGroup₄ B C →* WeilDeligneTheory.Mat d ℂ) :
    Prop :=
  UnitaryLift.Unr k ∧ Odd N ∧ 1 < N ∧ Datum B N C S ∧ (∀ w, conjPlace k w = w → Hyp B N C w (F.K ⊓ LocalUnitarySubgroup₂ B C w)) ∧
  N = 2 * b + 1 ∧ 0 < κ ∧ (∀ τ j, l.a τ j = ((κ : ℤ) - 1) * ((b : ℤ) - j.val)) ∧
  (∀ w : Pl k, (p : RingOfIntegers k) ∈ w.asIdeal → conjPlace k w ≠ w ∧ w ∉ S) ∧
  (p : RingOfIntegers k) ∈ w₀.asIdeal ∧ (p : RingOfIntegers k) ∉ w₀.asIdeal ^ 2 ∧ (SymplecticTransfer.qv w₀ : ℝ) = p ^ f ∧
  (p : RingOfIntegers k) ∈ w₁.asIdeal ∧ w₀ ≠ w₁ ∧ w₀ ≠ conjPlace k w₁ ∧ (∀ g ∈ PrincipalCongruenceSubgroup₆ w₁ N 1, IsOfFinOrder g → g = 1) ∧
  Cst F l π₀ σ₀ ∧ (∀ w ∉ S, conjPlace k w ≠ w → (σ₀ w).Sph) ∧
  (∀ g, (∀ w ∈ S, prG C w g = 1) → Λ g = 1) ∧ IsOpen {u : F.K | Λ u = 1} ∧ (Λ '' (F.K : Set (FiniteAdelicUnitaryGroup₄ B C))).Finite ∧
  (∃ φ₀ : (Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ), φ₀ ≠ 0 ∧ (∀ v, φ₀ v ∈ π₀) ∧
      ∀ u ∈ F.K, ∀ v, act t1 u (φ₀ v) = φ₀ (Λ u *ᵥ v)) ∧
  ∀ π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ), ConstA l π → ∀ φ : (Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ), φ ≠ 0 →
      (∀ v, φ v ∈ π) → (∀ u ∈ F.K, (∀ w ∉ S, prG C w u = 1) → ∀ v, act t1 u (φ v) = φ (Λ u *ᵥ v)) →
      ∀ w ∈ S, ∃ σ' : Rp (GLv (Fin N) w), LocalJacquetLanglandsComponent π w σ' ∧ IsUnramifiedTwist σ' (σ₀ w)

def Eig {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
    [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AutomorphyLiftingStatement.AdConj k} {S : Finset (Pl k)} {A : UnitaryTraceComparison.Arch N (E := k) B}
    (F : Frame N B C S) (l : HighestWeightDatum A) (p κ f : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (w₀ w₁ : Pl k) (h₁ : w₁ ∉ S)
    (σ₀ : ∀ w : Pl k, Rp (GLv (Fin N) w)) {d : ℕ} (Λ : FiniteAdelicUnitaryGroup₄ B C →* WeilDeligneTheory.Mat d ℂ) (m : ℕ) (θ : GLv (Fin N) w₁ → ℂ)
    (I : Finset (Pl k × ℕ)) : Set ((Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)) :=
  {φ | φ ∈ LevelEquivariantHom F l Λ h₁ m θ (AlgebraicAutomorphicForms C l) ∧ ∀ b ∈ I, ∃ c : ℂ, (Top F w₀ b φ = fun v => c • φ v) ∧
    ‖nv (N := N) p ι κ f w₀ b c - nv (N := N) p ι κ f w₀ b (ev0 w₀ σ₀ b)‖ < 1}

def AbstractCountForForms : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) (C : AutomorphyLiftingStatement.AdConj k) (S : Finset (Pl k))
  (A : UnitaryTraceComparison.Arch N (E := k) B) (F : Frame N B C S) (l : HighestWeightDatum A) (p b κ f : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ)
  (w₀ w₁ : Pl k) (π₀ : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)) (σ₀ : ∀ w : Pl k, Rp (GLv (Fin N) w)) (d : ℕ)
  (Λ : FiniteAdelicUnitaryGroup₄ B C →* WeilDeligneTheory.Mat d ℂ), AbsCount → PadicCoefficientSystem → SplitPlaceEmbeddingProperties → HeckeP → TypedFormsSpannedByConstituents →
  Ctx k B N C S A F l p b κ f ι w₀ w₁ π₀ σ₀ d Λ → ∀ (h₁ : w₁ ∉ S) (m m' : ℕ) (θ : GLv (Fin N) w₁ → ℂ), 1 ≤ m → m ≤ m' →
  (∀ g ∈ PrincipalCongruenceSubgroup₆ w₁ N m, ∀ h ∈ PrincipalCongruenceSubgroup₆ w₁ N m, θ (g * h) = θ g * θ h) → (∀ g ∈ PrincipalCongruenceSubgroup₆ w₁ N m', θ g = 1) →
  FiniteDimensional ℂ (Submodule.span ℂ (LevelEquivariantHom F l Λ h₁ m θ (AlgebraicAutomorphicForms C l))) ∧
  ∀ I : Finset (Pl k × ℕ), (∀ b ∈ I, IsAdmissibleHeckeIndex (N := N) (S := S) p w₀ w₁ b) →
    (PrincipalCongruenceSubgroup₆ w₁ N m).relIndex (PrincipalCongruenceSubgroup₆ w₁ N 1) ≤ Module.finrank ℂ (Submodule.span ℂ (Eig F l p κ f ι w₀ w₁ h₁ σ₀ Λ m θ I))

def SpecCP : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) (C : AutomorphyLiftingStatement.AdConj k) (S : Finset (Pl k))
  (A : UnitaryTraceComparison.Arch N (E := k) B) (F : Frame N B C S) (l : HighestWeightDatum A) (p b κ f : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ)
  (w₀ w₁ : Pl k) (π₀ : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)) (σ₀ : ∀ w : Pl k, Rp (GLv (Fin N) w)) (d : ℕ)
  (Λ : FiniteAdelicUnitaryGroup₄ B C →* WeilDeligneTheory.Mat d ℂ), HeckeP → TypedFormsSpannedByConstituents →
  Ctx k B N C S A F l p b κ f ι w₀ w₁ π₀ σ₀ d Λ → ∀ (h₁ : w₁ ∉ S) (m m' : ℕ) (θ : GLv (Fin N) w₁ → ℂ), 1 ≤ m → m ≤ m' →
  (∀ g ∈ PrincipalCongruenceSubgroup₆ w₁ N m, ∀ h ∈ PrincipalCongruenceSubgroup₆ w₁ N m, θ (g * h) = θ g * θ h) → (∀ g ∈ PrincipalCongruenceSubgroup₆ w₁ N m', θ g = 1) →
  FiniteDimensional ℂ (Submodule.span ℂ (LevelEquivariantHom F l Λ h₁ m θ (AlgebraicAutomorphicForms C l))) →
  ∃ I : Finset (Pl k × ℕ), (∀ b ∈ I, IsAdmissibleHeckeIndex (N := N) (S := S) p w₀ w₁ b) ∧
  ∃ (r : ℕ) (π : Fin r → Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)) (σ : Fin r → ∀ w : Pl k, Rp (GLv (Fin N) w)), iSupIndep π ∧
    (∀ y, Cst F l (π y) (σ y) ∧ (∀ w ∈ S, IsUnramifiedTwist (σ y w) (σ₀ w)) ∧
      (∀ w ∉ S, conjPlace k w ≠ w → w ≠ w₁ → w ≠ conjPlace k w₁ → (σ y w).Sph ∧ ((p : RingOfIntegers k) ∉ w.asIdeal →
        ∀ i, ‖ι.symm ((AutomorphicTensorProduct.sat (σ y w)).esymm i - (AutomorphicTensorProduct.sat (σ₀ w)).esymm i)‖ < 1)) ∧
      ∀ i ≤ N, ‖(p : Ql p) ^ (f * (κ * i * (N - i) / 2)) *
        ι.symm (((AutomorphicTensorProduct.sat (σ y w₀)).map (·⁻¹)).esymm i - ((AutomorphicTensorProduct.sat (σ₀ w₀)).map (·⁻¹)).esymm i)‖ < 1) ∧
    Module.finrank ℂ (Submodule.span ℂ (Eig F l p κ f ι w₀ w₁ h₁ σ₀ Λ m θ I)) ≤
      ∑ y, Module.finrank ℂ (Submodule.span ℂ (LevelEquivariantHom F l Λ h₁ m θ (π y)))

def DefiniteCountOfAbstractCount : Prop := AbsCount → ConstituentContribution → PadicCoefficientSystem → SplitPlaceEmbeddingProperties → LocalTypeProperties → HeckeP → TypedFormsSpannedByConstituents → SpecCP → DCount
end ArtinGalois.DC
