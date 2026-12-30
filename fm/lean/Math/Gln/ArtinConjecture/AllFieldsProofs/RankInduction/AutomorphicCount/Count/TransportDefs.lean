import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.UnitaryStatements
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroupCount.PadicForms
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroupCount.IntegralEigenvalues
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroupCount.SemilinearRank
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount.Count
open NumberField
open scoped Classical Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open UnitaryLift (cP)
open UnitaryBaseChange
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

section defs
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n : ℕ}

structure LocalGroupDecompositionData (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (w₁ : Pl k) (h₁ : w₁ ∉ Z.SB) where
  j : GLv (Fin (2 * n + 1)) w₁ →* FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)
  pr : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) →* GLv (Fin (2 * n + 1)) w₁
  T : Subgroup (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))
  U' : Subgroup (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))
  hj : ∀ x, j x = unitaryElementAtSplitPlace Z w₁ h₁ x
  hpr : ∀ g, pr g = Z.gl h₁ (prW w₁ g.1)
  hT : ∀ g, g ∈ T ↔ prW w₁ g.1 = 1 ∧ prW (cP w₁) g.1 = 1
  hU' : ∀ g, g ∈ U' ↔ g ∈ T ∧ ∀ w, prW w g.1 ∈ Z.K w
  D : ArtinGaloisProofs.UnitaryCountDimensionReduction.IsProductDecomposition₃ j pr T

structure PadicTransportData {Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)} {w₁ : Pl k} {h₁ : w₁ ∉ Z.SB} (G : LocalGroupDecompositionData Z w₁ h₁) {p : ℕ} [Fact p.Prime]
    (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (κ : ℕ) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) (W₀ : Finset (Pl k)) (M : Rp (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)))
    (i : M.Y →ₗ[ℂ] (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → (∀ j, Fin (l.d j)) → ℂ)) where
  E : LocalLiftingRing.Cf p
  hE : FiniteDimensional ℚ_[p] E
  τ : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) →* Matrix (∀ j, Fin (l.d j)) (∀ j, Fin (l.d j)) (AutomorphyLiftingStatement.Ql p)
  Tr : M.Y →ₛₗ[ι.symm.toRingHom] (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → (∀ j, Fin (l.d j)) → AutomorphyLiftingStatement.Ql p)
  inj : Function.Injective Tr
  left : ∀ y, ∀ δ ∈ (UnitaryBaseChange.rationalUnitaryInclusion (E := k) (𝔅 := UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)).range, ∀ x, Tr y (δ * x) = Tr y x
  right : ∀ y g x, Tr (M.π g y) x = τ g *ᵥ Tr y (x * g)
  onto : ∀ f : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → (∀ j, Fin (l.d j)) → AutomorphyLiftingStatement.Ql p,
    (∀ δ ∈ (UnitaryBaseChange.rationalUnitaryInclusion (E := k) (𝔅 := UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)).range, ∀ x, f (δ * x) = f x) →
    (∃ U : Subgroup (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)), IsOpen (U : Set (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))) ∧ ∀ u ∈ U, ∀ x, τ u *ᵥ f (x * u) = f x) →
    ∃ y, Tr y = f
  intU : ∀ u ∈ G.U', ∀ r c, τ u r c ∈ LocalLiftingRing.OE E
  intJ : ∀ u ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) 2, ∀ r c, τ (G.j u) r c ∈ LocalLiftingRing.OE E
  trivialAwayFromP : ∀ g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k), (∀ w : Pl k, (p : 𝓞 k) ∈ w.asIdeal → prW w g.1 = 1) → τ g = 1
  intW : ∀ w₀ ∈ W₀, ∀ (h₀ : w₀ ∉ Z.SB), ∀ a ≤ 2 * n + 1, ∀ x ∈ SymplecticTransfer.IntegralGLSubgroup w₀ (Fin (2 * n + 1)),
    ∀ y ∈ SymplecticTransfer.IntegralGLSubgroup w₀ (Fin (2 * n + 1)), ∀ r s, (Ideal.absNorm w₀.asIdeal : AutomorphyLiftingStatement.Ql p) ^ ((κ - 1) * a * (2 * n + 1 - a) / 2) *
      τ (unitaryElementAtSplitPlace Z w₀ h₀ (x * (UnitaryTraceFormula.tk w₀ (2 * n + 1) a)⁻¹ * y)) r s ∈ LocalLiftingRing.OE E

def IsIntegralHeckeOperatorData {Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)} {w₁ : Pl k} {h₁ : w₁ ∉ Z.SB} {G : LocalGroupDecompositionData Z w₁ h₁} {p : ℕ} [Fact p.Prime]
    {ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ} {κ : ℕ} {l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)} {W₀ : Finset (Pl k)} {M : Rp (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))}
    {i : M.Y →ₗ[ℂ] (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → (∀ j, Fin (l.d j)) → ℂ)} (P : PadicTransportData G ι κ l W₀ M i) (b : Pl k × ℕ)
    (J : Finset (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))) (s : AutomorphyLiftingStatement.Ql p) : Prop :=
  s ≠ 0 ∧ (∀ g ∈ J, g ∈ G.T) ∧ (∀ g ∈ J, ∀ r c, (s • P.τ g) r c ∈ LocalLiftingRing.OE P.E) ∧
  (∀ c : ℂ, nvD (n := n) p ι κ W₀ b c = s * ι.symm c) ∧
  ∃ (hb : b.1 ∉ Z.SB) (J' : Finset (GLv (Fin (2 * n + 1)) b.1)), IsHeckeCosetRepresentatives (n := n) W₀ b.1 b.2 J' ∧
    ∀ y, P.Tr (HcD Z M b.1 hb J' y) = ArtinGaloisProofs.UnitaryCountDimensionReduction.Og P.τ J 1 (P.Tr y)
end defs

def GrpExD : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ) (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1))
  (p : ℕ) [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (κ : ℕ) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) (M : Rp (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)))
  (i : M.Y →ₗ[ℂ] (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → (∀ j, Fin (l.d j)) → ℂ)) (w₁ : Pl k) (W₀ : Finset (Pl k))
  (N₀ : Submodule ℂ M.Y) (σ₀ : ∀ w : Pl k, Rp (GLv (Fin (2 * n + 1)) w)),
  LevelCountHypotheses k n unr so p ι κ l M i w₁ W₀ N₀ σ₀ → ∀ (h₁ : w₁ ∉ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).SB), SplitPlaceDecomposition → Nonempty (LocalGroupDecompositionData (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) w₁ h₁)

def PadExD : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ) (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1))
  (p : ℕ) [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (κ : ℕ) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) (M : Rp (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)))
  (i : M.Y →ₗ[ℂ] (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → (∀ j, Fin (l.d j)) → ℂ)) (w₁ : Pl k) (W₀ : Finset (Pl k))
  (N₀ : Submodule ℂ M.Y) (σ₀ : ∀ w : Pl k, Rp (GLv (Fin (2 * n + 1)) w)),
  LevelCountHypotheses k n unr so p ι κ l M i w₁ W₀ N₀ σ₀ → ∀ (h₁ : w₁ ∉ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).SB), PadicCoefficientSystemExists → SplitPlaceDecomposition → ∀ G : LocalGroupDecompositionData (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) w₁ h₁, Nonempty (PadicTransportData G ι κ l W₀ M i)

def FiniteDoubleCosets : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ) (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1))
  (p : ℕ) [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (κ : ℕ) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) (M : Rp (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)))
  (i : M.Y →ₗ[ℂ] (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → (∀ j, Fin (l.d j)) → ℂ)) (w₁ : Pl k) (W₀ : Finset (Pl k))
  (N₀ : Submodule ℂ M.Y) (σ₀ : ∀ w : Pl k, Rp (GLv (Fin (2 * n + 1)) w)),
  LevelCountHypotheses k n unr so p ι κ l M i w₁ W₀ N₀ σ₀ → ∀ (h₁ : w₁ ∉ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).SB), SplitPlaceDecomposition → ∀ G : LocalGroupDecompositionData (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) w₁ h₁, ∀ n' : ℕ,
  ∃ R : Finset (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)), ∀ x, ∃ δ ∈ (UnitaryBaseChange.rationalUnitaryInclusion (E := k) (𝔅 := UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)).range, ∃ r ∈ R,
    ∃ u ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) n', ∃ u' ∈ G.U', x = δ * r * (G.j u * u')

def StabilisersTrivial : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ) (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1))
  (p : ℕ) [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (κ : ℕ) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) (M : Rp (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)))
  (i : M.Y →ₗ[ℂ] (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → (∀ j, Fin (l.d j)) → ℂ)) (w₁ : Pl k) (W₀ : Finset (Pl k))
  (N₀ : Submodule ℂ M.Y) (σ₀ : ∀ w : Pl k, Rp (GLv (Fin (2 * n + 1)) w)),
  LevelCountHypotheses k n unr so p ι κ l M i w₁ W₀ N₀ σ₀ → ∀ (h₁ : w₁ ∉ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).SB), SplitPlaceDecomposition → ∀ G : LocalGroupDecompositionData (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) w₁ h₁,
  ∀ x, ∀ δ ∈ (UnitaryBaseChange.rationalUnitaryInclusion (E := k) (𝔅 := UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)).range, ∀ u ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) 2, ∀ u' ∈ G.U',
    x⁻¹ * δ * x = G.j u * u' → δ = 1

def ForwardPadicTransport : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ) (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1))
  (p : ℕ) [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (κ : ℕ) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) (M : Rp (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)))
  (i : M.Y →ₗ[ℂ] (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → (∀ j, Fin (l.d j)) → ℂ)) (w₁ : Pl k) (W₀ : Finset (Pl k))
  (N₀ : Submodule ℂ M.Y) (σ₀ : ∀ w : Pl k, Rp (GLv (Fin (2 * n + 1)) w)),
  LevelCountHypotheses k n unr so p ι κ l M i w₁ W₀ N₀ σ₀ → ∀ (h₁ : w₁ ∉ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).SB), SplitPlaceDecomposition → ∀ (G : LocalGroupDecompositionData (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) w₁ h₁) (P : PadicTransportData G ι κ l W₀ M i) (m : ℕ) (θ : GLv (Fin (2 * n + 1)) w₁ → ℂ),
  ∀ y ∈ LevelCharacterVectors (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M w₁ h₁ m θ ⊤, P.Tr y ∈ ArtinGaloisProofs.UnitaryCountDimensionReduction.PadicFormsOfLevel G.j (UnitaryBaseChange.rationalUnitaryInclusion).range G.U' P.τ (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m) (fun u => ι.symm (θ u))

def PadicFormsFromClassical : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ) (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1))
  (p : ℕ) [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (κ : ℕ) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) (M : Rp (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)))
  (i : M.Y →ₗ[ℂ] (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → (∀ j, Fin (l.d j)) → ℂ)) (w₁ : Pl k) (W₀ : Finset (Pl k))
  (N₀ : Submodule ℂ M.Y) (σ₀ : ∀ w : Pl k, Rp (GLv (Fin (2 * n + 1)) w)),
  LevelCountHypotheses k n unr so p ι κ l M i w₁ W₀ N₀ σ₀ → ∀ (h₁ : w₁ ∉ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).SB), SplitPlaceDecomposition → ∀ (G : LocalGroupDecompositionData (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) w₁ h₁) (P : PadicTransportData G ι κ l W₀ M i) (m m' : ℕ), m ≤ m' → ∀ (θ : GLv (Fin (2 * n + 1)) w₁ → ℂ),
  (∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m', θ g = 1) →
  ∀ f ∈ ArtinGaloisProofs.UnitaryCountDimensionReduction.PadicFormsOfLevel G.j (UnitaryBaseChange.rationalUnitaryInclusion).range G.U' P.τ (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m) (fun u => ι.symm (θ u)), ∃ y ∈ LevelCharacterVectors (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M w₁ h₁ m θ ⊤, P.Tr y = f

def HeckeOperatorExistence₂ : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ) (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1))
  (p : ℕ) [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (κ : ℕ) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) (M : Rp (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)))
  (i : M.Y →ₗ[ℂ] (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → (∀ j, Fin (l.d j)) → ℂ)) (w₁ : Pl k) (W₀ : Finset (Pl k))
  (N₀ : Submodule ℂ M.Y) (σ₀ : ∀ w : Pl k, Rp (GLv (Fin (2 * n + 1)) w)),
  LevelCountHypotheses k n unr so p ι κ l M i w₁ W₀ N₀ σ₀ → ∀ (h₁ : w₁ ∉ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).SB), SplitPlaceDecomposition → ∀ (G : LocalGroupDecompositionData (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) w₁ h₁) (P : PadicTransportData G ι κ l W₀ M i) (b : Pl k × ℕ), OkD (n := n) p W₀ w₁ b →
  ∃ (J : Finset (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))) (s : AutomorphyLiftingStatement.Ql p), IsIntegralHeckeOperatorData P b J s

def PadicEigenformExistence : Prop := ForwardPadicTransport → ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ) (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1))
  (p : ℕ) [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (κ : ℕ) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) (M : Rp (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)))
  (i : M.Y →ₗ[ℂ] (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → (∀ j, Fin (l.d j)) → ℂ)) (w₁ : Pl k) (W₀ : Finset (Pl k))
  (N₀ : Submodule ℂ M.Y) (σ₀ : ∀ w : Pl k, Rp (GLv (Fin (2 * n + 1)) w)),
  LevelCountHypotheses k n unr so p ι κ l M i w₁ W₀ N₀ σ₀ → ∀ (h₁ : w₁ ∉ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).SB), SplitPlaceDecomposition → HeckeD → ∀ (G : LocalGroupDecompositionData (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) w₁ h₁) (P : PadicTransportData G ι κ l W₀ M i) (I : Finset (Pl k × ℕ)) (J : {b // b ∈ I} → Finset (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))) (s : {b // b ∈ I} → AutomorphyLiftingStatement.Ql p),
  (∀ b : {b // b ∈ I}, OkD (n := n) p W₀ w₁ b.1 ∧ IsIntegralHeckeOperatorData P b.1 (J b) (s b)) →
  ∃ f₀ ∈ ArtinGaloisProofs.UnitaryCountDimensionReduction.PadicFormsOfLevel G.j (UnitaryBaseChange.rationalUnitaryInclusion).range G.U' P.τ (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) 2) 1, f₀ ≠ 0 ∧
    ∀ b : {b // b ∈ I}, ArtinGaloisProofs.UnitaryCountDimensionReduction.Og P.τ (J b) (s b) f₀ = (fun b : {b // b ∈ I} => nvD (n := n) p ι κ W₀ b.1 (baseHeckeEigenvalue W₀ σ₀ b.1)) b • f₀

def FieldD : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ) (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1))
  (p : ℕ) [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (κ : ℕ) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) (M : Rp (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)))
  (i : M.Y →ₗ[ℂ] (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → (∀ j, Fin (l.d j)) → ℂ)) (w₁ : Pl k) (W₀ : Finset (Pl k))
  (N₀ : Submodule ℂ M.Y) (σ₀ : ∀ w : Pl k, Rp (GLv (Fin (2 * n + 1)) w)),
  LevelCountHypotheses k n unr so p ι κ l M i w₁ W₀ N₀ σ₀ → ∀ (h₁ : w₁ ∉ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).SB), SplitPlaceDecomposition → ∀ (G : LocalGroupDecompositionData (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) w₁ h₁) (P : PadicTransportData G ι κ l W₀ M i) (m m' : ℕ) (θ : GLv (Fin (2 * n + 1)) w₁ → ℂ), 2 ≤ m → m ≤ m' →
  (∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m, ∀ h ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m, θ (g * h) = θ g * θ h) →
  (∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m', θ g = 1) → ∀ (I : Finset (Pl k × ℕ)) (J : {b // b ∈ I} → Finset (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))) (s : {b // b ∈ I} → AutomorphyLiftingStatement.Ql p),
  (∀ b : {b // b ∈ I}, OkD (n := n) p W₀ w₁ b.1 ∧ IsIntegralHeckeOperatorData P b.1 (J b) (s b)) →
(∃ R : Finset (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)), ∀ x, ∃ δ ∈ (UnitaryBaseChange.rationalUnitaryInclusion (E := k) (𝔅 := UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)).range, ∃ r ∈ R,
    ∃ u ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) 2, ∃ u' ∈ G.U', x = δ * r * (G.j u * u')) →
  (∃ f₀ ∈ ArtinGaloisProofs.UnitaryCountDimensionReduction.PadicFormsOfLevel G.j (UnitaryBaseChange.rationalUnitaryInclusion).range G.U' P.τ (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) 2) 1, f₀ ≠ 0 ∧ ∀ b : {b // b ∈ I}, ArtinGaloisProofs.UnitaryCountDimensionReduction.Og P.τ (J b) (s b) f₀ = (fun b : {b // b ∈ I} => nvD (n := n) p ι κ W₀ b.1 (baseHeckeEigenvalue W₀ σ₀ b.1)) b • f₀) →
  ∃ E : LocalLiftingRing.Cf p, FiniteDimensional ℚ_[p] E ∧ P.E ≤ E ∧ (∀ u ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m, ι.symm (θ u) ∈ LocalLiftingRing.OE E) ∧
    ∀ b : {b // b ∈ I}, (fun b : {b // b ∈ I} => nvD (n := n) p ι κ W₀ b.1 (baseHeckeEigenvalue W₀ σ₀ b.1)) b ∈ LocalLiftingRing.OE E

def PadicEigenformsSpan : Prop := ForwardPadicTransport → PadicFormsFromClassical → ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ) (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1))
  (p : ℕ) [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (κ : ℕ) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) (M : Rp (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)))
  (i : M.Y →ₗ[ℂ] (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → (∀ j, Fin (l.d j)) → ℂ)) (w₁ : Pl k) (W₀ : Finset (Pl k))
  (N₀ : Submodule ℂ M.Y) (σ₀ : ∀ w : Pl k, Rp (GLv (Fin (2 * n + 1)) w)),
  LevelCountHypotheses k n unr so p ι κ l M i w₁ W₀ N₀ σ₀ → ∀ (h₁ : w₁ ∉ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).SB), SplitPlaceDecomposition → HeckeD → ConstituentSpanning → ∀ (G : LocalGroupDecompositionData (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) w₁ h₁) (P : PadicTransportData G ι κ l W₀ M i) (m' : ℕ), 2 ≤ m' → ∀ (I : Finset (Pl k × ℕ)) (J : {b // b ∈ I} → Finset (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))) (s : {b // b ∈ I} → AutomorphyLiftingStatement.Ql p),
  (∀ b : {b // b ∈ I}, OkD (n := n) p W₀ w₁ b.1 ∧ IsIntegralHeckeOperatorData P b.1 (J b) (s b)) →
  ∀ f ∈ ArtinGaloisProofs.UnitaryCountDimensionReduction.PadicFormsOfLevel G.j (UnitaryBaseChange.rationalUnitaryInclusion).range G.U' P.τ (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m') 1,
    (∀ b, ArtinGaloisProofs.UnitaryCountDimensionReduction.Og P.τ (J b) (s b) f ∈ ArtinGaloisProofs.UnitaryCountDimensionReduction.PadicFormsOfLevel G.j (UnitaryBaseChange.rationalUnitaryInclusion).range G.U' P.τ (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m') 1) ∧
    (∀ b b', ArtinGaloisProofs.UnitaryCountDimensionReduction.Og P.τ (J b) (s b) (ArtinGaloisProofs.UnitaryCountDimensionReduction.Og P.τ (J b') (s b') f) =
      ArtinGaloisProofs.UnitaryCountDimensionReduction.Og P.τ (J b') (s b') (ArtinGaloisProofs.UnitaryCountDimensionReduction.Og P.τ (J b) (s b) f)) ∧
    f ∈ Submodule.span (AutomorphyLiftingStatement.Ql p) {f' | f' ∈ ArtinGaloisProofs.UnitaryCountDimensionReduction.PadicFormsOfLevel G.j (UnitaryBaseChange.rationalUnitaryInclusion).range G.U' P.τ (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m') 1 ∧
      ∀ b, ∃ c : AutomorphyLiftingStatement.Ql p, ArtinGaloisProofs.UnitaryCountDimensionReduction.Og P.τ (J b) (s b) f' = c • f'}

def CongruentEigenformsBackwardTransport : Prop := ForwardPadicTransport → PadicFormsFromClassical → ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ) (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1))
  (p : ℕ) [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (κ : ℕ) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) (M : Rp (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)))
  (i : M.Y →ₗ[ℂ] (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → (∀ j, Fin (l.d j)) → ℂ)) (w₁ : Pl k) (W₀ : Finset (Pl k))
  (N₀ : Submodule ℂ M.Y) (σ₀ : ∀ w : Pl k, Rp (GLv (Fin (2 * n + 1)) w)),
  LevelCountHypotheses k n unr so p ι κ l M i w₁ W₀ N₀ σ₀ → ∀ (h₁ : w₁ ∉ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).SB), SplitPlaceDecomposition → ∀ (G : LocalGroupDecompositionData (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) w₁ h₁) (P : PadicTransportData G ι κ l W₀ M i) (m m' : ℕ) (θ : GLv (Fin (2 * n + 1)) w₁ → ℂ), 2 ≤ m → m ≤ m' →
  (∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m, ∀ h ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m, θ (g * h) = θ g * θ h) →
  (∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m', θ g = 1) → ∀ (I : Finset (Pl k × ℕ)) (J : {b // b ∈ I} → Finset (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))) (s : {b // b ∈ I} → AutomorphyLiftingStatement.Ql p),
  (∀ b : {b // b ∈ I}, OkD (n := n) p W₀ w₁ b.1 ∧ IsIntegralHeckeOperatorData P b.1 (J b) (s b)) →
  FiniteDimensional ℂ (Submodule.span ℂ (LevelCharacterVectors (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M w₁ h₁ m θ ⊤)) →
  Module.finrank (AutomorphyLiftingStatement.Ql p) (Submodule.span (AutomorphyLiftingStatement.Ql p) {f | f ∈ ArtinGaloisProofs.UnitaryCountDimensionReduction.PadicFormsOfLevel G.j (UnitaryBaseChange.rationalUnitaryInclusion).range G.U' P.τ (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m) (fun u => ι.symm (θ u)) ∧
    ∀ b : {b // b ∈ I}, ∃ c : AutomorphyLiftingStatement.Ql p, ‖c - (fun b : {b // b ∈ I} => nvD (n := n) p ι κ W₀ b.1 (baseHeckeEigenvalue W₀ σ₀ b.1)) b‖ < 1 ∧ ArtinGaloisProofs.UnitaryCountDimensionReduction.Og P.τ (J b) (s b) f = c • f}) ≤
  Module.finrank ℂ (Submodule.span ℂ (CongruentEigenvectors (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M p ι κ W₀ w₁ h₁ σ₀ m θ I))

def CongruenceIndexIsPrimePower : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (w : Pl k) (N p : ℕ) [Fact p.Prime], (p : 𝓞 k) ∈ w.asIdeal →
  ∀ m' : ℕ, 2 ≤ m' → ∃ a : ℕ, (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m').relIndex (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N 2) = p ^ a

end ArtinAllFieldsProofs.EligibleFormCount.Count
