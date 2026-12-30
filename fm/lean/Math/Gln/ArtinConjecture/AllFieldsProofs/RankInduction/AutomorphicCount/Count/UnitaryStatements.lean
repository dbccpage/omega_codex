import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.UnitaryGroup
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount.Count
open NumberField
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open UnitaryLift (cP)
open UnitaryBaseChange
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

section defs
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n : ℕ} {unr : UnitaryLift.Unr k} {so : SimpleTraceFormula.Soft k (2 * n + 1)}

def unitaryElementAtSplitPlace (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (w : Pl k) (hw : w ∉ Z.SB) (x : GLv (Fin (2 * n + 1)) w) : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) :=
  Classical.epsilon fun g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) => Z.gl hw (prW w g.1) = x ∧ ∀ u, u ≠ w → u ≠ cP w → prW u g.1 = 1

def HcD (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (M : Rp (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))) (w : Pl k) (hw : w ∉ Z.SB)
    (J : Finset (GLv (Fin (2 * n + 1)) w)) (y : M.Y) : M.Y :=
  ∑ c ∈ J, M.π (unitaryElementAtSplitPlace Z w hw c) y

def LevelCharacterVectors (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (M : Rp (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))) (w₁ : Pl k) (h₁ : w₁ ∉ Z.SB) (m : ℕ)
    (θ : GLv (Fin (2 * n + 1)) w₁ → ℂ) (N : Submodule ℂ M.Y) : Set M.Y :=
  {y | y ∈ N ∧ ∀ u : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k), (∀ w, w ≠ w₁ → w ≠ cP w₁ → prW w u.1 ∈ Z.K w) →
    Z.gl h₁ (prW w₁ u.1) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m → M.π u y = θ (Z.gl h₁ (prW w₁ u.1)) • y}

def IsHeckeCosetRepresentatives (W₀ : Finset (Pl k)) (w : Pl k) (i : ℕ) (J : Finset (GLv (Fin (2 * n + 1)) w)) : Prop :=
  DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))) (if w ∈ W₀ then (UnitaryTraceFormula.tk w (2 * n + 1) i)⁻¹ else UnitaryTraceFormula.tk w (2 * n + 1) i) J

def baseHeckeEigenvalue (W₀ : Finset (Pl k)) (σ₀ : ∀ w : Pl k, Rp (GLv (Fin (2 * n + 1)) w)) (b : Pl k × ℕ) : ℂ :=
  if b.1 ∈ W₀ then UnitaryTraceFormula.ev b.1 (2 * n + 1) b.2 ((AutomorphicTensorProduct.sat (σ₀ b.1)).map (·⁻¹)) else UnitaryTraceFormula.ev b.1 (2 * n + 1) b.2 (AutomorphicTensorProduct.sat (σ₀ b.1))

def nvD (p : ℕ) [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (κ : ℕ) (W₀ : Finset (Pl k)) (b : Pl k × ℕ) (c : ℂ) : AutomorphyLiftingStatement.Ql p :=
  if b.1 ∈ W₀ then (Ideal.absNorm b.1.asIdeal : AutomorphyLiftingStatement.Ql p) ^ ((κ - 1) * b.2 * (2 * n + 1 - b.2) / 2) * ι.symm c
  else ι.symm c

def OkD (p : ℕ) (W₀ : Finset (Pl k)) (w₁ : Pl k) (b : Pl k × ℕ) : Prop :=
  cP b.1 ≠ b.1 ∧ b.1 ≠ w₁ ∧ b.1 ≠ cP w₁ ∧ b.2 ≤ 2 * n + 1 ∧ ((p : 𝓞 k) ∉ b.1.asIdeal ∨ b.1 ∈ W₀)

def CongruentEigenvectors (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (M : Rp (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))) (p : ℕ) [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (κ : ℕ)
    (W₀ : Finset (Pl k)) (w₁ : Pl k) (h₁ : w₁ ∉ Z.SB) (σ₀ : ∀ w : Pl k, Rp (GLv (Fin (2 * n + 1)) w)) (m : ℕ)
    (θ : GLv (Fin (2 * n + 1)) w₁ → ℂ) (I : Finset (Pl k × ℕ)) : Set M.Y :=
  {y | y ∈ LevelCharacterVectors Z M w₁ h₁ m θ ⊤ ∧ ∀ b ∈ I, ∃ (hb : b.1 ∉ Z.SB) (J : Finset (GLv (Fin (2 * n + 1)) b.1)) (c : ℂ),
    IsHeckeCosetRepresentatives W₀ b.1 b.2 J ∧ HcD Z M b.1 hb J y = c • y ∧
    ‖nvD (n := n) p ι κ W₀ b c - nvD (n := n) p ι κ W₀ b (baseHeckeEigenvalue W₀ σ₀ b)‖ < 1}
end defs

def LevelCountHypotheses (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ) (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1)) (p : ℕ)
    [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (κ : ℕ) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) (M : Rp (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)))
    (i : M.Y →ₗ[ℂ] (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → (∀ j, Fin (l.d j)) → ℂ)) (w₁ : Pl k) (W₀ : Finset (Pl k))
    (N₀ : Submodule ℂ M.Y) (σ₀ : ∀ w : Pl k, Rp (GLv (Fin (2 * n + 1)) w)) : Prop :=
  1 ≤ n ∧ IsAlgebraicAutomorphicSpace l M i ∧ IsSmoothAdmissibleUnitarisable M ∧ 0 < κ ∧ (∀ τ j, LiesOverPlaceIn ι W₀ τ → l.a τ j = ((κ : ℤ) - 1) * ((n : ℤ) - j.val)) ∧
  (∀ w : Pl k, (p : 𝓞 k) ∈ w.asIdeal → cP w ≠ w) ∧
  (p : 𝓞 k) ∈ w₁.asIdeal ∧ w₁ ∉ W₀ ∧ cP w₁ ∉ W₀ ∧ (∀ w ∈ W₀, (p : 𝓞 k) ∈ w.asIdeal) ∧
  (∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) 2, IsOfFinOrder g → g = 1) ∧
  IsConstituentWithLocalComponents (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M N₀ σ₀ ∧ IsSphericalAtNonsplitPlaces (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M N₀ ∧ AtLev (n := n) (𝔅 := UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) w₁ σ₀ ∧
  FixLev (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M w₁ N₀

def ConstituentCongruenceClauses (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ) (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1)) (p : ℕ)
    [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (κ : ℕ) (M : Rp (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))) (w₁ : Pl k) (W₀ : Finset (Pl k))
    (σ₀ : ∀ w : Pl k, Rp (GLv (Fin (2 * n + 1)) w)) (Ny : Submodule ℂ M.Y) (σ : ∀ w : Pl k, Rp (GLv (Fin (2 * n + 1)) w)) :
    Prop :=
  IsConstituentWithLocalComponents (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M Ny σ ∧ IsSphericalAtNonsplitPlaces (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M Ny ∧
    (∀ w, cP w ≠ w → w ≠ w₁ → w ≠ cP w₁ → (σ w).Sph ∧ ((p : 𝓞 k) ∉ w.asIdeal →
      ∀ j, ‖ι.symm ((AutomorphicTensorProduct.sat (σ w)).esymm j - (AutomorphicTensorProduct.sat (σ₀ w)).esymm j)‖ < 1)) ∧
    ∀ w ∈ W₀, ∀ f : ℕ, (SymplecticTransfer.qv w : ℝ) = (p : ℝ) ^ f → ∀ j ≤ 2 * n + 1,
      ‖(p : AutomorphyLiftingStatement.Ql p) ^ (f * (κ * j * (2 * n + 1 - j) / 2)) *
        ι.symm (((AutomorphicTensorProduct.sat (σ w)).map (·⁻¹)).esymm j - ((AutomorphicTensorProduct.sat (σ₀ w)).map (·⁻¹)).esymm j)‖ < 1

def IndexLeLevelDimension : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ) (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1))
  (p : ℕ) [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (κ : ℕ) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) (M : Rp (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)))
  (i : M.Y →ₗ[ℂ] (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → (∀ j, Fin (l.d j)) → ℂ)) (w₁ : Pl k) (W₀ : Finset (Pl k))
  (N₀ : Submodule ℂ M.Y) (σ₀ : ∀ w : Pl k, Rp (GLv (Fin (2 * n + 1)) w)),
  LevelCountHypotheses k n unr so p ι κ l M i w₁ W₀ N₀ σ₀ → ∀ (h₁ : w₁ ∉ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).SB) (m m' : ℕ)
  (θ : GLv (Fin (2 * n + 1)) w₁ → ℂ), 2 ≤ m → m ≤ m' →
  (∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m, ∀ h ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m, θ (g * h) = θ g * θ h) →
  (∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m', θ g = 1) →
  ∃ (r : ℕ) (Ny : Fin r → Submodule ℂ M.Y) (σ : Fin r → ∀ w : Pl k, Rp (GLv (Fin (2 * n + 1)) w)), iSupIndep Ny ∧
    (∀ y, ConstituentCongruenceClauses k n unr so p ι κ M w₁ W₀ σ₀ (Ny y) (σ y)) ∧
    (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m).relIndex (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) 2) ≤
      ∑ y, Module.finrank ℂ (Submodule.span ℂ (LevelCharacterVectors (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M w₁ h₁ m θ (Ny y)))

def ConstituentDimBound : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ) (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1))
  (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) (M : Rp (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))) (i : M.Y →ₗ[ℂ] (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → (∀ j, Fin (l.d j)) → ℂ)),
  1 ≤ n → IsAlgebraicAutomorphicSpace l M i → IsSmoothAdmissibleUnitarisable M → ∃ c : ℕ, ∀ (w₁ : Pl k) (h₁ : w₁ ∉ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).SB) (m : ℕ)
  (θ : GLv (Fin (2 * n + 1)) w₁ → ℂ) (N : Submodule ℂ M.Y) (σ : ∀ w : Pl k, Rp (GLv (Fin (2 * n + 1)) w)),
  cP w₁ ≠ w₁ → IsConstituentWithLocalComponents (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M N σ → IsSphericalAtNonsplitPlaces (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M N →
  FiniteDimensional ℂ (Submodule.span ℂ (LevelCharacterVectors (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M w₁ h₁ m θ N)) ∧
    Module.finrank ℂ (Submodule.span ℂ (LevelCharacterVectors (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M w₁ h₁ m θ N)) ≤ c * ArtinGalois.UnitaryFormCount.mlt m θ (σ w₁)

def SplitPlaceDecomposition : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ) (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1))
  (w : Pl k) (hw : w ∉ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).SB), 1 ≤ n → cP w ≠ w →
  let Z := UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so
  (∀ x, Z.gl hw (prW w (unitaryElementAtSplitPlace Z w hw x).1) = x) ∧ (∀ x u, u ≠ w → u ≠ cP w → prW u (unitaryElementAtSplitPlace Z w hw x).1 = 1) ∧
  (∀ x y, unitaryElementAtSplitPlace Z w hw (x * y) = unitaryElementAtSplitPlace Z w hw x * unitaryElementAtSplitPlace Z w hw y) ∧
  (∀ x, prW w (unitaryElementAtSplitPlace Z w hw x).1 ∈ Z.K w ↔ x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))) ∧
  (∀ g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k), ∃ h : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k), prW w h.1 = 1 ∧ prW (cP w) h.1 = 1 ∧
    g = unitaryElementAtSplitPlace Z w hw (Z.gl hw (prW w g.1)) * h) ∧
  (∀ x (h : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)), prW w h.1 = 1 → prW (cP w) h.1 = 1 → unitaryElementAtSplitPlace Z w hw x * h = h * unitaryElementAtSplitPlace Z w hw x) ∧
  ∀ γ : UnitarySubgroupOfUnits (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k), prW w (rationalUnitaryInclusion γ).1 = 1 → γ = 1

def HeckeD : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ) (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1))
  (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) (M : Rp (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))) (i : M.Y →ₗ[ℂ] (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → (∀ j, Fin (l.d j)) → ℂ))
  (N : Submodule ℂ M.Y) (σ : ∀ w : Pl k, Rp (GLv (Fin (2 * n + 1)) w)) (w : Pl k) (hw : w ∉ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).SB),
  1 ≤ n → IsAlgebraicAutomorphicSpace l M i → IsSmoothAdmissibleUnitarisable M → IsConstituentWithLocalComponents (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M N σ → cP w ≠ w →
  let Z := UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so
  (∃ y ∈ N, y ≠ 0 ∧ ∀ x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1)), M.π (unitaryElementAtSplitPlace Z w hw x) y = y) →
  (σ w).Sph ∧ (AutomorphicTensorProduct.sat (σ w)).card = 2 * n + 1 ∧ ∀ y ∈ N, (∀ x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1)), M.π (unitaryElementAtSplitPlace Z w hw x) y = y) →
    ∀ j ≤ 2 * n + 1, ∀ J : Finset (GLv (Fin (2 * n + 1)) w),
      (DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))) (UnitaryTraceFormula.tk w (2 * n + 1) j) J →
        HcD Z M w hw J y = UnitaryTraceFormula.ev w (2 * n + 1) j (AutomorphicTensorProduct.sat (σ w)) • y) ∧
      (DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))) (UnitaryTraceFormula.tk w (2 * n + 1) j)⁻¹ J →
        HcD Z M w hw J y = UnitaryTraceFormula.ev w (2 * n + 1) j ((AutomorphicTensorProduct.sat (σ w)).map (·⁻¹)) • y)

def ConstituentSpanning : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ) (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1))
  (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) (M : Rp (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))) (i : M.Y →ₗ[ℂ] (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → (∀ j, Fin (l.d j)) → ℂ))
  (w₁ : Pl k), cP w₁ ≠ w₁ → ∀ (h₁ : w₁ ∉ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).SB) (m : ℕ) (θ : GLv (Fin (2 * n + 1)) w₁ → ℂ),
  1 ≤ n → IsAlgebraicAutomorphicSpace l M i → IsSmoothAdmissibleUnitarisable M →
  (∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m, ∀ h ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m, θ (g * h) = θ g * θ h) →
  (∃ m', ∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m', θ g = 1) →
  LevelCharacterVectors (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M w₁ h₁ m θ ⊤ ⊆ Submodule.span ℂ (⋃ N ∈ {N : Submodule ℂ M.Y | ∃ σ,
    IsConstituentWithLocalComponents (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M N σ ∧ IsSphericalAtNonsplitPlaces (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M N}, LevelCharacterVectors (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M w₁ h₁ m θ N)

structure IsPadicCoefficientSystem {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n : ℕ} (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1))
    {p : ℕ} [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (κ : ℕ) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) (W₀ : Finset (Pl k)) (E : LocalLiftingRing.Cf p)
    {dξ : ℕ} (ξ : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) →* Matrix (Fin dξ) (Fin dξ) (AutomorphyLiftingStatement.Ql p)) (e : Fin dξ ≃ (∀ j, Fin (l.d j)))
    (Y : GL (∀ j, Fin (l.d j)) ℂ) : Prop where
  fin : FiniteDimensional ℚ_[p] E
  cont : Continuous fun g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) => ξ g
  rat : ∀ γ : UnitarySubgroupOfUnits (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k), Y.val * Matrix.reindex e e ((ξ (rationalUnitaryInclusion γ)).map ι) = l.ρ γ * Y.val
  coefficientTrivialAwayFromP : ∀ g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k), (∀ w : Pl k, (p : 𝓞 k) ∈ w.asIdeal → prW w g.1 = 1) → ξ g = 1
  int : ∀ u : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k), (∀ w, prW w u.1 ∈ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).K w) → ∀ r s, ξ u r s ∈ LocalLiftingRing.OE E
  w0 : ∀ w₀ ∈ W₀, ∀ (h₀ : w₀ ∉ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).SB), ∀ i ≤ 2 * n + 1, ∀ x ∈ SymplecticTransfer.IntegralGLSubgroup w₀ (Fin (2 * n + 1)),
    ∀ y ∈ SymplecticTransfer.IntegralGLSubgroup w₀ (Fin (2 * n + 1)), ∀ r s, (Ideal.absNorm w₀.asIdeal : AutomorphyLiftingStatement.Ql p) ^ ((κ - 1) * i * (2 * n + 1 - i) / 2) *
      ξ (unitaryElementAtSplitPlace (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) w₀ h₀ (x * (UnitaryTraceFormula.tk w₀ (2 * n + 1) i)⁻¹ * y)) r s ∈ LocalLiftingRing.OE E

def PadicCoefficientSystemExists : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ) (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1))
  (p : ℕ) [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (κ : ℕ) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) (W₀ : Finset (Pl k)),
  1 ≤ n → 0 < κ → (∀ τ j, LiesOverPlaceIn ι W₀ τ → l.a τ j = ((κ : ℤ) - 1) * ((n : ℤ) - j.val)) →
  (∀ w : Pl k, (p : 𝓞 k) ∈ w.asIdeal → cP w ≠ w) → (∀ w ∈ W₀, (p : 𝓞 k) ∈ w.asIdeal) →
  ∃ (E : LocalLiftingRing.Cf p) (dξ : ℕ) (ξ : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) →* Matrix (Fin dξ) (Fin dξ) (AutomorphyLiftingStatement.Ql p)) (e : Fin dξ ≃ (∀ j, Fin (l.d j)))
    (Y : GL (∀ j, Fin (l.d j)) ℂ), IsPadicCoefficientSystem unr so ι κ l W₀ E ξ e Y

def CongruentEigenvectorBound : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ) (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1))
  (p : ℕ) [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (κ : ℕ) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) (M : Rp (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)))
  (i : M.Y →ₗ[ℂ] (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → (∀ j, Fin (l.d j)) → ℂ)) (w₁ : Pl k) (W₀ : Finset (Pl k))
  (N₀ : Submodule ℂ M.Y) (σ₀ : ∀ w : Pl k, Rp (GLv (Fin (2 * n + 1)) w)),
  ArtinGalois.UnitaryFormCount.AbsCount → PadicCoefficientSystemExists → SplitPlaceDecomposition → HeckeD → ConstituentSpanning →
  LevelCountHypotheses k n unr so p ι κ l M i w₁ W₀ N₀ σ₀ →
  ∀ (h₁ : w₁ ∉ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).SB) (m m' : ℕ) (θ : GLv (Fin (2 * n + 1)) w₁ → ℂ), 2 ≤ m → m ≤ m' →
  (∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m, ∀ h ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m, θ (g * h) = θ g * θ h) →
  (∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m', θ g = 1) →
  FiniteDimensional ℂ (Submodule.span ℂ (LevelCharacterVectors (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M w₁ h₁ m θ ⊤)) ∧
  ∀ I : Finset (Pl k × ℕ), (∀ b ∈ I, OkD (n := n) p W₀ w₁ b) →
    (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m).relIndex (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) 2) ≤
      Module.finrank ℂ (Submodule.span ℂ (CongruentEigenvectors (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M p ι κ W₀ w₁ h₁ σ₀ m θ I))

def EigensystemSeparation : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ) (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1))
  (p : ℕ) [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (κ : ℕ) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) (M : Rp (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)))
  (i : M.Y →ₗ[ℂ] (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → (∀ j, Fin (l.d j)) → ℂ)) (w₁ : Pl k) (W₀ : Finset (Pl k))
  (N₀ : Submodule ℂ M.Y) (σ₀ : ∀ w : Pl k, Rp (GLv (Fin (2 * n + 1)) w)),
  HeckeD → ConstituentSpanning → LevelCountHypotheses k n unr so p ι κ l M i w₁ W₀ N₀ σ₀ →
  ∀ (h₁ : w₁ ∉ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).SB) (m m' : ℕ) (θ : GLv (Fin (2 * n + 1)) w₁ → ℂ), 2 ≤ m → m ≤ m' →
  (∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m, ∀ h ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m, θ (g * h) = θ g * θ h) →
  (∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m', θ g = 1) →
  FiniteDimensional ℂ (Submodule.span ℂ (LevelCharacterVectors (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M w₁ h₁ m θ ⊤)) →
  ∃ I : Finset (Pl k × ℕ), (∀ b ∈ I, OkD (n := n) p W₀ w₁ b) ∧
  ∃ (r : ℕ) (Ny : Fin r → Submodule ℂ M.Y) (σ : Fin r → ∀ w : Pl k, Rp (GLv (Fin (2 * n + 1)) w)), iSupIndep Ny ∧
    (∀ y, ConstituentCongruenceClauses k n unr so p ι κ M w₁ W₀ σ₀ (Ny y) (σ y)) ∧
    Module.finrank ℂ (Submodule.span ℂ (CongruentEigenvectors (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M p ι κ W₀ w₁ h₁ σ₀ m θ I)) ≤
      ∑ y, Module.finrank ℂ (Submodule.span ℂ (LevelCharacterVectors (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M w₁ h₁ m θ (Ny y)))
end ArtinAllFieldsProofs.EligibleFormCount.Count
