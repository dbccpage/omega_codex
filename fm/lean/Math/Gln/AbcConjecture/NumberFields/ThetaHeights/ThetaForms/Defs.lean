module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaForms.SiegelCone

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff
open AbcNumberFields.Preliminaries₃

def levelRoot (M : ℕ) : ℂ := exp (2 * Real.pi * I / (8 * M ^ 2))

def modularRing (g M : ℕ) : Subalgebra ℚ (BaseRing g) :=
  sInf {S | algebraMap ℂ (BaseRing g) (levelRoot M) ∈ S ∧ (∀ c, thetaNull M c ∈ S) ∧ (∀ E, gradientForm M E ∈ S) ∧
    ∀ F ∈ S, ∀ (f : Frame g M) (i : BaseIndex g),
      modularJacobian (Function.update (fun s => thetaNull M (f s)) i F) ∈ S}

def SameParity {M : ℕ} (a b : Characteristic g M) : Prop :=
  ∀ j, (a.1 j : ℕ) % 2 = (b.1 j : ℕ) % 2 ∧ (a.2 j : ℕ) % 2 = (b.2 j : ℕ) % 2

structure ThetaSymmetry (g M : ℕ) where
  map : (BaseIndex g → ℂ) → BaseIndex g → ℂ
  contDiffOn : ContDiffOn ℂ ∞ map (baseOpen g)
  mapsTo : Set.MapsTo map (baseOpen g) (baseOpen g)
  surjOn : Set.SurjOn map (baseOpen g) (baseOpen g)
  act : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ
  factor : Matrix (Fin g) (Fin g) ℂ → ℂ
  baseMatrix_map : ∀ x : baseOpen g, baseMatrix (map x) = act (baseMatrix x.1)
  map_none : ∀ x : baseOpen g, map x none = x.1 none * factor (baseMatrix x.1)
  factor_ne_zero : ∀ τ, Siegel τ → factor τ ≠ 0
  perm : Equiv.Perm (Characteristic g M)
  classPerm : Equiv.Perm (Characteristic g 2)
  exponent : Characteristic g M → ℕ
  volumeExponent : ℕ
  gradientExponent : ℕ
  inQuarterClass : ∀ a s, InQuarterClass a s → InQuarterClass (perm a) (classPerm s)
  sameParity : ∀ a b, SameParity a b → SameParity (perm a) (perm b)
  thetaConstant_eq : ∀ τ, Siegel τ → ∀ a,
    thetaConstant M τ a = levelRoot M ^ exponent a * factor τ * thetaConstant M (act τ) (perm a)
  gradientDeterminant_eq : ∀ τ, Siegel τ → ∀ E : Fin g → Characteristic g M,
    gradientDeterminant M τ E = levelRoot M ^ (gradientExponent + ∑ i, exponent (E i)) * factor τ ^ (g + 2) *
      gradientDeterminant M (act τ) (perm ∘ E)
  det_fderiv : ∀ x : baseOpen g, LinearMap.det (fderiv ℂ map x : (BaseIndex g → ℂ) →ₗ[ℂ] BaseIndex g → ℂ) =
    levelRoot M ^ volumeExponent * factor (baseMatrix x.1) ^ (2 * g + 3)

def ThetaSymmetry.pullback {M : ℕ} (Γ : ThetaSymmetry g M) : BaseRing g →ₐ[ℂ] BaseRing g :=
  smoothRing.pullback Γ.map Γ.contDiffOn Γ.mapsTo

def ReducesTo (g M : ℕ) (c : ℝ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∃ Γ : ThetaSymmetry g M, SiegelSet c (Γ.act τ)

def ExactReduction : Prop :=
  ∀ g : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ, 0 < M → 4 ∣ M → ReducesTo g M c

end AbcNumberFields.ThetaHeights
