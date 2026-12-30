import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11
namespace KosQ

variable {κ δ : Type} [Fintype κ] [LinearOrder κ] [Fintype δ] [DecidableEq δ]

def CoordinateDerivativeAtZero (U : (κ → ℝ) → Matrix δ δ ℂ) (j : κ) : Matrix δ δ ℂ :=
  Matrix.of fun r c => deriv (fun s : ℝ => U (Pi.single j s) r c) 0

def koszulIndexSign (j : κ) (S : Finset κ) : ℂ := (-1) ^ (S.filter (· < j)).card

def koszulDifferentialMatrix (U : (κ → ℝ) → Matrix δ δ ℂ) : Matrix (Finset κ × δ) (Finset κ × δ) ℂ :=
  Matrix.of fun Sr Tc => ∑ j ∈ Sr.1, if Tc.1 = Sr.1.erase j then koszulIndexSign j Sr.1 * CoordinateDerivativeAtZero U j Sr.2 Tc.2 else 0

def Deg (i : ℕ) (v : Finset κ × δ → ℂ) : Prop := ∀ S r, S.card ≠ i → v (S, r) = 0

def Model {M : Type} [Group M] (U : (κ → ℝ) → Matrix δ δ ℂ) (W' : M →* Matrix (Finset κ × δ) (Finset κ × δ) ℂ)
    (i : ℕ) {δ' : Type} [Fintype δ'] [DecidableEq δ'] (W'' : M →* Matrix δ' δ' ℂ)
    (z : (Finset κ × δ → ℂ) →ₗ[ℂ] (δ' → ℂ)) : Prop :=
  (∀ w, ∃ v, Deg i v ∧ (koszulDifferentialMatrix U).mulVec v = 0 ∧ z v = w) ∧
  (∀ v, Deg i v → (koszulDifferentialMatrix U).mulVec v = 0 → (z v = 0 ↔ ∃ u, (koszulDifferentialMatrix U).mulVec u = v)) ∧
  ∀ m v, Deg i v → (koszulDifferentialMatrix U).mulVec v = 0 → z ((W' m).mulVec v) = (W'' m).mulVec (z v)

end KosQ
end ArtinAllFieldsProofs.P3_11
