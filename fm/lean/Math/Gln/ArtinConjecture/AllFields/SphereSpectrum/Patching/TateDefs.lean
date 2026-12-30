import Gln.ArtinConjecture.AllFields.Chains.Defs
noncomputable section
namespace ArtinAllFields.SphereSpectrum.Pat
open Ch Finset
variable (p : ℕ) (R : Type) {M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [DifferentialGrading M] [AddCommGroup N] [Module R N] [DifferentialGrading N]

structure EqHom (g : M → M) (g' : N → N) (f : M → N) : Prop extends IsHom 0 f where
  eqv : ∀ x, f (g x) = g' (f x)

def EqHtpy (g : M → M) (g' : N → N) (f f' : M → N) : Prop :=
  ∃ h : M →ₗ[R] N, Deg 1 h ∧ ∀ x, h (g x) = g' (h x) ∧ f x - f' x = d (h x) + h (d x)

variable {R}

def Isog (r : R) (f : M → N) : Prop := ∃ g : N →ₗ[R] M, IsHom 0 g ∧ Htpy R 0 (g ∘ f) (r • ·) ∧ Htpy R 0 (f ∘ g) (r • ·)

def Fitting (z : M → M) : Prop := ∀ n, ∃ k, ∀ x ∈ DifferentialGrading.X n, d x = 0 →
  (∃ x' ∈ DifferentialGrading.X n, d x' = 0 ∧ ∃ y, z^[k] x = z^[k + 1] x' + d y) ∧ ((∃ y, d y = z^[k + 1] x) → ∃ y, d y = z^[k] x)

structure Localises (z : M → M) (q : M → N) : Prop where
  surj : ∀ n, ∀ y ∈ DifferentialGrading.X n, d y = 0 → ∃ x ∈ DifferentialGrading.X n, d x = 0 ∧ ∃ w, q x = y + d w
  ker : ∀ n, ∀ x ∈ DifferentialGrading.X n, d x = 0 → ((∃ w, d w = q x) ↔ ∃ k y, d y = z^[k] x)

def del (g : M → M) (a : ℕ) (x : M) : M := if Even a then g x - x else ∑ k ∈ range p, g^[k] x

def borel (g : M → M) (x : ℕ → M) (a : ℕ) : M := (-1 : ℤ) ^ a • d (x a) + del p g a (x (a + 1))

def HasTotalDegree (n : ℤ) (x : ℕ → M) : Prop := ∀ a : ℕ, x a ∈ DifferentialGrading.X (n - a)

structure BorelIso (g : M → M) (g' : N → N) (n : ℤ) (f : M → N) : Prop where
  inj : ∀ x y, HasTotalDegree n x → borel p g x = 0 → HasTotalDegree (n + 1) y → borel p g' y = f ∘ x → ∃ w, HasTotalDegree (n + 1) w ∧ borel p g w = x
  surj : ∀ y, HasTotalDegree n y → borel p g' y = 0 → ∃ x w, HasTotalDegree n x ∧ borel p g x = 0 ∧ HasTotalDegree (n + 1) w ∧ f ∘ x = y + borel p g' w

end ArtinAllFields.SphereSpectrum.Pat
