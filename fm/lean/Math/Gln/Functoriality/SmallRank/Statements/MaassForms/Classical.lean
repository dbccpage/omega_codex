import Mathlib
open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ContDiff
noncomputable section
namespace MaassForm

def dd (u : ℂ) (f : ℍ → ℂ) (z : ℍ) : ℂ := deriv (fun t : ℝ => f (ofComplex (z + t * u))) 0

def hyperbolicLaplacian (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  -(z.im : ℂ) ^ 2 * (dd 1 (dd 1 f) z + dd Complex.I (dd Complex.I f) z)

structure IsMaass (Γ : Subgroup SL(2, ℤ)) (lam : ℂ) (f : ℍ → ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ (f ∘ ofComplex) {z | 0 < z.im}
  inv : ∀ γ ∈ Γ, ∀ z, f (γ • z) = f z
  eig : ∀ z, hyperbolicLaplacian f z = lam * f z
  bdd : ∃ C, ∀ z, ‖f z‖ ≤ C
  cusp : ∀ (g : SL(2, ℤ)) (h : ℕ), 0 < h → g * ModularGroup.T ^ h * g⁻¹ ∈ Γ →
    ∀ z, ∫ x in (0 : ℝ)..h, f (g • (x +ᵥ z)) = 0
  ne : f ≠ 0

def aff (a : ℝ) (ha : 0 < a) (b : ℝ) (z : ℍ) : ℍ := ⟨a * z + b, by simpa using mul_pos ha z.im_pos⟩

def hecke {N : ℕ} (χ : DirichletCharacter ℂ N) (p : ℕ) (hp : 0 < p) (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  (Real.sqrt p : ℂ)⁻¹ * (χ p * f (aff p (by positivity) 0 z) +
    ∑ b : Fin p, f (aff (p : ℝ)⁻¹ (by positivity) ((b : ℕ) / p) z))

structure IsMaassCuspFormGamma0 (N : ℕ) (χ : DirichletCharacter ℂ N) (lam : ℂ) (f : ℍ → ℂ) : Prop
    extends IsMaass (Gamma1 N) lam f where
  neb : ∀ γ ∈ Gamma0 N, ∀ z, f (γ • z) = χ (γ 1 1 : ℤ) * f z

def Selberg : Prop := ∀ (Γ : Subgroup SL(2, ℤ)) (lam : ℂ) (f : ℍ → ℂ),
  IsCongruenceSubgroup Γ → IsMaass Γ lam f → ∃ x : ℝ, 1 / 4 ≤ x ∧ lam = x

def Ramanujan : Prop := ∀ (N : ℕ) (χ : DirichletCharacter ℂ N) (lam : ℂ) (f : ℍ → ℂ) (p : ℕ)
  (hp : p.Prime) (a : ℂ), N ≠ 0 → ¬ p ∣ N → IsMaassCuspFormGamma0 N χ lam f →
  (∀ z, hecke χ p hp.pos f z = a * f z) → ‖a‖ ≤ 2

def PowerEigenfunction : Prop := ∀ s : ℂ, (∀ z, hyperbolicLaplacian (fun z => (z.im : ℂ) ^ s) z = s * (1 - s) * (z.im : ℂ) ^ s) ∧
  ∀ (N : ℕ) (χ : DirichletCharacter ℂ N) (p : ℕ) (hp : 0 < p) (z : ℍ),
    hecke χ p hp (fun z => (z.im : ℂ) ^ s) z =
      (χ p * (p : ℂ) ^ (s - 1 / 2) + (p : ℂ) ^ (1 / 2 - s)) * (z.im : ℂ) ^ s
def LaplacianAgrees : Prop := ∀ f : ℍ → ℂ, ContDiffOn ℝ ∞ (f ∘ ofComplex) {z | 0 < z.im} →
  ∀ z : ℍ, hyperbolicLaplacian f z = -(z.im : ℂ) ^ 2 * Laplacian.laplacian (f ∘ ofComplex) (z : ℂ)
def ConstantsNotMaass : Prop := ∀ (Γ : Subgroup SL(2, ℤ)) (lam c : ℂ), IsCongruenceSubgroup Γ →
  ¬ IsMaass Γ lam fun _ => c
def HeckePreservesMaass : Prop := ∀ (N : ℕ) (χ : DirichletCharacter ℂ N) (lam : ℂ) (f : ℍ → ℂ) (p : ℕ)
  (hp : p.Prime), N ≠ 0 → ¬ p ∣ N → IsMaassCuspFormGamma0 N χ lam f → hecke χ p hp.pos f ≠ 0 →
  IsMaassCuspFormGamma0 N χ lam (hecke χ p hp.pos f)
end MaassForm
