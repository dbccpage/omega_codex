import Gln.Functoriality.SmallRank.Statements.MaassForms.Classical
open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ContDiff
noncomputable section
namespace MaassForm
structure IsMaassMod (Γ : Subgroup SL(2, ℤ)) (lam : ℂ) (f : ℍ → ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ (f ∘ ofComplex) {z | 0 < z.im}
  inv : ∀ γ ∈ Γ, ∀ z, f (γ • z) = f z
  eig : ∀ z, hyperbolicLaplacian f z = lam * f z
  growth : ∀ g : SL(2, ℤ), ∃ (C : ℝ) (A : ℕ), ∀ z : ℍ, 1 ≤ z.im → ‖f (g • z)‖ ≤ C * z.im ^ A
  cusp : ∀ (g : SL(2, ℤ)) (h : ℕ), 0 < h → g * ModularGroup.T ^ h * g⁻¹ ∈ Γ →
    ∀ z, ∫ x in (0 : ℝ)..h, f (g • (x +ᵥ z)) = 0
  ne : f ≠ 0
structure IsMaassFormModerateGrowthGamma0 (N : ℕ) (χ : DirichletCharacter ℂ N) (lam : ℂ) (f : ℍ → ℂ) : Prop
    extends IsMaassMod (Gamma1 N) lam f where
  neb : ∀ γ ∈ Gamma0 N, ∀ z, f (γ • z) = χ (γ 1 1 : ℤ) * f z
def SelbergMod : Prop := ∀ (Γ : Subgroup SL(2, ℤ)) (lam : ℂ) (f : ℍ → ℂ),
  IsCongruenceSubgroup Γ → IsMaassMod Γ lam f → ∃ x : ℝ, 1 / 4 ≤ x ∧ lam = x
def RamanujanMod : Prop := ∀ (N : ℕ) (χ : DirichletCharacter ℂ N) (lam : ℂ) (f : ℍ → ℂ) (p : ℕ)
  (hp : p.Prime) (a : ℂ), N ≠ 0 → ¬ p ∣ N → IsMaassFormModerateGrowthGamma0 N χ lam f →
  (∀ z, hecke χ p hp.pos f z = a * f z) → ‖a‖ ≤ 2
end MaassForm
