import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Statement

namespace AbsoluteGrothendieck.W77.FormDecomposition
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem galois_smul_mul₂ (σ : padicAbsGaloisGroup p) (x y : ℂ_[p]) : σ • (x * y) = σ • x * σ • y := map_mul (galoisExtendCompletion σ) x y
theorem galois_smul_add₂ (σ : padicAbsGaloisGroup p) (x y : ℂ_[p]) : σ • (x + y) = σ • x + σ • y := map_add (galoisExtendCompletion σ) x y
theorem galois_smul_sub₂ (σ : padicAbsGaloisGroup p) (x y : ℂ_[p]) : σ • (x - y) = σ • x - σ • y := map_sub (galoisExtendCompletion σ) x y
theorem galois_smul_neg (σ : padicAbsGaloisGroup p) (x : ℂ_[p]) : σ • (-x) = -(σ • x) := map_neg (galoisExtendCompletion σ) x
theorem galois_smul_inv (σ : padicAbsGaloisGroup p) (x : ℂ_[p]) : σ • x⁻¹ = (σ • x)⁻¹ := map_inv₀ (galoisExtendCompletion σ) x
theorem galois_smul_zero (σ : padicAbsGaloisGroup p) : σ • (0 : ℂ_[p]) = 0 := map_zero (galoisExtendCompletion σ)
theorem galois_smul_one (σ : padicAbsGaloisGroup p) : σ • (1 : ℂ_[p]) = 1 := map_one (galoisExtendCompletion σ)
theorem galois_smul_natCast (σ : padicAbsGaloisGroup p) (n : ℕ) : σ • (n : ℂ_[p]) = n := map_natCast (galoisExtendCompletion σ) n
theorem galois_smul_sum₃ {ι : Type} (σ : padicAbsGaloisGroup p) (s : Finset ι) (f : ι → ℂ_[p]) : σ • ∑ i ∈ s, f i = ∑ i ∈ s, σ • f i :=
  map_sum (galoisExtendCompletion σ) f s
theorem galois_one_smul₂ (x : ℂ_[p]) : (1 : padicAbsGaloisGroup p) • x = x := one_smul _ x
theorem galois_mul_smul (σ τ : padicAbsGaloisGroup p) (x : ℂ_[p]) : (σ * τ) • x = σ • τ • x := mul_smul σ τ x
theorem galois_inv_smul_smul (σ : padicAbsGaloisGroup p) (x : ℂ_[p]) : σ⁻¹ • σ • x = x := inv_smul_smul σ x
theorem galois_smul_inv_smul₂ (σ : padicAbsGaloisGroup p) (x : ℂ_[p]) : σ • σ⁻¹ • x = x := smul_inv_smul σ x

end
end AbsoluteGrothendieck.W77.FormDecomposition
