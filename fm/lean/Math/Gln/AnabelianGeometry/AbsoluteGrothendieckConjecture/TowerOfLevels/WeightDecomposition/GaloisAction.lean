import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Statement02

namespace AbsoluteGrothendieck.LevelTower.Dc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem padicAbsGalois_smul_mul₂ (σ : padicAbsGaloisGroup p) (x y : ℂ_[p]) : σ • (x * y) = σ • x * σ • y := map_mul (galoisExtendCompletion σ) x y
theorem padicAbsGalois_smul_add (σ : padicAbsGaloisGroup p) (x y : ℂ_[p]) : σ • (x + y) = σ • x + σ • y := map_add (galoisExtendCompletion σ) x y
theorem padicAbsGalois_smul_sub₂ (σ : padicAbsGaloisGroup p) (x y : ℂ_[p]) : σ • (x - y) = σ • x - σ • y := map_sub (galoisExtendCompletion σ) x y
theorem padicAbsGalois_smul_neg (σ : padicAbsGaloisGroup p) (x : ℂ_[p]) : σ • (-x) = -(σ • x) := map_neg (galoisExtendCompletion σ) x
theorem padicAbsGalois_smul_inv (σ : padicAbsGaloisGroup p) (x : ℂ_[p]) : σ • x⁻¹ = (σ • x)⁻¹ := map_inv₀ (galoisExtendCompletion σ) x
theorem padicAbsGalois_smul_zero₂ (σ : padicAbsGaloisGroup p) : σ • (0 : ℂ_[p]) = 0 := map_zero (galoisExtendCompletion σ)
theorem padicAbsGalois_smul_one (σ : padicAbsGaloisGroup p) : σ • (1 : ℂ_[p]) = 1 := map_one (galoisExtendCompletion σ)
theorem padicAbsGalois_smul_natCast (σ : padicAbsGaloisGroup p) (n : ℕ) : σ • (n : ℂ_[p]) = n := map_natCast (galoisExtendCompletion σ) n
theorem padicAbsGalois_smul_sum {ι : Type} (σ : padicAbsGaloisGroup p) (s : Finset ι) (f : ι → ℂ_[p]) : σ • ∑ i ∈ s, f i = ∑ i ∈ s, σ • f i :=
  map_sum (galoisExtendCompletion σ) f s
theorem padicAbsGalois_one_smul (x : ℂ_[p]) : (1 : padicAbsGaloisGroup p) • x = x := one_smul _ x
theorem padicAbsGalois_mul_smul₂ (σ τ : padicAbsGaloisGroup p) (x : ℂ_[p]) : (σ * τ) • x = σ • τ • x := mul_smul σ τ x
theorem padicAbsGalois_inv_smul_smul (σ : padicAbsGaloisGroup p) (x : ℂ_[p]) : σ⁻¹ • σ • x = x := inv_smul_smul σ x
theorem padicAbsGalois_smul_inv_smul (σ : padicAbsGaloisGroup p) (x : ℂ_[p]) : σ • σ⁻¹ • x = x := smul_inv_smul σ x

end
end AbsoluteGrothendieck.LevelTower.Dc
