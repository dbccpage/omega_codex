import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.StableChains.Defs02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.LevelMatrices.BlockCompatibility
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.WeightDecomposition.GaloisAction

namespace AbsoluteGrothendieck.LevelTower.Sc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
open AbsoluteGrothendieck.LevelTower.Dc AbsoluteGrothendieck.LevelTower.Nl
variable {p : ℕ} [Fact p.Prime]

theorem absGalois_smul_zc₂ (σ : padicAbsGaloisGroup p) (a : ℤ_[p]) : σ • GaussFieldAbelConverse.zc p a = GaussFieldAbelConverse.zc p a :=
  padicAbsGalois_smul_algebraMap σ (a : ℚ_[p])

theorem sc_form_comb {h : ℕ} {ι : Type} [Fintype ι] (c : Fin h → ℂ_[p]) (t : ι → ℤ_[p]) (v : ι → Fin h → ℤ_[p]) :
    form c (∑ m, t m • v m) = ∑ m, GaussFieldAbelConverse.zc p (t m) * form c (v m) := by
  simp only [form, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by ring

theorem sc_form_lin {h : ℕ} (c : Fin h → ℂ_[p]) (q : (Fin h → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h → ℤ_[p]))
    (a : Fin h → ℤ_[p]) : form c (q a) = ∑ m, GaussFieldAbelConverse.zc p (a m) * form c (q (Pi.single m 1)) := by
  have ha : a = ∑ m, a m • (Pi.single m 1 : Fin h → ℤ_[p]) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [ha]
  rw [map_sum]
  simp only [map_smul]
  exact sc_form_comb c _ _

theorem sc_form_add {h : ℕ} (c : Fin h → ℂ_[p]) (a a' : Fin h → ℤ_[p]) :
    form c (a + a') = form c a + form c a' := by
  simp only [form, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

def sc_tw {h : ℕ} (σ : padicAbsGaloisGroup p) (q : (Fin h → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h → ℤ_[p])) (c : Fin h → ℂ_[p]) :
    Fin h → ℂ_[p] := fun m => (chi p σ)⁻¹ * σ⁻¹ • form c (q (Pi.single m 1))

theorem sc_tw_form {h : ℕ} (σ : padicAbsGaloisGroup p) (q : (Fin h → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h → ℤ_[p]))
    (c : Fin h → ℂ_[p]) (a : Fin h → ℤ_[p]) :
    form c (q a) = chi p σ * σ • form (sc_tw σ q c) a := by
  have h1 : form (sc_tw σ q c) a = (chi p σ)⁻¹ * σ⁻¹ • form c (q a) := by
    rw [sc_form_lin c q a, padicAbsGalois_smul_sum, Finset.mul_sum]
    simp only [form, sc_tw]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [padicAbsGalois_smul_mul₂, absGalois_smul_zc₂]
    ring
  rw [h1, padicAbsGalois_smul_mul₂, padicAbsGalois_smul_inv, absGalois_smul_chi₂, padicAbsGalois_smul_inv_smul, ← mul_assoc, mul_inv_cancel₀ (chi_absGalois_ne_zero σ), one_mul]

end
end AbsoluteGrothendieck.LevelTower.Sc
