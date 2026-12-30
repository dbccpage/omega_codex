import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneSpectralNorm.NormalForms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneSpectralNorm.BaseField
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LeafRestriction.GroupLikeElements

namespace AbsoluteGrothendieck.ConstantClassPlane.Norm
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.ConstantClassPlane.Rho AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} (s : SrcAtEveryPrime z) (n : ℕ)

theorem lin_mem_baseGaussField_atEveryPrime (t : padicRationalSpace p s.S.h) (i : Fin s.S.g) : s.S.lin t i ∈ baseGaussFieldAtEveryPrime s := by
  refine Fin.cases ?_ (fun l => mem_baseGaussField_of_mem_leafConstants_atEveryPrime s (s.S.up_mem l t)) i
  show s.S.be t ∈ baseGaussFieldAtEveryPrime s
  exact sum_mem fun j _ => mul_mem (mem_baseGaussField_of_mem_leafConstants_atEveryPrime s (s.S.c_mem j t)) (ta_mem_baseGaussField_atEveryPrime s j)

theorem scaledLatticeVector_sub₃_atEveryPrime (a b : M.B) : scaledLatticeVector₄AtEveryPrime s n (a - b) = scaledLatticeVector₄AtEveryPrime s n a - scaledLatticeVector₄AtEveryPrime s n b := by
  ext i
  simp [scaledLatticeVector₄AtEveryPrime, toV, mul_sub]

theorem scaledLatticeVector_mem_lattice₃_atEveryPrime (b : M.B) : scaledLatticeVector₄AtEveryPrime s n b ∈ s.S.lat n := by
  intro i
  show ‖((p ^ n : ℕ) : ℚ_[p])⁻¹ * ((b (Fin.cast s.O.hh i) : ℤ_[p]) : ℚ_[p])‖ ≤ _
  rw [norm_mul, norm_inv, Nat.cast_pow, norm_pow, Padic.norm_p, inv_pow, inv_inv]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)

theorem scaledLatticeVector_mem_iff_levelSublattice_atEveryPrime (H : Subgroup s.Γ) (bp : s.BaseProperties₂ H) (b : M.B) :
    scaledLatticeVector₄AtEveryPrime s n b ∈ s.S.T ↔ (s.pb H bp).InLevelSublattice n b := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have ht : ‖firstGaussVariable₂AtEveryPrime s‖ = 1 := norm_gaussVariable_eq_one₃_atEveryPrime s _
  show s.S.gnorm _ < _ ↔ (p : ℝ) ^ n * ‖s.S.vr‖ * ‖s.β b‖ < _
  rw [gnorm_eq_norm_mul_norm s.S s.hD, beta_eq_scaledLatticeVector₂_atEveryPrime s n, norm_mul, norm_mul, norm_pow, s.G.norm_p, ht]
  have : (p : ℝ) ^ n * ‖s.S.vr‖ * ((p : ℝ)⁻¹ ^ n * 1 * ‖s.S.be (scaledLatticeVector₄AtEveryPrime s n b)‖) =
      ‖s.S.vr‖ * ‖s.S.be (scaledLatticeVector₄AtEveryPrime s n b)‖ := by
    rw [inv_pow]; field_simp
  rw [this]

end

end AbsoluteGrothendieck.ConstantClassPlane.Norm
