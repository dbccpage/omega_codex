import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.OrderOne.CosetStabiliser
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.WeightFrames.ExtensionByZero
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Assembly.TwistedDifferences
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.TateVanishing
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.OrderOneCase
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenOperatorOnFunctions.WeightFrameBasis AbsoluteGrothendieck.SenOperatorOnFunctions.Top Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)

theorem extendByZero_hom_apply_mul (V : Subgroup F) (φ : V → ℂ_[p]) (hφ : isContinuousHomToCp p V φ) (q : F) (v : V) (y : F) :
    xt p V q φ (v * y) = φ v * xt p V q 1 y + xt p V q φ y := by
  simp only [xt]
  by_cases h : y * q⁻¹ ∈ V
  · have h' : (v : F) * y * q⁻¹ ∈ V := by rw [mul_assoc]; exact V.mul_mem v.2 h
    simp only [dif_pos h, dif_pos h', Pi.one_apply, mul_one]
    rw [show (⟨(v : F) * y * q⁻¹, h'⟩ : V) = v * ⟨y * q⁻¹, h⟩ from Subtype.ext (by simp [mul_assoc])]
    exact hφ.2 _ _
  · have h' : (v : F) * y * q⁻¹ ∉ V := fun h2 => h (by
      rw [mul_assoc] at h2; exact (V.mul_mem_cancel_left v.2).mp h2)
    simp only [dif_neg h, dif_neg h', mul_zero, add_zero]

theorem extendByZero_mul (V : Subgroup F) (q : F) (m1 m2 : V → ℂ_[p]) :
    xt p V q (m1 * m2) = xt p V q m1 * xt p V q m2 := by
  funext y
  simp only [xt, Pi.mul_apply]
  split_ifs <;> simp

theorem extendByZero_one_mul_left (V : Subgroup F) (q : F) : ∀ v ∈ V, ∀ y, xt p V q 1 (v * y) = xt p V q 1 y := by
  intro v hv y
  simp only [xt, Pi.one_apply]
  by_cases h : y * q⁻¹ ∈ V
  · have h' : v * y * q⁻¹ ∈ V := by rw [mul_assoc]; exact V.mul_mem hv h
    simp only [dif_pos h, dif_pos h']
  · have h' : v * y * q⁻¹ ∉ V := fun h2 => h (by
      rw [mul_assoc] at h2; exact (V.mul_mem_cancel_left hv).mp h2)
    simp only [dif_neg h, dif_neg h']

theorem tgt_wt_one (V : Subgroup F) (q : F) (K : Subgroup (padicInertiaSubgroup p)) (hK : ∀ σ ∈ K, ∀ y, ac p ρ σ y * y⁻¹ ∈ V) :
    WtA p (ac p ρ) K 0 (xt p V q 1) := by
  intro σ hσ y
  have h1 : xt p V q 1 (ac p ρ σ y) = xt p V q 1 y := by
    simpa using extendByZero_one_mul_left p V q _ (hK σ hσ y) y
  rw [h1, chiPow_zero, one_mul]
  simp only [xt, Pi.one_apply]
  split_ifs
  · exact (map_one (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ)).symm
  · exact (map_zero (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ)).symm

theorem tgt_keeps (V : Subgroup F) (K : Subgroup (padicInertiaSubgroup p)) (hK : ∀ σ ∈ K, ∀ y, ac p ρ σ y * y⁻¹ ∈ V) :
    actionPreservesSubgroup p ρ K V := by
  intro σ hσ u
  have e : ac p ρ σ u = ρ σ u := by simp [ac]
  have h := V.mul_mem_cancel_left (hK σ hσ u) (y := u)
  rw [e] at h
  simpa using h
end

end
end AbsoluteGrothendieck.SenOperatorOnFunctions.OrderOneCase
