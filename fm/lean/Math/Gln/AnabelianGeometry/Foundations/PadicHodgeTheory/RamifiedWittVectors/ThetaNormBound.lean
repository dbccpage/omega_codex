import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.RamifiedWittVectors.StructureMaps
noncomputable section
open Classical TensorProduct
namespace PadicSections.G.RamifiedWittProjection
open PadicSections.G.IdempotentQuotientTorsionFree PadicSections.G.RamifiedWittQuotient PadicSections.G.RamifiedWittLift PadicSections.G.TensorLiftMap PadicSections.G.RamifiedWittThetaProjection

section S
variable (l : ℕ) [hl : Fact l.Prime] {W M O L : Type} [CommRing W] [CommRing M] [CommRing O] [NormedField L]
  [IsUltrametricDist L] [Algebra ℤ_[l] W] [Algebra ℤ_[l] M] [Algebra ℤ_[l] O] [Algebra ℤ_[l] L]
  (te0 : O →* W) (ζ : M) (zb : O) (n : ℕ) (nu : ℤ_[l])
  (hz : zb ^ n = 1) (hζ : ζ ^ n = 1) (hn : 0 < n) (hnu : nu * n = 1)
  (θ0 : W →ₐ[ℤ_[l]] L) (ι : M →ₐ[ℤ_[l]] L) (hιζ : ι ζ = θ0 (te0 zb))
  (pr0 : W →ₐ[ℤ_[l]] O) (ρ : M →ₐ[ℤ_[l]] O) (hρζ : ρ ζ = pr0 (te0 zb))

theorem pr_wittInclusion (x : W) : prA l te0 ζ zb n nu hz hn hnu pr0 ρ hρζ (ιW l te0 ζ zb n nu x) = pr0 x := by
  rw [ιW_apply, prA_mk, tensorLift_tmul₃, map_one, mul_one]

theorem pr_scalarInclusion (c : M) : prA l te0 ζ zb n nu hz hn hnu pr0 ρ hρζ (a0A l te0 ζ zb n nu c) = ρ c := by
  rw [a0A_apply, prA_mk, tensorLift_tmul₃, map_one, one_mul]

theorem norm_tensorQuotient_theta_le_one (hn0 : ∀ x, ‖θ0 x‖ ≤ 1) (hι : ∀ c, ‖ι c‖ ≤ 1) (a : AA l te0 ζ zb n nu) :
    ‖θA l te0 ζ zb n nu hz hn hnu θ0 ι hιζ a‖ ≤ 1 := by
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective a
  show ‖θA l te0 ζ zb n nu hz hn hnu θ0 ι hιζ (mkA l te0 ζ zb n nu t)‖ ≤ 1
  rw [θA_mk]
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x c =>
    rw [tensorLift_tmul₃, norm_mul]
    exact mul_le_one₀ (hn0 x) (norm_nonneg _) (hι c)
  | add t t' ht ht' =>
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ht ht')
end S
end PadicSections.G.RamifiedWittProjection
