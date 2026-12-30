import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.RamifiedWittVectors.TensorComplete
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.RamifiedWittVectors.TensorLift
noncomputable section
open Classical TensorProduct
namespace PadicSections.G.RamifiedWittThetaProjection
open PadicSections.G.IdempotentQuotientTorsionFree PadicSections.G.RamifiedWittQuotient PadicSections.G.RamifiedWittLift PadicSections.G.TensorLiftMap

section S
variable (l : ℕ) [hl : Fact l.Prime] {W M O L : Type} [CommRing W] [CommRing M] [CommRing O] [NormedField L]
  [IsUltrametricDist L] [Algebra ℤ_[l] W] [Algebra ℤ_[l] M] [Algebra ℤ_[l] O] [Algebra ℤ_[l] L]
  (te0 : O →* W) (ζ : M) (zb : O) (n : ℕ) (nu : ℤ_[l])
  (hz : zb ^ n = 1) (hζ : ζ ^ n = 1) (hn : 0 < n) (hnu : nu * n = 1)
  (θ0 : W →ₐ[ℤ_[l]] L) (ι : M →ₐ[ℤ_[l]] L) (hιζ : ι ζ = θ0 (te0 zb))
  (pr0 : W →ₐ[ℤ_[l]] O) (ρ : M →ₐ[ℤ_[l]] O) (hρζ : ρ ζ = pr0 (te0 zb))

def θA : AA l te0 ζ zb n nu →+* L :=
  tensorQuotientLift l te0 ζ zb n nu (tl l θ0 ι) (tensorLift_wT_eq_one l te0 ζ zb n θ0 ι hz hn hιζ) (tensorLift_uT l n nu θ0 ι hnu)

def prA : AA l te0 ζ zb n nu →+* O :=
  tensorQuotientLift l te0 ζ zb n nu (tl l pr0 ρ) (tensorLift_wT_eq_one l te0 ζ zb n pr0 ρ hz hn hρζ) (tensorLift_uT l n nu pr0 ρ hnu)

def composedMultiplicativeLift : O →* AA l te0 ζ zb n nu := (ιW l te0 ζ zb n nu).toMonoidHom.comp te0

theorem θA_mk (t : W ⊗[ℤ_[l]] M) : θA l te0 ζ zb n nu hz hn hnu θ0 ι hιζ (mkA l te0 ζ zb n nu t) = tl l θ0 ι t := rfl
theorem prA_mk (t : W ⊗[ℤ_[l]] M) : prA l te0 ζ zb n nu hz hn hnu pr0 ρ hρζ (mkA l te0 ζ zb n nu t) = tl l pr0 ρ t := rfl

theorem tensorQuotient_theta_const (c : M) : θA l te0 ζ zb n nu hz hn hnu θ0 ι hιζ (a0A l te0 ζ zb n nu c) = ι c := by
  rw [a0A_apply, θA_mk, tensorLift_tmul₃, map_one, one_mul]

theorem theta_teichmuller_ramifiedWitt (b : O) : θA l te0 ζ zb n nu hz hn hnu θ0 ι hιζ (composedMultiplicativeLift l te0 ζ zb n nu b) = θ0 (te0 b) := by
  show θA l te0 ζ zb n nu hz hn hnu θ0 ι hιζ (ιW l te0 ζ zb n nu (te0 b)) = _
  rw [ιW_apply, θA_mk, tensorLift_tmul₃, map_one, mul_one]

theorem pr_teichmuller_ramifiedWitt (hstr : ∀ b, pr0 (te0 b) = b) (b : O) :
    prA l te0 ζ zb n nu hz hn hnu pr0 ρ hρζ (composedMultiplicativeLift l te0 ζ zb n nu b) = b := by
  show prA l te0 ζ zb n nu hz hn hnu pr0 ρ hρζ (ιW l te0 ζ zb n nu (te0 b)) = _
  rw [ιW_apply, prA_mk, tensorLift_tmul₃, map_one, mul_one, hstr]

end S
end PadicSections.G.RamifiedWittThetaProjection
