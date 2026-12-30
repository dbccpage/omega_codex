import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.RamifiedWittVectors.QuotientDecomposition
noncomputable section
open Classical TensorProduct
namespace PadicSections.G.TensorLiftMap
open PadicSections.G.IdempotentQuotientTorsionFree PadicSections.G.RamifiedWittQuotient PadicSections.G.RamifiedWittLift

section S
variable (l : ℕ) [hl : Fact l.Prime] {W M O X : Type} [CommRing W] [CommRing M] [CommRing O] [CommRing X]
  [Algebra ℤ_[l] W] [Algebra ℤ_[l] M] [Algebra ℤ_[l] X]
  (te0 : O →* W) (ζ : M) (zb : O) (n : ℕ) (nu : ℤ_[l])

def tl (f : W →ₐ[ℤ_[l]] X) (g : M →ₐ[ℤ_[l]] X) : W ⊗[ℤ_[l]] M →+* X :=
  (Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)).toRingHom

theorem tensorLift_tmul₃ (f : W →ₐ[ℤ_[l]] X) (g : M →ₐ[ℤ_[l]] X) (x : W) (c : M) :
    tl l f g (x ⊗ₜ[ℤ_[l]] c) = f x * g c := Algebra.TensorProduct.lift_tmul _ _ _ _ _

theorem tensorLift_wT_eq_one (f : W →ₐ[ℤ_[l]] X) (g : M →ₐ[ℤ_[l]] X) (hz : zb ^ n = 1) (hn : 0 < n)
    (hg : g ζ = f (te0 zb)) : tl l f g (wT l te0 ζ zb n) = 1 := by
  unfold wT
  rw [tensorLift_tmul₃, hg, map_pow, ← pow_succ, Nat.sub_add_cancel hn, ← map_pow, ← map_pow, hz, map_one, map_one]

theorem tensorLift_uT (f : W →ₐ[ℤ_[l]] X) (g : M →ₐ[ℤ_[l]] X) (hnu : nu * n = 1) :
    tl l f g (uT l (W := W) (M := M) nu) * n = 1 := by
  unfold uT tl
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
  rw [← map_natCast (algebraMap ℤ_[l] X) n, ← map_mul, hnu, map_one]
end S
end PadicSections.G.TensorLiftMap
