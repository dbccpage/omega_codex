import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.RamifiedWittVectors.AveragingIdempotent
noncomputable section
open Classical TensorProduct
namespace PadicSections.G.RamifiedWittQuotient
open PadicSections.G.IdempotentQuotientTorsionFree

section S
variable (l : ℕ) [hl : Fact l.Prime] {W M O : Type} [CommRing W] [CommRing M] [CommRing O]
  [Algebra ℤ_[l] W] [Algebra ℤ_[l] M]
  (te0 : O →* W) (ζ : M) (zb : O) (n : ℕ) (nu : ℤ_[l])

def wT : W ⊗[ℤ_[l]] M := ((te0 zb) ^ (n - 1)) ⊗ₜ[ℤ_[l]] ζ

def uT : W ⊗[ℤ_[l]] M := algebraMap ℤ_[l] (W ⊗[ℤ_[l]] M) nu

def E : W ⊗[ℤ_[l]] M := ei (wT l te0 ζ zb n) n (uT l (W := W) (M := M) nu)

abbrev AA := (W ⊗[ℤ_[l]] M) ⧸ Ideal.span {1 - E l te0 ζ zb n nu}

def mkA : W ⊗[ℤ_[l]] M →+* AA l te0 ζ zb n nu := Ideal.Quotient.mk _

theorem wT_pow_eq_one (hz : zb ^ n = 1) (hζ : ζ ^ n = 1) (hn : 0 < n) : wT l te0 ζ zb n ^ n = 1 := by
  unfold wT
  rw [Algebra.TensorProduct.tmul_pow, ← pow_mul, mul_comm, pow_mul, ← map_pow, hz, map_one, one_pow, hζ]
  rfl

theorem tensorQuotient_uT_mul (hnu : nu * n = 1) : uT l (W := W) (M := M) nu * (n : W ⊗[ℤ_[l]] M) = 1 := by
  unfold uT
  rw [← map_natCast (algebraMap ℤ_[l] (W ⊗[ℤ_[l]] M)) n, ← map_mul, hnu, map_one]

theorem mem_iff (hz : zb ^ n = 1) (hζ : ζ ^ n = 1) (hn : 0 < n) (hnu : nu * n = 1) (x : W ⊗[ℤ_[l]] M) :
    x ∈ Ideal.span {1 - E l te0 ζ zb n nu} ↔ E l te0 ζ zb n nu * x = 0 :=
  PadicSections.G.IdempotentQuotientTorsionFree.mem_iff _ n _ (tensorQuotient_uT_mul l (W := W) (M := M) n nu hnu) (wT_pow_eq_one l te0 ζ zb n hz hζ hn) x

theorem mk_w (hz : zb ^ n = 1) (hζ : ζ ^ n = 1) (hn : 0 < n) (hnu : nu * n = 1) :
    mkA l te0 ζ zb n nu (wT l te0 ζ zb n) = 1 :=
  PadicSections.G.IdempotentQuotientTorsionFree.w_one _ n _ (tensorQuotient_uT_mul l (W := W) (M := M) n nu hnu) (wT_pow_eq_one l te0 ζ zb n hz hζ hn)

theorem mk_zeta (hz : zb ^ n = 1) (hζ : ζ ^ n = 1) (hn : 0 < n) (hnu : nu * n = 1) :
    mkA l te0 ζ zb n nu ((1 : W) ⊗ₜ[ℤ_[l]] ζ) = mkA l te0 ζ zb n nu ((te0 zb) ⊗ₜ[ℤ_[l]] (1 : M)) := by
  have e : (1 : W) ⊗ₜ[ℤ_[l]] ζ = ((te0 zb) ⊗ₜ[ℤ_[l]] (1 : M)) * wT l te0 ζ zb n := by
    unfold wT
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← pow_succ', Nat.sub_add_cancel hn, ← map_pow, hz, map_one]
  rw [e, map_mul, mk_w l te0 ζ zb n nu hz hζ hn hnu, mul_one]
end S
end PadicSections.G.RamifiedWittQuotient
