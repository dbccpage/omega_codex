import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.RamifiedWittVectors.ThetaNormBound
noncomputable section
open Classical TensorProduct
namespace PadicSections.G.RamifiedWittKernelLifting
open PadicSections.G.IdempotentQuotientTorsionFree PadicSections.G.RamifiedWittQuotient PadicSections.G.RamifiedWittLift PadicSections.G.TensorLiftMap PadicSections.G.RamifiedWittThetaProjection PadicSections.G.RamifiedWittProjection

section S
variable (l : ℕ) [hl : Fact l.Prime] {W M O L : Type} [CommRing W] [CommRing M] [CommRing O] [NormedField L]
  [IsUltrametricDist L] [Algebra ℤ_[l] W] [Algebra ℤ_[l] M] [Algebra ℤ_[l] O] [Algebra ℤ_[l] L]
  (te0 : O →* W) (ζ : M) (zb : O) (n : ℕ) (nu : ℤ_[l])
  (hz : zb ^ n = 1) (hζ : ζ ^ n = 1) (hn : 0 < n) (hnu : nu * n = 1)
  (θ0 : W →ₐ[ℤ_[l]] L) (ι : M →ₐ[ℤ_[l]] L) (hιζ : ι ζ = θ0 (te0 zb))
  (pr0 : W →ₐ[ℤ_[l]] O) (ρ : M →ₐ[ℤ_[l]] O) (hρζ : ρ ζ = pr0 (te0 zb))


include hz hζ hn hnu in
theorem tensorQuotient_pr_eq_zero_iff (hker0 : ∀ a, pr0 a = 0 ↔ ∃ b, a = (l : W) * b) (π uu vv : M) (e : ℕ) (he : 0 < e)
    (hπ : π ^ e = (l : M) * uu) (huv : uu * vv = 1) (hρπ : ρ π = 0)
    (hdec : ∀ c : M, ∃ i : ℕ, ∃ c', c = ζ ^ i + π * c' ∨ c = π * c') (a : AA l te0 ζ zb n nu) :
    prA l te0 ζ zb n nu hz hn hnu pr0 ρ hρζ a = 0 ↔ ∃ b, a = a0A l te0 ζ zb n nu π * b := by
  constructor
  · intro h
    obtain ⟨x, a', rfl⟩ := dec l te0 ζ zb n nu hz hζ hn hnu π hdec a
    rw [map_add, map_mul, pr_wittInclusion, pr_scalarInclusion, hρπ, zero_mul, add_zero, hker0] at h
    obtain ⟨y, rfl⟩ := h
    have hl : (l : AA l te0 ζ zb n nu) = a0A l te0 ζ zb n nu π ^ e * a0A l te0 ζ zb n nu vv := by
      rw [← map_pow, hπ, ← map_mul, mul_assoc, huv, mul_one, map_natCast]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt he
    refine ⟨a0A l te0 ζ zb n nu π ^ d * a0A l te0 ζ zb n nu vv * ιW l te0 ζ zb n nu y + a', ?_⟩
    rw [map_mul, map_natCast, hl]
    ring
  · rintro ⟨b, rfl⟩
    rw [map_mul, pr_scalarInclusion, hρπ, zero_mul]

include hz hζ hn hnu in
theorem ramifiedWitt_exists_lift_ringHom (hstr : ∀ b, pr0 (te0 b) = b)
    (hlft0 : ∀ g : O →+* O, ∃ G : W →ₐ[ℤ_[l]] W, (∀ a, pr0 (G a) = g (pr0 a)) ∧ ∀ b, G (te0 b) = te0 (g b))
    (g : O →+* O) (hg : ∀ c, g (prA l te0 ζ zb n nu hz hn hnu pr0 ρ hρζ (a0A l te0 ζ zb n nu c)) =
      prA l te0 ζ zb n nu hz hn hnu pr0 ρ hρζ (a0A l te0 ζ zb n nu c)) :
    ∃ G : AA l te0 ζ zb n nu →+* AA l te0 ζ zb n nu, (∀ c, G (a0A l te0 ζ zb n nu c) = a0A l te0 ζ zb n nu c) ∧
      ∀ a, prA l te0 ζ zb n nu hz hn hnu pr0 ρ hρζ (G a) = g (prA l te0 ζ zb n nu hz hn hnu pr0 ρ hρζ a) := by
  have hgc : ∀ c, g (ρ c) = ρ c := fun c => by simpa only [pr_scalarInclusion] using hg c
  have hgz : g zb = zb := by
    have := hgc ζ; rwa [hρζ, hstr] at this
  obtain ⟨G0, hG0p, hG0t⟩ := hlft0 g
  let GT : W ⊗[ℤ_[l]] M →+* W ⊗[ℤ_[l]] M := (Algebra.TensorProduct.map G0 (AlgHom.id ℤ_[l] M)).toRingHom
  have hGT : ∀ x c, GT (x ⊗ₜ[ℤ_[l]] c) = G0 x ⊗ₜ[ℤ_[l]] c := fun x c => Algebra.TensorProduct.map_tmul _ _ _ _
  let φ := (mkA l te0 ζ zb n nu).comp GT
  have hw : φ (wT l te0 ζ zb n) = 1 := by
    show mkA l te0 ζ zb n nu (GT (wT l te0 ζ zb n)) = 1
    unfold wT
    rw [hGT, map_pow, hG0t, hgz]
    exact mk_w l te0 ζ zb n nu hz hζ hn hnu
  have hu : φ (uT l (W := W) (M := M) nu) * n = 1 := by
    show mkA l te0 ζ zb n nu (GT (uT l (W := W) (M := M) nu)) * n = 1
    have : GT (uT l (W := W) (M := M) nu) = uT l (W := W) (M := M) nu := by
      unfold uT; exact AlgHom.commutes _ _
    rw [this, ← map_natCast (mkA l te0 ζ zb n nu), ← map_mul, tensorQuotient_uT_mul l n nu hnu, map_one]
  refine ⟨tensorQuotientLift l te0 ζ zb n nu φ hw hu, fun c => ?_, fun a => ?_⟩
  · rw [a0A_apply, tensorQuotientLift_mk]
    show mkA l te0 ζ zb n nu (GT _) = _
    rw [hGT, map_one]
  · obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective a
    show prA l te0 ζ zb n nu hz hn hnu pr0 ρ hρζ (tensorQuotientLift l te0 ζ zb n nu φ hw hu (mkA l te0 ζ zb n nu t)) =
      g (prA l te0 ζ zb n nu hz hn hnu pr0 ρ hρζ (mkA l te0 ζ zb n nu t))
    rw [tensorQuotientLift_mk, prA_mk]
    show tl l pr0 ρ (GT t) = g (tl l pr0 ρ t)
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x c => rw [hGT, tensorLift_tmul₃, tensorLift_tmul₃, map_mul, hG0p, hgc]
    | add t t' ht ht' => rw [map_add, map_add, ht, ht', map_add, map_add]
end S
end PadicSections.G.RamifiedWittKernelLifting
