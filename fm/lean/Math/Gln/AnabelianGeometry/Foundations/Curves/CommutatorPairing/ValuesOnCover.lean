import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CommutatorPairing.Statement
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.PrimeLevel
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilReciprocity.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.MovingLemma

namespace PadicSections
namespace G
namespace UnramifiedCoverValues

open B V K UnramifiedGaloisCover

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
  [Algebra F F'] [IsScalarTower k F F']

theorem mem (c : UnramifiedGaloisCover₂ k F F') (P' : HPlace k F') (a : F) :
    algebraMap F F' a ∈ P'.1 ↔ a ∈ (c.res P').1 := by
  have h := (c.hres P').1
  unfold PlaceLiesOver₅ at h
  rw [← h, ValuationSubring.mem_comap]

theorem vlt (c : UnramifiedGaloisCover₂ k F F') (P' : HPlace k F') (a : F) :
    P'.1.valuation (algebraMap F F' a) < 1 ↔ (c.res P').1.valuation a < 1 := by
  rw [S3ValT.vlt, S3ValT.vlt, ← map_inv₀, mem c, map_eq_zero]

theorem isVal_algebraMap_iff_isVal_res (c : UnramifiedGaloisCover₂ k F F') (P' : HPlace k F') (a : F) (x : k) :
    IsValueAtPlace P' (algebraMap F F' a) x ↔ IsValueAtPlace (c.res P') a x := by
  unfold IsValueAtPlace
  rw [IsScalarTower.algebraMap_apply k F F', ← map_sub, vlt c]

theorem one (c : UnramifiedGaloisCover₂ k F F') (P' : HPlace k F') (a : F)
    (ha : (c.res P').1.valuation a = 1) : P'.1.valuation (algebraMap F F' a) = 1 := by
  rcases lt_trichotomy (P'.1.valuation (algebraMap F F' a)) 1 with h | h | h
  · rw [vlt c] at h; rw [ha] at h; exact absurd h (lt_irrefl _)
  · exact h
  · have h2 : P'.1.valuation (algebraMap F F' a⁻¹) < 1 := by
      rw [map_inv₀, map_inv₀]; exact inv_lt_one_of_one_lt₀ h
    rw [vlt c, map_inv₀, ha, inv_one] at h2
    exact absurd h2 (lt_irrefl _)

theorem res_push (c : UnramifiedGaloisCover₂ k F F') (τ : F' ≃ₐ[F] F') (Q : HPlace k F') :
    c.res (HPlace.push (ConstantPreservingAut₄ (k := k) τ) Q) = c.res Q := by
  apply Subtype.ext
  ext a
  rw [← mem c, ← mem c, ClPerfFib_mem, AlgEquiv.commutes]

theorem ord (c : UnramifiedGaloisCover₂ k F F') (P' : HPlace k F') (a : F) (t : F) (m : ℤ)
    (ht : IsUnif (c.res P') t) (ha : (c.res P').1.valuation a = (c.res P').1.valuation t ^ m) :
    P'.1.valuation (algebraMap F F' a) = P'.1.valuation (algebraMap F F' t) ^ m := by
  have ht0 := Voc_unif_ne_zero _ ht
  have htne : t ≠ 0 := by rintro rfl; simp at ht0
  have hu : (c.res P').1.valuation (a / t ^ m) = 1 := by
    rw [map_div₀, map_zpow₀, ha, div_self (zpow_ne_zero _ ht0)]
  have h1 := one c P' _ hu
  have ht0' : P'.1.valuation (algebraMap F F' t) ≠ 0 := by
    rw [Valuation.ne_zero_iff, map_ne_zero]; exact htne
  simp only [map_div₀, map_zpow₀] at h1
  rw [div_eq_one_iff_eq (zpow_ne_zero _ ht0')] at h1
  exact h1

end UnramifiedCoverValues
end G
end PadicSections

namespace PadicSections
namespace G
namespace UnramifiedCoverValues

open B V K UnramifiedGaloisCover

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
  [Algebra F F'] [IsScalarTower k F F']

theorem isDivOf_root_pull [IsAlgClosed k] (hF : IsFunField k F) (hF' : IsFunField k F') (c : UnramifiedGaloisCover₂ k F F')
    {n : ℕ} (hn : n ≠ 0) {f : F} {y : F'} {D : HDiv k F} (hf0 : f ≠ 0)
    (hy : y ^ n = algebraMap F F' f) (hfD : IsDivOf k F f (n • D)) :
    IsDivOf k F' y (c.pull D) := by
  have hB := CBaseT_base k F hF
  have hB' := CBaseT_base k F' hF'
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hn, eq_comm, map_eq_zero] at hy
    exact hf0 hy
  obtain ⟨E, hE⟩ := hB'.2.2.1 y hy0
  have hEq : E = c.pull D := by
    ext P'
    rw [UnramifiedGaloisCover₂.pull_apply]
    obtain ⟨t, ht⟩ := hB.2.1 (c.res P')
    obtain ⟨t', ht'⟩ := hB'.2.1 P'
    have hram := (c.hres P').2 t t' ht ht'
    rw [pow_one] at hram
    have h2 := ord c P' f t ((n : ℤ) * D (c.res P')) ht (by
      rw [hfD _ t ht, Finsupp.smul_apply, nsmul_eq_mul])
    have h1 : P'.1.valuation y ^ n = P'.1.valuation (algebraMap F F' f) := by
      rw [← map_pow, hy]
    rw [h2, hram, hE P' t' ht', ← zpow_natCast, ← zpow_mul] at h1
    have hv0 := Voc_unif_ne_zero _ ht'
    have hv1 : P'.1.valuation t' ≠ 1 := ne_of_lt ht'.1
    have h3 : P'.1.valuation t' ^ (E P' * n - n * D (c.res P')) = 1 := by
      rw [zpow_sub₀ hv0, h1, div_self (zpow_ne_zero _ hv0)]
    rw [zpow_eq_one_iff_right₀ zero_le hv1] at h3
    have hl0 : (n : ℤ) ≠ 0 := by exact_mod_cast hn
    have h4 : (E P' - D (c.res P')) * n = 0 := by linarith
    rcases mul_eq_zero.1 h4 with h5 | h5
    · linarith
    · exact absurd h5 hl0
  exact hEq ▸ hE

theorem isVal_push_kummerGenerator (τ : F' ≃ₐ[F] F') {ζ : k} (hζ0 : ζ ≠ 0) {y : F'} (hsi : τ y = algebraMap k F' ζ * y)
    (Q : HPlace k F') (a : k) (ha : IsValueAtPlace Q y a) :
    IsValueAtPlace (HPlace.push (ConstantPreservingAut₄ (k := k) τ) Q) y (ζ⁻¹ * a) := by
  have h1 : y = algebraMap k F' ζ * τ.symm y := by
    conv_lhs => rw [← τ.symm_apply_apply y]
    rw [hsi, map_mul, ClPerf_keep (k := k)]
  have hsy : τ.symm y = algebraMap k F' ζ⁻¹ * y := by
    calc τ.symm y = algebraMap k F' ζ⁻¹ * (algebraMap k F' ζ * τ.symm y) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hζ0, map_one, one_mul]
      _ = _ := by rw [← h1]
  unfold IsValueAtPlace at ha ⊢
  have key : (HPlace.push (ConstantPreservingAut₄ (k := k) τ) Q).1.valuation (y - algebraMap k F' (ζ⁻¹ * a)) <
      (HPlace.push (ConstantPreservingAut₄ (k := k) τ) Q).1.valuation 1 := by
    rw [HPlace.push_lt_iff]
    have e1 : (ConstantPreservingAut₄ (k := k) τ).σ.symm (y - algebraMap k F' (ζ⁻¹ * a)) =
        algebraMap k F' ζ⁻¹ * (y - algebraMap k F' a) := by
      show τ.symm (y - algebraMap k F' (ζ⁻¹ * a)) = _
      rw [map_sub, hsy, ClPerf_keep (k := k), map_mul, mul_sub]
    rw [e1, map_one, map_one, map_mul, coverPlace_valuation_const_eq_one Q _ (inv_ne_zero hζ0), one_mul]
    exact ha
  simpa using key

end UnramifiedCoverValues
end G
end PadicSections
