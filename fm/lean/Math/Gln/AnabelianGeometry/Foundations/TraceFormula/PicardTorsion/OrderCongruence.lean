import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.KummerPairingStatements
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.DivisorsOnCover
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.ValuationExtension
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.Uniformizer
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G
namespace DescentToKummerCover

open B V K UnramifiedGaloisCover

theorem additive_eq_of_restrict_eq {k K F' Om : Type} [Field k] [Field K] [Algebra k K] [Field F'] [Field Om]
    [Algebra K F'] [Algebra K Om] {n : ℕ} (j : F' →ₐ[K] Om) (rs : (Om ≃ₐ[K] Om) → (F' ≃ₐ[K] F'))
    (hrs : ∀ σ (x : F'), σ (j x) = j (rs σ x)) (T : (Om ≃ₐ[K] Om) → Pic0Tors k K n)
    (hT : ∀ σ τ, T (σ * τ) = T σ + T τ) (hT0 : ∀ σ, (∀ x : F', σ (j x) = j x) → T σ = 0)
    (σ τ : Om ≃ₐ[K] Om) (h : rs σ = rs τ) : T σ = T τ := by
  have hfix : ∀ x : F', (σ⁻¹ * τ) (j x) = j x := by
    intro x
    change σ⁻¹ (τ (j x)) = j x
    rw [hrs τ x, ← h, ← hrs σ x]
    exact σ.symm_apply_apply (j x)
  have := hT σ (σ⁻¹ * τ)
  rw [mul_inv_cancel_left, hT0 _ hfix, add_zero] at this
  exact this.symm

variable {k K F' : Type} [Field k] [Field K] [Field F'] [Algebra k K] [Algebra k F']
  [Algebra K F'] [IsScalarTower k K F']

theorem cong_W [IsAlgClosed k] (hK : IsFunField k K) (hF' : IsFunField k F') (cv : UnramifiedGaloisCover₂ k K F')
    {Om : Type} [Field Om] [Algebra K Om] (j : F' →ₐ[K] Om) (W : HPlace k F') (u : Om) (U : F')
    (hU : U ≠ 0) (q p n : ℕ) (hpn : Nat.Coprime p n) (hjU : j U = u ^ q) (i : ℤ)
    (hnumberFieldArith : ∀ O : ValuationSubring Om, O.comap (algebraMap K Om) = (cv.res W).1 →
      ∀ t : K, IsUnif (cv.res W) t → ∃ (a : ℤ) (m : ℕ),
        O.valuation u ^ (p ^ m) = O.valuation (algebraMap K Om t) ^ ((p ^ m : ℕ) * i + n * a))
    (tW : F') (htW : IsUnif W tW) :
    ∃ a : ℤ, W.1.valuation U = W.1.valuation tW ^ ((q : ℤ) * i + n * a) := by
  obtain ⟨O, hO⟩ := exists_valuationSubring_comap_eq₆ j.toRingHom W.1
  have hO' : O.comap (algebraMap K Om) = (cv.res W).1 := by
    rw [← (cv.hres W).1, ← hO, ← j.comp_algebraMap]
    rfl
  obtain ⟨t, ht⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hK (cv.res W)
  obtain ⟨a, m, hm⟩ := hnumberFieldArith O hO' t ht
  obtain ⟨D, hD⟩ := (CBaseT_base k F' hF').2.2.1 U hU
  have hUW : W.1.valuation U = W.1.valuation tW ^ (D W) := hD W tW htW
  have hram : W.1.valuation (algebraMap K F' t) = W.1.valuation tW := by
    have := (cv.hres W).2 t tW ht htW
    rwa [pow_one] at this
  have ht0 : t ≠ 0 := fun h => Voc_unif_ne_zero _ ht (by rw [h, map_zero])
  have hat0 : algebraMap K F' t ≠ 0 := (map_ne_zero _).2 ht0
  have hUp : U ^ (p ^ m) ≠ 0 := pow_ne_zero _ hU
  have hOeq : O.valuation (j.toRingHom (U ^ (p ^ m))) =
      O.valuation (j.toRingHom (algebraMap K F' t)) ^ (((p ^ m : ℕ) * i + n * a) * q) := by
    change O.valuation (j (U ^ (p ^ m))) = O.valuation (j (algebraMap K F' t)) ^ _
    rw [map_pow, hjU, AlgHom.commutes, ← pow_mul, mul_comm q, pow_mul, map_pow, map_pow, hm,
      zpow_mul, zpow_natCast]
  have hWeq := (UnramifiedCoverDivisors.val_eq_zpow_iff j.toRingHom W.1 O hO hUp hat0 _).2 hOeq
  rw [map_pow, hUW, hram, ← zpow_natCast, ← zpow_mul] at hWeq
  have h0 : 0 < W.1.valuation tW := zero_lt_iff.2 (Voc_unif_ne_zero W htW)
  have hz := (zpow_right_strictAnti₀ h0 htW.1).injective hWeq
  have hdvd : (n : ℤ) ∣ (D W - q * i) * (p ^ m : ℕ) :=
    ⟨q * a, by push_cast at hz ⊢; linear_combination hz⟩
  have hcop : IsCoprime (n : ℤ) ((p ^ m : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.2 (Nat.Coprime.pow_left m hpn).symm
  obtain ⟨a', ha'⟩ := hcop.dvd_of_dvd_mul_right hdvd
  exact ⟨a', by rw [hUW]; congr 1; linear_combination ha'⟩

end DescentToKummerCover
end G
end PadicSections
