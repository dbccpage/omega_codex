import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.WeilReciprocity.ValueRatio

noncomputable section

namespace PadicSections
namespace G
namespace FiniteFieldIdentityProof

open HE LineArithmeticStep ChebotarevFiniteFieldSplit FrobeniusOrbitProductShift FrobeniusPowerPeriod NormPowerSymbol FrobeniusFixedUnit OrbitPolynomialValues Polynomial

theorem finiteFieldSymbolIdentity_holds : ChebotarevFiniteFieldSplit.FiniteFieldSymbolIdentity := by
  intro p l _ hl hpl f hf b hb s hs w₀ w₁ h0 h1 a a' d d' ha ha' hsd hsd' hld' hmod hav hav' hne hc
  have : CharP (RatFuncZModClosure p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (RatFuncZModClosure p)).injective p
  obtain ⟨k, hk, hkv⟩ := hc
  have hL : 0 < l ^ b := pow_pos hl.pos b
  have hq : 1 ≤ p ^ f := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hqs : 1 ≤ (p ^ f) ^ s := Nat.one_le_pow _ _ hq
  have hLs : l ^ b ∣ (p ^ f) ^ s - 1 :=
    hb.trans (by simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (p ^ f) 1 s)
  apply hne
  rw [Ph_pow_div_eq_prod_fz_pow_div p f s d (l ^ b) hL hb w₀ w₁ a h0 h1 ha.2.1,
    Ph_pow_div_eq_prod_fz_pow_div p f s d' (l ^ b) hL hb w₀ w₁ a' h0 h1 ha'.2.1]
  have hr := hv_ratio_eq_eval_pow_div p (gq (p ^ f) d a) (gq (p ^ f) d' a') w₀ w₁
  rw [frobeniusOrbitPolynomial_natDegree, frobeniusOrbitPolynomial_natDegree, ← u_eq, ← u_eq] at hr
  rw [hr] at hkv
  have hcop : Nat.Coprime (d' * k) (l ^ b) :=
    Nat.Coprime.pow_right b (Nat.Coprime.mul_left ((Nat.Prime.coprime_iff_not_dvd hl).mpr hld').symm hk)
  exact final_ne _ _ _ (l ^ b) d d' k hL
    (root_of_fixed _ _ _ hqs hLs (u_ne_zero _ _ _ _ _ hav) (u_fixed p f s d w₀ w₁ a h0 h1 ha.2.1))
    (root_of_fixed _ _ _ hqs hLs (u_ne_zero _ _ _ _ _ hav') (u_fixed p f s d' w₀ w₁ a' h0 h1 ha'.2.1))
    hmod hcop hkv

end FiniteFieldIdentityProof
end G
end PadicSections
