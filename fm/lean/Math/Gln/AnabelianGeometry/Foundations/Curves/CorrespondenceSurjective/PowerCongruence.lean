import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceSurjective.RationalFunctions

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusCongruenceAtPlace

open HE ConstantsValuationRigidity Polynomial IntegralRationalFunctionResidue

variable {p : ℕ} [hp : Fact p.Prime]

theorem pow_close (W : ValuationSubring (RatFuncZModClosure p)) {c : RatFuncZModClosure p}
    (hc : c ∈ kSet (K := RatFunc (ZMod p)) p) {n : ℕ} (hcn : c ^ (p ^ n) = c)
    (hW : W.valuation (cX p - c) < 1) (a : RatFunc (ZMod p))
    (ha : algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p) a ∈ W) :
    W.valuation ((algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p) a) ^ (p ^ n) -
      algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p) a) < 1 := by
  classical
  let ιW : (ZMod p)[X] →+* W := (iota p).codRestrict W (iota_mem W hc hW)
  let res := IsLocalRing.residue W
  have hcW : c ∈ W := cs_mem W (p := p) hc
  have hp0 : ((p : ℕ) : IsLocalRing.ResidueField W) = 0 := by
    rw [← map_natCast res]
    have : ((p : ℕ) : W) = 0 := Subtype.ext (by simp)
    rw [this, map_zero]
  haveI : CharP (IsLocalRing.ResidueField W) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hp0
  let R1 : (ZMod p)[X] →+* IsLocalRing.ResidueField W := res.comp ιW
  have key : ∀ w : W, res w = 0 ↔ W.valuation w < 1 := fun w => by
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  have hXc : R1 X = res ⟨c, hcW⟩ := by
    have : res (ιW X) - res ⟨c, hcW⟩ = 0 := by
      rw [← map_sub, key]
      show W.valuation (iota p X - c) < 1
      rw [iota_X]
      exact hW
    exact sub_eq_zero.mp this
  have hcres : res ⟨c, hcW⟩ ^ (p ^ n) = res ⟨c, hcW⟩ := by
    rw [← map_pow]
    congr 1
    exact Subtype.ext (by simpa using hcn)
  have hR : (iterateFrobenius (IsLocalRing.ResidueField W) p n).comp R1 = R1 := by
    apply Polynomial.ringHom_ext
    · intro b
      have : ((iterateFrobenius (IsLocalRing.ResidueField W) p n).comp R1).comp C = R1.comp C :=
        Subsingleton.elim _ _
      exact RingHom.congr_fun this b
    · rw [RingHom.comp_apply, iterateFrobenius_def, hXc, hcres]
  have hpow : ∀ f, R1 f ^ (p ^ n) = R1 f := fun f => by
    have := RingHom.congr_fun hR f
    rw [RingHom.comp_apply, iterateFrobenius_def] at this
    exact this
  have hd : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) a.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero a)
  have hden : a * algebraMap (ZMod p)[X] (RatFunc (ZMod p)) a.denom =
      algebraMap (ZMod p)[X] (RatFunc (ZMod p)) a.num := by
    rw [← eq_div_iff hd]
    exact (RatFunc.num_div_denom a).symm
  have hW' : (⟨_, ha⟩ : W) * ιW a.denom = ιW a.num := by
    apply Subtype.ext
    show algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p) a * iota p a.denom = iota p a.num
    simp only [iota, RingHom.comp_apply]
    rw [← map_mul, hden]
  obtain ⟨α, β, hαβ⟩ := RatFunc.isCoprime_num_denom a
  have h1 : R1 α * R1 a.num + R1 β * R1 a.denom = 1 := by
    rw [← map_mul, ← map_mul, ← map_add, hαβ, map_one]
  have hr : res ⟨_, ha⟩ * R1 a.denom = R1 a.num := by
    show res ⟨_, ha⟩ * res (ιW a.denom) = res (ιW a.num)
    rw [← map_mul, hW']
  have hd0 : R1 a.denom ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hr
    rw [← hr, h0] at h1
    simp at h1
  have hval : res ⟨_, ha⟩ = R1 a.num / R1 a.denom := by
    rw [eq_div_iff hd0, hr]
  have hz : res ((⟨_, ha⟩ : W) ^ (p ^ n) - ⟨_, ha⟩) = 0 := by
    rw [map_sub, map_pow, hval, div_pow, hpow, hpow, sub_self]
  exact (key _).mp hz

end FrobeniusCongruenceAtPlace
end G
end PadicSections

end
