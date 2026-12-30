import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerPullback.NonconstantReduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerPullback.FrobeniusTwist

noncomputable section

namespace PadicSections
namespace G
namespace KummerRootExtraction

open ConstantSetClosure ConstantIsoFrobenius

theorem ratio_mem {p : ℕ} [hp : Fact p.Prime] {K' : Type} [Field K']
    (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (g : HE.GK K')
    (hthc : ∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, th g x = x)
    {c : HE.Cl (RatFunc (ZMod p))} (hc : c ∈ HE.kSet (K := RatFunc (ZMod p)) p)
    {n : ℕ} (hn : 0 < n) (hpn : ¬ p ∣ n) {w : HE.Cl (RatFunc (ZMod p))} (hw : w ^ n = HE.ratFuncVariableInClosure - c) :
    th g w / w ∈ HE.kSet (K := RatFunc (ZMod p)) p := by
  by_cases h0 : w = 0
  · rw [h0, div_zero]; exact kSet_zero hp.out
  · refine kSet_root hp.out hn hpn ?_
    have hz : (th g) HE.ratFuncVariableInClosure = HE.ratFuncVariableInClosure := (th g).commutes _
    have hne : HE.ratFuncVariableInClosure - c ≠ 0 := by rw [← hw]; exact pow_ne_zero _ h0
    rw [div_pow, ← map_pow, hw, map_sub, hz, hthc c hc, div_self hne]

theorem expo {p : ℕ} {C D : Type} [Field C] [Field D] {j : HE.Cl C → HE.Cl D} (hj : HE.ConstIso p j)
    {y : HE.Cl C} (hy : y ∈ HE.kSet (K := C) p) (k m : ℕ) :
    j y ^ (p ^ k * m) = j (y ^ m) ^ (p ^ k) := by
  rw [constIso_map_pow₂ hj hy m, ← pow_mul, mul_comm]

theorem core {p : ℕ} [hp : Fact p.Prime] {K' : Type} [Field K'] [CharP (HE.Cl K') p]
    (th : HE.GK K' →* HE.GK (RatFunc (ZMod p)))
    (hker : ∀ g, (∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, th g c = c) ↔
      (∀ c ∈ HE.kSet (K := K') p, g c = c))
    (c : HE.Cl (RatFunc (ZMod p))) (hc : c ∈ HE.kSet (K := RatFunc (ZMod p)) p)
    (h : HasNonconstantKummerPowerMatchAt p th c) : ∃ j b, IsKummerMatchAt p th j b c := by
  obtain ⟨j', N, f, hj', hN, hf0, hfk, -, hrel⟩ := h
  obtain ⟨k, m, hpm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := N) (by omega) p hp.out.ne_one
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hN)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq f hm
  have hb0 : b ≠ 0 := by rintro rfl; exact hf0 (by rw [← hb, zero_pow hm.ne'])
  obtain ⟨hbij, hadd⟩ := frobeniusTwist_bijOn_kSet hp.out hj' k
  refine ⟨fun x => j' x ^ (p ^ k), b, hbij, hadd, ?_, ?_⟩
  · intro hbk; exact hfk (hb ▸ kSet_pow hbk m)
  intro g hg
  have hthc : ∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, th g x = x := (hker g).mpr hg.2
  refine ⟨?_, ?_⟩
  · obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (HE.ratFuncVariableInClosure - c) hm
    have h1 := hrel m hm hpm w hw b hb g hg
    rw [expo hj' (ratio_mem th g hthc hc hm hpm hw) k m, div_pow, ← map_pow, hw] at h1
    by_cases hz : HE.ratFuncVariableInClosure - c = 0
    · rw [hz, div_zero, constIso_map_zero hj' hp.out, zero_pow (pow_ne_zero _ hp.out.ne_zero)] at h1
      exact absurd h1.symm (div_ne_zero ((g.map_ne_zero_iff).mpr hb0) hb0)
    · have hz' : (th g) (HE.ratFuncVariableInClosure - c) = HE.ratFuncVariableInClosure - c := by
        have hz0 : (th g) HE.ratFuncVariableInClosure = HE.ratFuncVariableInClosure := (th g).commutes _
        rw [map_sub, hz0, hthc c hc]
      rw [hz', div_self hz, hj'.2.1, one_pow] at h1
      exact ((div_eq_one_iff_eq hb0).mp h1.symm)
  · intro n hn hpn w w' hw hw'
    obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq w hm
    have hnm : 0 < n * m := Nat.mul_pos hn hm
    have hpnm : ¬ p ∣ n * m := fun hd => (hp.out.dvd_mul.mp hd).elim hpn hpm
    have hv' : v ^ (n * m) = HE.ratFuncVariableInClosure - c := by rw [mul_comm, pow_mul, hv, hw]
    have hw'' : w' ^ (n * m) = f := by rw [pow_mul, hw', hb]
    have h1 := hrel (n * m) hnm hpnm v hv' w' hw'' g hg
    rw [expo hj' (ratio_mem th g hthc hc hnm hpnm hv') k m, div_pow, ← map_pow, hv] at h1
    exact h1

end KummerRootExtraction

theorem nonconstantKummerRootExtraction_holds : NonconstantKummerRootExtraction := by
  intro _ _ _ _ p l _ _ _ F K' _ _ _ _ _ _ th a hin _ c hc h
  have : CharP K' p := charP_of_injective_algebraMap (algebraMap F K').injective p
  have : CharP (HE.Cl K') p := charP_of_injective_algebraMap (algebraMap K' (HE.Cl K')).injective p
  exact KummerRootExtraction.core th hin.ker c hc h

theorem kummerMatchAtEachConstant_of_nonconstant₂ (h1 : NonconstantKummerPowerMatch) : KummerMatchAtEachConstant :=
  kummerMatchAtEachConstant_of_nonconstant h1 nonconstantKummerRootExtraction_holds

end G
end PadicSections
