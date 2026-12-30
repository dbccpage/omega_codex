import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MobiusKummerClass.Statements
import Gln.AnabelianGeometry.Foundations.FieldTheory.LinearFactorRoots.RootMembership
import Gln.AnabelianGeometry.Foundations.FieldTheory.LinearFactorRoots.SeparableElementMoved
import Gln.AnabelianGeometry.Foundations.FieldTheory.LinearFactorRoots.LargePrimeDegree
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerPullback.FrobeniusTwist
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceLevels.FrobeniusConjugation

noncomputable section

open Polynomial

namespace PadicSections
namespace G

theorem kummer_match_nonconstant_holds : PadicSections.G.KummerMatchFunctionNonconstant := by
  classical
  intro p _ K' _ th hOpen c hc j' N f hj hN hcomp hfk
  haveI := LinearFactorNoRoot.charP_cl p
  have hp : p.Prime := Fact.out
  have ht := transcendental_X_of_subset_kSet p (LinearFactorNoRoot.kF p) (fun x hx => hx)
  have hzc0 : HE.ratFuncVariableInClosure (F := ZMod p) - c ≠ 0 := by
    intro h
    apply ht
    rw [show HE.ratFuncVariableInClosure (F := ZMod p) = algebraMap (LinearFactorNoRoot.kF p) _ ⟨c, hc⟩ from sub_eq_zero.1 h]
    exact isAlgebraic_algebraMap _
  have hckz : c ∈ HE.kz (F := ZMod p) p := TameExtensionRoots.constantSet_le_constantExtension p hc
  have hzckz : HE.ratFuncVariableInClosure (F := ZMod p) - c ∈ HE.kz (F := ZMod p) p :=
    (HE.kz (F := ZMod p) p).sub_mem (TameExtensionRoots.chosenElement_mem₂ p) hckz
  have hbar1 : (1 : HE.GK K') ∈ HE.barPart (K := K') p ⊤ := ⟨Subgroup.mem_top _, fun _ _ => rfl⟩
  by_cases hf0 : f = 0
  · have h := hcomp 1 one_pos hp.not_dvd_one (HE.ratFuncVariableInClosure - c) (pow_one _) f (pow_one f) 1 hbar1
    rw [map_one, AlgEquiv.one_apply, div_self hzc0, hj.2.1, one_pow, hf0, div_zero] at h
    exact one_ne_zero h
  obtain ⟨m, hm, hfm⟩ := hfk
  let T : Finset (HE.Cl (RatFunc (ZMod p))) := {HE.ratFuncVariableInClosure - c, (HE.ratFuncVariableInClosure - c)⁻¹}
  have hT : ∀ t ∈ T, t ≠ 0 ∧ t ∈ HE.kz (F := ZMod p) p := by
    intro t ht'
    rcases Finset.mem_insert.1 ht' with rfl | ht'
    · exact ⟨hzc0, hzckz⟩
    · rw [Finset.mem_singleton.1 ht']
      exact ⟨inv_ne_zero hzc0, (HE.kz (F := ZMod p) p).inv_mem hzckz⟩
  obtain ⟨⟨L, -, hIsLocallyFiniteVector, hLs⟩, -⟩ := hOpen T hT
  obtain ⟨q, hqge, hq⟩ := Nat.exists_infinite_primes
    (Module.finrank (RatFunc (ZMod p)) L + N + p + 1)
  have hpq : ¬ p ∣ q := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq hp hq).1 h
    omega
  have hcpq : Nat.Coprime p q := (Nat.Prime.coprime_iff_not_dvd hp).2 hpq
  have hqN : Nat.Coprime q N := (Nat.Prime.coprime_iff_not_dvd hq).2 fun h =>
    absurd (Nat.le_of_dvd (by omega) h) (by omega)
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (HE.ratFuncVariableInClosure (F := ZMod p) - c) hq.pos
  have hP : ∀ v : ValuationSubring (HE.Cl (RatFunc (ZMod p))),
      (∀ t ∈ (T : Set (HE.Cl (RatFunc (ZMod p)))), ¬ v.valuation t < 1) →
      v.valuation (HE.ratFuncVariableInClosure (F := ZMod p) - c) = 1 := by
    intro v hv
    have h1 := hv (HE.ratFuncVariableInClosure - c) (by simp [T])
    have h2 := hv (HE.ratFuncVariableInClosure - c)⁻¹ (by simp [T])
    rw [map_inv₀] at h2
    have hne : v.valuation (HE.ratFuncVariableInClosure (F := ZMod p) - c) ≠ 0 := by
      rw [Ne, Valuation.zero_iff]; exact hzc0
    refine le_antisymm ?_ (not_lt.1 h1)
    by_contra hlt
    exact h2 (inv_lt_one_of_one_lt₀ (not_le.1 hlt))
  have hwM : w ∈ MaximalSolvablePrimeToPExtension (F := ZMod p) p (T : Set _) :=
    InertiaFixesKummerRoot.root_mem_gen p _ _ hzc0 hzckz hP q hq.pos hpq w hw
  have hcM : c ∈ MaximalSolvablePrimeToPExtension (F := ZMod p) p (T : Set _) := by
    by_cases hc0 : c = 0
    · rw [hc0]; exact zero_mem _
    refine InertiaFixesKummerRoot.root_mem_gen p _ c hc0 hckz (fun v _ => ?_) 1 one_pos hp.not_dvd_one c
      (pow_one c)
    have h1 : c ∈ v := FrobeniusOnConstants.mem_valuationSubring_of_mem_kSet p v hc
    have h2 : c⁻¹ ∈ v := FrobeniusOnConstants.mem_valuationSubring_of_mem_kSet p v (FrobeniusOnConstants.inv_mem_kSet p hc)
    have a1 := (v.valuation_le_one_iff c).2 h1
    have a2 := (v.valuation_le_one_iff c⁻¹).2 h2
    rw [map_inv₀] at a2
    have hne : v.valuation c ≠ 0 := by rw [Ne, Valuation.zero_iff]; exact hc0
    refine le_antisymm a1 ?_
    by_contra hlt
    exact absurd a2 (not_le.2 (one_lt_inv_iff₀.2 ⟨zero_lt_iff.2 hne, not_le.1 hlt⟩))
  have hfix : ∀ s : HE.GK (RatFunc (ZMod p)), (∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, s x = x) →
      (∀ x ∈ L, s x = x) → s w = w := by
    intro s hsk hsL
    obtain ⟨g, hg, hgs⟩ := hLs s hsk hsL
    obtain ⟨w', hw'⟩ := IsAlgClosed.exists_pow_nat_eq f hq.pos
    have hf1 : f ^ (p ^ m - 1) = 1 := by
      have hpm : p ^ m ≠ 0 := pow_ne_zero _ hp.ne_zero
      have := pow_sub_one_mul hpm f
      rw [hfm] at this
      exact mul_right_cancel₀ hf0 (this.trans (one_mul _).symm)
    have hw'1 : w' ^ (q * (p ^ m - 1)) = 1 := by rw [pow_mul, hw', hf1]
    have hpm1 : 0 < p ^ m - 1 := by
      have : 1 < p ^ m := Nat.one_lt_pow (by omega) hp.one_lt
      omega
    have hcop2 : Nat.Coprime p (p ^ m - 1) := by
      refine (Nat.Prime.coprime_iff_not_dvd hp).2 fun h => ?_
      have h2 : p ∣ p ^ m := dvd_pow_self p (by omega)
      have h3 := Nat.dvd_sub h2 h
      have : p ^ m - (p ^ m - 1) = 1 := by omega
      rw [this] at h3
      exact hp.not_dvd_one h3
    have hw'k : w' ∈ HE.kSet (K := K') p :=
      TameExtensionRoots.mem_kSet_of_pow_eq_one₃ p _ (Nat.mul_pos hq.pos hpm1) (Nat.Coprime.mul_right hcpq hcop2) w' hw'1
    have hw'0 : w' ≠ 0 := by rintro rfl; rw [zero_pow hq.ne_zero] at hw'; exact hf0 hw'.symm
    have h := hcomp q hq.pos hpq w hw w' hw' g hg
    rw [hg.2 w' hw'k, div_self hw'0, hgs w hwM] at h
    have hw0 : w ≠ 0 := by rintro rfl; rw [zero_pow hq.ne_zero] at hw; exact hzc0 hw.symm
    have hsz : s (HE.ratFuncVariableInClosure (F := ZMod p)) = HE.ratFuncVariableInClosure := s.commutes _
    have hsq : (s w / w) ^ q = 1 := by
      rw [div_pow, ← map_pow, hw, map_sub, hsz, hsk c hc, div_self hzc0]
    have hζk : s w / w ∈ HE.kSet (K := RatFunc (ZMod p)) p :=
      TameExtensionRoots.mem_kSet_of_pow_eq_one₃ p q hq.pos hcpq _ hsq
    have hN1 : (s w / w) ^ N = 1 := by
      have e1 : j' ((s w / w) ^ N) = j' 1 := by
        rw [ConstantIsoFrobenius.constIso_map_pow₂ hj hζk, h, hj.2.1]
      exact hj.1.injOn (ConstantSetClosure.kSet_pow hζk N) (ConstantSetClosure.kSet_one) e1
    have h1 : (s w / w) ^ Nat.gcd q N = 1 := pow_gcd_eq_one.2 ⟨hsq, hN1⟩
    rw [Nat.Coprime.gcd_eq_one hqN, pow_one] at h1
    exact (div_eq_one_iff_eq hw0).1 h1
  let A := IntermediateField.adjoin (HE.kz (F := ZMod p) p) (L : Set (HE.Cl (RatFunc (ZMod p))))
  let E := A.restrictScalars (RatFunc (ZMod p))
  have hkE : ∀ x ∈ HE.kz (F := ZMod p) p, x ∈ E := fun x hx =>
    (IntermediateField.mem_restrictScalars _).2 (IntermediateField.algebraMap_mem A ⟨x, hx⟩)
  have hLE : ∀ x ∈ L, x ∈ E := fun x hx =>
    (IntermediateField.mem_restrictScalars _).2 (IntermediateField.subset_adjoin _ _ hx)
  have hwE : w ∉ E := fun h => KummerRootNotMem.not_mem p L q hq (by omega) hc w hw
    ((IntermediateField.mem_restrictScalars _).1 h)
  let aE : E := ⟨HE.ratFuncVariableInClosure - c, hkE _ hzckz⟩
  have hqE : (q : E) ≠ 0 := by
    intro h
    have : (q : HE.Cl (RatFunc (ZMod p))) = 0 := by
      have := congrArg (algebraMap E (HE.Cl (RatFunc (ZMod p)))) h; simpa using this
    exact hpq ((CharP.cast_eq_zero_iff _ p q).1 this)
  have haE : aE ≠ 0 := fun h => hzc0 (congrArg Subtype.val h)
  have hsepP : (X ^ q - C aE).Separable := separable_X_pow_sub_C aE hqE haE
  have hrootE : aeval w (X ^ q - C aE) = 0 := by simp [aE, hw]
  have hsep : (minpoly E w).Separable := hsepP.of_dvd (minpoly.dvd E w hrootE)
  obtain ⟨σ, hσE, hσw⟩ := SeparableElementMoved.move (RatFunc (ZMod p)) _ E w hsep hwE
  exact hσw (hfix σ (fun x hx => hσE x (hkE x (TameExtensionRoots.constantSet_le_constantExtension p hx)))
    (fun x hx => hσE x (hLE x hx)))

end G
end PadicSections
