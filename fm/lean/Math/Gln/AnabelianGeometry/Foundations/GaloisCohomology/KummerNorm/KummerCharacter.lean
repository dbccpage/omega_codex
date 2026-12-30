import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerNorm.FixedElements
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerNorm.CosetRepresentatives

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE

section
variable {p : ℕ} {F : Type} [Field F] {K' : Type} [Field K'] {c : F}

def actionRatioClosure (th : GK K' →* (MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c)) (y : MaximalSolvablePrimeToPExtension₂ p c) (g : GK K') :
    Cl (RatFunc F) :=
  ((th g y : MaximalSolvablePrimeToPExtension₂ p c) : Cl (RatFunc F)) / (y : Cl (RatFunc F))

theorem ratioCharacter_fix (th : GK K' →* (MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c)) {j : Cl (RatFunc F) → Cl K'}
    (hj : ConstIso p j)
    (hc : ∀ g (x : MaximalSolvablePrimeToPExtension₂ p c), (x : Cl (RatFunc F)) ∈ kSet (K := RatFunc F) p → j (th g x) = g (j x))
    {a : GK K'} (ha : a ∈ constantsFixingSubgroup (K := K') p) {x : MaximalSolvablePrimeToPExtension₂ p c}
    (hx : (x : Cl (RatFunc F)) ∈ kSet (K := RatFunc F) p) : th a x = x := by
  obtain ⟨k, hk, hxk⟩ := hx
  have hxk' : x ^ (p ^ k) = x := Subtype.ext (by simpa using hxk)
  have h1 : ((th a x : MaximalSolvablePrimeToPExtension₂ p c) : Cl (RatFunc F)) ∈ kSet (K := RatFunc F) p := by
    refine ⟨k, hk, ?_⟩
    rw [← IntermediateField.coe_pow, ← map_pow, hxk']
  have h2 : j (th a x) = j x := by
    rw [hc a x ⟨k, hk, hxk⟩]
    exact ha _ (hj.1.mapsTo ⟨k, hk, hxk⟩)
  exact Subtype.ext (hj.1.injOn h1 ⟨k, hk, hxk⟩ h2)

theorem zz_ne_zero₂ : (ratFuncVariableInClosure : Cl (RatFunc F)) ≠ 0 := by
  unfold ratFuncVariableInClosure
  rw [map_ne_zero_iff _ (algebraMap (RatFunc F) (Cl (RatFunc F))).injective]
  exact RatFunc.X_ne_zero

theorem kummerRoot_ne_zero {n : ℕ} (hn : n ≠ 0) {y : MaximalSolvablePrimeToPExtension₂ p c} (hy : (y : Cl (RatFunc F)) ^ n = ratFuncVariableInClosure) :
    (y : Cl (RatFunc F)) ≠ 0 := by
  intro h
  rw [h, zero_pow hn] at hy
  exact zz_ne_zero₂ hy.symm

theorem galoisAction_kummerRoot_pow (th : GK K' →* (MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c)) {n : ℕ} {y : MaximalSolvablePrimeToPExtension₂ p c}
    (hy : (y : Cl (RatFunc F)) ^ n = ratFuncVariableInClosure) (g : GK K') :
    ((th g y : MaximalSolvablePrimeToPExtension₂ p c) : Cl (RatFunc F)) ^ n = ratFuncVariableInClosure := by
  have hyn : y ^ n = algebraMap (RatFunc F) (MaximalSolvablePrimeToPExtension₂ p c) RatFunc.X :=
    Subtype.ext (by rw [IntermediateField.coe_pow, hy]; rfl)
  rw [← IntermediateField.coe_pow, ← map_pow, hyn, AlgEquiv.commutes]
  rfl

theorem actionRatioClosure_pow (th : GK K' →* (MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c)) {n : ℕ} (hn : n ≠ 0)
    {y : MaximalSolvablePrimeToPExtension₂ p c} (hy : (y : Cl (RatFunc F)) ^ n = ratFuncVariableInClosure) (g : GK K') :
    actionRatioClosure th y g ^ n = 1 := by
  unfold actionRatioClosure
  rw [div_pow, galoisAction_kummerRoot_pow th hy g, hy, div_self zz_ne_zero₂]

theorem actionRatioClosure_mem (th : GK K' →* (MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c)) (hp : p.Prime) {n : ℕ}
    (hn : ¬ p ∣ n) {y : MaximalSolvablePrimeToPExtension₂ p c} (hy : (y : Cl (RatFunc F)) ^ n = ratFuncVariableInClosure) (g : GK K') :
    actionRatioClosure th y g ∈ kSet (K := RatFunc F) p :=
  rootOfUnity_mem_constants₃ hp hn (actionRatioClosure_pow th (by rintro rfl; exact hn (dvd_zero p)) hy g)

theorem actionRatioClosure_ne (th : GK K' →* (MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c)) {n : ℕ} (hn : n ≠ 0)
    {y : MaximalSolvablePrimeToPExtension₂ p c} (hy : (y : Cl (RatFunc F)) ^ n = ratFuncVariableInClosure) (g : GK K') :
    actionRatioClosure th y g ≠ 0 := by
  intro h
  have := actionRatioClosure_pow th hn hy g
  rw [h, zero_pow hn] at this
  exact zero_ne_one this

theorem actionRatioClosure_mul (th : GK K' →* (MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c)) (hp : p.Prime)
    {j : Cl (RatFunc F) → Cl K'} (hj : ConstIso p j)
    (hc : ∀ g (x : MaximalSolvablePrimeToPExtension₂ p c), (x : Cl (RatFunc F)) ∈ kSet (K := RatFunc F) p → j (th g x) = g (j x))
    {n : ℕ} (hn : ¬ p ∣ n) {y : MaximalSolvablePrimeToPExtension₂ p c} (hy : (y : Cl (RatFunc F)) ^ n = ratFuncVariableInClosure)
    {a : GK K'} (ha : a ∈ constantsFixingSubgroup (K := K') p) (b : GK K') :
    actionRatioClosure th y (a * b) = actionRatioClosure th y a * actionRatioClosure th y b := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hn (dvd_zero p)
  have hy0 : y ≠ 0 := fun h => kummerRoot_ne_zero hn0 hy (by rw [h]; rfl)
  set u : MaximalSolvablePrimeToPExtension₂ p c := th b y / y
  have hu : (u : Cl (RatFunc F)) = actionRatioClosure th y b := by
    simp [u, actionRatioClosure]
  have hfix : th a u = u := ratioCharacter_fix th hj hc ha (hu ▸ actionRatioClosure_mem th hp hn hy b)
  have hb : th b y = u * y := by simp [u, div_mul_cancel₀ _ hy0]
  unfold actionRatioClosure
  rw [map_mul, AlgEquiv.mul_apply, hb, map_mul, hfix, IntermediateField.coe_mul,
    IntermediateField.coe_mul]
  have hy0' := kummerRoot_ne_zero hn0 hy
  field_simp

end

end KummerReductionSourceData
end G
end PadicSections
