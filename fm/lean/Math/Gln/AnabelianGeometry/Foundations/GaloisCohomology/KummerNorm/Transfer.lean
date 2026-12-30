import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerNorm.KummerCharacter

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE

section
variable {p : ℕ} {F : Type} [Field F] {K' : Type} [Field K'] {c : F}

theorem mul_inv_mul_mul_cancel_left {G : Type*} [Group G] (a g b : G) : a * (a⁻¹ * g * b) = g * b := by
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]

theorem kummerCharacter_transfer_prod (th : GK K' →* (MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c)) (hp : p.Prime)
    {j : Cl (RatFunc F) → Cl K'} (hj : ConstIso p j)
    (hc : ∀ g (x : MaximalSolvablePrimeToPExtension₂ p c), (x : Cl (RatFunc F)) ∈ kSet (K := RatFunc F) p → j (th g x) = g (j x))
    {n : ℕ} (hn : ¬ p ∣ n) {y : MaximalSolvablePrimeToPExtension₂ p c} (hy : (y : Cl (RatFunc F)) ^ n = ratFuncVariableInClosure)
    {m : ℕ} (t : Fin m → GK K') (σ : Equiv.Perm (Fin m)) {g : GK K'}
    (hg : g ∈ constantsFixingSubgroup (K := K') p) (ht : ∀ i, t i ∈ constantsFixingSubgroup (K := K') p) :
    ∏ i, actionRatioClosure th y ((t (σ i))⁻¹ * g * t i) = actionRatioClosure th y g ^ m := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hn (dvd_zero p)
  have key : ∀ i, actionRatioClosure th y (t (σ i)) * actionRatioClosure th y ((t (σ i))⁻¹ * g * t i) =
      actionRatioClosure th y g * actionRatioClosure th y (t i) := by
    intro i
    rw [← actionRatioClosure_mul th hp hj hc hn hy (ht (σ i)), ← actionRatioClosure_mul th hp hj hc hn hy hg,
      mul_inv_mul_mul_cancel_left]
  have h := Finset.prod_congr rfl (fun i (_ : i ∈ Finset.univ) => key i)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Equiv.prod_comp σ (fun i => actionRatioClosure th y (t i)), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, mul_comm (actionRatioClosure th y g ^ m)] at h
  exact mul_left_cancel₀
    (Finset.prod_ne_zero_iff.2 fun i _ => actionRatioClosure_ne th hn0 hy (t i)) h

theorem map_root_div_root_mem_kSet (hp : p.Prime) {n : ℕ} (hn : ¬ p ∣ n) {f w : Cl K'} (hw : w ^ n = f)
    (hf : f ≠ 0) {h : GK K'} (hhf : h f = f) : h w / w ∈ kSet (K := K') p := by
  refine rootOfUnity_mem_constants₃ hp hn ?_
  rw [div_pow, ← map_pow, hw, hhf, div_self hf]

theorem normDescent_psi (hp : p.Prime) {n : ℕ} (hn : ¬ p ∣ n) {f w : Cl K'} (hw : w ^ n = f)
    (hf : f ≠ 0) {m : ℕ} (t : Fin m → GK K') (σ : Equiv.Perm (Fin m)) (g : GK K')
    (ht : ∀ i, t i ∈ constantsFixingSubgroup (K := K') p) (hfix : ∀ i, ((t (σ i))⁻¹ * g * t i) f = f) :
    g (∏ i, t i w) = (∏ i, (((t (σ i))⁻¹ * g * t i) w / w)) * ∏ i, t i w := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    have hn0 : n ≠ 0 := by rintro rfl; exact hn (dvd_zero p)
    rw [zero_pow hn0] at hw
    exact hf hw.symm
  have key : ∀ i, g (t i w) = (((t (σ i))⁻¹ * g * t i) w / w) * t (σ i) w := by
    intro i
    have h1 : g (t i w) = t (σ i) (((t (σ i))⁻¹ * g * t i) w) := by
      rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, mul_inv_mul_mul_cancel_left]
    rw [h1]
    conv_lhs => rw [← div_mul_cancel₀ (((t (σ i))⁻¹ * g * t i) w) hw0]
    rw [map_mul, ht (σ i) _ (map_root_div_root_mem_kSet hp hn hw hf (hfix i))]
  rw [map_prod, Finset.prod_congr rfl (fun i _ => key i), Finset.prod_mul_distrib,
    Equiv.prod_comp σ (fun i => t i w)]

end

end KummerReductionSourceData
end G
end PadicSections
