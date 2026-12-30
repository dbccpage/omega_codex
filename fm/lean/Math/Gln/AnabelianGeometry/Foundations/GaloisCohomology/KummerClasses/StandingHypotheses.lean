import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerClasses.CoordinateRoots

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE

structure KummerClassSetting (p : ℕ) {F : Type} [Field F] (c : F) (ka K' : Type) [Field ka] [Field K']
    [Algebra ka K'] (th : GK K' →* (MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c)) (j : Cl (RatFunc F) → Cl K')
    (S : Set (ValuationSubring K')) : Prop where
  hp : p.Prime
  hj : ConstIso p j
  hj3 : ∀ g (x : MaximalSolvablePrimeToPExtension₂ p c), (x : Cl (RatFunc F)) ∈ kSet (K := RatFunc F) p → j (th g x) = g (j x)
  hth : Continuous th
  hK : B.IsFunField ka K'
  hS : S.Finite
  trivialOnInertia₃ : ∀ w : ValuationSubring (Cl K'), w ≠ ⊤ → below w ∉ S → ∀ g, InertAt g w → th g = 1

variable {p : ℕ} {F : Type} [Field F] {c : F} {ka K' : Type} [Field ka] [Field K'] [Algebra ka K']
  {th : GK K' →* (MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c)} {j : Cl (RatFunc F) → Cl K'}
  {S : Set (ValuationSubring K')}

theorem root_ne_zero_of_pow_eq_algebraMap {N : ℕ} (hN : 1 ≤ N) {y : MaximalSolvablePrimeToPExtension₂ p c} {r : RatFunc F}
    (hy : y ^ N = algebraMap (RatFunc F) (MaximalSolvablePrimeToPExtension₂ p c) r) (hr : r ≠ 0) : y ≠ 0 := by
  rintro rfl
  rw [zero_pow (by omega)] at hy
  exact hr ((map_eq_zero_iff _ (algebraMap (RatFunc F) (MaximalSolvablePrimeToPExtension₂ p c)).injective).1 hy.symm)

theorem exists_kummer_rep_actionRatioCocycle (hK : KummerCocycleUnramifiedOff) [Finite ka] [CharP K' p] (X : KummerClassSetting p c ka K' th j S)
    {N : ℕ} (hN : 1 ≤ N) (hpN : ¬ p ∣ N) {y : MaximalSolvablePrimeToPExtension₂ p c} {r : RatFunc F}
    (hy : y ^ N = algebraMap (RatFunc F) (MaximalSolvablePrimeToPExtension₂ p c) r) (hr : r ≠ 0) :
    ∃ (b : K') (β : Cl K'), b ≠ 0 ∧ β ^ N = algebraMap K' (Cl K') b ∧
      (∀ g, actionRatioCocycle th j y g = g β / β) ∧
      ∀ v ∈ PlacesOverSubfield (K := K') ka, v ∉ S → ∃ t : K', t ≠ 0 ∧ v.valuation b = v.valuation t ^ N := by
  have hy0 := root_ne_zero_of_pow_eq_algebraMap hN hy hr
  exact hK p X.hp ka K' X.hK S X.hS N hN hpN (actionRatioCocycle th j y)
    (actionRatioCocycle_pow_eq_one X.hp hN hpN X.hj hy hr) (actionRatioCocycle_mul X.hp hN hpN X.hj X.hj3 hy hr)
    (exists_isOpen_actionRatioCocycle_eq_one X.hth X.hj hN hy hr)
    (fun w hw hb g hg => actionRatioCocycle_eq_one_of_fixed X.hj hy0 (by rw [X.trivialOnInertia₃ w hw hb g hg, AlgEquiv.one_apply]))

theorem exists_root_eq_actionRatioCocycle (X : KummerClassSetting p c ka K' th j S) {N : ℕ} (hN : 1 ≤ N) (hpN : ¬ p ∣ N)
    {y0 y : MaximalSolvablePrimeToPExtension₂ p c} {r : RatFunc F} (hy0 : y0 ^ N = algebraMap (RatFunc F) (MaximalSolvablePrimeToPExtension₂ p c) r)
    (hy : y ^ N = algebraMap (RatFunc F) (MaximalSolvablePrimeToPExtension₂ p c) r) (hr : r ≠ 0) {b : K'} {β0 : Cl K'}
    (hβ : β0 ^ N = algebraMap K' (Cl K') b) (hc : ∀ g, actionRatioCocycle th j y0 g = g β0 / β0) :
    ∃ β : Cl K', β ^ N = algebraMap K' (Cl K') b ∧ ∀ g, actionRatioCocycle th j y g = g β / β := by
  have hne := root_ne_zero_of_pow_eq_algebraMap hN hy0 hr
  have hr' : algebraMap (RatFunc F) (MaximalSolvablePrimeToPExtension₂ p c) r ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (algebraMap (RatFunc F) (MaximalSolvablePrimeToPExtension₂ p c)).injective]; exact hr
  set ζ := y / y0 with hζ
  have hz : ζ ^ N = 1 := by rw [hζ, div_pow, hy, hy0, div_self hr']
  have hyz : y = ζ * y0 := by rw [hζ, div_mul_cancel₀ _ hne]
  set J := j (ζ : Cl (RatFunc F)) with hJ
  have hJN : J ^ N = 1 := by
    rw [hJ, ← constIso_map_pow_of_pow_mem X.hj (coe_pow_mem_constants_of_pow_eq_one X.hp hN hpN hz), ← SubmonoidClass.coe_pow, hz]
    exact X.hj.2.1
  refine ⟨J * β0, by rw [mul_pow, hJN, one_mul, hβ], fun g => ?_⟩
  rw [hyz, cocycleTwist_twist X.hp hN hpN X.hj X.hj3 hy0 hr hz g, hc g, map_mul, mul_div_mul_comm]

end KummerReductionSourceData
end G
end PadicSections
