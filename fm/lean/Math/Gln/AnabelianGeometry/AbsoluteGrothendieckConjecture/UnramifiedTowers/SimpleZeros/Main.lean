import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.FreeQuotientStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.SimpleZeros.DifferenceQuotients

namespace AbsoluteGrothendieck.UnramifiedTowerOpen.SimpleZeroDifferenceQuotients
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Filter Topology Polynomial
noncomputable section

theorem unique_zero_near_simple_zero : AbsoluteGrothendieck.UnramifiedTowerOpen.UniqueZeroNearSimpleZero := by
  intro k _ _ _ M _ _ _ _ _ Ω _ _ n g c c0 φ φ' φ0 𝒰 hev hl hc hne
  set x : M := algebraMap (RatFunc k) M RatFunc.X with hx
  have hk : ∀ s : k, hasDifferenceQuotients 𝒰 φ φ' φ0 x 0 (algebraMap k M s) (dx k M (algebraMap k M s)) 0 := fun s => by
    rw [Derivation.map_algebraMap]
    exact hasDifferenceQuotients_of_eventually_eq (hev.mono fun N hN => (hN.1 s).1.trans (hN.1 s).2.symm)
  let S : Subfield M :=
    { carrier := {b | hasDifferenceQuotients 𝒰 φ φ' φ0 x 0 b (dx k M b) 0}
      mul_mem' := fun {a b} ha hb => by
        have := hasDifferenceQuotients_mul hl ha hb
        simpa [Derivation.leibniz] using this
      one_mem' := by simpa using hk 1
      add_mem' := fun {a b} ha hb => by simpa using hasDifferenceQuotients_add ha hb
      zero_mem' := by simpa using hk 0
      neg_mem' := fun {a} ha => by simpa using hasDifferenceQuotients_mul hl (hk (-1)) ha
      inv_mem' := fun a ha => by
        by_cases h0 : a = 0
        · simpa [h0] using hk 0
        refine hasDifferenceQuotients_of_separable (K := M) (dx k M) hl (C a * X - C 1) (fun m => ?_) (by simp [h0]) (by simpa using h0)
        rcases m with _ | _ | m
        · simpa using hk (-1)
        · simpa [coeff_one] using ha
        · simpa [coeff_one, coeff_X] using hk 0 }
  have hr : ∀ r, algebraMap (RatFunc k) M r ∈ S := W82.Ff.ratFunc_map_mem_subfield _ S
    (by
      change hasDifferenceQuotients 𝒰 φ φ' φ0 x 0 x (dx k M x) 0
      rw [hx, CrossedProductTowers.DE.dx_algebraMap_X_eq_one]
      exact hasDifferenceQuotients_fst)
    fun s => by rw [← IsScalarTower.algebraMap_apply]; exact hk s
  have hall : ∀ a : M, hasDifferenceQuotients 𝒰 φ φ' φ0 x 0 a (dx k M a) 0 := fun a =>
    hasDifferenceQuotients_of_separable (dx k M) hl (minpoly (RatFunc k) a) (fun m => hr _) (minpoly.aeval _ a)
      ((Algebra.IsSeparable.isSeparable (RatFunc k) a).aeval_derivative_ne_zero (minpoly.aeval _ a))
  choose Q Q' h1 h2 h3 using hall
  simp only [map_zero, sub_self, mul_zero, add_zero] at h3
  have hQ : Tendsto (fun N => ∑ j, c N j * Q (g j) N) 𝒰 (𝓝 (∑ j, c0 j * φ0 (dx k M (g j)))) :=
    tendsto_finsetSum _ fun j _ => (hc j).mul (h1 _)
  let b := Module.finBasis (RatFunc k) M
  filter_upwards [hev, hQ.eventually_ne hne, eventually_all.2 fun j => h3 (g j), eventually_all.2 fun i => h3 (b i)]
    with N a1 a2 a3 a4
  have e : φ N x - φ' N x = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left a2
    rw [Finset.sum_mul, ← sub_self (0 : Ω)]
    nth_rewrite 1 [← a1.2.1]
    rw [← a1.2.2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_assoc, ← a3 j, mul_sub]
  have hR : ∀ r, algebraMap (RatFunc k) M r ∈ RingHom.eqLocusField (φ N) (φ' N) := W82.Ff.ratFunc_map_mem_subfield _ _
    (sub_eq_zero.1 e) fun s => by
      rw [← IsScalarTower.algebraMap_apply]
      exact (a1.1 s).1.trans (a1.1 s).2.symm
  refine RingHom.ext fun a => ?_
  rw [← b.sum_repr a, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have a5 := a4 i
  rw [e, mul_zero, sub_eq_zero] at a5
  rw [Algebra.smul_def, map_mul, map_mul, a5]
  exact congrArg (· * _) (hR _)

end
end AbsoluteGrothendieck.UnramifiedTowerOpen.SimpleZeroDifferenceQuotients
