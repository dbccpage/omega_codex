import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTate.FunctionSpace
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.RankOne.RankThreeLemmas

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenSplittingMarkedGroup

noncomputable section

variable {p : ℕ} [Fact p.Prime] {h : ℕ}

def ht_C (l : Fin h → ℂ_[p]) : padicRationalSpace p h →+ ℂ_[p] where
  toFun a := ∑ k, l k * algebraMap ℚ_[p] ℂ_[p] (a k)
  map_zero' := by simp
  map_add' a b := by simp [mul_add, Finset.sum_add_distrib]

theorem ht_C_apply (l : Fin h → ℂ_[p]) (a : padicRationalSpace p h) :
    ht_C l a = ∑ k, l k * algebraMap ℚ_[p] ℂ_[p] (a k) := rfl

theorem ht_C_smul (l : Fin h → ℂ_[p]) (q : ℚ_[p]) (a : padicRationalSpace p h) :
    ht_C l (q • a) = algebraMap ℚ_[p] ℂ_[p] q * ht_C l a := by
  simp only [ht_C_apply, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem ht_C_cont (l : Fin h → ℂ_[p]) : Continuous (ht_C l) := by
  change Continuous fun a : padicRationalSpace p h => ∑ k, l k * algebraMap ℚ_[p] ℂ_[p] (a k)
  exact continuous_finset_sum _ fun k _ => continuous_const.mul
    ((alg_isometry p).continuous.comp (continuous_apply k))

theorem ht_C_cast {F : Type} [Group F] {V : Subgroup F} {ab : F → Fin h → ℤ_[p]}
    (l : Fin h → ℂ_[p]) (v : V) :
    ht_C l (fun k => ((ab (v : F) k : ℤ_[p]) : ℚ_[p])) = ht_L p V ab l v := by
  simp only [ht_C_apply, ht_L_apply, padicIntToCp_eq_algebraMap]

theorem ht_single_smul (a : padicRationalSpace p h) (k : Fin h) :
    (Pi.single k (a k) : padicRationalSpace p h) = a k • Pi.single k 1 := by
  funext j
  by_cases hj : j = k
  · subst hj; simp
  · simp [hj]

theorem ht_expand (A : padicRationalSpace p h → ℂ_[p]) (hadd : ∀ a b, A (a + b) = A a + A b)
    (hsm : ∀ (q : ℚ_[p]) a, A (q • a) = algebraMap ℚ_[p] ℂ_[p] q * A a) (a : padicRationalSpace p h) :
    A a = ∑ k, algebraMap ℚ_[p] ℂ_[p] (a k) * A (Pi.single k 1) := by
  have h0 : A 0 = 0 := by simpa using hsm 0 0
  let A' : padicRationalSpace p h →+ ℂ_[p] := { toFun := A, map_zero' := h0, map_add' := hadd }
  change A' a = _
  conv_lhs => rw [← Finset.univ_sum_single a]
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [ht_single_smul]; exact hsm _ _

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction
