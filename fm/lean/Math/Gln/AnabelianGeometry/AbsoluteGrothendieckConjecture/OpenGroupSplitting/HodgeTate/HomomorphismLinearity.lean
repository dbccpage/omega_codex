import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTate.BoundedAdditiveVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.RankOne.RankThreeLemmas

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights

noncomputable section

variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {h : ℕ}
  {ab : F → Fin h → ℤ_[p]}

theorem ht_iota_norm (a : ℤ_[p]) : ‖(rankOneBaseCp p).ι a‖ ≤ 1 := by
  rw [AbsoluteGrothendieck.FreeProPHodgeTateWeights.norm_padicIntToCp]; exact PadicInt.norm_le_one a

theorem ht_ab_mul (hab : ∀ i : Fin h, AbsoluteGrothendieck.SecondMomentDistributions.IsHom p V fun y => ab y i) {x y : F} (hx : x ∈ V)
    (hy : y ∈ V) : ab (x * y) = ab x + ab y := funext fun i => (hab i).2 x hx y hy

theorem ht_ab_inv (hab : ∀ i : Fin h, AbsoluteGrothendieck.SecondMomentDistributions.IsHom p V fun y => ab y i) {x : F} (hx : x ∈ V) :
    ab x⁻¹ = -ab x := by
  have h1 : ab 1 = 0 := by
    have := ht_ab_mul hab V.one_mem V.one_mem; rw [mul_one] at this
    exact left_eq_add.mp this
  have := ht_ab_mul hab (V.inv_mem hx) hx
  rw [inv_mul_cancel, h1] at this
  exact eq_neg_of_add_eq_zero_left this.symm

theorem ht_hom_inv {φ : V → ℂ_[p]} (hφ : isContinuousHomToCp p V φ) (x : V) : φ x⁻¹ = -φ x := by
  have h1 : φ 1 = 0 := by
    have := hφ.2 1 1; rw [mul_one] at this; exact left_eq_add.mp this
  have := hφ.2 x⁻¹ x
  rw [inv_mul_cancel, h1] at this
  exact eq_neg_of_add_eq_zero_left this.symm

theorem ht_wd (hab : ∀ i : Fin h, AbsoluteGrothendieck.SecondMomentDistributions.IsHom p V fun y => ab y i) {φ : V → ℂ_[p]}
    (hφ : isContinuousHomToCp p V φ) (hker : ∀ v : V, ab (v : F) = 0 → φ v = 0) {x y : V}
    (hxy : ab (x : F) = ab (y : F)) : φ x = φ y := by
  have h0 : ab ((x * y⁻¹ : V) : F) = 0 := by
    change ab ((x : F) * (y : F)⁻¹) = 0
    rw [ht_ab_mul hab x.2 (V.inv_mem y.2), ht_ab_inv hab y.2, hxy, add_neg_cancel]
  have := hker _ h0
  rw [hφ.2, ht_hom_inv hφ] at this
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact this)

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction
