import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.LevelRaising.Grading
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.RankDivisibility.PowerSeriesIdeals

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] {W W' : Subgroup F} {h : ℕ}

theorem up_ab_mul {ab : F → Fin h → ℤ_[p]} (hom : ∀ i, IsHom p W fun y => ab y i) {x y : F}
    (hx : x ∈ W) (hy : y ∈ W) : ab (x * y) = ab x + ab y :=
  funext fun i => (hom i).2 x hx y hy

theorem up_ab_one {ab : F → Fin h → ℤ_[p]} (hom : ∀ i, IsHom p W fun y => ab y i) : ab 1 = 0 := by
  have := up_ab_mul p hom W.one_mem W.one_mem
  rw [mul_one] at this
  exact left_eq_add.1 this

theorem up_ab_inv {ab : F → Fin h → ℤ_[p]} (hom : ∀ i, IsHom p W fun y => ab y i) {x : F}
    (hx : x ∈ W) : ab x⁻¹ = -ab x := by
  have := up_ab_mul p hom hx (W.inv_mem hx)
  rw [mul_inv_cancel, up_ab_one p hom] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

theorem up_ab_conj {ab : F → Fin h → ℤ_[p]} (hom : ∀ i, IsHom p W fun y => ab y i) {x y : F}
    (hx : x ∈ W) (hy : y ∈ W) : ab (x * y * x⁻¹) = ab y := by
  rw [up_ab_mul p hom (W.mul_mem hx hy) (W.inv_mem hx), up_ab_mul p hom hx hy, up_ab_inv p hom hx]
  abel

theorem up_mem {ab : F → Fin h → ℤ_[p]} (hom : ∀ i, IsHom p W fun y => ab y i)
    (hW' : ∀ y, y ∈ W' ↔ y ∈ W ∧ ∀ j, (p : ℤ_[p]) ∣ ab y j) {w1 w2 : F} (h1 : w1 ∈ W) (h2 : w2 ∈ W) :
    w1⁻¹ * w2 ∈ W' ↔ up_bar p (ab w1) = up_bar p (ab w2) := by
  rw [hW', up_ab_mul p hom (W.inv_mem h1) h2, up_ab_inv p hom h1, funext_iff]
  refine (and_iff_right (W.mul_mem (W.inv_mem h1) h2)).trans (forall_congr' fun j => ?_)
  rw [← padicInt_toZMod_eq_zero_iff_dvd, Pi.add_apply, Pi.neg_apply, map_add, map_neg, neg_add_eq_zero]
  rfl

theorem up_idx {ab : F → Fin h → ℤ_[p]} (hom : ∀ i, IsHom p W fun y => ab y i)
    (onto : ∀ a : Fin h → ℤ_[p], ∃ v ∈ W, ab v = a)
    (hW' : ∀ y, y ∈ W' ↔ y ∈ W ∧ ∀ j, (p : ℤ_[p]) ∣ ab y j) :
    W'.relIndex W = Fintype.card (up_Q p h) := by
  let φ : W →* Multiplicative (up_Q p h) := MonoidHom.mk' (fun w => Multiplicative.ofAdd (up_bar p (ab w)))
    fun x y => by
      rw [← ofAdd_add, Subgroup.coe_mul, up_ab_mul p hom x.2 y.2]
      congr 1
      funext j
      simp [up_bar]
  have hφ : ∀ w : W, φ w = Multiplicative.ofAdd (up_bar p (ab w)) := fun _ => rfl
  have hs : Function.Surjective φ := by
    intro q
    obtain ⟨v, hv, e⟩ := onto fun j => (((Multiplicative.toAdd q) j).val : ℤ_[p])
    refine ⟨⟨v, hv⟩, ?_⟩
    rw [hφ, ← ofAdd_toAdd q]
    congr 1
    funext j
    simp [up_bar, e]
  have hk : W'.subgroupOf W = φ.ker := by
    ext w
    have := up_mem p hom hW' W.one_mem w.2
    rw [inv_one, one_mul, up_ab_one p hom] at this
    rw [Subgroup.mem_subgroupOf, this, MonoidHom.mem_ker, hφ, ofAdd_eq_one, eq_comm]
    have e0 : up_bar p (0 : Fin h → ℤ_[p]) = 0 := by
      funext j
      simp [up_bar]
    rw [e0]
  rw [Subgroup.relIndex, hk, Subgroup.index_ker, MonoidHom.range_eq_top.2 hs, Subgroup.card_top,
    Nat.card_eq_fintype_card, Fintype.card_multiplicative]

theorem up_bar_nat {h : ℕ} (q : up_Q p h) : up_bar p (fun j => ((q j).val : ℤ_[p])) = q := by
  funext j
  simp [up_bar]

theorem up_bar_neg {h : ℕ} (a : Fin h → ℤ_[p]) : up_bar p (-a) = -up_bar p a := by
  funext j
  simp [up_bar]

theorem up_bar_add {h : ℕ} (a b : Fin h → ℤ_[p]) : up_bar p (a + b) = up_bar p a + up_bar p b := by
  funext j
  simp [up_bar]

end
end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
