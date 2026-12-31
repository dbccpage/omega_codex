import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.IntegralLogarithm.ValuesSubstitution
namespace AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.DeterminantFactorization MvPowerSeries Matrix Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section Cont
variable {T : Type} [TopologicalSpace T] (S : Set T)

def integralCoeffContinuousOn {h : ℕ} (f : T → padicIntMvPowerSeries p h) : Prop := ∀ I, ContinuousOn (fun t => coeff I (f t)) S

variable {S}

theorem integralCoeffContinuousOn_mul {h : ℕ} {f g : T → padicIntMvPowerSeries p h} (hf : integralCoeffContinuousOn S f) (hg : integralCoeffContinuousOn S g) :
    integralCoeffContinuousOn S (fun t => f t * g t) := fun I => by
  simp only [coeff_mul]
  exact continuousOn_finsetSum _ fun x _ => (hf x.1).mul (hg x.2)

theorem CC_const {h : ℕ} (F : padicIntMvPowerSeries p h) : integralCoeffContinuousOn S (fun _ : T => F) := fun _ =>
  continuousOn_const

theorem CC_sub {h : ℕ} {f g : T → padicIntMvPowerSeries p h} (hf : integralCoeffContinuousOn S f) (hg : integralCoeffContinuousOn S g) :
    integralCoeffContinuousOn S (fun t => f t - g t) := fun I => by
  simp only [map_sub]
  exact (hf I).sub (hg I)

theorem CC_pow {h : ℕ} {f : T → padicIntMvPowerSeries p h} (hf : integralCoeffContinuousOn S f) (k : ℕ) :
    integralCoeffContinuousOn S (fun t => f t ^ k) := by
  induction k with
  | zero => simpa using CC_const (S := S) (1 : padicIntMvPowerSeries p h)
  | succ k ih => simpa [pow_succ] using integralCoeffContinuousOn_mul ih hf

theorem CC_prod {h : ℕ} {ι : Type*} (s : Finset ι) {f : ι → T → padicIntMvPowerSeries p h}
    (hf : ∀ k ∈ s, integralCoeffContinuousOn S (f k)) : integralCoeffContinuousOn S (fun t => ∏ k ∈ s, f k t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CC_const (S := S) (1 : padicIntMvPowerSeries p h)
  | insert b s hb ih =>
    simp only [Finset.prod_insert hb]
    exact integralCoeffContinuousOn_mul (hf b (Finset.mem_insert_self b s))
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

theorem intCoeffContinuousOn_onePlusXPow {h : ℕ} (j : Fin h) {a : T → ℤ_[p]} (ha : ContinuousOn a S) :
    integralCoeffContinuousOn S (fun t => onePlusXPadicPow p j (a t)) := fun I => by
  simp only [coeff_onePlusXPow_eq_choose]
  split_ifs
  · exact (PadicInt.continuous_choose _).comp_continuousOn ha
  · exact continuousOn_const

theorem CC_grp {h : ℕ} {z : T → Fin h → ℤ_[p]} (hz : ∀ j, ContinuousOn (fun t => z t j) S) :
    integralCoeffContinuousOn S (fun t => grp p (z t)) := by
  unfold grp
  exact CC_prod _ fun j _ => intCoeffContinuousOn_onePlusXPow j (hz j)

end Cont

theorem mvPowerSeries_prod_X_pow_eq_monomial {R : Type*} [CommRing R] {j : ℕ} (d : Fin j →₀ ℕ) :
    ∏ i, (X i : MvPowerSeries (Fin j) R) ^ d i = monomial d 1 := by
  classical
  have key : ∀ s : Finset (Fin j), ∏ i ∈ s, (X i : MvPowerSeries (Fin j) R) ^ d i =
      monomial (∑ i ∈ s, Finsupp.single i (d i)) 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert b s hb ih =>
      rw [Finset.prod_insert hb, Finset.sum_insert hb, ih, X_pow_eq, monomial_mul_monomial, one_mul]
  rw [key]
  congr 1
  ext i
  simp [Finsupp.finset_sum_apply, Finsupp.single_apply]

end
end AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃
