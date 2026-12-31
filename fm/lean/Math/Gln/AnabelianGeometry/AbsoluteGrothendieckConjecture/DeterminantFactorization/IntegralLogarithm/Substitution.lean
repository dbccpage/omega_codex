import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.IntegralLogarithm.GroupElements
namespace AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Comp AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.DeterminantFactorization MvPowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section Field
variable {K : Type} [Field K] [CharZero K]

def binomialSubstitution (ι : ℤ_[p] →+* K) {j h : ℕ} (A : Matrix (Fin j) (Fin h) ℤ_[p]) (i : Fin j) :
    MvPowerSeries (Fin h) K :=
  (∏ l, binomialPowerOver ι l (A i l)) - 1

theorem PzK_const (ι : ℤ_[p] →+* K) {j h : ℕ} (A : Matrix (Fin j) (Fin h) ℤ_[p]) (i : Fin j) :
    constantCoeff (binomialSubstitution ι A i) = 0 := by
  unfold binomialSubstitution
  rw [map_sub, map_prod]
  simp [binomialPowerOver_const]

theorem PzK_hasSubst (ι : ℤ_[p] →+* K) {j h : ℕ} (A : Matrix (Fin j) (Fin h) ℤ_[p]) :
    HasSubst (binomialSubstitution ι A) :=
  hasSubst_of_constantCoeff_zero (PzK_const ι A)

theorem subst_pwK (ι : ℤ_[p] →+* K) {j h : ℕ} (A : Matrix (Fin j) (Fin h) ℤ_[p]) (k : Fin j)
    (b : ℤ_[p]) : subst (binomialSubstitution ι A) (binomialPowerOver ι k b) = ∏ l, binomialPowerOver ι l (b * A k l) := by
  unfold binomialPowerOver
  rw [subst_comp_subst_apply (hasSubst_const_X k) (PzK_hasSubst ι A),
    subst_X (PzK_hasSubst ι A)]
  have e : binomialSubstitution ι A k = (∏ l, (1 + (binomialPowerOver ι l (A k l) - 1))) - 1 := by
    unfold binomialSubstitution
    simp
  rw [e, bin_prod ι b _ _ (fun l => by rw [map_sub, binomialPowerOver_const, map_one, sub_self])]
  refine Finset.prod_congr rfl fun l _ => ?_
  exact binomialPowerOver_comp ι l (A k l) b

end Field

theorem grp_map {h : ℕ} (z : Fin h → ℤ_[p]) :
    MvPowerSeries.map (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) (grp p z) =
      ∏ k, binomialPowerOver PadicInt.Coe.ringHom k (z k) := by
  rw [grp, map_prod]
  simp only [map_padicBinomialPow_eq_subst]
  rfl

theorem push_hasSubst {j h : ℕ} (y : Matrix (Fin j) (Fin h) ℤ_[p]) :
    HasSubst (fun i : Fin j => grp p (y i) - 1) :=
  hasSubst_of_constantCoeff_zero fun i => by rw [map_sub, grp_cc, map_one, sub_self]

theorem map_push_eq_subst_binomialSubstitution {j h : ℕ} (y : Matrix (Fin j) (Fin h) ℤ_[p]) (f : padicIntMvPowerSeries p j) :
    MvPowerSeries.map (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) (push p y f) =
      subst (binomialSubstitution PadicInt.Coe.ringHom y) (MvPowerSeries.map PadicInt.Coe.ringHom f) := by
  unfold push
  rw [MvPowerSeries.map_subst (push_hasSubst y)]
  congr 1
  funext i
  rw [map_sub, grp_map, map_one]
  rfl

theorem push_grp {j h : ℕ} (y : Matrix (Fin j) (Fin h) ℤ_[p]) (z : Fin j → ℤ_[p]) :
    push p y (grp p z) = grp p (z ᵥ* y) := by
  apply mvPowerSeries_map_padicInt_coe_injective
  rw [map_push_eq_subst_binomialSubstitution, grp_map, grp_map, ← coe_substAlgHom (PzK_hasSubst _ y), map_prod]
  simp only [coe_substAlgHom, subst_pwK]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun l _ => ?_
  simp only [Matrix.vecMul, dotProduct]
  rw [binomialPowerOver_sum]

theorem push_push_eq_push_mul {i j h : ℕ} (y : Matrix (Fin j) (Fin h) ℤ_[p]) (y' : Matrix (Fin i) (Fin j) ℤ_[p])
    (f : padicIntMvPowerSeries p i) : push p y (push p y' f) = push p (y' * y) f := by
  have key : ∀ k : Fin i, subst (fun i : Fin j => grp p (y i) - 1) (grp p (y' k) - 1) =
      grp p ((y' * y) k) - 1 := by
    intro k
    rw [subst_sub (push_hasSubst y), mvPowerSeries_subst_one (push_hasSubst y)]
    have := push_grp y (y' k)
    unfold push at this
    rw [this]
    congr 2
  unfold push
  rw [subst_comp_subst_apply (push_hasSubst y') (push_hasSubst y)]
  congr 1
  funext k
  exact key k

theorem push_one_matrix {h : ℕ} (f : padicIntMvPowerSeries p h) : push p (1 : Matrix (Fin h) (Fin h) ℤ_[p]) f = f := by
  have e : (fun i : Fin h => grp p ((1 : Matrix (Fin h) (Fin h) ℤ_[p]) i) - 1) = X := by
    funext i
    have : (1 : Matrix (Fin h) (Fin h) ℤ_[p]) i = Pi.single i 1 := by
      funext k
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [this, grp_single]
    ring
  unfold push
  rw [e, subst_self]
  rfl

theorem push_cc {j h : ℕ} (y : Matrix (Fin j) (Fin h) ℤ_[p]) (f : padicIntMvPowerSeries p j) :
    constantCoeff (push p y f) = constantCoeff f :=
  constantCoeff_subst_of_constantCoeff_zero₂ (push_hasSubst y) (fun i => by rw [map_sub, grp_cc, map_one, sub_self]) f

theorem integralLog_push_order {j h : ℕ} (y : Matrix (Fin j) (Fin h) ℤ_[p]) (g : padicIntMvPowerSeries p j)
    (hg : 2 ≤ g.order) : 2 ≤ (push p y g).order := by
  have h1 : (1 : ℕ∞) ≤ ⨅ i, (grp p (y i) - 1).order := le_iInf fun i =>
    one_le_order_of_constantCoeff_eq_zero _ (by rw [map_sub, grp_cc, map_one, sub_self])
  calc (2 : ℕ∞) = 1 * 2 := by simp
    _ ≤ (⨅ i, (grp p (y i) - 1).order) * g.order := mul_le_mul' h1 hg
    _ ≤ _ := le_order_subst (push_hasSubst y) g

end
end AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃
