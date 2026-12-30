import Gln.Functoriality.SmallRank.LieTheory.WignerLemma.Capelli
import Gln.Functoriality.SmallRank.LieTheory.UnitaryCohomology.Statement
open Polynomial Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.ChevalleyEilenbergAlgebra
variable {σ : Type} [Fintype σ] [DecidableEq σ]
theorem refl_prod (s : Finset σ) (a : σ → ℂ) :
    reflect s.card (∏ i ∈ s, (X - C (a i))) = ∏ i ∈ s, (1 - C (a i) * X) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Finset.prod_insert hi, Finset.prod_insert hi, add_comm,
      reflect_mul _ _ (natDegree_X_sub_C_le _) (by rw [natDegree_finset_prod_X_sub_C_eq_card]), ih]
    congr 1
    rw [reflect_sub, reflect_one_X, reflect_C, pow_one]
theorem q_rec (lam : σ → ℂ) (q : ℂ[X]) (hq : q = ∏ i, (X - C (lam i + ((Fintype.card σ : ℂ) - 1) / 2)))
    (k : ℕ) (hk : k ≤ Fintype.card σ) : ((q - q.comp (X + C (-1))) * X).coeff k =
      ∑ i ∈ Finset.range (Fintype.card σ + 1 - k), q.coeff (k + i) * UnitaryWhittaker.pp lam i := by
  set l : σ → ℂ := fun i => lam i + ((Fintype.card σ : ℂ) - 1) / 2 with hl
  have q1 : q.comp (X + C (-1)) = ∏ i, (X - C (l i + 1)) := by
    rw [hq, prod_comp]; refine Finset.prod_congr rfl fun i _ => ?_; simp [hl]; ring
  set P := ∏ i, (1 - PowerSeries.C (lam i + ((Fintype.card σ : ℂ) + 1) / 2) * PowerSeries.X) *
    PowerSeries.mk fun j => l i ^ j with hP
  have p1 : P = 1 - PowerSeries.X * PowerSeries.mk (UnitaryWhittaker.pp lam) := by
    ext j
    rcases j with _ | j
    · simp [hP, map_prod]
    · simp [PowerSeries.coeff_succ_X_mul, UnitaryWhittaker.pp, hP, hl, PowerSeries.coeff_one]
  have g : ∀ a : ℂ, (1 - PowerSeries.C a * PowerSeries.X) * PowerSeries.mk (fun j => a ^ j) = 1 := by
    intro a; ext j
    rcases j with _ | j
    · simp
    · simp [sub_mul, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one, pow_succ']
  have r : ((reflect (Fintype.card σ) q : ℂ[X]) : PowerSeries ℂ) * P =
      (reflect (Fintype.card σ) (q.comp (X + C (-1))) : ℂ[X]) := by
    rw [q1, hq, ← Finset.card_univ, refl_prod, refl_prod, ← coeToPowerSeries.ringHom_apply,
      ← coeToPowerSeries.ringHom_apply, map_prod, map_prod, hP, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have : lam i + ((Fintype.card σ : ℂ) + 1) / 2 = l i + 1 := by simp only [hl]; ring
    simp only [coeToPowerSeries.ringHom_apply, coe_sub, coe_one, coe_mul, coe_C, coe_X, this]
    rw [mul_left_comm, Finset.card_univ, g, mul_one]
  have r2 := congrArg (PowerSeries.coeff (Fintype.card σ - k + 1)) r
  rw [p1, mul_sub, mul_one, mul_left_comm, mul_comm _ (PowerSeries.mk _), map_sub, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at r2
  simp only [coeff_coe, coeff_reflect, PowerSeries.coeff_mk] at r2
  have s : ∑ i ∈ Finset.range (Fintype.card σ + 1 - k), q.coeff (k + i) * UnitaryWhittaker.pp lam i =
      ∑ i ∈ Finset.range (Fintype.card σ - k).succ, UnitaryWhittaker.pp lam i * q.coeff (revAt (Fintype.card σ) (Fintype.card σ - k - i)) := by
    rw [show Fintype.card σ + 1 - k = (Fintype.card σ - k).succ by omega]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [revAt_le (by omega), mul_comm]; congr 2; omega
  rw [s, ← sub_eq_iff_eq_add'.2 (sub_eq_iff_eq_add.1 r2), ← coeff_sub]
  rcases k with _ | k
  · have d : ∀ a : σ → ℂ, (∏ i, (X - C (a i))).coeff (Fintype.card σ + 1) = 0 := fun a =>
      coeff_eq_zero_of_natDegree_lt (by rw [natDegree_finset_prod_X_sub_C_eq_card]; simp)
    rw [mul_coeff_zero, coeff_X_zero, mul_zero, Nat.sub_zero, revAt_eq_self_of_lt (by omega), coeff_sub, q1, hq, d, d]; simp
  · rw [coeff_mul_X, revAt_le (by omega)]; congr 1; omega
theorem shift_coeff {V : Type} [AddCommGroup V] [Module ℂ V] (D : (Module.End ℂ V)[X]) (v : V) (k : ℕ)
    (h : ∀ m > k + 1, D.coeff m v = 0) : (D - D.comp (X + C (-1))).coeff k v = (k + 1 : ℂ) • D.coeff (k + 1) v := by
  rw [comp_eq_sum_left, Polynomial.sum, coeff_sub, finset_sum_coeff]
  simp only [coeff_C_mul, coeff_X_add_C_pow, LinearMap.sub_apply, LinearMap.sum_apply]
  rw [Finset.sum_eq_add k (k + 1) (by omega)]
  · simp; rw [add_smul, one_smul, Nat.cast_smul_eq_nsmul]
  · intro m _ hm
    rcases lt_or_gt_of_ne hm.1 with a | a
    · simp [Nat.choose_eq_zero_of_lt a]
    · rw [← ((Commute.neg_one_right _).pow_right _ |>.mul_right (Nat.cast_commute _ _).symm).symm.eq,
        Module.End.mul_apply, h m (by omega), map_zero]
  · intro a; simp [notMem_support_iff.1 a]
  · intro a; simp [notMem_support_iff.1 a]
end UnitaryBaseChange.ChevalleyEilenbergAlgebra
namespace UnitaryBaseChange
open ChevalleyEilenbergAlgebra
theorem GLr_single_of_bracket {ι A : Type} [Fintype ι] [DecidableEq ι] [Ring A] [Algebra ℂ A] {L : Matrix ι ι ℂ →ₗ[ℂ] A}
    (hL : Br L) : SatisfiesGLCommutationRelations fun a b => L (single a b 1) := fun a b c d => by
  rw [← hL, map_sub]
  congr 1 <;> split_ifs with h <;> simp [h, single_mul_single_of_ne]
theorem ch : CharacteristicIdentity := by
  intro ι _ _ V _ _ L hL lam v hv a b
  obtain ⟨c, c1, c2, c3, c4⟩ := newton (GLr_single_of_bracket hL) a
  change ∀ m, ((of fun a b => L (single a b 1)) ^ m).trace v = _ at hv
  set q : ℂ[X] := ∏ i, (X - C (lam i + ((Fintype.card ι : ℂ) - 1) / 2)) with hq
  have qd : q.natDegree = Fintype.card ι := by rw [hq, natDegree_finset_prod_X_sub_C_eq_card]; simp
  have qm : q.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  set D := c - q.map (algebraMap ℂ (Module.End ℂ V)) with hD
  have dc : ∀ k, D.coeff k v = c.coeff k v - q.coeff k • v := fun k => by simp [hD]
  have R : ∀ k ≤ Fintype.card ι, ((D - D.comp (X + C (-1))) * X).coeff k v =
      ∑ i ∈ Finset.range (Fintype.card ι + 1 - k), UnitaryWhittaker.pp lam i • D.coeff (k + i) v := by
    intro k hk
    have : (D - D.comp (X + C (-1))) * X = (c - c.comp (X + C (-1))) * X -
        ((q - q.comp (X + C (-1))) * X).map (algebraMap ℂ (Module.End ℂ V)) := by
      simp only [hD, sub_comp, Polynomial.map_mul, Polynomial.map_sub, map_comp, map_X, Polynomial.map_add, map_C,
        map_neg, map_one, Polynomial.map_neg, Polynomial.map_one, sub_mul]
      abel
    rw [this, coeff_sub, coeff_map, c4 k hk, q_rec lam q hq k hk]
    simp [dc, hv, LinearMap.sum_apply, smul_sub, Finset.sum_smul, smul_smul, mul_comm]
  have p0 : ∀ T : Module.End ℂ V, UnitaryWhittaker.pp lam 0 • T v = (Fintype.card ι : ℂ) • T v := fun T => by
    rw [← map_smul, ← hv 0]; simp [Nat.cast_smul_eq_nsmul]
  have z : ∀ n k, Fintype.card ι ≤ k + n → D.coeff k v = 0 := by
    intro n
    induction n with
    | zero =>
      intro k hk
      rcases (show Fintype.card ι ≤ k from hk).eq_or_lt with e | e
      · rw [dc, ← e, c1, ← qd, qm.coeff_natDegree]; simp
      · rw [dc, c2 k e, coeff_eq_zero_of_natDegree_lt (qd ▸ e)]; simp
    | succ n ih =>
      intro k hk
      by_cases h : Fintype.card ι ≤ k + n
      · exact ih k h
      have r := R k (by omega)
      rw [show Fintype.card ι + 1 - k = (Fintype.card ι - k) + 1 by omega, Finset.sum_range_succ',
        Finset.sum_eq_zero fun i _ => by rw [ih _ (by omega), smul_zero], zero_add, p0, add_zero] at r
      have : ((D - D.comp (X + C (-1))) * X).coeff k v = (k : ℂ) • D.coeff k v := by
        rcases k with _ | k
        · simp
        · rw [coeff_mul_X, shift_coeff D v k fun m hm => ih m (by omega)]; simp
      rw [this, ← sub_eq_zero, ← sub_smul, smul_eq_zero, sub_eq_zero, Nat.cast_inj] at r
      exact r.resolve_left (by omega)
  have := congrArg (· v) (c3 a b)
  simp only [LinearMap.sum_apply, Module.End.mul_apply, fun i => sub_eq_zero.1 ((dc i).symm.trans (z _ i le_add_self)),
    map_smul] at this
  rw [aeval_eq_sum_range, qd]
  simpa [Matrix.sum_apply, LinearMap.sum_apply, UnitaryWhittaker.ElementaryImageMatrix] using this
end UnitaryBaseChange
