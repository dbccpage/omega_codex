import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaQuotients.RationalityOfProducts

noncomputable section

namespace PadicSections.G.ThetaQuotientsPart02

open PadicSections.G.ThetaVarieties PadicSections.G.ThetaQuotientsDefs PadicSections.G.IntegerCombinationProductMembership

theorem eid (n : ℤ) : (n + 1) * (n + 1 - 1) / 2 = n * (n - 1) / 2 + n := by
  rw [show (n + 1) * (n + 1 - 1) = n * (n - 1) + n * 2 by ring,
    Int.add_mul_ediv_right _ _ (by norm_num)]

theorem two_e (n : ℤ) : 2 * (n * (n - 1) / 2) = n ^ 2 - n := by
  have h : (2 : ℤ) ∣ n * (n - 1) := by
    have := Int.even_mul_succ_self (n - 1)
    rw [show n - 1 + 1 = n by ring, mul_comm] at this
    exact even_iff_two_dvd.1 this
  rw [Int.mul_ediv_cancel' h]; ring

theorem zpow_cycle {G : Type} [CommGroup G] (P : ℤ → G) (c β : G)
    (hstep : ∀ n : ℤ, P (n + 1) = P n * c * β ^ n) (h0 : P 0 = 1) :
    ∀ n : ℤ, P n = c ^ n * β ^ (n * (n - 1) / 2) := by
  have hiff : ∀ n : ℤ, P n = c ^ n * β ^ (n * (n - 1) / 2) ↔
      P (n + 1) = c ^ (n + 1) * β ^ ((n + 1) * (n + 1 - 1) / 2) := by
    intro n
    rw [hstep n, eid n, zpow_add, zpow_add, zpow_one]
    constructor
    · intro h; rw [h]; ac_rfl
    · intro h
      have h' : P n * (c * β ^ n) = c ^ n * β ^ (n * (n - 1) / 2) * (c * β ^ n) := by
        rw [← mul_assoc, h]; ac_rfl
      exact mul_right_cancel h'
  intro n
  induction n using Int.induction_on with
  | zero => simp [h0]
  | succ i ih => exact (hiff i).1 ih
  | pred i ih =>
    have := (hiff (-(i : ℤ) - 1)).2
    rw [show -(i : ℤ) - 1 + 1 = -(i : ℤ) by ring] at this
    exact this ih

theorem prod_zpow_eq_zpow_sum₂₁ {G ι : Type} [CommGroup G] (g : G) (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, g ^ f i = g ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add]

theorem thetaQuotient_lambda_holds : LatticeInvarianceStatement := by
  classical
  intro K Ω _ _ _ T o1 o2 r B ν h1 h2 h3 X y hy
  set yy : T.Λ := ⟨y, hy⟩ with hyy
  set β : Ωˣ := Additive.toMul (T.χ yy yy)
  have c0 : T.c 0 = 1 := by
    have h := (o2 0 0).2
    rw [add_zero, map_zero, AddMonoidHom.zero_apply, toMul_zero, mul_one] at h
    exact (mul_left_cancel (a := T.c 0) (by rw [mul_one]; exact h)).symm
  have cstep : ∀ n : ℤ, T.c ((n + 1) • yy) = T.c (n • yy) * T.c yy * β ^ n := by
    intro n
    rw [add_zsmul, one_zsmul, (o2 _ _).2]
    simp [β, map_zsmul, toMul_zsmul]
  have cform := zpow_cycle (fun n : ℤ => T.c (n • yy)) (T.c yy) β cstep (by simpa using c0)
  set α : Fin (r + 1) → Ωˣ := fun j =>
    Additive.toMul (T.χ yy ((Fin.cons X B : Fin (r + 1) → T.M) j))
  have hχ : ∀ v : Fin (r + 1) → ℤ, Additive.toMul (T.χ (v 0 • yy) (T.intLinearCombination v (Fin.cons X B))) =
      ∏ j, α j ^ (v 0 * v j) := by
    intro v
    simp only [ThetaVarietyData.intLinearCombination, map_zsmul, map_sum, AddMonoidHom.coe_smul, Pi.smul_apply, toMul_zsmul,
      toMul_sum, α]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← zpow_mul]
  let u : (Fin (r + 1) → ℤ) → Ωˣ := fun v =>
    T.c (v 0 • yy) * Additive.toMul (T.χ (v 0 • yy) (T.intLinearCombination v (Fin.cons X B)))
  have hu : ∀ v, T.ϑ (T.intLinearCombination v (Fin.cons (X + y) B)) = (u v : Ω) * T.ϑ (T.intLinearCombination v (Fin.cons X B)) := by
    intro v
    have e : T.intLinearCombination v (Fin.cons (X + y) B) = T.intLinearCombination v (Fin.cons X B) + ((v 0 • yy : T.Λ) : T.M) := by
      rw [intLinearCombination_cons₂, intLinearCombination_cons₂, AddSubgroup.coe_zsmul, smul_add]
      abel
    rw [e, o1]
    simp [u, ThetaVarietyData.χv, mul_assoc]
  have hprod : (ν.prod fun v n => u v ^ n) = 1 := by
    have hu' : ∀ v, u v = T.c yy ^ v 0 * β ^ (v 0 * (v 0 - 1) / 2) * ∏ j, α j ^ (v 0 * v j) := by
      intro v; simp only [u]; rw [hχ v, cform (v 0)]
    have s1 : (∑ v ∈ ν.support, v 0 * ν v) = 0 := by
      simpa [Finsupp.sum, mul_comm] using h1
    have s2 : (∑ v ∈ ν.support, (v 0 * (v 0 - 1) / 2) * ν v) = 0 := by
      have : 2 * (∑ v ∈ ν.support, (v 0 * (v 0 - 1) / 2) * ν v) = 0 := by
        rw [Finset.mul_sum]
        simp only [← mul_assoc, two_e]
        have e2 : (∑ v ∈ ν.support, v 0 ^ 2 * ν v) = 0 := by simpa [Finsupp.sum, mul_comm] using h2
        simp only [sub_mul, Finset.sum_sub_distrib, e2, s1, sub_zero]
      omega
    have s3 : ∀ j : Fin (r + 1), (∑ v ∈ ν.support, (v 0 * v j) * ν v) = 0 := by
      intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · have := h2; simpa [Finsupp.sum, mul_comm, sq] using this
      · have := h3 i; simpa [Finsupp.sum, mul_comm] using this
    unfold Finsupp.prod
    simp only [hu', mul_zpow, Finset.prod_mul_distrib, ← zpow_mul, ← Finset.prod_zpow]
    rw [Finset.prod_comm]
    simp only [prod_zpow_eq_zpow_sum₂₁, s1, s2, s3, zpow_zero, Finset.prod_const_one, mul_one]
  unfold gf
  have e3 : (fun v (n : ℤ) => T.ϑ (T.intLinearCombination v (Fin.cons (X + y) B)) ^ n) =
      fun v (n : ℤ) => (u v : Ω) ^ n * T.ϑ (T.intLinearCombination v (Fin.cons X B)) ^ n := by
    funext v n; rw [hu, mul_zpow]
  rw [e3, Finsupp.prod_mul]
  have e4 : (ν.prod fun v (n : ℤ) => (u v : Ω) ^ n) = 1 := by
    have := congrArg (fun z : Ωˣ => (z : Ω)) hprod
    simpa [Finsupp.prod, Units.coe_prod, Units.val_zpow_eq_zpow_val] using this
  rw [e4, one_mul]

end PadicSections.G.ThetaQuotientsPart02
