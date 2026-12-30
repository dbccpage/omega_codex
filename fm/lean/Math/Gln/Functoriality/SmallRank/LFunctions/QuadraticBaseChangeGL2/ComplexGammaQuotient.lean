import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.TwoTwists
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct.ComplexGammaQuotient
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions BaseChangeAndInduction BaseChangeAndInduction.Ar DirichletSeriesPositivity
def Y (u₁ u₂ : ℂ) : Multiset (ℤ × ℂ) := {(0, u₁), (0, u₂)}
def O (X : Multiset (ℤ × ℂ)) (t : ℂ) : ℤ :=
  (X.map fun x => pole (t + yv x) - pole (1 - t - x.2 + (x.1.natAbs : ℂ) / 2)).sum
theorem pole_nn (y : ℂ) : 0 ≤ pole y := by unfold pole; split_ifs <;> simp
theorem pole_zero : pole 0 = 1 := by rw [pole, if_pos ⟨0, by simp⟩]
theorem O_eq {X Z : Multiset (ℤ × ℂ)} {C : ℂ} (hC : C ≠ 0) (e : MeromorphicEq (gR X) fun s => C * gR Z s) (t : ℂ) : O X t = O Z t := by
  have o1 := (hasOrd_gammaQuotient X t).2
  have o2 := ((hasOrd_zero (f := fun _ => C) analyticAt_const hC).mul (hasOrd_gammaQuotient Z t)).2
  rw [e.order t] at o1
  rw [o1, zero_add] at o2
  exact WithTop.coe_injective o2
theorem O_nn {X : Multiset (ℤ × ℂ)} (hX : ∀ x ∈ X, |x.2.re| < 1 / 2) {t : ℂ} (ht : t.re ≤ 1 / 2) : 0 ≤ O X t := by
  refine Multiset.sum_nonneg fun a ha => ?_
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ha
  have b := abs_lt.1 (hX x hx)
  have : pole (1 - t - x.2 + (x.1.natAbs : ℂ) / 2) = 0 := pole_of_pos (by
    simp; linarith [(Nat.cast_nonneg x.1.natAbs : (0 : ℝ) ≤ x.1.natAbs), abs_nonneg (x.1 : ℝ)])
  rw [this, sub_zero]; exact pole_nn _
theorem multiset_sum_nonpos_int (s : Multiset ℤ) (h : ∀ a ∈ s, a ≤ 0) : s.sum ≤ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons]
    have := h a (Multiset.mem_cons_self _ _)
    have := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    omega
theorem order_nonpos_of_half_le_re {X : Multiset (ℤ × ℂ)} (hX : ∀ x ∈ X, |x.2.re| < 1 / 2) {t : ℂ} (ht : 1 / 2 ≤ t.re) : O X t ≤ 0 := by
  refine multiset_sum_nonpos_int _ fun a ha => ?_
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ha
  have b := abs_lt.1 (hX x hx)
  have : pole (t + yv x) = 0 := pole_of_pos (by
    simp [yv]; linarith [(Nat.cast_nonneg x.1.natAbs : (0 : ℝ) ≤ x.1.natAbs), abs_nonneg (x.1 : ℝ)])
  rw [this, zero_sub]; linarith [pole_nn (1 - t - x.2 + (x.1.natAbs : ℂ) / 2)]
theorem O_Y (a b t : ℂ) : O (Y a b) t = pole (t + a) - pole (1 - t - a) + (pole (t + b) - pole (1 - t - b)) := by
  simp [O, Y, yv]
theorem half {X : Multiset (ℤ × ℂ)} {a b : ℂ} (hX : ∀ x ∈ X, |x.2.re| < 1 / 2) (hab : |(a - b).re| < 1)
    (h : ∀ t, O X t = O (Y a b) t) : |a.re| < 1 / 2 := by
  have c := abs_lt.1 hab
  simp only [sub_re] at c
  refine abs_lt.2 ⟨not_le.1 fun l => ?_, not_le.1 fun l => ?_⟩
  · have h1 := order_nonpos_of_half_le_re hX (t := -a) (by simpa using by linarith)
    rw [h, O_Y] at h1
    have p1 : pole (1 - -a - a) = 0 := pole_of_pos (by simp)
    have p2 : pole (1 - -a - b) = 0 := pole_of_pos (by simp; linarith)
    have p3 : pole (-a + a) = 1 := by simp [pole_zero]
    rw [p1, p2, p3] at h1
    linarith [pole_nn (-a + b)]
  · have h1 := O_nn hX (t := 1 - a) (by simp; linarith)
    rw [h, O_Y] at h1
    have p1 : pole (1 - a + a) = 0 := pole_of_pos (by simp)
    have p2 : pole (1 - a + b) = 0 := pole_of_pos (by simp; linarith)
    have p3 : pole (1 - (1 - a) - a) = 1 := by
      rw [show (1 : ℂ) - (1 - a) - a = 0 by ring]; exact pole_zero
    rw [p1, p2, p3] at h1
    linarith [pole_nn (1 - (1 - a) - b)]
theorem Y_comm (a b : ℂ) : Y a b = Y b a := Multiset.pair_comm _ _
def ng (X : Multiset (ℤ × ℂ)) : Multiset (ℤ × ℂ) := X.map fun x => (x.1, -x.2)
theorem gammaQuotient_one_sub (X : Multiset (ℤ × ℂ)) (s : ℂ) : gR X (1 - s) = (gR (ng X) s)⁻¹ := by
  unfold gR ng
  rw [Multiset.map_map, ← Multiset.prod_map_inv]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun x _ => ?_)
  simp only [Function.comp, inv_div]
  congr 2 <;> ring
theorem main {X : Multiset (ℤ × ℂ)} {u₁ u₂ C : ℂ} (hX : ∀ x ∈ X, |x.2.re| < 1 / 2) (hu : |(u₁ - u₂).re| < 1) (hC : C ≠ 0)
    (e : MeromorphicEq (gR X) fun s => C * gR (Y u₁ u₂) s) : X = Y u₁ u₂ ∧ |u₁.re| < 1 / 2 ∧ |u₂.re| < 1 / 2 := by
  have h := O_eq hC e
  have b1 := half hX hu h
  have b2 := half hX (a := u₂) (b := u₁) (by rw [← abs_neg]; simpa using hu) (by rw [Y_comm]; exact h)
  have hY : ∀ x ∈ Y u₁ u₂, |x.2.re| < 1 / 2 := fun x hx => by
    simp only [Y, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have c1 := core hX hY hC e
  have hng : ∀ {Z : Multiset (ℤ × ℂ)}, (∀ x ∈ Z, |x.2.re| < 1 / 2) → ∀ x ∈ ng Z, |x.2.re| < 1 / 2 := fun hZ x hx => by
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    simpa using hZ y hy
  have e2 : MeromorphicEq (gR (ng X)) fun s => C⁻¹ * gR (ng (Y u₁ u₂)) s := by
    have := (e.refl 1).inv
    refine (MeromorphicEq.of_eq fun s => ?_).trans (this.trans (MeromorphicEq.of_eq fun s => ?_))
    · rw [gammaQuotient_one_sub, inv_inv]
    · rw [gammaQuotient_one_sub, mul_inv, inv_inv]
  have c2 := core (hng hX) (hng hY) (inv_ne_zero hC) e2
  have s1 := congrArg Multiset.sum c1
  have s2 := congrArg Multiset.sum c2
  have z : ∀ x ∈ X, x.1 = 0 := by
    have : (X.map fun x => ((x.1.natAbs : ℕ) : ℂ)).sum = 0 := by
      have key : (X.map fun x => ((x.1.natAbs : ℕ) : ℂ)).sum = (X.map yv).sum + ((ng X).map yv).sum := by
        rw [ng, Multiset.map_map, ← Multiset.sum_map_add]
        refine congrArg Multiset.sum (Multiset.map_congr rfl fun x _ => ?_)
        simp only [yv, Function.comp]; ring
      rw [key, s1, s2]
      simp [Y, ng, yv]; ring
    have n0 : (X.map fun x => x.1.natAbs).sum = 0 := by
      have e : (((X.map fun x => x.1.natAbs).sum : ℕ) : ℂ) = (X.map fun x => ((x.1.natAbs : ℕ) : ℂ)).sum := by
        rw [Nat.cast_multiset_sum, Multiset.map_map]; rfl
      exact_mod_cast e.trans this
    intro x hx
    have := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (fun x : ℤ × ℂ => x.1.natAbs) hx)
    rw [n0] at this
    exact Int.natAbs_eq_zero.1 (Nat.le_zero.1 this)
  refine ⟨?_, b1, b2⟩
  have e1 : X = (X.map yv).map fun y => ((0 : ℤ), y) := by
    rw [Multiset.map_map]
    conv_lhs => rw [← Multiset.map_id' X]
    refine Multiset.map_congr rfl fun x hx => ?_
    simp [yv, z x hx, Prod.ext_iff]
  rw [e1, c1]
  simp [Y, yv]
end AutomorphicTensorProduct.ComplexGammaQuotient
