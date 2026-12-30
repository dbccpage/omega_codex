import Gln.AnabelianGeometry.TameKummerData.MagnusAlgebra.Basic
import Gln.AnabelianGeometry.TameKummerData.MagnusAlgebra.PadicPowers

namespace TameKummerData

noncomputable section

open NoncommPadicPowerSeries S6Cusps

namespace NoncommPadicPowerSeries

variable {p : ℕ} [Fact p.Prime] {ι : Type}

theorem tr_mul_assoc (f g h : NoncommPadicPowerSeries p ι) : mul (mul f g) h = mul f (mul g h) := ncSeries_mul_assoc f g h
theorem tr_one_mul (f : NoncommPadicPowerSeries p ι) : mul one f = f := ncSeries_one_mul f
theorem tr_mul_one (f : NoncommPadicPowerSeries p ι) : mul f one = f := ncSeries_mul_one f
theorem tr_mul_add (f g h : NoncommPadicPowerSeries p ι) : mul f (add g h) = add (mul f g) (mul f h) := ncSeries_mul_add f g h
theorem tr_add_mul (f g h : NoncommPadicPowerSeries p ι) : mul (add f g) h = add (mul f h) (mul g h) := ncSeries_add_mul f g h
theorem tr_mul_smul (a : ℤ_[p]) (f g : NoncommPadicPowerSeries p ι) : mul f (smul a g) = smul a (mul f g) :=
  ncSeries_mul_smul_comm a f g
theorem tr_smul_mul (a : ℤ_[p]) (f g : NoncommPadicPowerSeries p ι) : mul (smul a f) g = smul a (mul f g) :=
  ncSeries_smul_mul_assoc a f g

theorem tr_mul_upTo {n : ℕ} {f f' g g' : NoncommPadicPowerSeries p ι} (hf : tEqUpTo n f f') (hg : tEqUpTo n g g') :
    tEqUpTo n (mul f g) (mul f' g') := ncSeries_eqUpTo_mul hf hg

theorem tr_inv_mul {f : NoncommPadicPowerSeries p ι} (hf : f [] = 1) : mul (inv f) f = one := ncSeries_inv_mul_cancel hf
theorem tr_mul_inv {f : NoncommPadicPowerSeries p ι} (hf : f [] = 1) : mul f (inv f) = one := ncSeries_mul_inv_cancel hf
theorem tr_inv_const {f : NoncommPadicPowerSeries p ι} (hf : f [] = 1) : inv f [] = 1 := ncSeries_inv_apply_nil f
theorem tr_mul_const (f g : NoncommPadicPowerSeries p ι) : mul f g [] = f [] * g [] := ncSeries_mul_apply_nil f g

theorem tr_npow_succ' (f : NoncommPadicPowerSeries p ι) (n : ℕ) : npow f (n + 1) = mul f (npow f n) :=
  ncSeries_npow_succ_left f n
theorem padicIntPow_apply_nil {g : NoncommPadicPowerSeries p ι} (hg : g [] = 1) (a : ℤ_[p]) : padicIntPow g a [] = 1 :=
  trB_padicIntPow_const g a
theorem padicIntPow_natCast {g : NoncommPadicPowerSeries p ι} (hg : g [] = 1) (n : ℕ) : padicIntPow g (n : ℤ_[p]) = npow g n :=
  trB_padicIntPow_nat hg n

theorem padicIntPow_add {g : NoncommPadicPowerSeries p ι} (hg : g [] = 1) (a b : ℤ_[p]) :
    padicIntPow g (a + b) = mul (padicIntPow g a) (padicIntPow g b) := by
  have hnat : ∀ m n : ℕ, padicIntPow g ((m : ℤ_[p]) + n) = mul (padicIntPow g m) (padicIntPow g n) := by
    intro m n
    rw [← Nat.cast_add, trB_padicIntPow_nat hg, trB_padicIntPow_nat hg, trB_padicIntPow_nat hg, ncSeries_npow_add]
  have hstep : ∀ n : ℕ, ∀ a : ℤ_[p], padicIntPow g (a + n) = mul (padicIntPow g a) (padicIntPow g n) := by
    intro n a
    exact eq_of_isCoeffwiseContinuous_of_natCast (F := fun a => padicIntPow g (a + n)) (G := fun a => mul (padicIntPow g a) (padicIntPow g n))
      (isCoeffwiseContinuous_comp_of_dvd (isCoeffwiseContinuous_padicIntPow g) fun a b => by rw [show a + n - (b + n) = a - b by ring])
      (isCoeffwiseContinuous_mul (isCoeffwiseContinuous_padicIntPow g) (isCoeffwiseContinuous_const _)) (fun m => hnat m n) a
  exact eq_of_isCoeffwiseContinuous_of_natCast (F := fun b => padicIntPow g (a + b)) (G := fun b => mul (padicIntPow g a) (padicIntPow g b))
    (isCoeffwiseContinuous_comp_of_dvd (isCoeffwiseContinuous_padicIntPow g) fun x y => by rw [show a + x - (a + y) = x - y by ring])
    (isCoeffwiseContinuous_mul (isCoeffwiseContinuous_const _) (isCoeffwiseContinuous_padicIntPow g)) (fun n => hstep n a) b

theorem padicIntPow_zero (g : NoncommPadicPowerSeries p ι) : padicIntPow g 0 = one := by
  funext w
  simp only [padicIntPow]
  rw [Finset.sum_range_succ']
  simp [Ring.choose_zero_succ, npow]

theorem padicIntPow_neg {g : NoncommPadicPowerSeries p ι} (hg : g [] = 1) (a : ℤ_[p]) :
    padicIntPow g (-a) = inv (padicIntPow g a) := by
  have h0 : mul (padicIntPow g (-a)) (padicIntPow g a) = one := by
    rw [← padicIntPow_add hg, neg_add_cancel, padicIntPow_zero]
  calc padicIntPow g (-a) = mul (padicIntPow g (-a)) one := (ncSeries_mul_one _).symm
    _ = mul (padicIntPow g (-a)) (mul (padicIntPow g a) (inv (padicIntPow g a))) := by
        rw [ncSeries_mul_inv_cancel (trB_padicIntPow_const g a)]
    _ = mul (mul (padicIntPow g (-a)) (padicIntPow g a)) (inv (padicIntPow g a)) := (ncSeries_mul_assoc _ _ _).symm
    _ = inv (padicIntPow g a) := by rw [h0, ncSeries_one_mul]

theorem padicIntPow_padicIntPow {g : NoncommPadicPowerSeries p ι} (hg : g [] = 1) (a b : ℤ_[p]) :
    padicIntPow (padicIntPow g a) b = padicIntPow g (a * b) := by
  have hga := trB_padicIntPow_const g a
  have hnat : ∀ n : ℕ, padicIntPow (padicIntPow g a) n = padicIntPow g (a * n) := by
    intro n
    rw [trB_padicIntPow_nat hga]
    induction n with
    | zero => rw [Nat.cast_zero, mul_zero, padicIntPow_zero]; rfl
    | succ n ih => rw [npow, ih, Nat.cast_succ, mul_add, mul_one, padicIntPow_add hg]
  exact eq_of_isCoeffwiseContinuous_of_natCast (F := fun b => padicIntPow (padicIntPow g a) b) (G := fun b => padicIntPow g (a * b))
    (isCoeffwiseContinuous_padicIntPow _)
    (isCoeffwiseContinuous_comp_of_dvd (isCoeffwiseContinuous_padicIntPow g) fun x y => by rw [← mul_sub]; exact dvd_mul_left _ _)
    hnat b

theorem padicIntPow_one {g : NoncommPadicPowerSeries p ι} (hg : g [] = 1) : padicIntPow g 1 = g := by
  have h := trB_padicIntPow_nat hg 1
  rw [Nat.cast_one] at h
  rw [h]
  exact ncSeries_one_mul g

theorem padicIntPow_coeffwise_continuous {g : NoncommPadicPowerSeries p ι} (hg : g [] = 1) (m n : ℕ) :
    ∃ k : ℕ, ∀ a b : ℤ_[p], (p : ℤ_[p]) ^ k ∣ a - b →
      ∀ u : List ι, u.length ≤ n → (p : ℤ_[p]) ^ m ∣ padicIntPow g a u - padicIntPow g b u := by
  obtain ⟨k, hk⟩ := exists_forall_le_pow_dvd_ringChoose_sub (p := p) n m
  refine ⟨k, fun a b hab u hu => ?_⟩
  simp only [padicIntPow]
  rw [← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro j hj
  rw [← sub_mul]
  exact (hk j (by simp only [Finset.mem_range] at hj; omega) a b hab).mul_right _

theorem mul_padicIntPow_of_commute {g h : NoncommPadicPowerSeries p ι} (hg : g [] = 1) (hh : h [] = 1)
    (hc : mul g h = mul h g) (a : ℤ_[p]) : padicIntPow (mul g h) a = mul (padicIntPow g a) (padicIntPow h a) := by
  have hgh : mul g h [] = 1 := by rw [ncSeries_mul_apply_nil, hg, hh, one_mul]
  have hnat : ∀ n : ℕ, padicIntPow (mul g h) n = mul (padicIntPow g n) (padicIntPow h n) := by
    intro n
    rw [trB_padicIntPow_nat hgh, trB_padicIntPow_nat hg, trB_padicIntPow_nat hh, ncSeries_mul_npow_of_commute hc]
  exact eq_of_isCoeffwiseContinuous_of_natCast (F := fun a => padicIntPow (mul g h) a) (G := fun a => mul (padicIntPow g a) (padicIntPow h a))
    (isCoeffwiseContinuous_padicIntPow _) (isCoeffwiseContinuous_mul (isCoeffwiseContinuous_padicIntPow g) (isCoeffwiseContinuous_padicIntPow h)) hnat a

theorem conj_padicIntPow {b g : NoncommPadicPowerSeries p ι} (hb : b [] = 1) (hg : g [] = 1) (a : ℤ_[p]) :
    conj b (padicIntPow g a) = padicIntPow (conj b g) a := by
  have hcg : conj b g [] = 1 := by
    simp only [conj, ncSeries_mul_apply_nil, hg, hb, ncSeries_inv_apply_nil, one_mul]
  have hnat : ∀ n : ℕ, conj b (padicIntPow g n) = padicIntPow (conj b g) n := by
    intro n
    rw [trB_padicIntPow_nat hg, trB_padicIntPow_nat hcg, ncSeries_conj_npow hb]
  exact eq_of_isCoeffwiseContinuous_of_natCast (F := fun a => conj b (padicIntPow g a)) (G := fun a => padicIntPow (conj b g) a)
    (isCoeffwiseContinuous_mul (isCoeffwiseContinuous_const _) (isCoeffwiseContinuous_mul (isCoeffwiseContinuous_padicIntPow g) (isCoeffwiseContinuous_const b)))
    (isCoeffwiseContinuous_padicIntPow _) hnat a

end NoncommPadicPowerSeries

end

end TameKummerData
