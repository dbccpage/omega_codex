import Gln.AnabelianGeometry.TameKummerData.MagnusAlgebra.RingStructure

namespace TameKummerData

noncomputable section

open NoncommPadicPowerSeries S6Cusps

namespace NoncommPadicPowerSeries

variable {p : ℕ} [Fact p.Prime] {ι : Type}

attribute [local instance] trRingInst

theorem ncSeries_npow_succ_left (f : NoncommPadicPowerSeries p ι) (n : ℕ) : npow f (n + 1) = mul f (npow f n) :=
  pow_succ' f n

theorem ncSeries_npow_add (f : NoncommPadicPowerSeries p ι) (m n : ℕ) : npow f (m + n) = mul (npow f m) (npow f n) :=
  pow_add f m n

theorem ncSeries_mul_npow_of_commute {g h : NoncommPadicPowerSeries p ι} (hc : mul g h = mul h g) (n : ℕ) :
    npow (mul g h) n = mul (npow g n) (npow h n) :=
  (Commute.mul_pow hc n : (g * h) ^ n = g ^ n * h ^ n)

theorem ncSeries_npow_apply_nil (f : NoncommPadicPowerSeries p ι) (n : ℕ) : npow f n [] = f [] ^ n := by
  induction n with
  | zero => simp [npow, one]
  | succ n ih => rw [npow, ncSeries_mul_apply_nil, ih, pow_succ]

theorem ncSeries_conj_npow {b : NoncommPadicPowerSeries p ι} (hb : b [] = 1) (g : NoncommPadicPowerSeries p ι) (n : ℕ) :
    conj b (npow g n) = npow (conj b g) n := by
  have h1 : inv b * b = 1 := ncSeries_inv_mul_cancel hb
  have h2 : b * inv b = 1 := ncSeries_mul_inv_cancel hb
  show inv b * (g ^ n * b) = (inv b * (g * b)) ^ n
  induction n with
  | zero => rw [pow_zero, pow_zero, one_mul, h1]
  | succ n ih =>
    rw [pow_succ, pow_succ, ← ih]
    simp only [mul_assoc]
    rw [← mul_assoc b (inv b), h2, one_mul]

theorem trB_padicIntPow_const (g : NoncommPadicPowerSeries p ι) (a : ℤ_[p]) : padicIntPow g a [] = 1 := by
  simp [padicIntPow, npow, one]

theorem trB_padicIntPow_nat {g : NoncommPadicPowerSeries p ι} (hg : g [] = 1) (n : ℕ) : padicIntPow g (n : ℤ_[p]) = npow g n := by
  funext w
  have hg' : g = aug g + 1 := by
    rw [add_comm, ncSeries_one_def, ncSeries_add_def]; exact (ncSeries_one_add_aug hg).symm
  rw [← ncSeries_pow_def]
  conv_rhs => rw [hg']
  rw [(Commute.one_right (aug g)).add_pow, ncSeries_sum_apply]
  simp only [one_pow, mul_one, ncSeries_mul_natCast_apply, ncSeries_pow_def, padicIntPow, Ring.choose_natCast]
  have e1 : ∑ m ∈ Finset.range (w.length + 1), ((n.choose m : ℕ) : ℤ_[p]) * npow (aug g) m w =
      ∑ m ∈ Finset.range (w.length + n + 1), ((n.choose m : ℕ) : ℤ_[p]) * npow (aug g) m w := by
    apply Finset.sum_subset
    · intro m hm; simp only [Finset.mem_range] at hm ⊢; omega
    · intro m _ hm
      simp only [Finset.mem_range] at hm
      rw [ncSeries_vanishing_npow (ncSeries_vanishing_one_aug g) m w (by omega), mul_zero]
  have e2 : ∑ m ∈ Finset.range (n + 1), ((n.choose m : ℕ) : ℤ_[p]) * npow (aug g) m w =
      ∑ m ∈ Finset.range (w.length + n + 1), ((n.choose m : ℕ) : ℤ_[p]) * npow (aug g) m w := by
    apply Finset.sum_subset
    · intro m hm; simp only [Finset.mem_range] at hm ⊢; omega
    · intro m _ hm
      simp only [Finset.mem_range] at hm
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  rw [e1, e2]

def isPadicUniformlyContinuous (F : ℤ_[p] → ℤ_[p]) : Prop :=
  ∀ m : ℕ, ∃ k : ℕ, ∀ a b : ℤ_[p], (p : ℤ_[p]) ^ k ∣ a - b → (p : ℤ_[p]) ^ m ∣ F a - F b

theorem isPadicUniformlyContinuous_const (c : ℤ_[p]) : isPadicUniformlyContinuous (fun _ : ℤ_[p] => c) :=
  fun _ => ⟨0, fun _ _ _ => by simp⟩

theorem isPadicUniformlyContinuous_add {F G : ℤ_[p] → ℤ_[p]} (hF : isPadicUniformlyContinuous F) (hG : isPadicUniformlyContinuous G) :
    isPadicUniformlyContinuous (fun a => F a + G a) := by
  intro m
  obtain ⟨k1, h1⟩ := hF m
  obtain ⟨k2, h2⟩ := hG m
  refine ⟨max k1 k2, fun a b h => ?_⟩
  rw [show F a + G a - (F b + G b) = (F a - F b) + (G a - G b) by ring]
  exact dvd_add (h1 a b ((pow_dvd_pow _ (le_max_left _ _)).trans h))
    (h2 a b ((pow_dvd_pow _ (le_max_right _ _)).trans h))

theorem isPadicUniformlyContinuous_mul {F G : ℤ_[p] → ℤ_[p]} (hF : isPadicUniformlyContinuous F) (hG : isPadicUniformlyContinuous G) :
    isPadicUniformlyContinuous (fun a => F a * G a) := by
  intro m
  obtain ⟨k1, h1⟩ := hF m
  obtain ⟨k2, h2⟩ := hG m
  refine ⟨max k1 k2, fun a b h => ?_⟩
  rw [show F a * G a - F b * G b = F a * (G a - G b) + (F a - F b) * G b by ring]
  exact dvd_add (Dvd.dvd.mul_left (h2 a b ((pow_dvd_pow _ (le_max_right _ _)).trans h)) _)
    (Dvd.dvd.mul_right (h1 a b ((pow_dvd_pow _ (le_max_left _ _)).trans h)) _)

theorem isPadicUniformlyContinuous_neg {F : ℤ_[p] → ℤ_[p]} (hF : isPadicUniformlyContinuous F) : isPadicUniformlyContinuous (fun a => - F a) := by
  intro m
  obtain ⟨k, h⟩ := hF m
  refine ⟨k, fun a b hab => ?_⟩
  rw [show -F a - -F b = -(F a - F b) by ring]
  exact (h a b hab).neg_right

theorem isPadicUniformlyContinuous_sum {α : Type} (s : Finset α) {F : α → ℤ_[p] → ℤ_[p]} (h : ∀ i ∈ s, isPadicUniformlyContinuous (F i)) :
    isPadicUniformlyContinuous (fun a => ∑ i ∈ s, F i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPadicUniformlyContinuous_const (0 : ℤ_[p])
  | insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact isPadicUniformlyContinuous_add (h x (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isPadicUniformlyContinuous_comp_affine {F : ℤ_[p] → ℤ_[p]} (hF : isPadicUniformlyContinuous F) (c d : ℤ_[p]) :
    isPadicUniformlyContinuous (fun a => F (c * a + d)) := by
  intro m
  obtain ⟨k, h⟩ := hF m
  refine ⟨k, fun a b hab => h _ _ ?_⟩
  rw [show c * a + d - (c * b + d) = c * (a - b) by ring]
  exact hab.mul_left c

theorem padicInt_eq_zero_of_forall_pow_dvd₉ {x : ℤ_[p]} (h : ∀ m : ℕ, (p : ℤ_[p]) ^ m ∣ x) : x = 0 := by
  by_contra hx
  have := (PadicInt.mem_span_pow_iff_le_valuation x hx (x.valuation + 1)).1
    (Ideal.mem_span_singleton.2 (h _))
  omega

theorem eq_of_isPadicUniformlyContinuous_of_natCast {F G : ℤ_[p] → ℤ_[p]} (hF : isPadicUniformlyContinuous F) (hG : isPadicUniformlyContinuous G)
    (h : ∀ n : ℕ, F n = G n) (a : ℤ_[p]) : F a = G a := by
  rw [← sub_eq_zero]
  apply padicInt_eq_zero_of_forall_pow_dvd₉
  intro m
  obtain ⟨k1, h1⟩ := hF m
  obtain ⟨k2, h2⟩ := hG m
  have hN := Ideal.mem_span_singleton.1 (PadicInt.appr_spec (max k1 k2) a)
  set N := PadicInt.appr a (max k1 k2)
  rw [show F a - G a = (F a - F N) - (G a - G N) by rw [h N]; ring]
  exact dvd_sub (h1 _ _ ((pow_dvd_pow _ (le_max_left _ _)).trans hN))
    (h2 _ _ ((pow_dvd_pow _ (le_max_right _ _)).trans hN))

theorem exists_pow_dvd_ringChoose_sub (j m : ℕ) : ∃ k : ℕ, ∀ a b : ℤ_[p], (p : ℤ_[p]) ^ k ∣ a - b →
    (p : ℤ_[p]) ^ m ∣ Ring.choose a j - Ring.choose b j := by
  have hne : (j.factorial : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
  obtain ⟨u, hu⟩ : ∃ u : ℤ_[p]ˣ, (j.factorial : ℤ_[p]) =
      u * (p : ℤ_[p]) ^ (j.factorial : ℤ_[p]).valuation := ⟨_, PadicInt.unitCoeff_spec hne⟩
  set v := (j.factorial : ℤ_[p]).valuation
  refine ⟨m + v, fun a b hab => ?_⟩
  have hpoly : a - b ∣ (descPochhammer ℤ j).smeval a - (descPochhammer ℤ j).smeval b := by
    rw [← Polynomial.aeval_eq_smeval, ← Polynomial.aeval_eq_smeval, Polynomial.aeval_def,
      Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.eval_map]
    exact Polynomial.sub_dvd_eval_sub a b _
  rw [Ring.descPochhammer_eq_factorial_smul_choose, Ring.descPochhammer_eq_factorial_smul_choose,
    nsmul_eq_mul, nsmul_eq_mul, ← mul_sub, hu] at hpoly
  have h3 := hab.trans hpoly
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h4 : (p : ℤ_[p]) ^ v * (p : ℤ_[p]) ^ m ∣
      (p : ℤ_[p]) ^ v * ((u : ℤ_[p]) * (Ring.choose a j - Ring.choose b j)) := by
    rw [← pow_add, add_comm]
    convert h3 using 1
    ring
  exact u.isUnit.dvd_mul_left.1 ((mul_dvd_mul_iff_left (pow_ne_zero v hp0)).1 h4)

theorem exists_forall_le_pow_dvd_ringChoose_sub (n m : ℕ) : ∃ k : ℕ, ∀ j ≤ n, ∀ a b : ℤ_[p], (p : ℤ_[p]) ^ k ∣ a - b →
    (p : ℤ_[p]) ^ m ∣ Ring.choose a j - Ring.choose b j := by
  induction n with
  | zero =>
    obtain ⟨k, hk⟩ := exists_pow_dvd_ringChoose_sub (p := p) 0 m
    exact ⟨k, fun j hj => by obtain rfl : j = 0 := by omega
                             exact hk⟩
  | succ n ih =>
    obtain ⟨k1, h1⟩ := ih
    obtain ⟨k2, h2⟩ := exists_pow_dvd_ringChoose_sub (p := p) (n + 1) m
    refine ⟨max k1 k2, fun j hj a b h => ?_⟩
    rcases Nat.lt_or_ge j (n + 1) with hj' | hj'
    · exact h1 j (by omega) a b ((pow_dvd_pow _ (le_max_left _ _)).trans h)
    · obtain rfl : j = n + 1 := by omega
      exact h2 a b ((pow_dvd_pow _ (le_max_right _ _)).trans h)

theorem isPadicUniformlyContinuous_ringChoose (j : ℕ) : isPadicUniformlyContinuous (fun a : ℤ_[p] => Ring.choose a j) :=
  fun m => exists_pow_dvd_ringChoose_sub j m

theorem isPadicUniformlyContinuous_comp_of_dvd {F : ℤ_[p] → ℤ_[p]} (hF : isPadicUniformlyContinuous F) {φ : ℤ_[p] → ℤ_[p]}
    (hφ : ∀ a b, a - b ∣ φ a - φ b) : isPadicUniformlyContinuous (fun a => F (φ a)) := by
  intro m
  obtain ⟨k, h⟩ := hF m
  exact ⟨k, fun a b hab => h _ _ (hab.trans (hφ a b))⟩

def isCoeffwiseContinuous₂ (F : ℤ_[p] → NoncommPadicPowerSeries p ι) : Prop := ∀ u : List ι, isPadicUniformlyContinuous (fun a => F a u)

theorem isCoeffwiseContinuous_const (g : NoncommPadicPowerSeries p ι) : isCoeffwiseContinuous₂ (fun _ : ℤ_[p] => g) :=
  fun u => isPadicUniformlyContinuous_const (g u)

theorem isCoeffwiseContinuous_mul {F G : ℤ_[p] → NoncommPadicPowerSeries p ι} (hF : isCoeffwiseContinuous₂ F) (hG : isCoeffwiseContinuous₂ G) :
    isCoeffwiseContinuous₂ (fun a => mul (F a) (G a)) :=
  fun _ => isPadicUniformlyContinuous_sum _ fun _ _ => isPadicUniformlyContinuous_mul (hF _) (hG _)

theorem isCoeffwiseContinuous_aug {F : ℤ_[p] → NoncommPadicPowerSeries p ι} (hF : isCoeffwiseContinuous₂ F) : isCoeffwiseContinuous₂ (fun a => aug (F a)) := by
  intro u
  by_cases hu : u = []
  · have : (fun a => aug (F a) u) = fun _ => (0 : ℤ_[p]) := funext fun a => by simp [aug, hu]
    rw [this]; exact isPadicUniformlyContinuous_const 0
  · have : (fun a => aug (F a) u) = fun a => F a u := funext fun a => by simp [aug, hu]
    rw [this]; exact hF u

theorem isCoeffwiseContinuous_npow {F : ℤ_[p] → NoncommPadicPowerSeries p ι} (hF : isCoeffwiseContinuous₂ F) (n : ℕ) :
    isCoeffwiseContinuous₂ (fun a => npow (F a) n) := by
  induction n with
  | zero => exact isCoeffwiseContinuous_const one
  | succ n ih => exact isCoeffwiseContinuous_mul ih hF

theorem isCoeffwiseContinuous_padicIntPow (g : NoncommPadicPowerSeries p ι) : isCoeffwiseContinuous₂ (fun a => padicIntPow g a) :=
  fun _ => isPadicUniformlyContinuous_sum _ fun n _ => isPadicUniformlyContinuous_mul (isPadicUniformlyContinuous_ringChoose n) (isPadicUniformlyContinuous_const _)

theorem isCoeffwiseContinuous_comp_of_dvd {F : ℤ_[p] → NoncommPadicPowerSeries p ι} (hF : isCoeffwiseContinuous₂ F) {φ : ℤ_[p] → ℤ_[p]}
    (hφ : ∀ a b, a - b ∣ φ a - φ b) : isCoeffwiseContinuous₂ (fun a => F (φ a)) :=
  fun u => isPadicUniformlyContinuous_comp_of_dvd (hF u) hφ

theorem eq_of_isCoeffwiseContinuous_of_natCast {F G : ℤ_[p] → NoncommPadicPowerSeries p ι} (hF : isCoeffwiseContinuous₂ F) (hG : isCoeffwiseContinuous₂ G)
    (h : ∀ n : ℕ, F n = G n) (a : ℤ_[p]) : F a = G a :=
  funext fun u => eq_of_isPadicUniformlyContinuous_of_natCast (hF u) (hG u) (fun n => by rw [h n]) a

end NoncommPadicPowerSeries

end

end TameKummerData
