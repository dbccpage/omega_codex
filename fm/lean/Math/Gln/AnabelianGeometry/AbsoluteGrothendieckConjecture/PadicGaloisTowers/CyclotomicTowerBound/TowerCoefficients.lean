import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicTowerBound.Basic

noncomputable section

namespace AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Finset

variable {p : ℕ} [hp : Fact (Nat.Prime p)] {ζ : ℕ → ℂ_[p]}

theorem compatible_roots_pow_sub (hc : ∀ j, ζ (j + 1) ^ p = ζ j) {j m : ℕ} (h : j ≤ m) :
    ζ m ^ (p ^ (m - j)) = ζ j := by
  have := compatible_roots_pow_add hc j (m - j)
  rwa [Nat.add_sub_cancel' h] at this

theorem coeff_eq_zero_of_sum_mul_pow_eq_zero (hT : isCyclotomicPowerBasisTower p ζ) {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) (c : ℕ → ℂ_[p])
    (hc : ∀ i, c i ∈ completedMaxUnramifiedAdjoin p (ζ j)) (h0 : ∑ i ∈ range (p ^ (m - j)), c i * ζ m ^ i = 0) :
    ∀ i < p ^ (m - j), c i = 0 := by
  intro i hi
  have := (hT j m hj hjm).1 (fun i => c i) (fun i => hc i) (by rw [Finset.sum_range] at h0; exact h0)
  exact this ⟨i, hi⟩

theorem exists_eq_sum_mul_pow_norm_coeff_le (hT : isCyclotomicPowerBasisTower p ζ) {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) {y : ℂ_[p]}
    (hy : y ∈ completedMaxUnramifiedAdjoin p (ζ m)) :
    ∃ c : ℕ → ℂ_[p], (∀ i, c i ∈ completedMaxUnramifiedAdjoin p (ζ j)) ∧
      y = ∑ i ∈ range (p ^ (m - j)), c i * ζ m ^ i ∧ ∀ i, ‖c i‖ ≤ p * ‖y‖ := by
  obtain ⟨c, hc, hy, hn⟩ := (hT j m hj hjm).2 y hy
  refine ⟨fun i => if h : i < p ^ (m - j) then c ⟨i, h⟩ else 0, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs
    · exact hc _
    · exact zero_mem _
  · rw [hy, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [dif_pos i.2, Fin.eta]
  · intro i
    dsimp only
    split_ifs
    · exact hn _
    · rw [norm_zero]; positivity

def hasNoConstantTerm (ζ : ℕ → ℂ_[p]) (j m : ℕ) (v : ℂ_[p]) : Prop :=
  ∃ c : ℕ → ℂ_[p], (∀ i, c i ∈ completedMaxUnramifiedAdjoin p (ζ j)) ∧ c 0 = 0 ∧
    v = ∑ i ∈ range (p ^ (m - j)), c i * ζ m ^ i

theorem hasNoConstantTerm_zero (j m : ℕ) : hasNoConstantTerm ζ j m 0 :=
  ⟨fun _ => 0, fun _ => zero_mem _, rfl, by simp⟩

theorem hasNoConstantTerm_add {j m : ℕ} {v w : ℂ_[p]} (hv : hasNoConstantTerm ζ j m v) (hw : hasNoConstantTerm ζ j m w) :
    hasNoConstantTerm ζ j m (v + w) := by
  obtain ⟨c, hc, h0, rfl⟩ := hv
  obtain ⟨d, hd, h0', rfl⟩ := hw
  refine ⟨fun i => c i + d i, fun i => add_mem (hc i) (hd i), by simp [h0, h0'], ?_⟩
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (add_mul _ _ _).symm

theorem hasNoConstantTerm_mul {j m : ℕ} {a v : ℂ_[p]} (ha : a ∈ completedMaxUnramifiedAdjoin p (ζ j)) (hv : hasNoConstantTerm ζ j m v) :
    hasNoConstantTerm ζ j m (a * v) := by
  obtain ⟨c, hc, h0, rfl⟩ := hv
  refine ⟨fun i => a * c i, fun i => mul_mem ha (hc i), by simp [h0], ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

theorem hasNoConstantTerm_neg {j m : ℕ} {v : ℂ_[p]} (hv : hasNoConstantTerm ζ j m v) : hasNoConstantTerm ζ j m (-v) := by
  have := hasNoConstantTerm_mul (neg_mem (one_mem (completedMaxUnramifiedAdjoin p (ζ j)))) hv
  rwa [neg_one_mul] at this

theorem hasNoConstantTerm_sub {j m : ℕ} {v w : ℂ_[p]} (hv : hasNoConstantTerm ζ j m v) (hw : hasNoConstantTerm ζ j m w) :
    hasNoConstantTerm ζ j m (v - w) := by
  rw [sub_eq_add_neg]
  exact hasNoConstantTerm_add hv (hasNoConstantTerm_neg hw)

theorem hasNoConstantTerm_sum {j m : ℕ} (s : Finset ℕ) (f : ℕ → ℂ_[p]) (hf : ∀ i ∈ s, hasNoConstantTerm ζ j m (f i)) :
    hasNoConstantTerm ζ j m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact hasNoConstantTerm_zero j m
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasNoConstantTerm_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem hasNoConstantTerm_unique (hT : isCyclotomicPowerBasisTower p ζ) {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) {r : ℂ_[p]}
    (hr : r ∈ completedMaxUnramifiedAdjoin p (ζ j)) (hV : hasNoConstantTerm ζ j m r) : r = 0 := by
  obtain ⟨c, hc, h0, hr'⟩ := hV
  have hpos : 0 < p ^ (m - j) := pow_pos hp.out.pos _
  have key := coeff_eq_zero_of_sum_mul_pow_eq_zero hT hj hjm (fun i => c i - if i = 0 then r else 0)
    (fun i => by
      split_ifs
      · exact sub_mem (hc i) hr
      · rw [sub_zero]; exact hc i)
    (by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_range, hpos, if_true, pow_zero, mul_one]
      rw [← hr', sub_self]) 0 hpos
  simpa [h0] using key

theorem hasNoConstantTerm_pow (hc : ∀ j, ζ (j + 1) ^ p = ζ j) {j m : ℕ} (hjm : j ≤ m) {a : ℂ_[p]}
    (ha : a ∈ completedMaxUnramifiedAdjoin p (ζ j)) {e : ℕ} (he : ¬ p ^ (m - j) ∣ e) :
    hasNoConstantTerm ζ j m (a * ζ m ^ e) := by
  have hN : 0 < p ^ (m - j) := pow_pos hp.out.pos _
  refine ⟨fun i => if i = e % p ^ (m - j) then a * ζ j ^ (e / p ^ (m - j)) else 0, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs
    · exact mul_mem ha (pow_mem (self_mem_adjoinUnramifiedClosure _) _)
    · exact zero_mem _
  · dsimp only
    rw [if_neg]
    intro h
    exact he (Nat.dvd_of_mod_eq_zero h.symm)
  · simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range, Nat.mod_lt e hN, if_true]
    rw [← compatible_roots_pow_sub hc hjm, ← pow_mul, mul_assoc, ← pow_add, Nat.div_add_mod]

theorem hasNoConstantTerm_smul (hζ : ∀ j, IsPrimitiveRoot (ζ j) (p ^ j)) (hc : ∀ j, ζ (j + 1) ^ p = ζ j)
    {j m : ℕ} (hjm : j ≤ m) (γ : padicInertiaSubgroup p) {v : ℂ_[p]} (hv : hasNoConstantTerm ζ j m v) :
    hasNoConstantTerm ζ j m (γ • v) := by
  obtain ⟨c, hcm, h0, rfl⟩ := hv
  have hu := ZMod.val_coe_unit_coprime
    (Units.map (PadicInt.toZModPow m : ℤ_[p] →+* ZMod (p ^ m)).toMonoidHom (inertiaCyclotomicChar p γ))
  rw [Units.coe_map] at hu
  have hu' : Nat.Coprime (PadicInt.toZModPow m (inertiaCyclotomicChar p γ : ℤ_[p])).val (p ^ m) := hu
  have hcop : Nat.Coprime (p ^ (m - j)) (PadicInt.toZModPow m (inertiaCyclotomicChar p γ : ℤ_[p])).val :=
    Nat.Coprime.symm (Nat.Coprime.coprime_dvd_right (pow_dvd_pow p (Nat.sub_le m j)) hu')
  have hs : γ • ∑ i ∈ range (p ^ (m - j)), c i * ζ m ^ i =
      ∑ i ∈ range (p ^ (m - j)), γ • (c i * ζ m ^ i) :=
    Finset.smul_sum (r := (γ : padicAbsGaloisGroup p))
  rw [hs]
  apply hasNoConstantTerm_sum
  intro i hi
  rw [padicInertiaSubgroup_smul_mul₂, inertia_smul_pow, inertiaCyclotomicChar_cyc m (ζ m) (hζ m).pow_eq_one γ, ← pow_mul]
  by_cases h : i = 0
  · subst h
    rw [h0, padicInertiaSubgroup_smul_zero₄, zero_mul]
    exact hasNoConstantTerm_zero j m
  · apply hasNoConstantTerm_pow hc hjm (smul_mem_adjoinUnramifiedClosure hζ γ j (hcm i))
    intro hd
    have := Nat.Coprime.dvd_of_dvd_mul_left hcop (by rwa [mul_comm] at hd)
    exact h (Nat.eq_zero_of_dvd_of_lt this (Finset.mem_range.1 hi))

theorem hasNoConstantTerm_up (hc : ∀ j, ζ (j + 1) ^ p = ζ j) {i m : ℕ} (him : i + 1 ≤ m) {v : ℂ_[p]}
    (hv : hasNoConstantTerm ζ i (i + 1) v) : hasNoConstantTerm ζ i m v := by
  obtain ⟨c, hcm, h0, rfl⟩ := hv
  rw [Nat.add_sub_cancel_left, pow_one]
  apply hasNoConstantTerm_sum
  intro k hk
  by_cases h : k = 0
  · subst h
    rw [h0, zero_mul]
    exact hasNoConstantTerm_zero i m
  · rw [← compatible_roots_pow_sub hc him, ← pow_mul]
    apply hasNoConstantTerm_pow hc (by omega) (hcm k)
    intro hd
    have e1 : m - i = m - (i + 1) + 1 := by omega
    rw [e1, pow_succ', mul_comm (p ^ (m - (i + 1))) k] at hd
    have hd' := Nat.dvd_of_mul_dvd_mul_right (pow_pos hp.out.pos _) hd
    exact h (Nat.eq_zero_of_dvd_of_lt hd' (Finset.mem_range.1 hk))

theorem hasNoConstantTerm_down (hT : isCyclotomicPowerBasisTower p ζ) (hc : ∀ j, ζ (j + 1) ^ p = ζ j) {i m : ℕ} (hi : 1 ≤ i)
    (him : i + 1 ≤ m) {v : ℂ_[p]} (hv : hasNoConstantTerm ζ (i + 1) m v) : hasNoConstantTerm ζ i m v := by
  obtain ⟨c, hcm, h0, rfl⟩ := hv
  apply hasNoConstantTerm_sum
  intro l hl
  by_cases h : l = 0
  · subst h
    rw [h0, zero_mul]
    exact hasNoConstantTerm_zero i m
  · obtain ⟨d, hd, hcl, -⟩ := exists_eq_sum_mul_pow_norm_coeff_le hT hi (by omega : i ≤ i + 1) (hcm l)
    rw [hcl, Nat.add_sub_cancel_left, pow_one, Finset.sum_mul]
    apply hasNoConstantTerm_sum
    intro k hk
    rw [← compatible_roots_pow_sub hc him, ← pow_mul, mul_assoc, ← pow_add]
    apply hasNoConstantTerm_pow hc (by omega) (hd k)
    intro hdv
    have e1 : m - i = m - (i + 1) + 1 := by omega
    rw [e1, pow_succ] at hdv
    have h2 : p ^ (m - (i + 1)) ∣ p ^ (m - (i + 1)) * k + l :=
      (Dvd.intro _ rfl).trans hdv
    have h3 : p ^ (m - (i + 1)) ∣ l := (Nat.dvd_add_right (Dvd.intro _ rfl)).1 h2
    exact h (Nat.eq_zero_of_dvd_of_lt h3 (Finset.mem_range.1 hl))

end AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower
