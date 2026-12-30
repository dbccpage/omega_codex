import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Defs

namespace AbsoluteGrothendieck.SecondMomentDistributions.DigitCellVanishingCriterion
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

def padicDigits (n : ℕ) (x : ℤ_[p]) : ℕ := (PadicInt.toZModPow n x).val

instance instNeZeroPrimePowDigits (n : ℕ) : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩

theorem padicDigits_lt (n : ℕ) (x : ℤ_[p]) : padicDigits n x < p ^ n := ZMod.val_lt _

theorem padicDigits_natCast_eq_mod (n c : ℕ) : padicDigits n (c : ℤ_[p]) = c % p ^ n := by
  simp [padicDigits, map_natCast, ZMod.val_natCast]

theorem padicDigits_natCast_of_lt (n a : ℕ) (ha : a < p ^ n) : padicDigits n (a : ℤ_[p]) = a := by
  rw [padicDigits_natCast_eq_mod, Nat.mod_eq_of_lt ha]

theorem toZModPow_eq_iff_norm_sub_le_zpow (n : ℕ) (x y : ℤ_[p]) :
    PadicInt.toZModPow n x = PadicInt.toZModPow n y ↔ ‖x - y‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
    map_sub, sub_eq_zero]

theorem padicDigits_eq_iff (n : ℕ) (x y : ℤ_[p]) :
    padicDigits n x = padicDigits n y ↔ ‖x - y‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  rw [← toZModPow_eq_iff_norm_sub_le_zpow, padicDigits, padicDigits, (ZMod.val_injective (p ^ n)).eq_iff]

theorem norm_sub_padicDigits_le (n : ℕ) (x : ℤ_[p]) :
    ‖x - (padicDigits n x : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  rw [← toZModPow_eq_iff_norm_sub_le_zpow, map_natCast, padicDigits, ZMod.natCast_zmod_val]

theorem padicDigits_eq_succ_mod (n : ℕ) (x : ℤ_[p]) : padicDigits n x = padicDigits (n + 1) x % p ^ n := by
  rw [← padicDigits_natCast_eq_mod, padicDigits_eq_iff]
  refine (norm_sub_padicDigits_le (n + 1) x).trans ?_
  exact zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_lt.le) (by omega)

theorem isLocallyConstant_padicDigits (n : ℕ) : IsLocallyConstant (padicDigits (p := p) n) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hpos : (0 : ℝ) < (p : ℝ) ^ (-(n : ℤ)) := zpow_pos (by exact_mod_cast hp.out.pos) _
  filter_upwards [Metric.ball_mem_nhds x hpos] with y hy
  rw [padicDigits_eq_iff]
  rw [Metric.mem_ball, dist_eq_norm] at hy
  exact hy.le

def residueCellIndicator (n a : ℕ) : LocallyConstant ℤ_[p] ℂ_[p] :=
  ⟨fun x => if padicDigits n x = a then 1 else 0, (isLocallyConstant_padicDigits n).comp (fun k => if k = a then (1 : ℂ_[p]) else 0)⟩

@[simp] theorem residueCellIndicator_apply (n a : ℕ) (x : ℤ_[p]) :
    residueCellIndicator (p := p) n a x = if padicDigits n x = a then 1 else 0 := rfl

theorem χ_ind (n a : ℕ) : IsInd p (residueCellIndicator n a) {x | padicDigits n x = a} := by
  intro x
  constructor
  · intro h; simp only [Set.mem_ofPred_eq] at h; simp [h]
  · intro h; simp only [Set.mem_ofPred_eq] at h; simp [h]

theorem locallyConstant_sum_apply {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (g : ι → LocallyConstant X ℂ_[p]) (x : X) : (∑ i ∈ s, g i) x = ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, LocallyConstant.add_apply, ih]

theorem residueCellIndicator_eq_zero (n a : ℕ) (ha : p ^ n ≤ a) : residueCellIndicator (p := p) n a = 0 := by
  ext x
  have := padicDigits_lt n x
  simp only [residueCellIndicator_apply, LocallyConstant.coe_zero, Pi.zero_apply]
  rw [if_neg (by omega)]

theorem residueCellIndicator_eq_sum (n a : ℕ) : residueCellIndicator (p := p) n a =
    ∑ c ∈ (Finset.range (p ^ (n + 1))).filter (fun c => c % p ^ n = a), residueCellIndicator (n + 1) c := by
  ext x
  rw [locallyConstant_sum_apply]
  simp only [residueCellIndicator_apply]
  rw [Finset.sum_ite_eq]
  have e : (padicDigits (n + 1) x ∈ (Finset.range (p ^ (n + 1))).filter (fun c => c % p ^ n = a)) ↔
      padicDigits n x = a := by
    rw [Finset.mem_filter, Finset.mem_range, ← padicDigits_eq_succ_mod]; simp [padicDigits_lt]
  by_cases h : padicDigits n x = a
  · rw [if_pos h, if_pos (e.2 h)]
  · rw [if_neg h, if_neg (fun h' => h (e.1 h'))]

theorem exists_level_padicDigits (f : LocallyConstant ℤ_[p] ℂ_[p]) :
    ∃ n : ℕ, ∀ x y, padicDigits n x = padicDigits n y → f x = f y := by
  obtain ⟨δ, hδ, hc⟩ := lebesgue_number_lemma_of_metric (isCompact_univ (X := ℤ_[p]))
    (c := fun y : ℤ_[p] => {x | f x = f y}) (fun y => f.isLocallyConstant.isOpen_fiber _)
    (fun x _ => Set.mem_iUnion.2 ⟨x, rfl⟩)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (p : ℝ) ^ (-(n : ℤ)) < δ := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt) : (p : ℝ)⁻¹ < 1)
    exact ⟨n, by rw [zpow_neg, zpow_natCast, ← inv_pow]; exact hn⟩
  refine ⟨n, fun x y hxy => ?_⟩
  obtain ⟨z, hz⟩ := hc x (Set.mem_univ _)
  have hx : x ∈ Metric.ball x δ := Metric.mem_ball_self hδ
  have hy : y ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
    exact lt_of_le_of_lt ((padicDigits_eq_iff n x y).1 hxy) hn
  have h1 : f x = f z := hz hx
  have h2 : f y = f z := hz hy
  rw [h1, h2]

theorem eq_sum_smul_residueCellIndicator (n : ℕ) (f : LocallyConstant ℤ_[p] ℂ_[p])
    (hf : ∀ x y, padicDigits n x = padicDigits n y → f x = f y) :
    f = ∑ a ∈ Finset.range (p ^ n), f (a : ℤ_[p]) • residueCellIndicator n a := by
  ext x
  rw [locallyConstant_sum_apply]
  simp only [LocallyConstant.coe_smul, Pi.smul_apply, residueCellIndicator_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (padicDigits_lt n x))]
  exact hf _ _ (padicDigits_natCast_of_lt n _ (padicDigits_lt n x)).symm

end
end AbsoluteGrothendieck.SecondMomentDistributions.DigitCellVanishingCriterion
