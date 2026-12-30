import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.VanishingCriterion.HaarDistribution

namespace AbsoluteGrothendieck.SecondMomentDistributions.DigitCellVanishingCriterion
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

def latticeDiagonalMap {ι : Type} (c : ι → ℤ_[p]) : Lat p ι →ₗ[ℤ_[p]] Lat p ι where
  toFun x := fun i => c i * x i
  map_add' x y := funext fun i => by simp [mul_add]
  map_smul' a x := funext fun i => by simp [smul_eq_mul]; ring

@[simp] theorem latticeDiagonalMap_apply {ι : Type} (c : ι → ℤ_[p]) (x : Lat p ι) (i : ι) :
    latticeDiagonalMap c x i = c i * x i := rfl

theorem iso_scale {ι : Type} [Fintype ι] (c : ι → ℤ_[p]) (hc : ∀ i, ‖c i‖ = 1) :
    preservesCongruences (fun x : Lat p ι => fun i => c i * x i) := by
  intro n x y
  simp only [← mul_sub, norm_mul, hc, one_mul]

theorem norm_U2 (b : ℤ_[p]) (hb : b ∈ U2 p) : ‖b‖ = 1 := by
  have h : ‖b - 1‖ < ‖(1 : ℤ_[p])‖ := by
    rw [norm_one]
    refine lt_of_le_of_lt hb ?_
    exact zpow_lt_one_of_neg₀ (by exact_mod_cast hp.out.one_lt) (by norm_num)
  rw [norm_eq_of_norm_sub_lt_ultrametric h, norm_one]

theorem cell_lev {ι : Type} (f : LocallyConstant (Lat p ι) ℂ_[p]) (n : ℕ) (a : Lat p ι)
    (h : IsInd p f (cell p n a)) : Lev p f n := by
  have key : ∀ x y : Lat p ι, (∀ i, ‖x i - y i‖ ≤ InvPrimePow₂ p n) → x ∈ cell p n a → y ∈ cell p n a := by
    intro x y hxy hx i
    have e : y i - a i = (y i - x i) + (x i - a i) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (hx i))
    rw [norm_sub_rev]; exact hxy i
  intro x y hxy
  have hyx : ∀ i, ‖y i - x i‖ ≤ InvPrimePow₂ p n := fun i => by rw [norm_sub_rev]; exact hxy i
  by_cases hx : x ∈ cell p n a
  · rw [(h x).1 hx, (h y).1 (key x y hxy hx)]
  · have hy : y ∉ cell p n a := fun hy => hx (key y x hyx hy)
    rw [(h x).2 hx, (h y).2 hy]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem isLocallyConstant_latticeReduction (n : ℕ) : IsLocallyConstant (latticeResidues (p := p) (ι := ι) n) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hpos : (0 : ℝ) < (p : ℝ) ^ (-(n : ℤ)) := zpow_pos (by exact_mod_cast hp.out.pos) _
  filter_upwards [Metric.ball_mem_nhds x hpos] with y hy
  rw [latticeReduction_eq_iff]
  rw [Metric.mem_ball, dist_pi_lt_iff hpos] at hy
  intro i
  have := hy i
  rw [dist_eq_norm] at this
  exact this.le

def residueCellIndicator₂ (n : ℕ) (r : ι → Fin (p ^ n)) : LocallyConstant (Lat p ι) ℂ_[p] :=
  ⟨fun x => if latticeResidues n x = r then 1 else 0,
    (isLocallyConstant_latticeReduction n).comp (fun k => if k = r then (1 : ℂ_[p]) else 0)⟩

@[simp] theorem χL_apply (n : ℕ) (r : ι → Fin (p ^ n)) (x : Lat p ι) :
    residueCellIndicator₂ n r x = if latticeResidues n x = r then 1 else 0 := rfl

theorem χL_lev (n : ℕ) (r : ι → Fin (p ^ n)) : Lev p (residueCellIndicator₂ n r) n := by
  intro x y h
  simp only [χL_apply, (latticeReduction_eq_iff n x y).2 h]

theorem H_χL (n : ℕ) (r : ι → Fin (p ^ n)) :
    haarDistribution (residueCellIndicator₂ n r) = ((p : ℂ_[p]) ^ (n * Fintype.card ι))⁻¹ := by
  rw [haarDistribution_eq_levelAverage _ n (χL_lev n r), levelAverage]
  simp only [χL_apply, latticeReduction_lift, Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_one]

abbrev wzγ : ℤ_[p] := 1 + (p : ℤ_[p]) ^ 2

theorem gamma_mem_U2 : wzγ (p := p) ∈ U2 p := by
  show ‖1 + (p : ℤ_[p]) ^ 2 - 1‖ ≤ _
  rw [add_sub_cancel_left, PadicInt.norm_p_pow]; rfl

theorem gamma_sq_mem_U2 : wzγ (p := p) ^ 2 ∈ U2 p := by
  show ‖(1 + (p : ℤ_[p]) ^ 2) ^ 2 - 1‖ ≤ _
  have e : (1 + (p : ℤ_[p]) ^ 2) ^ 2 - 1 = (p : ℤ_[p]) ^ 2 * (2 + (p : ℤ_[p]) ^ 2) := by ring
  rw [e, norm_mul, PadicInt.norm_p_pow]
  have := PadicInt.norm_le_one (2 + (p : ℤ_[p]) ^ 2)
  have h0 : (0 : ℝ) ≤ (p : ℝ) ^ (-(2 : ℕ) : ℤ) := by positivity
  calc (p : ℝ) ^ (-(2 : ℕ) : ℤ) * ‖2 + (p : ℤ_[p]) ^ 2‖ ≤ (p : ℝ) ^ (-(2 : ℕ) : ℤ) * 1 :=
        mul_le_mul_of_nonneg_left this h0
    _ = _ := by rw [mul_one]; rfl

theorem one_U2 : (1 : ℤ_[p]) ∈ U2 p := by
  show ‖(1 : ℤ_[p]) - 1‖ ≤ _
  rw [sub_self, norm_zero]; positivity

theorem padicInt_prime_sq_ne_zero : (p : ℤ_[p]) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)

theorem gamma_ne_one : wzγ (p := p) ≠ 1 := by
  intro h; apply padicInt_prime_sq_ne_zero (p := p); linear_combination h

theorem gamma_sq_ne_one : wzγ (p := p) ^ 2 ≠ 1 := by
  intro h
  have h2 : (2 + (p : ℤ_[p]) ^ 2) ≠ 0 := by
    have : ((2 + p ^ 2 : ℕ) : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
    simpa using this
  apply mul_ne_zero (padicInt_prime_sq_ne_zero (p := p)) h2
  linear_combination h

theorem gamma_sq_ne_gamma : wzγ (p := p) ^ 2 ≠ wzγ := by
  intro h
  have h1 : wzγ (p := p) ≠ 0 := by
    intro h0; have := norm_U2 _ (gamma_mem_U2 (p := p)); rw [h0, norm_zero] at this
    exact zero_ne_one this
  apply mul_ne_zero h1 (sub_ne_zero.2 (gamma_ne_one (p := p)))
  linear_combination h

theorem U2_norm_lt (b : ℤ_[p]) (hb : b ∈ U2 p) (x : ℤ_[p]) : ‖(b - 1) * x‖ < 1 := by
  rw [norm_mul]
  refine lt_of_le_of_lt (mul_le_mul hb (PadicInt.norm_le_one x) (norm_nonneg _) (by positivity)) ?_
  rw [mul_one]
  exact zpow_lt_one_of_neg₀ (by exact_mod_cast hp.out.one_lt) (by norm_num)

end
end AbsoluteGrothendieck.SecondMomentDistributions.DigitCellVanishingCriterion
