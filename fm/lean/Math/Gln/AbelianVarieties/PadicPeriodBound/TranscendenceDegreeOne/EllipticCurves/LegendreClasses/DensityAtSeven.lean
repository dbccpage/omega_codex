import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.LegendreFamily.IsogeniesTransportFrobenius

open Matrix
noncomputable section
namespace MumfordTateTateForms.LG.Sd
section
variable {F : Type} [Field F] {k : ℕ} {W : Submodule F (TensorCoordinates₂ 1 k F)} {a b : M2 F}
def tensorPowerLinearMap (k : ℕ) (a : M2 F) : TensorCoordinates₂ 1 k F →ₗ[F] TensorCoordinates₂ 1 k F where
  toFun := tp a
  map_add' x y := funext fun s => by simp [tp, slotwiseTensorAction, mul_add, Finset.sum_add_distrib]
  map_smul' r x := funext fun s => by simp [tp, slotwiseTensorAction, Finset.mul_sum, mul_left_comm]
theorem tensorPower_one_apply (c : TensorCoordinates₂ 1 k F) : tp 1 c = c := funext fun s => by
  unfold tp slotwiseTensorAction
  rw [Finset.sum_eq_single s]
  · simp
  · intro b _ h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i) (by exact one_apply_ne hi.symm)) _
  · simp
theorem tensor_power_action_mul_field (a b : M2 F) (c : TensorCoordinates₂ 1 k F) : tp (a * b) c = tp a (tp b c) := tensorPower_mul₃ a b c
theorem Stab.nmul (h : Stab W a) (h' : Stab W b) : Stab W (a * b) := fun c m => tensor_power_action_mul_field a b c ▸ h _ (h' c m)
theorem Stab.nsmul (h : Stab W a) (r : F) : Stab W (r • a) := fun c m => by
  have : tp (r • a) c = r ^ (2 * k) • tp a c := funext fun s => by
    simp [tp, slotwiseTensorAction, Finset.prod_mul_distrib, Finset.mul_sum, mul_assoc]
  exact this ▸ W.smul_mem _ (h c m)
theorem Stab.stabilizes_of_mul_eq_one (h : Stab W a) (e : b * a = 1) : Stab W b := fun c m => by
  have l : ∀ x : TensorCoordinates₂ 1 k F, tp b (tp a x) = x := fun x => by rw [← tensor_power_action_mul_field, e, tensorPower_one_apply]
  have i : Function.Injective ((tensorPowerLinearMap k a).restrict (p := W) (q := W) h) := fun x y q =>
    Subtype.ext (by rw [← l x.1, ← l y.1]; exact congrArg (tp b) (congrArg Subtype.val q))
  obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.1 i ⟨c, m⟩
  have : tp a x.1 = c := congrArg Subtype.val hx
  rw [← this, l]; exact x.2
end
section
variable {p : ℕ} [Fact p.Prime] {x y : ℂ_[p]}
theorem norm_add_eq_left_of_norm_lt₅ (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le]
theorem n_unit (h : ‖x‖ = 1) (h' : ‖y‖ < 1) : ‖x + y‖ = 1 := by rw [norm_add_eq_left_of_norm_lt₅ (h ▸ h'), h]
theorem n_le {r : ℝ} (h : ‖x‖ ≤ r) (h' : ‖y‖ ≤ r) : ‖x + y‖ ≤ r := (IsUltrametricDist.norm_add_le_max x y).trans (max_le h h')
theorem n_lt {r : ℝ} (h : ‖x‖ < r) (h' : ‖y‖ < r) : ‖x + y‖ < r := (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt h h')
theorem n_ext (z : ℚ_[p]) : ‖algebraMap ℚ_[p] ℂ_[p] z‖ = ‖z‖ := norm_algebraMap' _ z
theorem n_nat {n : ℕ} (h : ¬p ∣ n) : ‖(n : ℂ_[p])‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), n_ext, Padic.norm_natCast_eq_one_iff]
  exact (Nat.Prime.coprime_iff_not_dvd Fact.out).2 h
theorem n_p : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), n_ext, Padic.norm_p]
def nO (p : ℕ) [Fact p.Prime] : Subring ℂ_[p] where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' a b := by rw [Set.mem_setOf_eq, norm_mul]; exact mul_le_one₀ a (norm_nonneg _) b
  one_mem' := norm_one.le
  add_mem' := n_le
  zero_mem' := by simp
  neg_mem' a := by simpa using a
theorem n_mul_le (h : y ∈ nO p) : ‖x * y‖ ≤ ‖x‖ := by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) h
theorem n_of (h : x ∈ nO p) (h' : y ∈ nO p) (e : ‖x * y‖ = 1) : ‖x‖ = 1 := le_antisymm h (e ▸ n_mul_le h')
theorem exists_one_add_pow_sub_one_eq₂ (h : x ∈ nO p) (n : ℕ) : ∃ z ∈ nO p, (1 + x) ^ n - 1 = x * (n + x * z) := by
  induction n with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ n i =>
    obtain ⟨z, m, e⟩ := i
    exact ⟨z + n + x * z, add_mem (add_mem m (natCast_mem _ n)) (mul_mem h m), by push_cast; linear_combination (1 + x) * e⟩
end
macro "nmem" : tactic => `(tactic| repeat' first | assumption | exact ofNat_mem _ _ | exact one_mem _ | exact intCast_mem _ _ | apply add_mem | apply sub_mem | apply neg_mem | apply pow_mem | apply mul_mem)
theorem n_seven : ‖(7 : ℂ_[7])‖ = 7⁻¹ := by simpa using n_p (p := 7)
theorem n_root (n : ℕ) : n ≠ 0 → ∀ e : ℂ_[7], e ≠ 0 → ‖e‖ ^ 2 ≤ 7⁻¹ → (1 + e) ^ n ≠ 1 := by
  induction n using Nat.strong_induction_on with
  | _ n i =>
    intro n0 e e0 l q
    have l1 : ‖e‖ < 1 := by nlinarith [norm_nonneg e]
    have m : e ∈ nO 7 := l1.le
    by_cases d : 7 ∣ n
    · obtain ⟨c, rfl⟩ := d
      have z : (3 + 5 * e + 5 * e ^ 2 + 3 * e ^ 3 + e ^ 4) ∈ nO 7 := by nmem
      have u : ‖7 * (1 + e * (3 + 5 * e + 5 * e ^ 2 + 3 * e ^ 3 + e ^ 4))‖ = 7⁻¹ := by
        rw [norm_mul, n_unit norm_one ((n_mul_le z).trans_lt l1), n_seven, mul_one]
      have v : ‖7 * (1 + e * (3 + 5 * e + 5 * e ^ 2 + 3 * e ^ 3 + e ^ 4)) + (e ^ 2) ^ 3‖ = 7⁻¹ := by
        rw [norm_add_eq_left_of_norm_lt₅, u]; rw [u, norm_pow, norm_pow]
        exact (pow_le_pow_left₀ (by positivity) l 3).trans_lt (by norm_num)
      refine i c (by omega) (by omega) _ (mul_ne_zero e0 (norm_pos_iff.1 ((show (0 : ℝ) < 7⁻¹ by norm_num).trans_eq v.symm))) ?_ ?_
      · rw [norm_mul, v]; nlinarith [sq_nonneg ‖e‖]
      · rw [pow_mul] at q; convert q using 2; ring
    · obtain ⟨z, mz, h⟩ := exists_one_add_pow_sub_one_eq₂ m n
      rw [q, sub_self] at h
      have := n_unit (n_nat d) ((n_mul_le mz).trans_lt l1)
      rw [(mul_eq_zero.1 h.symm).resolve_left e0] at this; simp at this
theorem n_hyp7 {t x y : ℂ_[7]} (h : ‖t‖ = 1) (n : x * y ≠ 0) (l : ‖x * y‖ ≤ 7⁻¹) : Hyp (F := ℂ_[7]) !![t, x; y, t] := by
  obtain ⟨s, e⟩ := IsAlgClosed.exists_pow_nat_eq (x * y) two_pos
  rw [← e] at n l; rw [norm_pow] at l
  have l1 : ‖s‖ < 1 := by nlinarith [norm_nonneg s]
  have a := n_unit h l1
  have b := n_unit h (y := -s) (by rwa [norm_neg])
  have b0 : t + -s ≠ 0 := norm_pos_iff.1 (b ▸ one_pos)
  refine ⟨t + s, t + -s, (trace_fin_two_of _ _ _ _).trans (by ring), (det_fin_two_of _ _ _ _).trans (by linear_combination e),
    mul_ne_zero (norm_pos_iff.1 (a ▸ one_pos)) b0, fun m m0 q => n_root m m0 (2 * s / (t + -s))
      (div_ne_zero (mul_ne_zero two_ne_zero fun z => n (by simp [z])) b0) ?_ ?_⟩
  · rwa [norm_div, b, norm_mul, show ‖(2 : ℂ_[7])‖ = 1 by simpa using n_nat (p := 7) (n := 2) (by norm_num), div_one, one_mul]
  · rw [show 1 + 2 * s / (t + -s) = (t + s) / (t + -s) by field_simp; ring, div_pow, q, div_self (pow_ne_zero _ b0)]
theorem densityAtSeven_of_density (D : LegendreDensity) : DensityAtSeven := fun k W u φ H u0 i ⟨ha, hd, hc, he, b0, hb⟩ s => by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, φ = !![a, b; c, d] := ⟨_, _, _, _, eta_fin_two φ⟩
  change ‖a‖ = 1 at ha; change ‖d‖ = 1 at hd; change ‖c‖ = 1 at hc; change ‖a ^ 2 - d ^ 2‖ = 1 at he; change b ≠ 0 at b0; change ‖b‖ ≤ _ at hb
  have nz : ∀ {x : ℂ_[7]}, ‖x‖ = 1 → x ≠ 0 := fun h => norm_pos_iff.1 (h ▸ one_pos)
  have ad : ‖a * d‖ = 1 := by simp [ha, hd]
  have bc : ‖b * c‖ < 1 := by rw [norm_mul, hc]; linarith
  have t := n_unit ad bc
  have dt : a * d - b * c ≠ 0 := nz (sub_eq_add_neg (a * d) _ ▸ n_unit ad (by rwa [norm_neg]))
  have two : ‖(2 : ℂ_[7])‖ = 1 := by simpa using n_nat (p := 7) (n := 2) (by norm_num)
  have s1 : Stab W !![d, -b; -c, a] := by
    have := (s.stabilizes_of_mul_eq_one (b := (a * d - b * c)⁻¹ • !![d, -b; -c, a]) (by
      rw [smul_mul_assoc, mul_fin_two, one_fin_two]; ext x y; fin_cases x <;> fin_cases y <;> simp <;> field_simp <;> ring_nf <;> simp)).nsmul (a * d - b * c)
    rwa [smul_smul, mul_inv_cancel₀ dt, one_smul] at this
  have s2 : Stab W !![a, -b; -c, d] := by
    convert ((i.nmul s).nmul i).nsmul (u * u)⁻¹ using 1
    rw [mul_fin_two, mul_fin_two]; ext x y; fin_cases x <;> fin_cases y <;> simp <;> field_simp
  refine D _ k W !![a * d + b * c, -(2 * a * b); -(2 * c * d), a * d + b * c] !![a * d + b * c, -(2 * b * d); -(2 * a * c), a * d + b * c] H ?_ ?_
    (n_hyp7 t (by simp [nz ha, nz hd, nz hc, b0]) (by simpa [ha, hd, hc, two] using hb))
    (n_hyp7 t (by simp [nz ha, nz hd, nz hc, b0]) (by simpa [ha, hd, hc, two] using hb)) ?_
  · convert s2.nmul s1 using 1
    rw [mul_fin_two]; ext x y; fin_cases x <;> fin_cases y <;> simp <;> ring
  · convert s1.nmul s2 using 1
    rw [mul_fin_two]; ext x y; fin_cases x <;> fin_cases y <;> simp <;> ring
  · rw [mul_fin_two, mul_fin_two, det_fin_two]
    convert neg_ne_zero.2 (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (mul_ne_zero (show (4 : ℂ_[7]) ≠ 0 by norm_num) b0) (nz hc)) (nz he))) using 1
    simp only [Matrix.sub_apply, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]; ring

end MumfordTateTateForms.LG.Sd
