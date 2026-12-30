import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.Statements

noncomputable section
namespace ProPGrothendieck.MarkedLine
open NoncommPowerSeries
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {B : Type} [Ring B] [Algebra ℤ_[p] B]
def evE (b : Fin n → B) : ℕ → NoncommPowerSeries p n → B
  | 0, _ => 0
  | N + 1, f => f [] • 1 + ∑ a, b a * evE b N (dl a f)
theorem ev_lin (b : Fin n → B) (N : ℕ) : ∀ (c : ℤ_[p]) (f g : NoncommPowerSeries p n), evE b N (c • f + g) = c • evE b N f + evE b N g := by
  induction N with
  | zero => simp [evE]
  | succ N ih =>
    intro c f g
    have : ∀ a, dl a (c • f + g) = c • dl a f + dl a g := fun _ => rfl
    simp only [evE, this, ih, noncommSeries_add_apply, noncommSeries_smul_apply, mul_add, Finset.sum_add_distrib, add_smul, mul_smul, smul_add, mul_smul_comm, Finset.smul_sum]
    abel
theorem leftDeriv_mem_lengthIdeal_of_mem_succ {j : ℕ} {f : NoncommPowerSeries p n} (h : f ∈ J p n (j + 1)) (a) : dl a f ∈ J p n j := fun w hw => h (a :: w) (by simpa using hw)
theorem ev_zero (b : Fin n → B) (N : ℕ) : ∀ f ∈ J p n N, evE b N f = 0 := by
  induction N with
  | zero => simp [evE]
  | succ N ih => intro f h; simp [evE, h [] (by simp), fun a => ih _ (leftDeriv_mem_lengthIdeal_of_mem_succ h a)]
def evL (b : Fin n → B) (N : ℕ) : NoncommPowerSeries p n →ₗ[ℤ_[p]] B where
  toFun := evE b N
  map_add' f g := by simpa using ev_lin b N 1 f g
  map_smul' c f := by simpa [ev_zero b N 0 (zero_mem (J p n N))] using ev_lin b N c f 0
theorem ev_one (b : Fin n → B) (N : ℕ) : evE b (N + 1) (1 : NoncommPowerSeries p n) = 1 := by
  have : ∀ a, dl a (1 : NoncommPowerSeries p n) = 0 := fun _ => rfl
  simp [evE, this, ev_zero b N 0 (zero_mem (J p n N))]
theorem ev_X (b : Fin n → B) (N : ℕ) (i) : evE b (N + 2) (X i : NoncommPowerSeries p n) = b i := by
  rw [evE]; simp [leftDeriv_X, apply_ite (evE b (N + 1)), ev_one, ev_zero b _ 0 (zero_mem (J p n (N + 1)))]
section
variable {b : Fin n → B} {I : ℕ → Submodule ℤ_[p] B} (h0 : ∀ x, x ∈ I 0) (h1 : ∀ N a, ∀ x ∈ I N, b a * x ∈ I (N + 1))
include h0 h1
theorem ev_stab (N : ℕ) : ∀ M, N ≤ M → ∀ f : NoncommPowerSeries p n, evE b N f - evE b M f ∈ I N := by
  induction N with
  | zero => exact fun _ _ _ => h0 _
  | succ N ih =>
    rintro (_ | M) h f
    · omega
    simp only [evE, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← mul_sub]
    exact sum_mem fun a _ => h1 _ _ _ (ih _ (by omega) _)
theorem ev_mul (M N : ℕ) (g : NoncommPowerSeries p n) : N ≤ M → ∀ f : NoncommPowerSeries p n, evE b N (f * g) - evE b N f * evE b M g ∈ I N := by
  induction N with
  | zero => exact fun _ _ => h0 _
  | succ N ih =>
    intro h f
    convert add_mem ((I _).smul_mem (f []) (ev_stab h0 h1 _ _ h g)) (sum_mem fun a (_ : a ∈ Finset.univ) => h1 _ a _ (ih (by omega) (dl a f))) using 1
    simp only [evE, leftDeriv_mul, ev_lin, mul_nil, mul_add, mul_sub, add_mul, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_mul, Finset.smul_sum, mul_smul_comm, smul_mul_assoc, one_mul, mul_smul, mul_assoc]
    abel
end
theorem ev_nil (b : Fin n → B) (N : ℕ) (h : ∀ w : List (Fin n), w.length = N → (w.map b).prod = 0) :
    ∃ ev : NoncommPowerSeries p n →ₐ[ℤ_[p]] B, (∀ i, ev (X i) = b i) ∧ ∀ f ∈ J p n N, ev f = 0 := by
  let I : ℕ → Submodule ℤ_[p] B := fun k => ⨅ w : List (Fin n), ⨅ _ : w.length + k = N, (LinearMap.mulLeft ℤ_[p] (w.map b).prod).ker
  have hI : ∀ k x, x ∈ I k ↔ ∀ w : List (Fin n), w.length + k = N → (w.map b).prod * x = 0 := by simp [I]
  have h0 : ∀ x, x ∈ I 0 := fun x => (hI _ _).2 fun w hw => by rw [h w hw, zero_mul]
  have h1 : ∀ k a, ∀ x ∈ I k, b a * x ∈ I (k + 1) := fun k a x hx => (hI _ _).2 fun w hw => by
    simpa [mul_assoc] using (hI _ _).1 hx (w ++ [a]) (by simp; omega)
  have hN : ∀ x y, x - y ∈ I N → x = y := fun x y hx => by simpa [sub_eq_zero] using (hI _ _).1 hx [] (by simp)
  exact ⟨AlgHom.ofLinearMap (evL b N) ((hN _ _ (ev_stab h0 h1 N _ N.le_succ 1)).trans (ev_one b N)) fun f g => hN _ _ (ev_mul h0 h1 N N g le_rfl f),
    fun i => (hN _ _ (ev_stab h0 h1 N _ (N.le_add_right 2) (X i))).trans (ev_X b N i), ev_zero b N⟩
theorem ev_unit (f : NoncommPowerSeries p n) (h : f [] = 1) : IsUnit f := by
  have hu : ∀ k, (1 - f) ^ k ∈ J p n k := fun k => by
    induction k with
    | zero => exact J_zero _
    | succ k ih => rw [pow_succ]; exact J_mul ih (J_one.2 (by simp [h]))
  let g : NoncommPowerSeries p n := fun w => (∑ k ∈ Finset.range (w.length + 1), (1 - f) ^ k : NoncommPowerSeries p n) w
  have hg : ∀ N, g - ∑ k ∈ Finset.range N, (1 - f) ^ k ∈ J p n N := fun N w hw => by
    rw [noncommSeries_sub_apply, sub_eq_zero]; simp only [g, noncommSeries_sum_apply]
    exact Finset.sum_subset (Finset.range_mono hw) fun k _ hk => hu k w (by simpa using hk)
  refine ⟨⟨f, g, sub_eq_zero.1 (J_inf fun N => ?_), sub_eq_zero.1 (J_inf fun N => ?_)⟩, rfl⟩
  · have := mul_neg_geom_sum (1 - f) N
    rw [sub_sub_cancel] at this
    convert sub_mem (J_mul_left f (hg N)) (hu N) using 1
    rw [mul_sub, this]; abel
  · have := geom_sum_mul_neg (1 - f) N
    rw [sub_sub_cancel] at this
    convert sub_mem (J_mul_right (hg N) f) (hu N) using 1
    rw [sub_mul, this]; abel
theorem ev_cont (g : Fin n → NoncommPowerSeries p n) (N : ℕ) : Continuous (evE g N : NoncommPowerSeries p n → NoncommPowerSeries p n) := by
  induction N with
  | zero => exact continuous_const
  | succ N ih => exact ((continuous_noncommSeries_apply []).smul continuous_const).add (continuous_finsetSum _ fun a _ => continuous_const.mul (ih.comp (continuous_noncommSeries_iff.2 fun w => continuous_noncommSeries_apply (a :: w))))
theorem ev_split (f : NoncommPowerSeries p n) : f = f [] • 1 + ∑ a, X a * dl a f := noncommSeries_ext fun w => by
  cases w <;> simp [noncommSeries_sum_apply, X_mul_cons]
theorem ev_main : NoncommPowerSeriesSubstitution := by
  intro p _ n
  refine ⟨fun g hg => ?_, fun B _ _ => ev_nil, ev_unit⟩
  have h1 : ∀ N a, ∀ x ∈ J p n N, g a * x ∈ J p n (N + 1) := fun N a x hx => add_comm 1 N ▸ J_mul (hg a) hx
  let L : NoncommPowerSeries p n →ₗ[ℤ_[p]] NoncommPowerSeries p n := ⟨⟨fun f w => evL g (w.length + 1) f w, fun _ _ => noncommSeries_ext fun w => by simp; rfl⟩, fun _ _ => noncommSeries_ext fun w => by simp; rfl⟩
  have hL : ∀ N f, L f - evE g N f ∈ J p n N := fun N f w hw => ev_stab J_zero h1 _ N hw f w (Nat.lt_succ_self _)
  let S := AlgHom.ofLinearMap L (noncommSeries_ext fun w => congrFun (ev_one g w.length) w) fun f f' => sub_eq_zero.1 (J_inf fun N => by
    convert sub_mem (sub_mem (add_mem (hL N (f * f')) (ev_mul J_zero h1 N N f' le_rfl f)) (J_mul_right (hL N f) (evE g N f'))) (J_mul_left (L f) (hL N f')) using 1
    noncomm_ring)
  have hX : ∀ i, S (X i) = g i := fun i => sub_eq_zero.1 (J_inf fun N => J_mono (N.le_add_right 2) (ev_X (p := p) g N i ▸ hL (N + 2) (X i)))
  have hJ : ∀ j, ∀ f ∈ J p n j, S f ∈ J p n j := fun j f hf => by simpa [S, ev_zero g j f hf] using hL j f
  refine ⟨S, continuous_noncommSeries_iff.2 fun w => ((continuous_noncommSeries_apply w).comp (ev_cont g (w.length + 1)) :), hX, hJ, fun la hl j => ?_⟩
  induction j with
  | zero => exact fun f _ => J_one.2 (by simpa [S, evE] using J_one.1 (hL 1 f))
  | succ j ih =>
    intro f hf
    rw [ev_split f, hf [] (by simp), zero_smul, zero_add, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine sum_mem fun a _ => ?_
    have k1 := J_mul (hl a) (hJ j _ (leftDeriv_mem_lengthIdeal_of_mem_succ hf a))
    have k2 := (J p n _).smul_mem la (J_mul (X_mem a) (ih _ (leftDeriv_mem_lengthIdeal_of_mem_succ hf a)))
    rw [add_comm] at k1 k2
    convert add_mem k1 k2 using 1
    simp only [map_mul, hX, sub_mul, mul_sub, smul_sub, smul_mul_assoc, mul_smul_comm, pow_succ', mul_smul]
    abel
end ProPGrothendieck.MarkedLine
