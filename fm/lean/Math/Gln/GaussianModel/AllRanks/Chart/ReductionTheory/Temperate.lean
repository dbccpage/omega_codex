import Mathlib
import Gln.GaussianModel.AllRanks.Limit.BoundedFamilies

noncomputable section

namespace Grand.Tube

open Limit Set Filter Topology
open scoped ContDiff

variable {ι κ : Type*} {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {R R' : ι → ℝ} {f f' : ι → E → F}

structure Temperate (R : ι → ℝ) (f : ι → E → F) : Prop where
  smooth (i) : ContDiff ℝ ∞ (f i)
  bound (r : ℕ) : ∃ C : ℕ, ∀ i x, ‖iteratedFDeriv ℝ r (f i) x‖ ≤ (big (R i) + ‖x‖) ^ C

omit [NormedSpace ℝ E] in
theorem two_le_big_add (r : ℝ) (x : E) : 2 ≤ big r + ‖x‖ := by linarith [two_le_big r, norm_nonneg x]

theorem pow_le_pow_two {T : ℝ} (h : 2 ≤ T) {a b : ℕ} (l : a ≤ b) : T ^ a ≤ T ^ b := pow_le_pow_right₀ (by linarith) l

theorem exists_le_pow (M : ℝ) : ∃ C : ℕ, ∀ T : ℝ, 2 ≤ T → M ≤ T ^ C :=
  (exists_le_big_pow M).imp fun _ h T t => big_eq t ▸ h T

theorem add_le_pow {T a b : ℝ} {k l : ℕ} (h : 2 ≤ T) (ha : a ≤ T ^ k) (hb : b ≤ T ^ l) : a + b ≤ T ^ (k + l + 1) := by
  have : 0 ≤ T ^ (k + l) := by positivity
  rw [pow_succ]; nlinarith [pow_le_pow_two h (k.le_add_right l), pow_le_pow_two h (l.le_add_left k)]

namespace Temperate

theorem bound_le (h : Temperate R f) (r : ℕ) : ∃ C : ℕ, ∀ i x, ∀ k ≤ r, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ (big (R i) + ‖x‖) ^ C := by
  choose C hC using h.bound
  exact ⟨(Finset.Iic r).sup C, fun i x k l => (hC k i x).trans (pow_le_pow_two (two_le_big_add _ _) (Finset.le_sup (by simpa)))⟩

theorem congr (h : Temperate R f) (e : ∀ i x, f i x = f' i x) : Temperate R f' := funext₂ e ▸ h

theorem reindex (h : Temperate R f) (e : κ → ι) {S : κ → ℝ} (b : Bounded S fun k => R (e k)) : Temperate S fun k => f (e k) := by
  refine ⟨fun k => h.smooth _, fun r => ?_⟩
  obtain ⟨C, hC⟩ := h.bound r
  obtain ⟨D, hD⟩ := b.exists_big_le
  refine ⟨(D + 1 + 1) * C, fun k x => (hC _ x).trans ?_⟩
  have p := big_pos (S k)
  rw [pow_mul]
  refine pow_le_pow_left₀ (by linarith [two_le_big_add (R (e k)) x]) (add_le_pow (two_le_big_add _ _) ((hD k).trans ?_) (by linarith)) _
  gcongr; linarith [norm_nonneg x]

theorem fixed {f : E → F} (h : f.HasTemperateGrowth) : Temperate R fun _ => f := by
  refine ⟨fun _ => h.1, fun r => ?_⟩
  obtain ⟨k, M, hM⟩ := h.2 r
  obtain ⟨C, hC⟩ := exists_le_pow M
  refine ⟨C + k, fun i x => (hM x).trans ?_⟩
  have := one_le_big (R i)
  rw [pow_add]; gcongr; exact hC _ (two_le_big_add _ _)

theorem const {c : ι → F} (h : Bounded R c) : Temperate R fun i (_ : E) => c i := by
  obtain ⟨C, hC⟩ := h
  refine ⟨fun _ => contDiff_const, fun r => ⟨C, fun i x => ?_⟩⟩
  have := big_pos (R i)
  rcases eq_or_ne r 0 with rfl | z
  · rw [norm_iteratedFDeriv_zero]; exact (hC i).trans (by gcongr; linarith [norm_nonneg x])
  · simp only [iteratedFDeriv_const_of_ne z, Pi.zero_apply, norm_zero]; positivity

theorem linear {L : ι → E →L[ℝ] F} (h : Bounded R L) : Temperate R fun i => L i := by
  obtain ⟨C, hC⟩ := id h
  refine ⟨fun i => (L i).contDiff, ?_⟩
  rintro (_ | r)
  · refine ⟨C + 1, fun i x => ?_⟩
    have := big_pos (R i)
    rw [norm_iteratedFDeriv_zero, pow_succ]
    refine ((L i).le_of_opNorm_le (hC i) x).trans ?_
    gcongr <;> linarith [norm_nonneg x]
  · refine ((const (E := E) h).bound r).imp fun D hD i x => ?_
    rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (L i) = fun _ => L i from funext fun _ => (L i).fderiv]
    exact hD i x

theorem add (h : Temperate R f) (h' : Temperate R f') : Temperate R fun i x => f i x + f' i x := by
  refine ⟨fun i => (h.smooth i).add (h'.smooth i), fun r => ?_⟩
  obtain ⟨C, hC⟩ := h.bound r
  obtain ⟨D, hD⟩ := h'.bound r
  refine ⟨C + D + 1, fun i x => ?_⟩
  rw [fun_iteratedFDeriv_add_apply (contDiff_infty.1 (h.smooth i) r).contDiffAt (contDiff_infty.1 (h'.smooth i) r).contDiffAt]
  exact (norm_add_le _ _).trans (add_le_pow (two_le_big_add _ _) (hC i x) (hD i x))

theorem comp {g : ι → F → G} (hg : Temperate R g) (h : Temperate R f) : Temperate R fun i x => g i (f i x) := by
  refine ⟨fun i => (hg.smooth i).comp (h.smooth i), fun r => ?_⟩
  obtain ⟨C, hC⟩ := h.bound_le r
  obtain ⟨D, hD⟩ := hg.bound_le r
  obtain ⟨A, hA⟩ := exists_le_pow r.factorial
  refine ⟨A + (1 + C + 1) * D + C * r, fun i x => ?_⟩
  have t := two_le_big_add (R i) x
  refine (norm_iteratedFDeriv_comp_le (hg.smooth i) (h.smooth i) (by exact_mod_cast le_top) x
    (C := ((big (R i) + ‖x‖) ^ (1 + C + 1)) ^ D) (D := (big (R i) + ‖x‖) ^ C) (fun k l => (hD i _ k l).trans ?_)
    fun k a l => (hC i x k l).trans (le_self_pow₀ (one_le_pow₀ (by linarith)) (by omega))).trans ?_
  · exact pow_le_pow_left₀ (by linarith [two_le_big_add (R i) (f i x)]) (add_le_pow t (by simp) (by simpa using hC i x 0 r.zero_le)) _
  · rw [pow_add _ _ (C * r), pow_add _ A, pow_mul, pow_mul]; gcongr; exact hA _ t

theorem mul {f g : ι → E → ℝ} (h : Temperate R f) (h' : Temperate R g) : Temperate R fun i x => f i x * g i x := by
  have k (c : ℝ) : Temperate R fun _ (y : ℝ) => c * y ^ 2 := fixed (by fun_prop)
  exact ((((k 2⁻¹).comp (h.add h')).add ((k (-2⁻¹)).comp h)).add ((k (-2⁻¹)).comp h')).congr fun i x => by ring

theorem neg (h : Temperate R f) : Temperate R fun i x => -f i x := (fixed (f := fun y : F => -y) (by fun_prop)).comp h

theorem sub (h : Temperate R f) (h' : Temperate R f') : Temperate R fun i x => f i x - f' i x :=
  (h.add h'.neg).congr fun _ _ => (sub_eq_add_neg _ _).symm

theorem const_smul {c : ι → ℝ} (b : Bounded R c) (h : Temperate R f) : Temperate R fun i x => c i • f i x :=
  (linear (L := fun i => c i • ContinuousLinearMap.id ℝ F) (b.mono fun i => (norm_smul_le (c i) (ContinuousLinearMap.id ℝ F)).trans
    (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le))).comp h

theorem self : Temperate R fun _ (x : E) => x := fixed (by fun_prop)

theorem sum_fixed {s : Finset κ} {f : κ → ι → E → F} (h : ∀ k, Temperate R (f k)) : Temperate R fun i x => ∑ k ∈ s, f k i x := by
  induction s using Finset.cons_induction with
  | empty => simpa using const (E := E) (Bounded.const (R := R) (0 : F))
  | cons k s _ ih => simpa using (h k).add ih

theorem prod_fixed {s : Finset κ} {f : κ → ι → E → ℝ} (h : ∀ k, Temperate R (f k)) : Temperate R fun i x => ∏ k ∈ s, f k i x := by
  induction s using Finset.cons_induction with
  | empty => simpa using const (E := E) (Bounded.const (R := R) (1 : ℝ))
  | cons k s _ ih => simpa using (h k).mul ih

theorem map (h : Temperate R f) (L : F →L[ℝ] G) : Temperate R fun i x => L (f i x) := (fixed L.hasTemperateGrowth).comp h

theorem pi {A : Type} [Fintype A] {f : ι → E → A → F} (h : ∀ a, Temperate R fun i x => f i x a) : Temperate R f := by
  classical
  exact (sum_fixed (s := .univ) fun a => (h a).map (.single ℝ (fun _ => F) a)).congr fun i x => Finset.univ_sum_single _

theorem det {A : Type} [Fintype A] [DecidableEq A] {f : ι → E → Matrix A A ℝ} (h : ∀ a b, Temperate R fun i x => f i x a b) :
    Temperate R fun i x => (f i x).det := by
  simp only [Matrix.det_apply']
  exact sum_fixed fun σ => (const (Bounded.const _)).mul (prod_fixed fun a => h _ _)

theorem sum {s : ι → Finset κ} {f : ι → κ → E → F} (b : Bounded R fun i => ((s i).card : ℝ))
    (h : Temperate (fun p : Σ i, s i => R p.1) fun p => f p.1 p.2) : Temperate R fun i x => ∑ k ∈ s i, f i k x := by
  refine ⟨fun i => .sum fun k m => h.smooth ⟨i, k, m⟩, fun r => ?_⟩
  obtain ⟨C, hC⟩ := h.bound r
  obtain ⟨D, hD⟩ := b.exists_le
  refine ⟨D + C, fun i x => ?_⟩
  have := big_pos (R i)
  rw [iteratedFDeriv_fun_sum_apply fun k m => (contDiff_infty.1 (h.smooth ⟨i, k, m⟩) r).contDiffAt]
  refine (norm_sum_le_of_le _ (n := fun _ => (big (R i) + ‖x‖) ^ C) fun k m => hC ⟨i, k, m⟩ x).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, pow_add]
  gcongr; exact (hD i).trans (by gcongr; linarith [norm_nonneg x])

theorem exists_le (h : Temperate R f) {S : ι → ℝ} (b : Bounded R S) (s : ∀ i x, f i x ≠ 0 → ‖x‖ ≤ S i) (r : ℕ) :
    ∃ C : ℕ, ∀ i x, ∀ k ≤ r, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ big (R i) ^ C := by
  obtain ⟨C, hC⟩ := h.bound_le r
  obtain ⟨D, hD⟩ := b.exists_le
  refine ⟨(1 + D + 1) * C, fun i x k l => ?_⟩
  have := big_pos (R i)
  by_cases z : iteratedFDeriv ℝ k (f i) x = 0
  · rw [z, norm_zero]; positivity
  have m : ‖x‖ ≤ S i := closure_minimal (s i) (isClosed_le continuous_norm continuous_const) (support_iteratedFDeriv_subset k z)
  rw [pow_mul]
  exact (hC i x k l).trans (pow_le_pow_left₀ (by positivity) (add_le_pow (two_le_big _) (by simp) (m.trans (hD i))) _)

end Temperate

theorem hasTemperateGrowth_of_ends {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) {a b : ℝ} {m : ℤ} (hm : m ≤ 0) (l : ∀ y < 0, f y = a)
    (u : ∀ y > 2, f y = b * y ^ m) : f.HasTemperateGrowth := by
  refine ⟨h, fun r => ?_⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := 0) (b := 2)).exists_bound_of_continuousOn
    (h.continuous_iteratedDeriv r (by exact_mod_cast le_top)).continuousOn
  refine ⟨0, max M (max ‖a‖ ‖b * ∏ i ∈ Finset.range r, ((m : ℝ) - i)‖), fun y => ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, pow_zero, mul_one, le_max_iff, le_max_iff]
  rcases lt_or_ge y 0 with p | p
  · rw [EventuallyEq.iteratedDeriv_eq (g := fun _ => a) r ((eventually_lt_nhds p).mono l), iteratedDeriv_const]
    exact .inr (.inl (by split_ifs <;> simp))
  rcases le_or_gt y 2 with q | q
  · exact .inl (hM y ⟨p, q⟩)
  rw [EventuallyEq.iteratedDeriv_eq (g := fun y => b * y ^ m) r ((eventually_gt_nhds q).mono u), iteratedDeriv_const_mul_field,
    iteratedDeriv_eq_iterate, iter_deriv_zpow, ← mul_assoc, norm_mul, Real.norm_of_nonneg (zpow_nonneg p _)]
  exact .inr (.inr (mul_le_of_le_one_right (norm_nonneg _) (zpow_le_one_of_nonpos₀ (by linarith) (by omega))))

def recip (y : ℝ) : ℝ := Real.smoothTransition (2 * y - 1) / y

theorem recip_eq {y : ℝ} (h : 1 ≤ y) : recip y = y⁻¹ := by rw [recip, Real.smoothTransition.one_of_one_le (by linarith), one_div]

theorem recip_eq_zero {y : ℝ} (h : y ≤ 2⁻¹) : recip y = 0 := by rw [recip, Real.smoothTransition.zero_of_nonpos (by linarith), zero_div]

theorem recip_nonneg {y : ℝ} (h : 0 ≤ y) : 0 ≤ recip y := div_nonneg (Real.smoothTransition.nonneg _) h

theorem mul_recip_le (y : ℝ) : y * recip y ≤ 1 := by
  rcases eq_or_ne y 0 with rfl | z
  · simp
  · rw [recip, mul_div_cancel₀ _ z]; exact Real.smoothTransition.le_one _

theorem hasTemperateGrowth_recip : recip.HasTemperateGrowth := by
  refine hasTemperateGrowth_of_ends (a := 0) (b := 1) (m := -1) (contDiff_iff_contDiffAt.2 fun y => ?_) (by simp)
    (fun y h => recip_eq_zero (by linarith)) fun y h => by simp [recip_eq (y := y) (by linarith)]
  rcases lt_or_ge y 2⁻¹ with p | p
  · exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq ((eventually_le_nhds p).mono fun _ => recip_eq_zero)
  · exact (Real.smoothTransition.contDiff.comp (by fun_prop)).contDiffAt.div contDiffAt_id (by positivity)

end Grand.Tube
