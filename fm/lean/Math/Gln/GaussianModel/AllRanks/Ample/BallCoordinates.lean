import Gln.GaussianModel.AllRanks.Ample.Exact
import Gln.GaussianModel.AllRanks.Ample.Cells
noncomputable section
namespace Grand.Ample.Inner
open Limit Entry Real MeasureTheory
variable {n C : ℕ}

section
variable {c : Chain n} {N : Window} (A : Atoms c N) {t r y ρ w : ℝ} {a : A}

open Classical in
theorem theta_eq (m : t ∈ c.times N.mod) (F) : (c.ball N t).theta F = ∑' a : A, if A.Present t a then F (A.addr a) (A.quad t a) else 0 := by
  obtain ⟨j, f, h⟩ := (c.ball N t).exists_frame
  obtain ⟨e, i, p, u, q⟩ := A.exists_embedding m h
  rw [← h, ← i.tsum_eq fun a k => (p a).2 (ite_ne_right_iff.1 k).1]
  exact tsum_congr fun a => by rw [ite_eq_left ((p _).1 ⟨a, rfl⟩), u, q]

theorem quad_nonneg (t a) : 0 ≤ A.quad t a := by unfold Atoms.quad; positivity

theorem time_le_iff (p : 0 < ρ) : (a ≠ 0 → A.time a ≤ t + log ρ * c.z) ↔ A.Present t a ∧ A.quad t a ≤ ρ ^ 2 := by
  by_cases e : a = 0
  · simp [Atoms.Present, Atoms.quad, e, sq_nonneg]
  rcases c.z_nonneg.eq_or_lt' with s | s
  · simp [Atoms.Present, Atoms.quad, s, sq_nonneg]
  simp [Atoms.Present, Atoms.quad, e, s.ne', ← le_log_iff_exp_le (pow_pos p 2), div_le_iff₀ s]
  constructor <;> intro <;> linarith

theorem first_of_len (p : 0 < ρ) (hw : 2 * ρ ≤ w) (l : t + log ρ * c.z + c.z < A.stop w) (h : A.Present t a) (k : A.quad t a + ‖(A.addr a).1‖ ^ 2 ≤ ρ ^ 2) :
    first A w (A.addr a).2 = a :=
  first_eq A (by linarith) (by nlinarith [quad_nonneg A t a]) fun ne => by linarith [(time_le_iff A p).2 ⟨h, by nlinarith⟩ ne]

theorem blur_dec (c : Chain n) (y) (l : r ≤ 0) : blur c (y + r) = dec c.z (-r) • blur c y := by
  by_cases s : c.z = 0
  · simp [blur_of_sharp s]
  · rw [blur_eq c _ y, dec, ite_eq_right (by linarith), ite_eq_right s]; congr 2; ring

theorem theta_eq_sum (p : 1 ≤ ρ) (hw : 2 * ρ ≤ w) (hy : y + c.z ≤ A.stop w) (l : r < 0) {F : N.Cell n → Euc (Fin n) → ℝ → ℝ}
    (supp : ∀ a u b, F a u b ≠ 0 → b + ‖u‖ ^ 2 < ρ ^ 2) : (c.ball N (y - log ρ * c.z + r)).theta (fun x => F x.2 x.1) =
      F 0 0 0 + ∑ a, F a (spot A w a) (ρ ^ 2 * dec c.z (r + disc ρ (spot A w a) * A.age y (first A w a))) := by
  classical
  have p0 : 0 < ρ := by linarith
  have zero (a u) {b} (k : ρ ^ 2 ≤ b + ‖u‖ ^ 2) : F a u b = 0 := of_not_not fun e => (supp a u b e).not_ge k
  let g (x : A) := if A.Present (y - log ρ * c.z + r) x then F (A.addr x).2 (A.addr x).1 (A.quad (y - log ρ * c.z + r) x) else 0
  have H := hasSum_sum (s := .univ) fun a _ => hasSum_single (f := fun x => if (A.addr x).2 = a then g x else 0) (first A w a) fun x => not_imp_comm.1 fun k => by
    obtain ⟨rfl, k'⟩ := ite_ne_right_iff.1 k
    obtain ⟨h, k⟩ := ite_ne_right_iff.1 k'
    exact (first_of_len A p0 hw (by linarith) h (supp _ _ _ k).le).symm
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at H
  rw [theta_eq A (mem_times_of_lt A (w := w) (by linarith) (by linarith [c.z_nonneg, mul_nonneg (log_nonneg p) c.z_nonneg])),
    ← Fintype.sum_ite_eq (0 : N.Cell n) fun _ => F 0 0 0, ← Finset.sum_add_distrib]
  refine H.tsum_eq.trans (Finset.sum_congr rfl fun a _ => ?_)
  by_cases e : first A w a = 0
  · simp [e, g, Atoms.Present, Atoms.quad, Atoms.age, dec, l, zero a _ (b := ρ ^ 2) (le_add_of_nonneg_right (sq_nonneg _))]
  have ne : 0 ≠ a := fun k => e (k ▸ first_zero A (by linarith))
  simp only [g, addr_first A e, ne, ↓reduceIte, zero_add]
  have q0 := quad_nonneg A (y - log ρ * c.z + r) (first A w a)
  rcases le_total ρ ‖spot A w a‖ with k | k
  · rw [zero a _ (by nlinarith), zero a _ (le_add_of_nonneg_of_le (mul_nonneg (sq_nonneg _) (dec_nonneg ..)) (by gcongr)), ite_self]
  rw [disc_eq_one k, one_mul, Atoms.age, ite_eq_right e]
  rcases le_or_gt (A.time (first A w a)) (y + r) with t | t
  · rw [ite_eq_left ((time_le_iff A p0).1 fun _ => by linarith).1, max_eq_left (by linarith), dec, ite_eq_right (by linarith), Atoms.quad]
    by_cases s : c.z = 0
    · simp [s]
    rw [ite_eq_right (by tauto), ite_eq_right s, ← exp_log (pow_pos p0 2), ← exp_add, log_pow]; congr 2; field_simp; ring
  rw [dec, ite_eq_left (c := _ < _) (by rw [add_max, max_lt_iff]; constructor <;> linarith), zero a _ (b := ρ ^ 2 * 1) (by simp)]
  exact ite_eq_right_iff.2 fun h => zero a _ (le_add_of_le_of_nonneg (le_of_not_ge fun q => by linarith [(time_le_iff A p0).2 ⟨h, q⟩ e]) (sq_nonneg _))
end

theorem integral_Iic_shift {f g : ℝ → ℝ} (y : ℝ) (h : IntegrableOn g (Set.Iic 0)) (e : ∀ r < 0, f (y + r) = g r) :
    IntegrableOn f (Set.Iic y) ∧ ∫ t in Set.Iic y, f t = ∫ r in Set.Iic 0, g r := by
  have m := measurePreserving_add_left volume y
  rw [integrableOn_Iic_iff_integrableOn_Iio, ← m.integrableOn_comp_preimage (measurableEmbedding_addLeft y), integral_Iic_eq_integral_Iio,
    integral_Iic_eq_integral_Iio, ← m.setIntegral_preimage_emb (measurableEmbedding_addLeft y), Set.preimage_const_add_Iio, sub_self]
  exact ⟨(h.mono_set Set.Iio_subset_Iic_self).congr_fun (fun r l => (e r l).symm) measurableSet_Iio, setIntegral_congr_fun measurableSet_Iio e⟩

variable {ι P : Type} [Places n P]

structure Recorded (S : Regime ι P) (N : ι → Window) (ℓ : ι → ℝ) (y : ι → P → ℝ) : Prop where
  regular : S.Regular y
  alg {W} : S.Mem W → (∀ i p, 0 ≤ W i p) → ∃ A : Alg S.R S.ε (window W), (Record A ℓ fun i x => (chain x.1).ball (N i) (y i x.1 + x.2)) ∧
    ∀ F, A.Mem F → (∀ i p, Measurable fun r => F i (p, r)) → S.Mem fun i p => ∫ r in -W i p..0, F i (p, r)
  half {F : ∀ i, (N i).Cell n → Profile n} : SmoothCells S.R F → (∀ i a u b q, F i a u b q ≠ 0 → b + ‖u‖ ^ 2 < ℓ i) →
    ∃ u, S.Regular u ∧ Ord S.R (fun _ => majorant) u ∧ ∀ i p, IntegrableOn (fun t => thetaOf (F i) ((chain p).ball (N i) t) - F i 0 0 0 0) (Set.Iic (y i p)) ∧
      ∫ t in Set.Iic (y i p), thetaOf (F i) ((chain p).ball (N i) t) - F i 0 0 0 0 = u i p

variable {S : Regime ι P} {N : ι → Window} {A : ∀ i (p : P), Atoms (chain p) (N i)} {W w ρ ℓ : ι → ℝ} {y : ι → P → ℝ}

theorem Stopped.recorded (h : Stopped A S C W w y) (ρ1 : ∀ i, 1 ≤ ρ i) (hw : ∀ i, 2 * ρ i ≤ w i) (hl : ∀ i, 4 * ℓ i ≤ ρ i ^ 2)
    (H : ∀ (a : ∀ i, (N i).Cell n) {ω}, SmoothAddr S.R ω → (∀ i u, ω i u ≠ 0 → ‖u‖ ≤ 2 * ρ i) →
      S.Regular fun i p => ω i (spot (A i p) (w i) (a i)) * horo A w y i (a i) p) : Recorded S N ℓ fun i p => y i p - log (ρ i) * z p := by
  have hρ : Bounded S.R ρ := h.bounded.of_nonneg (fun i => by linarith [ρ1 i]) fun i => by linarith [ρ1 i, hw i]
  have z0 := h.fibre.nonneg
  have h' : Stopped A S C W w fun i p => y i p - log (ρ i) * z p := { h with
    regular := h.regular.sub (h.fibre.mem.1.smul (hρ.log ρ1))
    early := fun i p => by linarith [h.early i p, mul_nonneg (log_nonneg (ρ1 i)) (z0 p)] }
  let Y (i a p) := disc (ρ i) (spot (A i p) (w i) a) * horo A w y i a p
  have hor (a : ∀ i, (N i).Cell n) : S.Horocycle (fun i p => spot (A i p) (w i) (a i)) fun i => Y i (a i) :=
    ⟨fun _ _ => mul_nonneg (hat_nonneg _) (age_nonneg ..), (h.horo_size a).mono fun i p => by grw [abs_mul, disc, abs_of_nonneg (hat_nonneg _), hat_le, one_mul],
      .of_bounded h.bounded fun i _ _ l p => (norm_spot _ (h.pos i).le _).trans l, fun {ω} hω => (H a (ω := fun i u => ω i u * disc (ρ i) u)
        (fun _ _ _ _ _ _ _ a => (hω a).mul (smooth_disc ρ1 a)) fun i u k => le_of_disc (ρ1 i) (right_ne_zero_of_mul k)).congr fun _ _ => mul_assoc ..⟩
  have card := bounded_cells (n := n) h.size
  have vanish {i} {F : Profile n} (supp : ∀ u b q, F u b q ≠ 0 → b + ‖u‖ ^ 2 < ℓ i) {t} (l : t < 0) (z u q) : F u (ρ i ^ 2 * dec z t) q = 0 :=
    of_not_not fun k => by have := supp _ _ _ k; rw [dec, ite_eq_left l] at this; nlinarith [hl i]
  have eq {i} {F : (N i).Cell n → Profile n} (supp : ∀ a u b q, F a u b q ≠ 0 → b + ‖u‖ ^ 2 < ℓ i) (p : P) {r} (l : r < 0) :
      thetaOf F ((chain p).ball (N i) (y i p - log (ρ i) * z p + r)) = F 0 0 0 (dec (z p) (-r) • Entry.blur (chain p) (y i p - log (ρ i) * z p)) +
        ∑ a, F a (spot (A i p) (w i) a) (ρ i ^ 2 * dec (z p) (r + Y i a p)) (dec (z p) (-r) • Entry.blur (chain p) (y i p - log (ρ i) * z p)) := by
    rw [thetaOf, q'_ball, blur_dec _ _ l.le]
    exact theta_eq_sum (A i p) (ρ1 i) (hw i) (by linarith [h.le_stop' i p, z0 p]) l (F := fun a u b => F a u b _) fun a u b k => (supp _ _ _ _ k).trans_le (by nlinarith [hl i])
  refine ⟨h'.regular, fun {V} hV V0 => ?_, fun {F} hF supp => ?_⟩
  · obtain ⟨B, I, hq, K⟩ := h'.blur.exists_alg card (fun i a p => spot (A i p) (w i) a) Y (fun a => (hor a).isTimeFunction_of_horocycle) hV V0
    refine ⟨B, ⟨h.size, fun i x m j f e a c l => ?_, fun k l => (hq k l).congr fun i x m => by rw [q'_ball, blur_dec _ _ m.2.le]; rfl, fun {F} hF supp => ?_⟩, I⟩
    · obtain ⟨e, inj, p, u, q⟩ := (A i x.1).exists_embedding (mem_times_of_lt _ (h.pos i) (h'.lt_stop (by linarith [m.2]))) e
      have := first_of_len (A i x.1) (one_pos.trans_le (ρ1 i)) (hw i) (by linarith [m.2, h.le_stop' i x.1, z0 x.1]) ((p _).1 ⟨a, rfl⟩) (by rw [u, q]; exact l.trans (hl i))
      exact inj (by rw [← this, u, c, first_zero _ (h.pos i), map_zero])
    have psd (i) (x : P × ℝ) (_ : x ∈ window V i) := (h'.blur.psd i x.1).smul (dec_nonneg (z x.1) (-x.2))
    refine .congr (.add (hF 0 (u := fun _ _ => 0) ⟨fun _ => B.zero, B.zero, hq, fun _ _ _ => le_rfl, psd⟩) (.sum card fun a => ?_)) fun i x m => (eq (supp i) x.1 m.2).symm
    refine (hF a (u := fun i x => if x.2 + Y i (a i) x.1 < 0 then 0 else spot (A i x.1) (w i) (a i)) ⟨fun k => ((K a).2 k).congr fun _ _ _ => by split_ifs <;> rfl,
      (K a).1.smul (hρ.pow 2), hq, fun _ _ _ => mul_nonneg (sq_nonneg _) (dec_nonneg ..), psd⟩).congr fun i x _ => ?_
    split_ifs with k
    exacts [(vanish (supp i _) k ..).trans (vanish (supp i _) k ..).symm, rfl]
  have Z := h'.blur.regular_zero (hF 0)
  have K (a) := h'.blur.regular_integral (hor a) (hF a) (hρ.pow 2) fun _ => sq_nonneg _
  have ω (a : ∀ i, (N i).Cell n) : SmoothAddr S.R fun i u => F i (a i) u 0 0 := fun _ _ _ A _ _ _ k =>
    hF a (q := 0) ⟨k.addr, A.zero, fun _ _ => A.zero, fun _ _ _ => le_rfl, fun _ _ _ => .zero⟩
  let g (i a p r) := F i a (spot (A i p) (w i) a) (ρ i ^ 2 * dec (z p) (r + Y i a p)) (dec (z p) (-r) • Entry.blur (chain p) (y i p - log (ρ i) * z p))
  refine ⟨_, Z.2.1.add (.sum (u := fun i a p => ∫ r in -Y i a p..0, g i a p r) card fun a => ((K a).2.1.add ((hor a).regular (ω a))).congr fun _ _ => sub_add_cancel ..),
    (Z.2.2.trans S.e_le).add (.sum card fun a => (((K a).2.2.trans S.e_le).add ((hor a).size.mul_one (v := fun i p => F i (a i) (spot (A i p) (w i) (a i)) 0 0)
      (((ω a).lipschitz_addr h.bounded).mono fun i _ _ k p => by simpa using (k _ (norm_spot (A i p) (h.pos i).le (a i))).1))).congr fun _ _ => by ring), fun i p => ?_⟩
  have G (a) : IntegrableOn (g i a p) (Set.Iic 0) ∧ ∫ r in Set.Iic 0, g i a p r = ∫ r in -Y i a p..0, g i a p r := by
    classical
    obtain ⟨a, rfl⟩ : ∃ b : ∀ i, (N i).Cell n, b i = a := ⟨Function.update 0 i a, by simp⟩
    have l := neg_nonpos.2 ((hor a).nonneg i p)
    have v (r) (m : r ∈ Set.Iic 0 \ Set.Icc (-Y i (a i) p) 0) : g i (a i) p r = 0 := vanish (supp i _) (lt_of_not_ge fun k => m.2 ⟨by linarith, m.1⟩) ..
    refine ⟨((intervalIntegrable_iff_integrableOn_Icc_of_le l).1 ((K a).1 i p)).of_forall_diff_eq_zero measurableSet_Iic v, ?_⟩
    rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Iic Set.Icc_subset_Iic_self v, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le l]
  have I := integrable_finsetSum .univ fun a _ => (G a).1
  refine (integral_Iic_shift _ ((Z.1 i p).add I) fun r l => ?_).imp_right fun e => e.trans ?_
  · rw [eq (supp i) p l]; exact add_sub_right_comm ..
  · rw [integral_add' (Z.1 i p) I, integral_finsetSum _ fun a _ => (G a).1]; simp only [G]
end Grand.Ample.Inner
