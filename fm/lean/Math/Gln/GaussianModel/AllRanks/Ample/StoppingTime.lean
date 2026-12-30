import Gln.GaussianModel.AllRanks.Ample.Vertical
import Gln.GaussianModel.AllRanks.EntryTimes.Divisors
noncomputable section
namespace Grand.Ample.Inner
open Limit Entry Real
variable {n C d : ℕ}

section
variable {c : Chain n} {N : Window} (A : Atoms c N) {w W τ t δ h R : ℝ} {a : N.Cell n} {u : Euc (Fin n)}

open Classical in
def first (w : ℝ) (a : N.Cell n) : A :=
  if h : ∃ t : A, (A.addr t).2 = a ∧ 2 * ‖(A.addr t).1‖ ≤ w ∧ A.time t + c.z < A.stop w then h.choose else 0

def spot (w : ℝ) (a : N.Cell n) : Euc (Fin n) := (A.addr (first A w a)).1

theorem first_spec (ne : first A w a ≠ 0) : (A.addr (first A w a)).2 = a ∧ 2 * ‖spot A w a‖ ≤ w ∧ A.time (first A w a) + c.z < A.stop w := by
  unfold spot first at *; split_ifs at * with h
  exacts [h.choose_spec, absurd rfl ne]

theorem addr_first (ne : first A w a ≠ 0) : A.addr (first A w a) = (spot A w a, a) := Prod.ext rfl (first_spec A ne).1

theorem norm_spot (hw : 0 ≤ w) (a) : ‖spot A w a‖ ≤ w := by
  by_cases e : first A w a = 0
  exacts [by simpa [spot, e], by linarith [(first_spec A e).2.1]]

theorem first_eq (hw : 0 < w) {t : A} (l : 2 * ‖(A.addr t).1‖ ≤ w) (e : t ≠ 0 → A.time t + c.z < A.stop w) : first A w (A.addr t).2 = t := by
  unfold first; split_ifs with h
  · exact ((A.le_stop hw).1 le_rfl).2.2.eq (fun _ => h.choose_spec.2.2) e ⟨h.choose_spec.1, (norm_sub_le _ _).trans (by linarith [h.choose_spec.2.1])⟩
  · exact (of_not_not fun ne => h ⟨t, rfl, l, e ne⟩).symm

theorem first_zero (hw : 0 < w) : first A w 0 = 0 := by simpa using first_eq A hw (t := 0) (by simpa using hw.le) (by simp)

theorem le_entry_first (E : Estimates c C h) (hd : d ≠ 0) (hδ : 0 < δ) (ha : a ≠ 0) (l : 2 * (‖u‖ + 2 * δ) ≤ w) (hτ : τ + c.z ≤ A.stop w)
    (H : first A w a ≠ 0 → ‖spot A w a - u‖ ≤ 2 * δ → τ ≤ A.time (first A w a)) : cap c δ τ - C * c.z ≤ entry c N d δ (u, a) + c.zp d := by
  have := norm_nonneg u
  have hw : 0 < w := by linarith
  obtain ⟨i, -, m⟩ := (A.le_stop hw).1 (show τ ≤ _ by linarith [c.z_nonneg])
  refine E.le_entry A hd hδ i (fun t ne k => m t ne ⟨k.1, k.2.trans (by linarith)⟩) (fun t ne k => le_of_not_gt fun lt => ?_) fun k => ha k.1
  obtain rfl : first A w a = t := (congrArg _ k.1.symm).trans
    (first_eq A hw (by linarith [norm_sub_norm_le (A.addr t).1 u, k.2]) fun _ => by linarith)
  exact lt.not_ge (H ne k.2)

theorem mem_times_of_lt (hw : 0 < w) (l : t < A.stop w) : t ∈ c.times N.mod := ((A.le_stop hw).1 le_rfl).1 l

theorem moderate_of_lt (hw : 1 ≤ w) (l : t < A.stop w) (k : w ≤ R) (s : N.size ≤ R) : Moderate R (c.ball N t) :=
  have ⟨i, r, m⟩ := (A.le_stop (one_pos.trans_le hw)).1 le_rfl
  m.moderate (i l) l (((spread_mono c l.le).trans r).trans k) s (by nlinarith)

theorem spread_cap (hW : 0 < W) (τ) : spread c (cap c W τ) ≤ W := ((le_cap hW).1 le_rfl).2

theorem stop_le (E : Estimates c C h) (hw : 1 ≤ w) (two : 2 ≤ R) (k : w ≤ R) (s : N.size ≤ R) : A.stop w ≤ R ^ C * h :=
  le_of_forall_lt_imp_le_of_dense fun _ l => E.moderate_le two s (mem_times_of_lt A (by linarith) l) (moderate_of_lt A hw l k s)

theorem spread_early (E : Estimates c C h) (two : 2 ≤ R) : spread c (-(R ^ C * h)) ≤ 1 :=
  (spread_mono c (neg_le_neg (mul_le_mul_of_nonneg_right
    (le_trans (mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two two C)) E.pos.le))).trans E.early_spread

theorem le_cap_stop (E : Estimates c C h) (hW : 1 ≤ W) (hw : 1 ≤ w) (two : 2 ≤ R) (k : w ≤ R) (s : N.size ≤ R) : -(R ^ C * h) ≤ cap c W (A.stop w) :=
  (le_cap (by linarith)).2 ⟨(A.le_stop (by linarith)).2 ⟨fun _ l => c.isLowerSet_times _ (le_of_lt l) (E.early_times two s), (spread_early E two).trans hw,
    fun a ne m => E.le_time A two s ne (by simpa using m.2.trans k)⟩, (spread_early E two).trans hW⟩

theorem cap_stop_anti {w'} (hW : 0 < W) (l : W ≤ w) (l' : w ≤ w') : cap c W (A.stop w') ≤ cap c W (A.stop w) :=
  have ⟨i, _, m⟩ := (A.le_stop (by linarith)).1 (cap_le c W (A.stop w'))
  (le_cap hW).2 ⟨(A.le_stop (by linarith)).2 ⟨i, (spread_cap hW _).trans l, fun a ne k => m a ne ⟨k.1, k.2.trans l'⟩⟩, spread_cap hW _⟩

theorem age_nonneg (τ) (a : A) : 0 ≤ A.age τ a := by unfold Atoms.age; positivity
end

variable {ι P : Type} [Places n P] {S : Regime ι P} {N : ι → Window} (A : ∀ i (p : P), Atoms (chain p) (N i)) {W w : ι → ℝ}

theorem Regime.Fibre.up_neg_zp (F : S.Fibre z) {d : ι → ℕ} (hd : Bounded S.R fun i => Real.log (d i)) (ne : ∀ i, d i ≠ 0) :
    S.Up fun i p => -(chain p).zp (d i) :=
  ((Up.up_of_isConvex fun i => .of_unit (neg_mem (anomaly_mem_units (d i)))).add (F.mem.smul hd).1.down).congr fun i p => by
    simp [Chain.anomaly_nat _ (ne i), z]; ring

theorem upAll_entry {d : ι → ℕ} (ne : ∀ i, d i ≠ 0) (δ ρ : ι → ℝ) (a : ∀ i, (N i).Cell n) :
    S.UpAll fun i (u : Metric.closedBall (0 : Euc (Fin n)) (ρ i)) p => -entry (chain p) (N i) (d i) (δ i) (u, a i) := by
  refine .upAll_of_isConvex (fun i => ?_) fun i _ => isConvex_neg_entry (ne i) ..
  refine .of_continuous (fun _ => isConvex_neg_entry (ne i) ..) fun u η hη => ?_
  have := sizeContinuousOn_entry (P := P) (N := N i) (ne i) (δ i) .univ (u, a i) trivial η hη
  rw [nhdsWithin_univ] at this
  exact (((continuous_subtype_val.prodMk continuous_const).tendsto u).eventually this).mono fun _ h p => by rw [neg_sub_neg]; exact h.symm p

theorem exists_stop (F : S.Fibre z) (E : ∀ p : P, Estimates (chain p) C (majorant p)) (six : ∀ i, 6 ∣ (N i).size) (hw : Bounded S.R w)
    (W1 : ∀ i, 1 ≤ W i) (le : ∀ i, 12 * W i ≤ w i) : ∃ y : ι → P → ℝ, (∀ S' : Regime ι P, S'.R = S.R → S'.ε = S.ε → S'.Fibre z → S'.Up fun i p => -y i p) ∧
      ∀ i p, cap (chain p) (W i) ((A i p).stop (2 * w i)) - (2 * C + 2) * z p ≤ y i p ∧ y i p ≤ cap (chain p) (W i) ((A i p).stop (w i)) := by
  have w1 (i) : 1 ≤ w i := by linarith [W1 i, le i]
  have hW : Bounded S.R W := hw.of_nonneg (fun i => by linarith [W1 i]) fun i => by linarith [W1 i, le i]
  obtain ⟨d, hd, D⟩ := F.exists_modulus hW W1 1
  let y (i) (p : P) := min (least (chain p) (N i) (d i) (W i) (shell n _ (w i)) + (chain p).zp (d i) - C * z p)
    (least (chain p) (N i) 1 (S.ε i) (shell n _ (w i)) + log (W i / S.ε i) * z p)
  have up {S' : Regime ι P} (e : S'.R = S.R) (F' : S'.Fibre z) : S'.Up fun i p => -y i p := ((((Regime.Up.up_of_isConvex fun i => isConvex_neg_least (N := N i) (D i).1 (W i) (isCompact_shell (w i))).add
    (F'.up_neg_zp (e ▸ hd) fun i => (D i).1)).add (F'.mem.smul (.const (C : ℝ))).1.up).max
    ((Regime.Up.up_of_isConvex fun i => isConvex_neg_least (N := N i) one_ne_zero (S.ε i) (isCompact_shell (w i))).add (F'.mem.smul (e ▸ F.log_div hW W1)).1.down)).congr
    fun i p => by simp only [y, ← max_neg_neg]; congr 1 <;> ring
  refine ⟨fun i p => min (y i p) (cap (chain p) (W i) ((A i p).stop (w i))), fun S' e e' F' => ((up e F').add (.of_small (u := fun i p => max (y i p - cap (chain p) (W i) ((A i p).stop (w i))) 0)
    (.of_le S'.εh_nonneg ((Bounded.const (C : ℝ)).mul ((Bounded.const 1).add (e ▸ F.log_div hw w1))) fun i p => ?_))).congr fun i p => ?_,
    fun i p => ⟨?_, min_le_right ..⟩⟩ <;> have := W1 i <;> have := le i <;> have := S.ε_pos i <;> have := S.ε_le i
  · have := majorant_pos p
    have := w1 i
    have : 0 ≤ log (w i / S.ε i) := log_nonneg ((one_le_div (S.ε_pos i)).2 (by linarith))
    have : 0 ≤ log (w i / W i) := log_nonneg ((one_le_div (by linarith)).2 (by linarith))
    rw [abs_of_nonneg (le_max_right ..), e']
    refine max_le (sub_le_iff_le_add.2 ?_) (by positivity)
    rcases (chain p).z_nonneg.eq_or_lt' with s | s
    · refine (min_le_right ..).trans ?_
      grw [(E p).least_le (A i p) (six i) (fun _ => rfl) (S.ε_pos i) (by linarith) (by simpa)]
      simp only [cap, z, s]; push_cast; linarith
    · refine (min_le_left ..).trans ?_
      grw [(E p).least_le (A i p) (six i) (fun e => absurd e s.ne') (by linarith) (le i) (D i).2.1, atom_zp_eq_zero_of_z_pos s, (D i).2.2,
        show log (w i / W i) ≤ log (w i / S.ε i) by gcongr; linarith]
      linarith
  · rcases le_total (y i p) (cap (chain p) (W i) ((A i p).stop (w i))) with h | h <;> simp [h]; ring
  refine le_min (le_min ?_ ?_) ?_
  · linarith [(E p).le_least (A i p) (D i).1 (by linarith) (le i)]
  · have a := sub_le_cap (c := chain p) (S.ε_pos i) (by linarith) (spread_cap (show 0 < W i by linarith) ((A i p).stop (2 * w i)))
    have b := (le_cap (S.ε_pos i)).2 ⟨(cap_le (chain p) (S.ε i) _).trans (cap_le (chain p) (W i) ((A i p).stop (2 * w i))), spread_cap (S.ε_pos i) _⟩
    linarith [(E p).le_least (A i p) one_ne_zero (S.ε_pos i) (show _ ≤ w i by linarith), fibreWeight_one (chain p), mul_nonneg C.cast_nonneg (F.nonneg p)]
  · linarith [cap_stop_anti (A i p) (show 0 < W i by linarith) (show _ ≤ w i by linarith) (show _ ≤ 2 * w i by linarith), mul_nonneg C.cast_nonneg (F.nonneg p), F.nonneg p]

structure Stopped (S : Regime ι P) (C : ℕ) (W w : ι → ℝ) (y : ι → P → ℝ) : Prop where
  fibre : S.Fibre z
  est (p : P) : Estimates (chain p) C (majorant p)
  size : Bounded S.R fun i => ((N i).size : ℝ)
  bounded : Bounded S.R w
  one_le (i) : 1 ≤ W i
  le (i) : 12 * W i ≤ w i
  regular : S.Regular y
  early (i p) : y i p + (2 * C + 16) * z p ≤ cap (chain p) (W i) ((A i p).stop (w i))

def horo (w : ι → ℝ) (y : ι → P → ℝ) (i) (a : (N i).Cell n) (p : P) : ℝ := (A i p).age (y i p) (first (A i p) (w i) a)

namespace Stopped
variable {A} {y : ι → P → ℝ} (h : Stopped A S C W w y) {i : ι} {p : P} {t : ℝ}
include h
theorem twelve (i) : 12 ≤ w i := by linarith [h.one_le i, h.le i]

theorem pos (i) : 0 < w i := by linarith [h.twelve i]

theorem radius : Bounded S.R W := h.bounded.of_nonneg (fun i => by linarith [h.one_le i]) fun i => by linarith [h.one_le i, h.le i]

theorem le_stop (i p) : y i p + (2 * C + 16) * z p ≤ (A i p).stop (w i) := (h.early i p).trans (cap_le ..)

theorem le_stop' (i p) : y i p + 2 * z p ≤ (A i p).stop (w i) := by
  linarith [h.le_stop i p, mul_nonneg C.cast_nonneg (h.fibre.nonneg p), h.fibre.nonneg p]

theorem lt_stop (l : t < y i p) : t < (A i p).stop (w i) := by linarith [h.le_stop' i p, h.fibre.nonneg p]

theorem spread_le (l : t ≤ y i p + (2 * C + 16) * z p) : spread (chain p) t ≤ W i :=
  ((le_cap (by linarith [h.one_le i])).1 (l.trans (h.early i p))).2

theorem spread_le' (l : t ≤ y i p) : spread (chain p) t ≤ W i :=
  h.spread_le (by linarith [mul_nonneg C.cast_nonneg (h.fibre.nonneg p), h.fibre.nonneg p])

theorem horo_size (a : ∀ i, (N i).Cell n) : Ord S.R (fun _ => majorant) fun i => horo A w y i (a i) := by
  refine .of_le (fun _ => h_nonneg) ((Bounded.const 2).mul ((h.bounded.add h.size).pow C)) fun i p => ?_
  have := h.twelve i
  have := h_nonneg p
  have : (0 : ℝ) ≤ (N i).size := by positivity
  rw [horo, abs_of_nonneg (age_nonneg ..), Atoms.age]
  split_ifs with e
  · positivity
  refine max_le ?_ (by positivity)
  linarith [h.le_stop' i p, h.fibre.nonneg p, stop_le (A i p) (R := w i + (N i).size) (w := w i) (h.est p) (by linarith) (by linarith) (by linarith) (by linarith),
    (h.est p).le_time (A i p) (R := w i + (N i).size) (by linarith) (by linarith) e ((norm_spot (A i p) (h.pos i).le _).trans (by linarith))]
end Stopped
end Grand.Ample.Inner
