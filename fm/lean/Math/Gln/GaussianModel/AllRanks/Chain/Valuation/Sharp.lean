import Gln.GaussianModel.AllRanks.Chain.Valuation.Basic
import Gln.GaussianModel.AllRanks.EntryTimes.SharpPlaces
import Gln.GaussianModel.AllRanks.EntryTimes.StoppingTime

noncomputable section

namespace Grand.Chain.Same

open MeasureTheory Filter Topology 𝔸 Set
open Entry (Within)

variable {n : ℕ} {c c' : Chain n} {N : Window} {t τ : ℝ}

theorem eventually_eq (y x : N.Point n) : ∀ᶠ w in 𝓝 0, Within w y x → y = x := by
  by_cases e : y.1 = x.1
  · exact .of_forall fun _ k => Prod.ext e k.1
  · exact (eventually_lt_nhds (norm_sub_pos_iff.2 e)).mono fun _ l k => (l.not_ge k.2).elim

theorem eventually_isolated (s : c.z = 0) (ht : t ∈ c.times N.mod) (x) : ∀ᶠ w in 𝓝 0, ∀ y ∈ c.atoms N t, Within w y x → y = x := by
  filter_upwards [(c.finite_atoms N s ht (‖x.1‖ + 1)).eventually_all.2 fun y _ => eventually_eq y x, eventually_le_nhds one_pos] with w a l y m k
  exact a y ⟨m, norm_le_norm_add_const_of_dist_le ((dist_eq_norm ..).trans_le (k.2.trans l))⟩ k

variable (h : Same c c') (s : c.z = 0) (M : ℕ) [NeZero M]
include h s

theorem atoms_le_of_gap (ht : τ ∈ c'.times N.mod) (gap : ∀ᶠ w in 𝓝 0, ∀ t < τ, t ∈ c.times N.mod → ∀ y ∈ c.atoms N t, Within w y 0 → y = 0) :
    c.atoms N τ ≤ c'.atoms N τ := fun x m => c'.mem_atoms_of_forall_gt N fun r l => by
  obtain ⟨t, g, T, le⟩ := (((c'.isOpen_times _).eventually_mem ht).and (eventually_le_nhds l)).exists_gt
  refine c'.atoms_mono N le (by_contra fun no => ?_)
  obtain ⟨w, p, a, b, d⟩ := (gap.and ((eventually_isolated (h.z ▸ s) T x).and (eventually_eq x 0))).exists_gt
  have u := Entry.entry_le_of_sharp s p a m fun k => no (d k ▸ zero_mem _)
  have v := Entry.le_entry_of_sharp (c := c') (τ := t) (x := x) (h.z ▸ s) one_ne_zero p fun r l =>
    ⟨c'.isLowerSet_times _ l.le T, fun y m k => have m := c'.atoms_mono N l.le m; no (b y m k ▸ m)⟩
  rw [Entry.entry_one] at u v
  rw [Entry.fibreWeight_one, ← h.G] at v; linarith

theorem atoms_le (ht : τ ∈ c'.times N.mod) : c.atoms N τ ≤ c'.atoms N τ :=
  h.atoms_le_of_gap s ht <| (eventually_isolated (h.z ▸ s) ht 0).mono fun _ k _ l T y m => k y <| c'.atoms_mono N l.le <|
    h.atoms_le_of_gap s (c'.isLowerSet_times _ l.le ht) ((eventually_isolated s T 0).mono fun _ k _ l _ y m => k y (c.atoms_mono N l.le m)) m

theorem times_subset : c'.times M ⊆ c.times M := fun τ ht => by_contra fun no => by
  obtain ⟨p, l, pp⟩ := Nat.exists_infinite_primes (c'.leg + 1)
  have : NeZero p := ⟨pp.ne_zero⟩
  have le : (Window.of p M).image c.core ≤ c'.atoms (.of p M) τ := c.group_of_notMem M no ▸ h.atoms_le (N := .of p M) s ht
  obtain ⟨u, z, k⟩ | k := c.hasLine_core
  · obtain ⟨w, o, a⟩ := (eventually_isolated (N := .of p M) (h.z ▸ s) ht 0).exists_gt
    simpa [o.ne', z] using a ((w / ‖u‖) • u, 0) (le ⟨0, Window.inCell_zero.2 (zero_mem _), k _⟩) ⟨rfl, by simp [norm_smul, z, abs_of_pos o]⟩
  obtain ⟨a, o, m⟩ := Entry.exists_order_of_line (N := .of p M) pp (dvd_mul_right ..) (k p pp)
  obtain ⟨i, e⟩ := c'.exists_leg_pow_smul (.of p M) (h.z ▸ s) ht (le m) rfl
  exact (Nat.le_of_dvd c'.leg_prime.pos (pp.dvd_of_dvd_pow (o.symm.dvd.trans (addOrderOf_dvd_of_nsmul_eq_zero (congrArg Prod.snd e))))).not_gt l

theorem times_of_sharp : c.times M = c'.times M := (h.symm.times_subset (h.z ▸ s) M).antisymm (h.times_subset s M)

theorem ball_eq_of_sharp (ht : t ∈ c.times N.mod) : c.ball N t = c'.ball N t := by
  rw [c.ball_of_sharp N s, c'.ball_of_sharp N (h.z ▸ s), (h.atoms_le s (h.times_of_sharp s N.mod ▸ ht)).antisymm (h.symm.atoms_le (h.z ▸ s) ht)]

theorem measure_eq_of_sharp (t) : c.measure M t = c'.measure M t := by
  by_cases ht : t ∈ c.times M; swap
  · rw [c.measure_of_notMem M ht, c'.measure_of_notMem M (h.times_of_sharp s M ▸ ht)]
  refine Integrates.ext (c.integrable M t) (c'.integrable M t) fun φ => ?_
  obtain ⟨N, F, d⟩ := exists_fits φ M
  have e {t} (m : t ∈ c.times N.mod) : t ∈ c'.times N.mod := h.times_of_sharp s N.mod ▸ m
  obtain ⟨τ, T, rfl⟩ : ∃ τ ∈ c.times N.mod, c.modulusChangeTime N.mod M τ = t := ⟨_, c.timeChange_mem_times M _ ht, by rw [c.timeChange_timeChange _ _ _ ht, c.timeChange_self M ht]⟩
  have v {t} (m : t ∈ c.times N.mod) : c.speed N.mod M t = c'.speed N.mod M t := by
    rw [c.speed_eq_card N M m d, c'.speed_eq_card N M (e m) d, h.ball_eq_of_sharp s m]
  have k : c.modulusChangeTime N.mod M τ = c'.modulusChangeTime N.mod M τ := by
    rw [(c.modulusChangeTime_eq_integral _ M T).2, (c'.modulusChangeTime_eq_integral _ M (e T)).2, setIntegral_congr_fun measurableSet_Iic fun t l => congrArg (· - 1) (v (c.isLowerSet_times _ l T))]
  refine mul_left_cancel₀ (c.speed_pos _ M T).ne' ?_
  rw [← mass_apply, ← mass_apply, c.speed_mul_mass_timeChange _ M T, k, v T, c'.speed_mul_mass_timeChange _ M (e T), c.mass_eq_ball N T F, c'.mass_eq_ball N (e T) F, h.ball_eq_of_sharp s T]

end Grand.Chain.Same
