import Gln.GaussianModel.AllRanks.EntryTimes.AdelicBumps

noncomputable section

namespace Grand.Entry

open MeasureTheory 𝔸 Matrix Set Real
open scoped SchwartzMap

variable {n : ℕ} {c : Chain n} {N : Window} {t τ w : ℝ} {x : N.Point n} {d M : ℕ} {f : 𝓢(Euc (Fin n), ℝ)} {u : Fin n → 𝔸}

theorem fits_bump (N : Window) (f : 𝓢(Euc (Fin n), ℝ)) : N.Fits (bump f N.mod 0) := by
  refine ⟨fun h => (N.inCell_zero.2 (by simpa using not_imp_comm.1 bump_of_notMem h)).mem, fun {x y} e m => ?_⟩
  have := add_mem_cancel_left m (y := finite y)
  rw [sub_add_cancel] at this
  classical simp [bump_zero, Test.cell_apply, NeZero.ne, e, this]

theorem one_le_mass_bump [NeZero M] (s : c.z = 0) (h : IsBump w f) (ht : t ∈ c.times M) : 1 ≤ c.mass M t (bump f M 0) := by
  simpa [h.zero] using le_hasSum (c.hasSum_mass (.int M) s ht (fits_bump _ f)) 0 fun _ _ => h.bump_nonneg ..

theorem le_G_gap_of_sharp [NeZero M] (s : c.z = 0) (h : IsBump w f) (H : ∀ t < τ, t ∈ c.times M ∧ ∀ x ∈ c.group M t, bump f M u x = 0) :
    τ ≤ c.G (gap f M u) := by
  refine le_of_forall_lt_imp_le_of_dense fun r l => ((hasTotal_step r).mono (hasTotal_gap c M h ((H r l).2 0 (zero_mem _))) rfl fun t => ?_).trans
    (sub_le_self _ (tailPart_gap_nonneg h M u))
  obtain lt | lt := le_or_gt t r
  · obtain ⟨ht, z⟩ := H t (lt.trans_lt l)
    have : c.mass M t (bump f M u) = 0 := integral_eq_zero_of_ae ((c.ae_mem_group M s t).mono z)
    simpa [lt, gap_eq, this] using one_le_mass_bump s h ht
  · simpa [lt] using mass_gap_nonneg h M M t u

theorem le_entry_of_sharp (s : c.z = 0) (hd : d ≠ 0) (hw : 0 < w) (h : ∀ t < τ, t ∈ c.times N.mod ∧ ∀ y ∈ c.atoms N t, ¬Within w y x) :
    τ ≤ entry c N d w x + c.zp d := by
  have : NeZero d := ⟨hd⟩
  obtain ⟨u, e, m, eq⟩ := exists_entry_eq_G c hd w x
  rw [eq, ← sub_le_iff_le_add]
  refine le_G_gap_of_sharp s (isBump_round hw) fun t l => ?_
  obtain ⟨ht, H⟩ := h (t + c.anomaly d) (by rw [c.anomaly_nat hd, s]; linarith)
  have sm := (isBump_round hw).lives (d * N.mod) u
  exact ⟨(c.mem_times_mul _ hd).2 ht, fun v hv => by_contra fun ne =>
    H (real v, x.2) ⟨finite v, inCell_of_sub m (sm.mem ne), c.group_mul_le _ hd t hv⟩ ⟨rfl, e ▸ sm.near ne⟩⟩

theorem entry_le_of_sharp (s : c.z = 0) (hw : 0 < w) (h : ∀ t < τ, t ∈ c.times N.mod → ∀ y ∈ c.atoms N t, Within w y 0 → y = 0)
    (hx : x ∈ c.atoms N τ) (far : ¬Within w x 0) : entry c N 1 w x ≤ τ := by
  obtain ⟨y, m, g⟩ := hx
  have b := isBump_round (E := Euc (Fin n)) hw
  have T := hasTotal_gap c N.mod b (b.far (d := 1) (u := vec x.1 y) rfl m far)
  rw [tailPart_gap_eq_zero_of_mem_core (c.group_le_core _ τ g), sub_zero] at T
  refine (entry_le_G (u := vec x.1 y) one_ne_zero rfl m).trans (T.mono (hasTotal_step τ) rfl fun t => ?_)
  have pos : (0 : ℝ) ≤ (Iic τ).indicator 1 t := indicator_nonneg (by simp) t
  rw [one_mul]
  obtain l | l := le_or_gt τ t
  · rwa [gap, map_sub, c.mass_apply, c.mass_apply, Chain.integral_translate_of_map (c.map_add_measure _ s (c.group_mono _ l g)), sub_self]
  by_cases ht : t ∈ c.times N.mod
  swap
  · rwa [c.mass_apply, c.measure_of_notMem _ ht, integral_zero_measure]
  have : c.mass N.mod t (bump (round _ w) N.mod 0) = 1 := by
    refine (c.hasSum_mass N s ht (fits_bump ..)).tsum_eq.symm.trans
      ((tsum_eq_single 0 fun a ne => by_contra fun z => ne (Subtype.ext (h t l ht a a.2 ?_))).trans (by simp [b.zero]))
    have h₁ := (b.lives N.mod 0).mem z
    have h₂ := (b.lives N.mod 0).near z
    exact ⟨(N.inCell_lift a.1.2).unique (N.inCell_zero.2 (by simpa [Window.point] using h₁)), by simpa [Window.point] using h₂⟩
  simpa [gap_eq, this, l.le] using mass_bump_nonneg b ..

end Grand.Entry
