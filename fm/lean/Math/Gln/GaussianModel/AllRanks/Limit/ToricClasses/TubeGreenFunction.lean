import Gln.GaussianModel.AllRanks.EntryTimes.SharpPlaces

namespace Grand.Limit.Build

open Entry Filter Topology

variable {n : ℕ} {c : Chain n} {N : Window} {t t' : ℝ}

theorem exists_atom (s : c.z = 0) (ht : t ∈ c.times N.mod) (rank : (c.ball N t).rank = n) : ∃ x ∈ c.atoms N t, x.1 ≠ 0 := by
  by_contra! h
  have sharp : (c.ball N t).IsSharp := by rw [c.ball_of_sharp N s]; exact AtomicBall.isSharp_sharp _
  rw [sharp.rank_eq, c.points_ball N s ht, Submodule.span_eq_bot.2 (Set.forall_mem_image.2 h), finrank_bot] at rank
  exact c.dim_ne_zero rank.symm

theorem exists_entry_lt (s : c.z = 0) (ht : t ∈ c.times N.mod) (lt : t' < t) {x} (hx : x ∈ c.atoms N t') (x0 : x.1 ≠ 0) :
    ∃ w y, entry c N 1 w x < entry c N 1 w y + c.zp 1 := by
  have small {y : Euc (Fin n)} (h : y ≠ 0) : ∀ᶠ w in 𝓝[>] (0 : ℝ), w < ‖y‖ / 3 := nhdsWithin_le_nhds (eventually_lt_nhds (by positivity))
  obtain ⟨w, hw, wx, far⟩ : ∃ w : ℝ, 0 < w ∧ w < ‖x.1‖ / 3 ∧ ∀ y ∈ {y | y ∈ c.atoms N t ∧ ‖y.1‖ ≤ ‖x.1‖}, y.1 ≠ 0 → w < ‖y.1‖ / 3 :=
    (eventually_mem_nhdsWithin.and ((small x0).and ((c.finite_atoms N s ht _).eventually_all.2 fun _ _ => eventually_imp_distrib_left.2 small))).exists
  have zero {y} (hy : y ∈ c.atoms N t) (l : ‖y.1‖ ≤ 3 * w) : y.1 = 0 := by_contra fun h => by linarith [far y ⟨hy, by linarith⟩ h]
  have : Nontrivial (Euc (Fin n)) := ⟨_, _, x0⟩
  obtain ⟨u, hu⟩ := exists_norm_eq (Euc (Fin n)) (c := 2 * w) (by positivity)
  have a := entry_le_of_sharp s hw (fun r hr _ y hy h => Prod.ext (zero (c.atoms_mono _ (hr.trans lt).le hy) (by linarith [show ‖y.1‖ ≤ w by simpa using h.2])) h.1)
    hx fun h => by linarith [show ‖x.1‖ ≤ w by simpa using h.2]
  have b := le_entry_of_sharp (N := N) (x := (u, 0)) (τ := t) s one_ne_zero hw fun r hr => ⟨c.isLowerSet_times _ hr.le ht, fun y hy h => by
    have d : ‖y.1 - u‖ ≤ w := h.2
    rw [zero (c.atoms_mono _ hr.le hy) (by linarith [norm_sub_norm_le y.1 u]), zero_sub, norm_neg] at d
    linarith⟩
  exact ⟨w, _, (a.trans_lt lt).trans_le b⟩

theorem val_ne_zero (tube : c.InTube) (balance : ∀ φ, ∃ ψ, c.G φ = c.val ψ) : c.val ≠ 0 := fun e => by
  have G (φ) : c.G φ = 0 := let ⟨_, h⟩ := balance φ; by rw [h, e, AddMonoidHom.zero_apply]
  have s : c.z = 0 := by simp [Chain.z, Chain.anomaly, G]
  have T (N : Window) (w) (x : N.Point n) : entry c N 1 w x = 0 := by
    simp only [entry, G]
    exact le_antisymm (Real.sInf_nonpos (Set.forall_mem_image.2 fun _ _ => le_rfl)) (Real.sInf_nonneg (Set.forall_mem_image.2 fun _ _ => le_rfl))
  obtain ⟨t, ht, t', lt, rank⟩ := tube
  obtain ⟨x, hx, x0⟩ := exists_atom (N := .sym 1) s (c.isLowerSet_times 1 lt.le ht) rank
  obtain ⟨w, y, h⟩ := exists_entry_lt (N := .sym 1) s ht lt hx x0
  simp [T, Chain.zp, Chain.anomaly, G] at h

end Grand.Limit.Build
