import Gln.GaussianModel.AllRanks.Heights.FarCycle.ScalarApproximation
import Gln.GaussianModel.AllRanks.ShtukaLowerBound.EvenBoxes

noncomputable section

namespace Grand.FarCycle
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass RankTwoForms.Planes Filter Topology Far Real Lower Finset
open GaussianFoundations.Motives (Qbar)
open _root_.Height (logHeight₁)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {𝕂 : Type} [Field 𝕂] [NumberField 𝕂] {𝔢 : 𝕂 →+* GaussianFoundations.Motives.Qbar} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {l ε η β : ℝ}

theorem ht_kern_le (p : 0 < l) (e : 0 ≤ ε) (e1 : ε ≤ 1) (z : ℚ) {X : L.Sub Unit} (b : Bdl X) :
    ht (kern W l z ε) ≤ ht X + l * (logHeight₁ z + log 2) * (ε * exc (kern W l z ε) X + exc X (kern W l z ε)) := by
  have k : Bdl (kern W l z ε) := Frame.bdl_frame_kernel _
  have s := (levels W).scale_width p
  unfold kern at *
  generalize (levels W).frame l = F at *
  have d (D : L.Div) (X : L.Sub Unit) : deg (fun _ => D) X = rk X * ddeg D - ht X := by simpa [deg, Degrees.vol_zero] using! Degrees.vol_add (fun _ => 0) D X
  have u : ht (X ⊓ F.kernel Unit 1 z ε) ≤ ht X + l * ddeg (taylorSize W z) * exc X (F.kernel Unit 1 z ε) := by
    have m := (F.mor_jet (κ := Unit) z ε zero_le_one).congr (f' := F.jet Unit z ε) fun x => by rw [Lin.Map.comp_apply, F.mem_polys.1 (by simp [F.polys_eq_top])]
    have := m.ht_ker_add_image b
    rw [Lin.Map.rk_image, map_smul, s, one_mul, smul_eq_mul] at this
    rw [Acts.kernel, F.polys_eq_top (by simp), top_inf_eq]; linarith [ht_nonneg (m.bundle_image b)]
  have v : ht (F.kernel Unit 1 z ε) ≤ ht (X ⊓ F.kernel Unit 1 z ε) + ε * l * ddeg (taylorSize W (-z : ℚ)) * exc (F.kernel Unit 1 z ε) X := by
    have m := F.mor_mul (κ := Unit) (f := ((levels W).width l).root z ε) (D := (ε * l) • taylorSize W (-z : ℚ)) (by
      simpa [s, ← sub_eq_add_neg] using! Coeffs.X_add_C_pow (W := W) (Z := .univ) (-z) (Width.ratio_N _ (((levels W).width l).ratio_len e)) (.of_forall fun _ => le_rfl))
    have n := F.neutral_polys (κ := Unit) (v := 1 - ε)
    have := m.fibre n.1 (Bdl.inf b k)
    rw [← F.multiples_eq (.root (by simp) e) e1 (by simp), ← F.kernel_eq (by simp) e, sup_eq_left.2 inf_le_right] at this
    simp only [Pi.zero_def, d, map_zero, map_smul, smul_eq_mul, n.2] at this
    rw [excess_eq_rank_sub_rank_inf₂, inf_comm _ X]
    linarith [ht_nonneg (Bdl.inf n.1 (Class.HasMap.preimage (P := Bdl) m.bundle_graph₃ (Bdl.inf b k)))]
  have := exc_nonneg X (F.kernel Unit 1 z ε); have := exc_nonneg (F.kernel Unit 1 z ε) X
  grw [v, u, ddeg_taylorSize_le_logHeight, ddeg_taylorSize_le_logHeight, _root_.Height.logHeight₁_neg]; linarith

namespace Base
variable (C : Base W 𝔢 ι) (j : ι)

theorem ht_kernel_le (p : 0 < l) (e : 0 ≤ ε) (e1 : ε ≤ 1) {X} (b : Bdl X) :
    letI K := C.emb j (C.kernel (coord j) l ε); ht K ≤ ht X + l * (ε * exc K X + exc X K) := by
  obtain ⟨Y, y⟩ := (C.limit j).exists_best b
  have k := C.rep_kernel_coord j p ε j
  refine (k.ht_le_of_tendsto (.of_forall fun n => ⟨Frame.bdl_frame_kernel _, ?_⟩) (y.tendsto_ht.add
    ((((C.tendsto_log j j).add ((C.tendsto_unit j).const_div_atTop (log 2))).const_mul l).mul (((k.tendsto_excess₂ y.1).const_mul ε).add (y.1.tendsto_excess₂ k))))).2.trans (by simp)
  exact (div_le_div_of_nonneg_right (ht_kern_le p e e1 _ (y.bdl n)) (C.unit_pos n).le).trans_eq (by rw [logHeight_int]; ring)

theorem le_tiltHt_kernel {d : ℝ} (p : 0 < l) (lt : d < l) : ∀ᶠ N : ℕ in atTop, d ≤ N * tiltHt l (C.emb j (C.kernel (coord j) l (N : ℝ)⁻¹)) := by
  obtain ⟨δ, lo, hi⟩ := exists_between (max_lt p lt)
  rw [max_lt_iff] at lo
  obtain ⟨a, val, im⟩ := C.exists_im (coord j) ⟨δ, lo.1⟩ 0 (coordUnit j) (by simp [coordUnit])
  have t := tendsto_const_div_atTop_nhds_zero_nat l
  filter_upwards [eventually_gt_atTop 0, t.eventually_lt_const (sub_pos.2 hi),
    (tendsto_nhdsWithin_iff.2 ⟨t, (eventually_gt_atTop 0).mono fun _ _ => Set.mem_Ioi.2 (by positivity)⟩).eventually (im.eventually_tilt (sub_pos.2 lo.2))] with N n thin near
  have b : 0 < l / N := by positivity
  have e : N * (l / N) = l := by field
  have r := ratio_rounding (τ := τ) lo.1
  have u := C.cost_apply_rels_jet_le_mul_kernel (coord j) (g := ![fun _ => 1, fun i => .X ^ (rounding τ δ i).toNat]) b n (Fin.forall_fin_two.2 ⟨.one, .X_pow (.of_ratio r)⟩)
    (Fin.forall_fin_two.2 ⟨⟨_, r, by simp⟩, ⟨_, r, by simp⟩⟩) (by linarith) (tiltedCostHeight (C.height j) l rfl)
  have v := (tiltedCostHeight (C.height j) l rfl).ratio_le ![1, a (l / N)] 0 1
  rw [show (fun b => (![1, a (l / N)] b).1) = fun b => C.jet (coord j) (l / N) (![fun _ => 1, fun i => .X ^ (rounding τ δ i).toNat] b) by
    simp [funext_iff, C.jet_one _ b, val _ b]] at v
  replace near := (abs_le.1 (near j l p.le)).1
  rw [← pow_one (coordUnit j), C.tilt_scal _ _ _ _ p.le] at near
  replace v := v.trans u
  rw [← Cost.apply_graph_matrixClass] at v
  simp [e, hi.le, abs_of_pos p] at v near
  exact near.trans v

def cell (l β : ℝ) : Sys C.Φ := sys ⊤ (C.kernel (coord j) l (β / l))

theorem excess_kernel (z) (p : 0 < l) (e : 0 ≤ ε) (e1 : ε ≤ 1) : exc ⊤ (C.kernel z l ε) = ε := by simp [excess_of_ge₂, C.rk_kernel z p e, e1]

theorem rank_cell (p : 0 < β) (le : β ≤ l) : (C.cell j l β).rank = β / l :=
  have q := p.trans_le le
  (Sys.rank_sys ..).trans (C.excess_kernel _ q (by positivity) (div_le_one_of_le₀ le q.le))

theorem over_cell (p : 0 < l) (q : 0 < β) : (C.cell j l β).Over C.k ⊤ :=
  Sys.over_sys.2 ⟨C.k.top, trivial, by simp [excess_of_ge₂, C.rk_kernel _ p (div_pos q p).le, p, q]⟩

theorem even_cell (p : 0 < l) (e : 0 < η) (i) : ∀ᶠ N : ℕ in atTop, (C.height i).Even (C.cell j l (l / N)) (Pi.single (M := fun _ => ℝ) j l i) η η := by
  have D0 : 0 ≤ Pi.single (M := fun _ => ℝ) j l i := by rw [Pi.single_apply]; positivity
  obtain ⟨ε, pos, even⟩ := isEven_of_low (L := C.M i) (ι := Unit) D0 (half_pos e) e
  filter_upwards [eventually_gt_atTop 0, C.le_tiltHt_kernel j p (sub_lt_self l pos), (tendsto_const_div_atTop_nhds_zero_nat l).eventually_le_const (half_pos e)]
    with N n low thin
  have n0 : 0 < (N : ℝ)⁻¹ := by positivity
  have rank := ((C.emb i).excess_hom_eq _ _).trans (C.excess_kernel (coord j) p n0.le (Nat.cast_inv_le_one N))
  have size := C.hasSize_kernel i j p n0.le
  rw [(C.emb i).map_top] at rank
  rw [cell, div_div_cancel_left' p.ne', (C.height i).even_sys C.k.top trivial]
  change IsEven (C.emb i ⊤) (C.emb i _) _ _ _
  rw [(C.emb i).map_top]
  convert even _ _ Neutral.top ?_ ?_ using 1
  · ring
  all_goals rw [top_inf_eq, rank]
  · exact size.mono (by rw [Pi.single_apply, Pi.single_apply]; split <;> nlinarith) (by positivity)
  refine le_lowHt fun X b => ?_
  obtain rfl | ne := eq_or_ne i j
  · have a := C.ht_kernel_le i p n0.le (Nat.cast_inv_le_one N) b
    have t := tiltHt_le p.le (hasSize_zero.1 size).1 (C.emb i (C.kernel (coord i) l (N : ℝ)⁻¹))
    rw [dist_self] at t
    grw [Pi.single_eq_same, low, mul_right_comm, mul_inv_cancel₀ (by positivity), t, a, ← thin]
    exacts [by rw [div_eq_mul_inv]; linarith, exc_nonneg ..]
  · rw [Pi.single_eq_of_ne ne]; linarith [ht_nonneg b, mul_pos pos n0, mul_nonneg e.le (exc_nonneg (C.emb i (C.kernel (coord j) l (N : ℝ)⁻¹)) X)]

theorem isBox_cell {a : ι → ℝ} (p : ∀ i, 0 < a i) (e : 0 < η) : ∀ᶠ N : ℕ in atTop, Maass.Height.IsBox C.height (fun i => C.cell i (a i) (a i / N)) a η η := by
  filter_upwards [eventually_gt_atTop 0, eventually_all.2 fun j => eventually_all.2 (C.even_cell j (p j) e)] with N n h
  exact ⟨fun i => C.over_cell i (p i) (div_pos (p i) (mod_cast n)), fun i => by simpa using h i i, fun {i j} n => by simpa [n] using h i j⟩

end Base
end Grand.FarCycle
