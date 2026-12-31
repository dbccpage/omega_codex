import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Polydiscs.Polynomials
noncomputable section
open Filter Topology
namespace ArtinSoluble.C.Rec
variable {p : ℕ} [Fact p.Prime] {ι κ κ' X Y Z : Type} [Fintype ι] [Fintype κ] [Fintype κ']
  {R R' : Subring ℂ_[p]}

namespace Disc
variable {D : Disc p ι X} {E : Disc p κ Y} {F : Disc p κ' Z} {f g : X → ℂ_[p]} {c : (ι → PInvertedNaturals p) → ℂ_[p]}
  {φ : X → Y} {ρ ε : ℝ}
open Ser

def _root_.ArtinSoluble.C.Rec.Ser.Conv (c : (ι → PInvertedNaturals p) → ℂ_[p]) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ < 1 → Tendsto (fun a => ‖c a‖ * ρ ^ deg a) cofinite (𝓝 0)

theorem _root_.ArtinSoluble.C.Rec.Ser.conv_iff : Conv c ↔ ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∀ ε > 0, ∀ᶠ a in cofinite, ‖c a‖ * ρ ^ deg a ≤ ε := by
  refine forall₃_congr fun ρ h0 _ => ?_
  rw [Metric.nhds_basis_closedBall.tendsto_right_iff]
  simp [abs_of_pos (Real.rpow_pos_of_pos h0 _)]

theorem exists_isSeries (D : Disc p ι X) (h : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → Tendsto (fun a => ‖c a‖ * ρ ^ deg a) cofinite (𝓝 0)) :
    ∃ f, D.IsSeries c f := by
  refine ⟨fun x => ∑' a, c a * D.mon a x, h, fun x => Summable.hasSum ?_⟩
  obtain ⟨ρ, h0, h1, hx⟩ := exists_rho (D.rad_lt x)
  exact NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (squeeze_zero_norm (fun a => norm_term_le hx _ a) (h ρ h0 h1))

theorem _root_.ArtinSoluble.C.Rec.Ser.series_add {d} (h : D.IsSeries c f) (k : D.IsSeries d g) : D.IsSeries (c + d) (f + g) := by
  refine ⟨fun ρ h0 h1 => ?_, fun x => by simpa [add_mul] using (h.sum x).add (k.sum x)⟩
  have := (h.conv ρ h0 h1).add (k.conv ρ h0 h1)
  rw [add_zero] at this
  refine squeeze_zero (fun a => by positivity) (fun a => ?_) this
  rw [← add_mul]; gcongr; exact norm_add_le _ _

theorem _root_.ArtinSoluble.C.Rec.Ser.series_smul (r : ℂ_[p]) (h : D.IsSeries c f) : D.IsSeries (r • c) (r • f) :=
  ⟨fun ρ h0 h1 => by simpa [mul_assoc] using (h.conv ρ h0 h1).const_mul ‖r‖,
    fun x => by simpa [mul_assoc] using (h.sum x).mul_left r⟩

theorem _root_.ArtinSoluble.C.Rec.Ser.series_sub {d} (h : D.IsSeries c f) (k : D.IsSeries d g) : D.IsSeries (c - d) (f - g) := by
  simpa [sub_eq_add_neg] using series_add h (series_smul (-1) k)

theorem _root_.ArtinSoluble.C.Rec.Ser.series_mon (a : ι → PInvertedNaturals p) : D.IsSeries (fun b => if b = a then 1 else 0) (D.mon a) := by
  refine ⟨fun ρ _ _ => tendsto_const_nhds.congr' ?_, fun x => ?_⟩
  · filter_upwards [eventually_cofinite_ne a] with b hb; simp [hb]
  · simpa using hasSum_single (f := fun b => (if b = a then 1 else 0) * D.mon b x) a (fun b hb => by simp [hb])

theorem _root_.ArtinSoluble.C.Rec.Ser.tail_le (h : D.IsSeries c f) (s : Finset (ι → PInvertedNaturals p)) (hε : 0 ≤ ε)
    (hs : ∀ a ∉ s, ‖c a‖ * ρ ^ deg a ≤ ε) {x : X} (hx : D.rad x ≤ ρ) : ‖f x - ∑ a ∈ s, c a * D.mon a x‖ ≤ ε :=
  hasSum_norm_le (s.hasSum_iff_compl.1 (h.sum x)) hε fun a => (norm_term_le hx _ _).trans (hs a a.2)

theorem _root_.ArtinSoluble.C.Rec.Ser.eventually_tail (h : D.IsSeries c f) (hρ : ρ < 1) (hε : 0 < ε) :
    ∀ᶠ s in atTop, ∀ x, D.rad x ≤ ρ → ‖f x - ∑ a ∈ s, c a * D.mon a x‖ ≤ ε := by
  obtain ⟨r, h0, h1, hr⟩ := exists_rho hρ
  have := eventually_cofinite.1 (conv_iff.1 h.conv r h0 h1 ε hε)
  filter_upwards [eventually_ge_atTop this.toFinset] with s hs x hx
  exact tail_le h s hε.le (fun a ha => by_contra fun k => ha (hs (this.mem_toFinset.2 k))) (hx.trans hr)

theorem IsSeries.mem (h : D.IsSeries c f) (hc : ∀ a, c a ∈ R) : f ∈ D.holIn R := by
  refine Approx.mem fun ρ hρ ε hε => ?_
  obtain ⟨s, hs⟩ := (eventually_tail h hρ hε).exists
  exact ⟨∑ a ∈ s, (fun _ => c a) * D.mon a, sum_mem fun a _ => mul_mem (const_mem (hc a)) (mon_mem a),
    by simpa using hs⟩

theorem _root_.ArtinSoluble.C.Rec.Ser.series_le_iff (h : D.IsSeries c f) (h0 : 0 < ρ) (h1 : ρ < 1) :
    (∀ x, D.rad x ≤ ρ → ‖f x‖ ≤ ε) ↔ ∀ a, ‖c a‖ * ρ ^ deg a ≤ ε := by
  refine ⟨fun H a => le_of_lt_rho h0 fun r r0 r1 => ?_, fun H x hx => ?_⟩
  · obtain ⟨x, hx, hm⟩ := exists_pt D r0 r1 h1.le
    refine le_of_forall_gt_imp_ge_of_dense fun δ hδ => ?_
    obtain ⟨s, hs, ha⟩ := ((eventually_tail h h1 (((norm_nonneg _).trans (H x hx)).trans_lt hδ)).and
      (eventually_ge_atTop {a})).exists
    refine le_trans ?_ (term_le (c := c) (s.erase a) a (by simp) (fun y hy => ?_) hx)
    · rw [norm_mul]; gcongr; exact hm a
    · rw [Finset.add_sum_erase s (fun b => c b * D.mon b y) (ha (by simp))]
      simpa using sub_le' ((H y hy).trans hδ.le) (hs y hy)
  · simpa using tail_le h ∅ (le_trans (by positivity) (H 0)) (fun a _ => H a) hx

theorem _root_.ArtinSoluble.C.Rec.Ser.exists_series (hf : f ∈ D.holIn R) : ∃ c, D.IsSeries c f ∧ ∀ a, c a ∈ closure (R : Set ℂ_[p]) := by
  obtain ⟨g, hg, H⟩ := approx_seq (mem_holIn.1 hf)
  have : ∀ n, ∃ c, D.IsSeries c (g n) ∧ ∀ a, c a ∈ R := fun n => by
    refine poly_ind (P := fun g => ∃ c, D.IsSeries c g ∧ ∀ a, c a ∈ R) ?_ ?_ (hg n)
    · refine fun r hr a => ⟨_, series_smul r (series_mon a), fun b => ?_⟩
      by_cases h : b = a <;> simp [h, hr]
    · rintro _ _ ⟨c, h, hc⟩ ⟨d, k, hd⟩
      exact ⟨_, series_add h k, fun a => add_mem (hc a) (hd a)⟩
  choose d hd hR using this
  have K : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∀ ε > 0, ∃ N, (∀ x, D.rad x ≤ ρ → ‖f x - g N x‖ ≤ ε) ∧
      ∀ n ≥ N, ∀ a, ‖d n a - d N a‖ * ρ ^ deg a ≤ ε := fun ρ h0 h1 ε hε => by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (H ρ h1 ε hε)
    refine ⟨N, hN N le_rfl, fun n hn => (series_le_iff (series_sub (hd n) (hd N)) h0 h1).1 fun x hx => ?_⟩
    simpa using sub_le' (hN N le_rfl x hx) (hN n hn x hx)
  have : ∀ a, ∃ c, Tendsto (d · a) atTop (𝓝 c) := fun a => by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
    obtain ⟨N, -, hN⟩ := K (1 / 2) (by norm_num) (by norm_num) (ε / 2 * (1 / 2) ^ deg a) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    exact (le_of_mul_le_mul_right (hN n hn a) (by positivity)).trans_lt (half_lt_self hε)
  choose c hc using this
  have K : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∀ ε > 0, ∃ N, (∀ x, D.rad x ≤ ρ → ‖f x - g N x‖ ≤ ε) ∧
      ∀ a, ‖c a - d N a‖ * ρ ^ deg a ≤ ε := fun ρ h0 h1 ε hε => by
    obtain ⟨N, h, hN⟩ := K ρ h0 h1 ε hε
    exact ⟨N, h, fun a => le_of_tendsto (((hc a).sub_const _).norm.mul_const _)
      (eventually_atTop.2 ⟨N, fun n hn => hN n hn a⟩)⟩
  obtain ⟨f', h⟩ := D.exists_isSeries (c := c) <| conv_iff.2 fun ρ h0 h1 ε hε => by
    obtain ⟨N, -, hN⟩ := K ρ h0 h1 ε hε
    filter_upwards [conv_iff.1 (hd N).conv ρ h0 h1 ε hε] with a ha
    have := hN a
    rw [← le_div_iff₀ (by positivity)] at this ha ⊢
    simpa using add_le' this ha
  obtain rfl : f = f' := funext fun x => eq_of_forall_dist_le fun ε hε => by
    obtain ⟨ρ, h0, h1, hx⟩ := exists_rho (D.rad_lt x)
    obtain ⟨N, k, hN⟩ := K ρ h0 h1 ε hε
    simpa [dist_eq_norm] using sub_le' (k x hx) ((series_le_iff (series_sub h (hd N)) h0 h1).2 hN x hx)
  exact ⟨c, h, fun a => mem_closure_of_tendsto (hc a) (.of_forall fun n => hR n a)⟩

theorem IsSeries.coeff_eq (h : D.IsSeries c f) : D.coeff f = c := by
  have k : D.IsSeries (D.coeff f) f := Classical.epsilon_spec (p := (D.IsSeries · f)) ⟨c, h⟩
  funext a
  have := (series_le_iff (ρ := 1 / 2) (ε := 0) (series_sub k h) (by norm_num) (by norm_num)).1 (by simp) a
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (nonpos_of_mul_nonpos_left this (by positivity)))
theorem isSeries_coeff (hf : f ∈ D.hol) : D.IsSeries (D.coeff f) f := by
  obtain ⟨c, h, -⟩ := exists_series hf
  rwa [h.coeff_eq]
theorem coeff_mem (hR : IsClosed (R : Set ℂ_[p])) (hf : f ∈ D.holIn R) (a) : D.coeff f a ∈ R := by
  obtain ⟨c, h, k⟩ := exists_series hf
  rw [h.coeff_eq]; exact hR.closure_subset (k a)
theorem coeff_add (hf : f ∈ D.hol) (hg : g ∈ D.hol) : D.coeff (f + g) = D.coeff f + D.coeff g :=
  (series_add (isSeries_coeff hf) (isSeries_coeff hg)).coeff_eq
theorem coeff_smul (r : ℂ_[p]) (hf : f ∈ D.hol) : D.coeff (r • f) = r • D.coeff f :=
  (series_smul r (isSeries_coeff hf)).coeff_eq
theorem coeff_mon (a b : ι → PInvertedNaturals p) : D.coeff (D.mon a) b = if b = a then 1 else 0 :=
  congrFun (series_mon a).coeff_eq b

theorem _root_.ArtinSoluble.C.Rec.Ser.hasSum_coeff {σ : Type} (e : σ → ι → PInvertedNaturals p) (u : σ → ℂ_[p])
    (hu : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → Tendsto (fun s => ‖u s‖ * ρ ^ deg (e s)) cofinite (𝓝 0))
    (h : ∀ x, HasSum (fun s => u s * D.mon (e s) x) (f x)) (a : ι → PInvertedNaturals p) :
    HasSum (fun s => if e s = a then u s else 0) (D.coeff f a) := by
  have hs : ∀ a, Summable fun s => if e s = a then u s else 0 := fun a => by
    have := (hu (1 / 2) (by norm_num) (by norm_num)).div_const ((1 / 2) ^ deg a)
    rw [zero_div] at this
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (squeeze_zero_norm (fun s => ?_) this)
    split_ifs with k
    · rw [k, le_div_iff₀ (by positivity)]
    · rw [norm_zero]; positivity
  suffices D.IsSeries (fun a => ∑' s, if e s = a then u s else 0) f by rw [this.coeff_eq]; exact (hs a).hasSum
  refine ⟨conv_iff.2 fun ρ h0 h1 ε hε => ?_, fun x => ((h x).tsum_fiberwise e).congr_fun fun a => ?_⟩
  · filter_upwards [((eventually_cofinite.1 ((hu ρ h0 h1).eventually_le_const hε)).image e).eventually_cofinite_notMem]
      with a ha
    rw [← le_div_iff₀ (by positivity)]
    refine hasSum_norm_le (hs a).hasSum (by positivity) fun s => ?_
    split_ifs with k
    · rw [le_div_iff₀ (by positivity), ← k]; exact by_contra fun H => ha ⟨s, H, k⟩
    · rw [norm_zero]; positivity
  · rw [tsum_subtype (e ⁻¹' {a}) fun s => u s * D.mon (e s) x, ← tsum_mul_right]
    exact tsum_congr fun s => by by_cases k : e s = a <;> simp [k]

theorem coeff_mul (hf : f ∈ D.hol) (hg : g ∈ D.hol) (a : ι → PInvertedNaturals p) :
    HasSum (fun b : (ι → PInvertedNaturals p) × (ι → PInvertedNaturals p) => if b.1 + b.2 = a then D.coeff f b.1 * D.coeff g b.2 else 0)
      (D.coeff (f * g) a) := by
  have : NonarchimedeanRing ℂ_[p] := ⟨NonarchimedeanAddGroup.is_nonarchimedean⟩
  have h := isSeries_coeff hf
  have k := isSeries_coeff hg
  refine hasSum_coeff _ _ (fun ρ h0 h1 => ?_) (fun x => ?_) a
  · refine (tendsto_mul_cofinite_nhds_zero (h.conv ρ h0 h1) (k.conv ρ h0 h1)).congr fun b => ?_
    rw [deg_add, Real.rpow_add h0, norm_mul]; ring
  · refine ((h.sum x).mul_of_nonarchimedean (k.sum x)).congr_fun fun b => ?_
    rw [mon_add, Pi.mul_apply]; ring

theorem norm_le_iff_on (hf : f ∈ D.hol) (h0 : 0 < ρ) (h1 : ρ < 1) :
    (∀ x, D.rad x ≤ ρ → ‖f x‖ ≤ ε) ↔ ∀ a, ‖D.coeff f a‖ * ρ ^ deg a ≤ ε := series_le_iff (isSeries_coeff hf) h0 h1
theorem norm_le_iff (hf : f ∈ D.hol) : (∀ x, ‖f x‖ ≤ ε) ↔ ∀ a, ‖D.coeff f a‖ ≤ ε := by
  refine ⟨fun H a => ?_, fun H x => hasSum_norm_le ((isSeries_coeff hf).sum x) ((norm_nonneg _).trans (H 0)) fun a => ?_⟩
  · simpa using le_of_lt_rho one_pos fun r h0 h1 => (norm_le_iff_on hf h0 h1).1 (fun x _ => H x) a
  · exact (norm_term_le (D.rad_lt x).le _ a).trans (by simpa using H a)
theorem mem_int : f ∈ D.int ↔ f ∈ D.hol ∧ ∀ x, ‖f x‖ ≤ 1 :=
  ⟨fun h => ⟨mem_hol h, (norm_le_iff (mem_hol h)).2 (coeff_mem IsRingOfIntegersOfClosed.closed h)⟩,
    fun h => (isSeries_coeff h.1).mem ((norm_le_iff h.1).1 h.2)⟩
theorem exists_bound (hf : f ∈ D.hol) (h : ρ < 1) : ∃ B, ∀ x, D.rad x ≤ ρ → ‖f x‖ ≤ B :=
  (approx_bound (mem_holIn.1 hf) h).imp fun _ => And.right

theorem _root_.ArtinSoluble.C.Rec.Ser.near_const (hf : f ∈ D.int) (h : ρ < 1) : ∃ B < 1, ∀ x, D.rad x ≤ ρ → ‖f x - D.coeff f 0‖ ≤ B := by
  obtain ⟨r, h0, h1, hr⟩ := exists_rho h
  have hs := isSeries_coeff (mem_hol hf)
  have fin := eventually_cofinite.1 (conv_iff.1 hs.conv r h0 h1 r h0)
  have : ∀ a, ∀ᶠ B in 𝓝 (1 : ℝ), a ≠ 0 → ‖D.coeff f a‖ * r ^ deg a ≤ B := fun a =>
    eventually_imp_distrib_left.2 fun ha => eventually_ge_nhds <|
      (mul_le_of_le_one_left (by positivity) (coeff_mem IsRingOfIntegersOfClosed.closed hf a)).trans_lt
        (Real.rpow_lt_one h0.le h1 (deg_pos ha))
  obtain ⟨B, hB, k, hrB⟩ := ((fin.eventually_all.2 fun a _ => this a).and (eventually_ge_nhds h1)).exists_lt
  refine ⟨B, hB, fun x hx => ?_⟩
  simpa [mon_zero] using tail_le hs {0} (h0.le.trans hrB) (fun a ha => by
    by_cases H : ‖D.coeff f a‖ * r ^ deg a ≤ r
    exacts [H.trans hrB, k a H (by simpa using ha)]) (hx.trans hr)

theorem _root_.ArtinSoluble.C.Rec.Ser.sub_const_lt (hf : f ∈ D.int) (x : X) : ‖f x - D.coeff f 0‖ < 1 := by
  obtain ⟨B, hB, h⟩ := near_const hf (D.rad_lt x)
  exact (h x le_rfl).trans_lt hB

theorem exists_bound_lt (hf : f ∈ D.int) {x₀ : X} (h₀ : ‖f x₀‖ < 1) (h : ρ < 1) :
    ∃ B < 1, ∀ x, D.rad x ≤ ρ → ‖f x‖ ≤ B := by
  obtain ⟨B, hB, k⟩ := near_const hf h
  refine ⟨max B ‖D.coeff f 0‖, max_lt hB (by simpa using sub_lt' h₀ (sub_const_lt hf x₀)), fun x hx => ?_⟩
  rw [← sub_add_cancel (f x) (D.coeff f 0)]
  exact add_le' (le_max_of_le_left (k x hx)) (le_max_right _ _)

theorem _root_.ArtinSoluble.C.Rec.Ser.exists_top (hf : f ∈ D.hol) (hne : f ≠ 0) (h0 : 0 < ρ) (h1 : ρ < 1) :
    ∃ m > 0, ∃ A : Finset (ι → PInvertedNaturals p), A.Nonempty ∧ (∀ a, ‖D.coeff f a‖ * ρ ^ deg a ≤ m) ∧
      ∀ a, a ∈ A ↔ ‖D.coeff f a‖ * ρ ^ deg a = m := by
  obtain ⟨a, ha⟩ : ∃ a, 0 < ‖D.coeff f a‖ := by
    by_contra! H
    exact hne (funext fun x => norm_le_zero_iff.1 ((norm_le_iff hf).2 H x))
  let w := fun a => ‖D.coeff f a‖ * ρ ^ deg a
  have hw : 0 < w a := mul_pos ha (by positivity)
  have fin : {b | w a ≤ w b}.Finite := by
    simpa using eventually_cofinite.1 (((isSeries_coeff hf).conv ρ h0 h1).eventually_lt_const hw)
  obtain ⟨b, hb, H⟩ := Set.exists_max_image _ w fin ⟨a, le_refl (w a)⟩
  have fin' : {d | w d = w b}.Finite := fin.subset fun d (hd : _ = _) => le_trans hb hd.ge
  exact ⟨w b, hw.trans_le hb, fin'.toFinset, ⟨b, by simp⟩,
    fun d => (le_total (w a) (w d)).elim (H d) (·.trans hb), fun d => fin'.mem_toFinset⟩

theorem _root_.ArtinSoluble.C.Rec.Ser.hol_mul_ne_zero (hf : f ∈ D.hol) (hg : g ∈ D.hol) (f0 : f ≠ 0) (g0 : g ≠ 0) : f * g ≠ 0 := by
  obtain ⟨ρ, h0, h1, -⟩ := exists_rho one_pos
  obtain ⟨m, m0, A, A0, hm, hA⟩ := exists_top hf f0 h0 h1
  obtain ⟨n, n0, B, B0, hn, hB⟩ := exists_top hg g0 h0 h1
  obtain ⟨a, ha, b, hb, U⟩ := UniqueSums.uniqueAdd_of_nonempty A0 B0
  intro H
  have z : D.coeff (f * g) (a + b) = 0 := norm_le_zero_iff.1 ((norm_le_iff (mul_mem hf hg)).1 (by rw [H]; simp) _)
  have key : ∀ a b, ‖D.coeff f a * D.coeff g b‖ * ρ ^ deg (a + b) =
      (‖D.coeff f a‖ * ρ ^ deg a) * (‖D.coeff g b‖ * ρ ^ deg b) := fun a b => by
    rw [deg_add, Real.rpow_add h0, norm_mul]; ring
  have := hasSum_norm_lt (ε := ‖D.coeff f a * D.coeff g b‖) (hasSum_ite_sub_hasSum (coeff_mul hf hg (a + b)) (a, b)) ?_
  · simp [z] at this
  rintro ⟨u, v⟩
  refine lt_of_mul_lt_mul_right (a := ρ ^ deg (a + b)) ?_ (by positivity)
  rw [key, (hA a).1 ha, (hB b).1 hb]
  split_ifs with k l
  · simpa using mul_pos m0 n0
  · rw [← l, key]
    rcases (hm u).lt_or_eq with hu | hu
    · exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hu (hn v) (by positivity) n0
    rcases (hn v).lt_or_eq with hv | hv
    · exact mul_lt_mul' (hm u) hv (by positivity) m0
    exact (k (Prod.ext_iff.2 (U ((hA u).2 hu) ((hB v).2 hv) l))).elim
  · simpa using mul_pos m0 n0

instance : IsDomain (D.holIn R) := by
  have := D.nonempty
  have : NoZeroDivisors (D.holIn R) := ⟨fun {f g} h => by
    by_contra! H
    exact hol_mul_ne_zero (mem_hol f.2) (mem_hol g.2) (by simpa using H.1) (by simpa using H.2) (congrArg Subtype.val h)⟩
  exact NoZeroDivisors.to_isDomain _

end Disc
end ArtinSoluble.C.Rec
