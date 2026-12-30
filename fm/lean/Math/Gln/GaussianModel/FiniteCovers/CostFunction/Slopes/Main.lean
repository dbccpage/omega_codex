import Gln.GaussianModel.FiniteCovers.CostFunction.Defs
import Gln.GaussianModel.FiniteCovers.CostFunction.Locality.BoundedOrders
import Gln.GaussianModel.FiniteCovers.CostFunction.Slopes.EnergyCancellation
import Gln.GaussianModel.Foundations.Zeros.Binomial.NarrowProfiles

noncomputable section
namespace FiniteCoverTheory.Cost
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Motives GaussianFoundations.Graphs GaussianFoundations.Crossings MeasureTheory Set Filter Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow}

namespace Slopes

theorem ht_sub_le {K K' X : L.Sub Unit} {J : L.Place → ℝ} (k' : Bdl K') (x : Bdl X) (i : Integrable J) (n : 0 ≤ᵐ[volume] J)
    (h : excMod J K K' + (ht K + ht K' - ht (K ⊓ K')) ≤ exc K K' * ∫ v, J v) : ht K - ht X ≤ (∫ v, J v) * dist X K + ht (K ⊓ K') := by
  have a := Places.ht_add_le_height i (Sheaf.sheaf X ⊔ Sheaf.sheaf K')
  rw [Sheaf.height_sheaf_sup x k', Hom.map_sup, Sheaf.sat_sheaf x, Sheaf.sat_sheaf k'] at a
  have b := mul_le_mul_of_nonneg_right (excess_triangle₄ K X K') (integral_nonneg_of_ae n)
  rw [show exc X K' = rk (X ⊔ K') - rk K' from rfl] at b
  rw [dist_eq_excess_add_excess]
  linarith [excMod_eq i n x k', show excMod J X K' ≤ excMod J K K' + exc X K * ∫ v, J v by simpa using excMod_le i n X K' K K',
    Degrees.ht_nonneg (Bdl.sup x k'), Degrees.ht_nonneg (Bdl.inf x k')]

variable (P : Plane L Z) (H : OpenSubgroup Z)

def distant (M : ℝ) : Set Z := Z.pos ⁻¹' Icc (-M) 1 ∩ ((H : Set Z)ᶜ ∪ Z.pos ⁻¹' Iic (-1 / 40))

theorem isCompact_distant (M) : IsCompact (distant H M) :=
  (Z.isCompact_preimage_pos isCompact_Icc).inter_right (H.isOpen.isClosed_compl.union (isClosed_Iic.preimage Z.continuous_pos))

theorem one_notMem_distant (M) : 1 ∉ distant H M := by norm_num [distant]

theorem distant_ne_top (M) : P.c.κTotal (distant H M) ≠ ⊤ := (P.c.crosses_total.finite (isCompact_distant H M) (one_notMem_distant H M)).ne

theorem distant_le : ∃ C ≥ 0, ∀ M ≥ 0, P.c.κTotal.real (distant H M) ≤ M + C := by
  obtain ⟨S, s⟩ := Arith.solved (c := P.c)
  obtain ⟨K, mertens⟩ := Zeros.mertens_measure
  refine ⟨|K| + P.c.κTotal.real (distant H 1), by positivity, fun M p => ?_⟩
  have c : IsCompact {z | -Z.pos z ∈ Icc (1 / 4) M} := Z.isCompact_preimage_pos isCompact_Icc.neg
  have sub : distant H M ⊆ {z | -Z.pos z ∈ Icc (1 / 4) M} ∪ distant H 1 := fun z m => (le_total (Z.pos z) (-1)).imp
    (fun l => ⟨by linarith, by linarith [m.1.1]⟩) fun l => ⟨⟨l, m.1.2⟩, m.2⟩
  grw [measureReal_mono sub (measure_union_ne_top (s.crosses.finite c (by norm_num)).ne (distant_ne_top P H 1)), measureReal_union_le,
    Zeros.Binom.measure_left s.crosses s.full measurableSet_Icc (Icc_subset_Ici_self.trans (by simp))]
  linarith [le_of_abs_le (mertens M p), le_abs_self K]

theorem fin_cut {Ψ : Z → ℝ} (f : P.Fin Ψ) (a b : ℝ) {U : Set Z} (u : IsClopen U) : P.Fin ((Z.pos ⁻¹' Ioo a b ∩ U).indicator Ψ) := by
  obtain ⟨h, p, l⟩ := f.isOpen.bdd.exists_ge 1
  convert (f.lattice (P.energy_ne_top.1 (P.M.energy_clopen a b (one_pos.trans_le p) u))).2.1 using 1
  ext z; by_cases m : z ∈ Z.pos ⁻¹' Ioo a b ∩ U
  · simpa only [constIndicatorProfile, Pi.inf_apply, indicator_of_mem m, left_eq_inf] using l _ (mem_range_self z)
  · simpa only [constIndicatorProfile, Pi.inf_apply, indicator_of_notMem m, right_eq_inf, Pi.zero_apply] using f.isOpen.nonneg z

theorem Fills.exists_rest {w C m : ℝ} {Ψ : Z → ℝ} (h : Fills P.c.square.energy halfIntervalBump w C m Ψ) : P.Fin (targetProfileOn H) ∧ ∃ β, P.Fin β ∧ targetProfileOn H + β = Ψ ∧
    ∀ z ∈ tsupport β, Z.pos z ∈ Icc (-m - C) (11 / 20) ∧ (z ∉ H ∨ Z.pos z ≤ -1 / 10) := by
  have s {ξ} (n : halfIntervalBump ξ ≠ 0) : -1 / 20 < ξ ∧ ξ < 11 / 20 := by
    have := halfIntervalBump.support_eq.le n; rw [ball_eq_Ioo] at this; norm_num [halfIntervalBump] at this ⊢; exact this
  have t {z} (n : Ψ z ≠ 0) : Z.pos z ∈ Ioo (-m - C) (11 / 20) :=
    ⟨not_le.1 (mt h.far n), not_le.1 fun l => (s (h.near (z := z) (by linarith) ▸ n)).2.not_ge l⟩
  have e : targetProfileOn H = (Z.pos ⁻¹' Ioo (-1 / 10) 1 ∩ H).indicator Ψ := by
    rw [targetProfileOn, inter_comm, ← indicator_indicator]; congr 1; ext z
    by_cases k : z ∈ Z.pos ⁻¹' Ioo (-1 / 10) 1
    · rw [indicator_of_mem k, h.near k.1.le]
    · rw [indicator_of_notMem k]; exact of_not_not fun n => k ⟨by linarith [s n], by linarith [s n]⟩
  refine ⟨e ▸ fin_cut P h.fin _ _ H.isClopen, _, ((fin_cut P h.fin (-m - C) 1 H.isClopen.compl).lattice (fin_cut P h.fin (-m - C) (-1 / 10) isClopen_univ)).1,
    ?_, fun z k => closure_minimal (t := Z.pos ⁻¹' Icc (-m - C) (11 / 20) ∩ ((H : Set Z)ᶜ ∪ Z.pos ⁻¹' Iic (-1 / 10))) (fun z => ?_)
      ((isClosed_Icc.preimage Z.continuous_pos).inter (H.isOpen.isClosed_compl.union (isClosed_Iic.preimage Z.continuous_pos))) k⟩
  · classical ext z; have := @s (Z.pos z); have := h.near (z := z); have := @t z; have : 0 ≤ Ψ z := h.fin.isOpen.nonneg z
    simp only [targetProfileOn, Pi.add_apply, Pi.sup_apply, Set.indicator, mem_inter_iff, mem_preimage, mem_Ioo, mem_compl_iff, mem_univ] at *; grind
  · classical have := @t z
    simp only [Function.mem_support, Pi.sup_apply, Set.indicator, mem_inter_iff, mem_preimage, mem_Ioo, mem_compl_iff, mem_univ, mem_Icc,
      mem_union, mem_Iic] at this ⊢; grind

end Slopes

open Slopes in
theorem eventually_ht_sub_le (P : Plane L Z) (H : OpenSubgroup Z) : ∀ᶠ w : ℕ in atTop, Bdl (P.K w (targetProfileOn H)) ∧ ∃ C ≥ 1, ∀ m ≥ 0, ∀ X, Bdl X →
    ht (P.K w (targetProfileOn H)) - ht X ≤ C * (m + 1) * dist X (P.K w (targetProfileOn H)) + C * exp (-m) := by
  obtain ⟨S, s⟩ := Arith.solved (c := P.c)
  obtain ⟨K, K₀, mertens⟩ := distant_le P H
  filter_upwards [(exists_fills s.gives (A := halfIntervalBump) halfIntervalBump.contDiff halfIntervalBump.nonneg' (by rw [halfIntervalBump.support_eq, ball_eq_Ioo]; norm_num [halfIntervalBump])).natCast_atTop,
    eventually_gt_atTop 0] with w ⟨C, C₁, h⟩ w₀
  have w₁ : (1 : ℝ) ≤ w := by exact_mod_cast w₀
  have f := ((h 0 le_rfl).choose_spec.exists_rest P H).1
  refine ⟨P.isBundle_K w f, max ((C + 1 + K) * (3 * (1 + C))) (3 + C), le_max_of_le_right (by linarith), fun m m₀ X x => ?_⟩
  obtain ⟨Ψ, h⟩ := h m m₀
  obtain ⟨-, β, b, rfl, supp⟩ := h.exists_rest P H
  have own : tsupport (targetProfileOn H) ⊆ H ∩ Z.pos ⁻¹' Icc (-1 / 20) (11 / 20) := closure_minimal
    (fun z n => (targetProfileOn_ne_zero.1 n).imp_right (Ioo_subset_Icc_self ·)) (H.isClosed.inter (isClosed_Icc.preimage Z.continuous_pos))
  have three {z} (l : Z.pos z ≤ 11 / 20) : Z.exp z < 3 := (exp_le_exp.2 (by linarith)).trans_lt exp_one_lt_three
  let U := Z.pos ⁻¹' Ioo (-(m + C + 1)) 1 ∩ ((H : Set Z)ᶜ ∪ Z.pos ⁻¹' Iio (-1 / 40))
  have o : IsOpen U := (isOpen_Ioo.preimage Z.continuous_pos).inter (H.isClosed.isOpen_compl.union (isOpen_Iio.preimage Z.continuous_pos))
  have sub : U ⊆ distant H (m + C + 1) := fun z k => ⟨Ioo_subset_Icc_self k.1, k.2.imp_right (le_of_lt (α := ℝ))⟩
  have mem (x) (a : x ∈ tsupport (targetProfileOn H)) (y) (b : y ∈ tsupport β) : x⁻¹ * y ∈ U := by
    obtain ⟨a, _, _⟩ := own a; obtain ⟨⟨_, _⟩, b⟩ := supp y b
    have e : Z.pos (x⁻¹ * y) = -Z.pos x + Z.pos y := by simp [Z.pos_mul]
    exact ⟨⟨by linarith, by linarith⟩, b.imp (mt (mul_mem_cancel_left (inv_mem a)).1) fun _ => show Z.pos _ < _ by linarith⟩
  have fin := ne_top_of_le_ne_top (distant_ne_top P H _) (measure_mono sub)
  have meas : Measurable fun v => P.c.κ v U := (Measure.measurable_coe o.measurableSet).comp P.c.measurable_κ
  have total : P.c.κTotal U = ∫⁻ v, P.c.κ v U := Measure.bind_apply o.measurableSet P.c.measurable_κ.aemeasurable
  let J (v) := (P.c.κ v).real U * (3 * (1 + C))
  have J₀ (v) : 0 ≤ J v := by positivity
  have i : Integrable J := (integrable_toReal_of_lintegral_ne_top meas.aemeasurable (total ▸ fin)).mul_const _
  have deg : ∫ v, J v ≤ (C + 1 + K) * (3 * (1 + C)) * (m + 1) := by
    rw [integral_mul_const, mul_right_comm]; gcongr
    simp only [measureReal_def]; rw [integral_toReal meas.aemeasurable (ae_lt_top meas (total ▸ fin)), ← total]
    exact ((measureReal_mono sub (distant_ne_top P H _)).trans (mertens _ (by positivity))).trans (by nlinarith)
  have μ : mass (targetProfileOn H + β) = w - exp (-m) := h.mass
  have lt : mass (targetProfileOn H + β) < w := by linarith [exp_pos (-m)]
  have d : Disjoint (tsupport (targetProfileOn H)) (tsupport β) :=
    disjoint_left.2 fun z a b => one_notMem_distant H _ (inv_mul_cancel z ▸ sub (mem z a z b))
  have zero : targetProfileOn H ⊓ β = 0 := funext fun z => by
    by_cases a : targetProfileOn H z = 0
    · simpa [a] using b.isOpen.nonneg z
    · simpa [image_eq_zero_of_notMem_tsupport (disjoint_left.1 d (subset_tsupport _ a))] using f.isOpen.nonneg z
  have sup : targetProfileOn H ⊔ β = targetProfileOn H + β := by rw [← inf_add_sup, zero, zero_add]
  have kills : excMod J (P.K w (targetProfileOn H)) (P.K w β) + (ht (P.K w (targetProfileOn H)) + ht (P.K w β) - ht (P.K w (targetProfileOn H) ⊓ P.K w β)) =
      exc (P.K w (targetProfileOn H)) (P.K w β) * ∫ v, J v := by
    have e : ∫ v, P.c.crossLen (targetProfileOn H) β v = ∫ v, J v * mass β - w * excessUpToDepth (P.K w (targetProfileOn H)) (P.K w β) v (J v) := by
      refine integral_congr_ae (P.c.isLocal.mono fun v l => ?_)
      have z := P.crossTail_measure (m := 3 * (1 + C)) f.isOpen b.isOpen o ((isCompact_distant H _).isBounded.subset sub)
        (fun k => one_notMem_distant H _ (closure_minimal sub (isCompact_distant H _).isClosed k)) (by positivity) (targetProfileOn_le_one H)
        (fun z => le_of_add_le_of_nonneg_right (h.le z) (f.isOpen.nonneg z)) (fun x a y b => ⟨by gcongr; exact three (own a).2.2, mem x a y b⟩) l.1
      rw [crossTail_comm f.profile b.profile] at z
      rw [crossLen_comm f.profile b.profile, crossLen_eq b.profile f.profile z,
        crossTo_eq (P.F w) b.profile f.profile (P.le_width w₀ (by rw [sup_comm, sup]; exact lt.le)) (J₀ v), P.width w₀]
    rw [integral_sub (i.mul_const _) ((integrable_excessUpToDepth _ _ i).const_mul _), integral_mul_const, integral_const_mul, ← P.ht_cross f b d lt] at e
    rw [← P.K_add w f.profile b.profile zero, exc, ← P.K_inf w₀ f.profile b.profile (sup ▸ lt.le), zero, P.K_zero, rk_top,
      P.rk_K w₀ b.profile (le_trans (integral_mono b.profile.integrable h.fin.profile.integrable (le_add_of_nonneg_left f.isOpen.nonneg)) lt.le),
      excMod, Nat.card_unique]
    field_simp; push_cast; linarith
  have small : ht (P.K w (targetProfileOn H) ⊓ P.K w β) ≤ (3 + C) * exp (-m) := by
    have ν : comass (targetProfileOn H + β) ≤ 3 * w := by
      grw [← lt, mass, ← integral_const_mul]
      refine integral_mono_of_nonneg (.of_forall fun z => mul_nonneg (Z.exp_pos z).le (h.fin.isOpen.nonneg z))
        (h.fin.profile.integrable.const_mul _) (.of_forall fun z => ?_)
      by_cases n : (targetProfileOn H + β) z = 0
      · simp only [n, mul_zero, le_rfl]
      exact mul_le_mul_of_nonneg_right (three ((Function.support_add _ _ n).elim (fun a => (own (subset_tsupport _ a)).2.2)
        fun a => (supp z (subset_tsupport _ a)).1.2)).le (h.fin.isOpen.nonneg z)
    refine le_of_mul_le_mul_left ?_ (one_pos.trans_le w₁)
    grw [← P.K_add w f.profile b.profile zero, P.ht_K w₀ h.fin lt, μ, sub_sub_cancel, ν, show P.E _ ≤ _ from h.energy]
    nlinarith [show 0 ≤ C * exp (-m) by positivity]
  grw [ht_sub_le (P.isBundle_K w b) x i (.of_forall J₀) kills.le, deg, small]
  gcongr ?_ * _ * _ + ?_ * _ <;> simp

theorem exists_target {P : Plane L Z} (G : P.Gauss) (d : HasNoDiffusionPart P.energy P.ι) (r : HasRate P.D P.θ) : ∃ T : Target P, T.toGauss = G := by
  obtain ⟨w, ⟨b, C, C₁, h⟩, l⟩ := ((eventually_ht_sub_le P G.H).and (eventually_ge_atTop 4)).exists
  have q : IsSubbundlePair ⊥ (P.K w (targetProfileOn G.H)) := ⟨Bdl.bot, b, bot_le⟩
  have n := Degrees.ht_nonneg b
  refine ⟨⟨G, d, r, w, l, ⟨C * C + C * ht (P.K w (targetProfileOn G.H)), fun l l₁ => ?_⟩, ⟨4 * C, fun X x => ?_⟩⟩, rfl⟩
  · rcases le_total l C with k | k
    · grw [h1_le_ht q (by positivity), le_div_iff₀ (by positivity)]; nlinarith
    refine h1_le q fun X x _ m => ?_
    have a := h (l / C - 1) (sub_nonneg.2 ((one_le_div (by positivity)).2 k)) X x
    have e : exp (-(l / C - 1)) ≤ C / l := by rw [exp_neg, ← inv_div l]; gcongr; linarith [add_one_le_exp (l / C - 1)]
    grw [e, sub_add_cancel, mul_div_cancel₀ _ (by positivity), dist_of_le m] at a
    rw [add_div, mul_div_assoc]; linarith [show 0 ≤ C * ht (P.K w (targetProfileOn G.H)) / l by positivity]
  · rcases (rk_nonneg X).eq_or_lt' with z | p
    · simp [rk_eq_zero.1 z]
    obtain ⟨m, m₀, e⟩ : ∃ m ≥ 0, rk X = exp (-m) := ⟨-log (rk X), neg_nonneg.2 (log_nonpos p.le X.rk_le_one), by simp [exp_log p]⟩
    have k : dist X.1 (P.K w (targetProfileOn G.H)) ≤ exp (-m) := by
      rw [dist_comm, dist_of_le X.ge, ← X.corank_mul_rank, ← e]; exact mul_le_of_le_one_left p.le (by simp [FiniteCoverTheory.cork])
    grw [h m m₀ _ x, k, e, ← exp_mul, show -m * (2 / 3) = m / 3 + -m by ring, exp_add, ← add_one_le_exp (m / 3)]
    nlinarith [show 0 ≤ C * exp (-m) by positivity]

end FiniteCoverTheory.Cost
