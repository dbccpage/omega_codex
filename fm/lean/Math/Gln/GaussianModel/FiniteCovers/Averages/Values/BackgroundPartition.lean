import Gln.GaussianModel.FiniteCovers.Averages.Values.CurveHypotheses
import Gln.GaussianModel.Foundations.SlidingFunctions.Values.BackgroundMarking.Main

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells.Build
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window weight_pos)
open Rules (IsOpenProfile mass comass)

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z Y : Flow} {w : ℕ}

theorem exists_counts' {C : Motives.Curve D Z} {K₀ : Class L} (tr : FiniteCoverTheory.TranslatesOver K₀ C) (B : Background C w) (n : ∀ i, (B.mark i).In (K₀ ·)) : ∃ κ, ∀ u, Counts (moved B u) κ := by
  let Q (τ φ) := IsOpenProfile φ ∧ B.Free φ ∧ mass φ = w - B.top + τ
  refine ⟨fun τ => if τ ≤ -B.top then -τ else if B.top ≤ τ then 0 else w * rk (B.sections ⊓ C.K w (Classical.epsilon (Q τ))), fun u => ?_⟩
  have e : (moved B u).top = B.top := by simp [Background.top]
  refine ⟨fun h => by simp [e ▸ h], fun h => by have := B.top_nonneg; grind, fun {τ φ} h o f m => ?_⟩
  rw [e] at h m
  have q : Q τ (Z.shift u⁻¹ φ) := ⟨o.shift _, fun i z z' a b => by
    simpa using f i (z * u) (z' * u) (by simpa [Flow.shift]) (by simpa [Flow.shift] using b), by simpa⟩
  have q' := Classical.epsilon_spec ⟨_, q⟩
  have lt {φ} (k : Q τ φ) : mass φ < w := by linarith [k.2.2, h.2]
  have le {φ φ'} (k : Q τ φ) (k' : Q τ φ') := Background.rk_free (S := B) k.1 k'.1 k.2.1 k'.2.1 (k.2.2.trans k'.2.2.symm).le (lt k')
  simp only [h.1.not_ge, h.2.not_ge, ite_false, (le q q').antisymm (le q' q)]
  obtain ⟨P, σ, c, k⟩ := tr u
  have K {l j} (i) (h : j ∈ Finset.range (l + 1)) := k w _ ((B.profiles.1 i).smul (sub_nonneg.2 (grid_mem B h).2))
    (B.mass_smul_lt i (by linarith [(grid_mem B h).1]))
  have inf {I : Type} {s : Finset I} {X Y : I → L.Sub Unit} (h : ∀ i ∈ s, P (X i) ∧ σ (X i) = Y i) : P (s.inf X) ∧ σ (s.inf X) = s.inf Y :=
    ⟨P.finsetInf fun i m => (h i m).1, (σ.map_finsetInf fun i m => (h i m).1).trans (Finset.inf_congr rfl fun i m => (h i m).2)⟩
  refine congrArg _ (tendsto_nhds_unique (tendsto_rk ((tendsto_conditions _).inf_nhds tendsto_const_nhds))
    ((tendsto_rk ((tendsto_conditions B).inf_nhds tendsto_const_nhds)).congr fun l => ?_))
  have a : _ ∧ σ (Finset.univ.inf (conditions B l)) = Finset.univ.inf (conditions (moved B u) l) := inf fun i _ => inf fun j h =>
    ⟨P.sup (c _ (n i _)).1 (K i h).1, by rw [σ.map_sup (c _ (n i _)).1 (K i h).1, (c _ (n i _)).2, (K i h).2]; rfl⟩
  have b := k w _ q.1 (lt q)
  rw [← σ.rk_eq (P.inf a.1 b.1), σ.map_inf a.1 b.1, a.2, b.2]; congr 3; ext; simp [Flow.shift]

theorem BackgroundData.near' [Averaging L] {T : Frobenius D Z} {m : Z → L.SubspaceFlag} {N : ℝ}
    {C : FullCurve D Y} (P : BackgroundData C.toCurve w) (q : Onto Z Y) (h : IsMarking N P.ρ m) (l : 1 ≤ N) (small : N ^ 2 * P.δ ≤ 1)
    (hole : ∀ ζ, -Z.pos ζ ∈ Icc P.x P.y → m ζ = 0) {e : Z → ℝ} (n : 0 ≤ e) (i : Integrable e)
    (k : ∀ i ζ, 0 < P.tiling.ψ i (q ζ)⁻¹ → d2 (P.mark i) (m ζ) ≤ N⁻¹ + e ζ) (t ξ) :
    ∫ z in unitBand Z ξ, d2 (T.avg (P.marking q) t z) (T.avg m t z) ≤ 4 * ((∫ ζ, e ζ) + (2 * P.ρ + 1) / N) := by
  obtain ⟨-, i1, l1⟩ := P.integral_lost q
  obtain ⟨i2, l2⟩ := integrable_and_integral_slab (Z := Z) P.ρ_nonneg N⁻¹
  grw [T.mean_d2_avg_le (P.marked q) h.marked]; gcongr 4 * ?_
  refine (integral_mono_of_nonneg (.of_forall fun _ => d2_nonneg ..) ((i2.add i).add (i1.const_mul N)) (.of_forall fun ζ => ?_)).trans ?_
  · have a : 0 ≤ constIndicatorProfile N⁻¹ (Z.pos ⁻¹' Icc (-P.ρ) P.ρ) ζ := indicator_nonneg (fun _ _ => by positivity) _
    have b := mul_nonneg (zero_le_one.trans l) (P.lost_nonneg q ζ); have c : 0 ≤ e ζ := n ζ
    simp only [Pi.add_apply, marking]
    obtain ⟨i, c, eq⟩ | ⟨out, eq⟩ := P.m_eq (q ζ)⁻¹ <;> rw [eq]
    · have p : 0 < P.tiling.ψ i (q ζ)⁻¹ := P.tiling.eq_one c ▸ one_pos
      have := abs_le.2 (region_subset (by linarith [P.scales.1]) (P.pos_mem p))
      rw [constIndicatorProfile, indicator_of_mem (s := Z.pos ⁻¹' _) (abs_le.1 (by simpa [q.pos_hom] using this))]; linarith [k i ζ p]
    by_cases z : m ζ = 0
    · rw [z, d2_self]; linarith
    have : P.lost q ζ = 1 := indicator_of_mem (s := P.bad) ⟨by
      have a := h.support z; have b := mt (hole ζ) z; have c := P.scales.1
      simp only [mem_preimage, Y.pos_inv, q.pos_hom, region]; clear * - a b c; grind, by simpa⟩ _
    rw [this, d2_comm, d2_zero]; linarith [(h.moment ζ).norm_le l]
  · rw [integral_add' (i2.add i) (i1.const_mul N), integral_add' i2 i, integral_const_mul, l2]
    grw [l1, show P.δ ^ 3 / 4 ≤ P.δ by linarith [P.scales]]; field_simp; linarith

namespace BackgroundData
variable {C : FullCurve D Y} (T : Frobenius D Z) (q : Onto Z Y) (P : BackgroundData C.toCurve w)

theorem total_le' (z) : T.total (‖P.marking q ·‖) z ≤ P.β * (8 * P.ρ + 4) :=
  T.total_le (fun ζ => (abs_of_nonneg (by simp)).trans_le (P.norm_marking q ζ)) P.ρ_nonneg (fun _ n => P.support_marking q (by simpa using n)) z

variable {T q} (fr : ∀ ω, C.frob ω = q (T.θ ω))
include fr

theorem nearly_good' (ξ) : Nearly (onBand Y ξ) P.δ P.Good := by
  obtain ⟨m, i, l⟩ := P.integral_lost q
  have c : Confined (P.lost q) := ⟨⟨m, 1, fun ζ => (norm_indicator_le_norm_self (1 : Y → ℝ) _).trans (by simp)⟩, P.ρ + P.M⁻¹, fun ζ n => by
    obtain ⟨a, b⟩ := (mem_of_indicator_ne_zero n).1.1
    rw [Y.pos_inv, q.pos_hom] at a b; exact abs_le.2 ⟨by linarith, by linarith⟩⟩
  let f z := (weights D).real {ω | z * (C.frob ω)⁻¹ ∈ P.bad}
  have e z : f (q z) = T.total (P.lost q) z := (integral_indicator_one (P.measurableSet_bad.preimage (C.measurable_frob.inv.const_mul _))).symm.trans <|
    integral_congr_ae (.of_forall fun ω => by classical simp [lost, indicator_apply, fr])
  obtain ⟨a, B, b⟩ := T.bddReal_total c measurable_id
  have k : BddReal f := ⟨(q.measurePreserving.1.measurable_comp_iff_of_surjective q.surjective).1 (by simpa [Function.comp_def, e] using a), B,
    q.surjective.forall.2 (by simpa [e] using b)⟩
  refine .of_integral k.integrable (.of_forall fun _ => measureReal_nonneg) (pow_pos P.δ_pos 2) ?_
  rw [← (preserving_onto q ξ).map_eq, integral_map (preserving_onto q ξ).aemeasurable k.1.aestronglyMeasurable]
  simp only [e]; linarith [T.mean_total_le i m (P.lost_nonneg q) ξ]

variable (parts : ∀ p U, MeasurableSet U → IsPart D p {v | C.frob (p, v) ∈ U})
include parts

omit fr in
theorem isMarks' (z) : IsMarks D fun ω => P.m (z * (C.frob ω)⁻¹) := ⟨fun _ => P.m.finite_range.subset (range_comp_subset_range _ P.m), fun p U => by
  simpa using parts p _ ((P.m.measurableSet_preimage U).preimage (measurable_inv.const_mul z))⟩

variable [Averaging L] [C.Sharp]

theorem exists_stage' {Q : Class L} (tr : FiniteCoverTheory.TranslatesOver Q C.toCurve) (inQ : ∀ i, (P.mark i).In (Q ·))
    {S : Set Site} {ε b : ℝ} {R : ℕ} (cS : S.Countable) (dS : Disjoint S C.sites) (on : ∀ i, (P.mark i).In (On S ·))
    (hR : P.M ^ 10 ≤ R) (hℓ : P.ℓ ≤ ((R : ℝ) ^ 3)⁻¹) (hε : ε ∈ Ioc 0 (1 / 10000)) (hν : P.ν ≤ ε) (hδ : P.δ ≤ (ε / w) ^ 20) (hb : P.β * (8 * P.ρ + 4) ≤ b)
    (hw : 4 * b ≤ w) (wM : w ≤ P.M) (weighs : Marks.Weighs P.M) : ∃ κ, ∀ t, ∃ A : Stage D Y, Nonempty (Probed A κ) ∧ A.C = C ∧ A.t = t ∧ A.S = S ∧
      (A.b = b ∧ A.w = w ∧ A.ε = ε ∧ A.R = R ∧ Icc P.x P.y ⊆ A.free) ∧ A.ι = P.ℓ ^ 2 ∧ A.outer = Y.shift (Y.real (-t)) P.shape.outer ∧
      ∀ z, A.Y (q z) = T.avg (P.marking q) t z := by
  refine (exists_counts' tr P.base inQ).imp fun κ counts t => ?_
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := P.scales
  have pM := P.M_pos; have pβ := P.β_pos; have pρ := P.ρ_nonneg; have pi := P.shape.mass_pos; have mk := P.marked q; have ⟨ε0, ε1⟩ := hε
  have one : 1 ≤ P.M := (one_le_exp pρ).trans P.exp_le
  have MR : P.M ≤ R := (le_self_pow₀ one (by norm_num)).trans hR
  have pR := pM.trans_le MR
  have w1 : (1 : ℝ) ≤ w := by linarith [P.le_w]
  have δε : P.δ ≤ ε := have h := div_le_self ε0.le w1; hδ.trans ((pow_le_of_le_one (by positivity) (by linarith) (by norm_num)).trans h)
  have inv : (R : ℝ)⁻¹ ≤ ε := by grw [← MR]; linarith
  have io := Rules.mass_mono P.shape.open_inner.profile P.shape.open_outer.profile P.shape.inner_le
  obtain ⟨F, e⟩ : ∃ F : Y → L.SubspaceFlag, ∀ z, F (q z) = T.avg (P.marking q) t z :=
    ⟨fun z => weighted D (exp (Y.pos z - t)) fun ω => P.m (z * (C.frob ω)⁻¹), by simp [Frobenius.avg, marking, fr, q.pos_hom]⟩
  have eq {ξ z} (h : Z.pos z ∈ Icc ξ (ξ + P.M⁻¹)) (t) :
      T.avg (P.marking q) t z = average D (P.load ξ) (exp (Z.pos z - t)) fun ω => P.m (q z * (C.frob ω)⁻¹) := by
    refine (T.avg_eq mk t z (P.load_nonneg ξ) fun ω n => (P.load_apply ..).trans (ite_eq_left (region_near (P.pos_of_ne n) ?_))).trans (by simp [marking, fr])
    rw [Y.pos_inv, q.pos_hom, T.pos_θ_mul_inv, abs_le]; constructor <;> linarith [h.1, h.2]
  have en {ψ} (o : IsOpenProfile ψ) (l : mass P.shape.inner ≤ mass ψ) (h : C.energy ψ ≤ .ofReal (P.M * mass P.shape.inner)) :
      C.energy (Y.shift (Y.real (-t)) ψ) ≤ .ofReal (R * mass (Y.shift (Y.real (-t)) ψ) * exp (-t)) := by
    grw [C.energy_shift o, h, Y.exp_real, ← ENNReal.ofReal_mul (exp_pos _).le, l, MR, Rules.mass_shift, mul_comm]; linarith
  have top : (P.B t).top ≤ b := by rw [top_eq]; nlinarith only [P.sum_mass_le, hb, pβ, pρ]
  refine ⟨{
    C, w, t, ε, R, b, ι := P.ℓ ^ 2, whole := ⟨R, rfl⟩, big := by simpa using le_inv_of_le_inv₀ (a := (R : ℝ)⁻¹) (b := 10000) (inv_pos.2 (by linarith)) (by linarith)
    small := ε1, inv_le := inv, one_le_b := by nlinarith [P.one_le], wide := hw, w_le := wM.trans MR
    ι_le := (pow_le_of_le_one P.ℓ_pos.le (by linarith [P.ℓ_le]) two_ne_zero).trans hℓ, good p l := P.good p (MR.trans l), weight {ξ} f := ?_
    outer := Y.shift (Y.real (-t)) P.shape.outer, inner := Y.shift (Y.real (-t)) P.shape.inner
    open_outer := P.shape.open_outer.shift _, open_inner := P.shape.open_inner.shift _, outer_le _ := P.shape.outer_le _, inner_le _ := P.shape.inner_le _
    outer_eq := P.shape.outer_eq, pos_mem p := by simpa using P.shape.pos_mem p, mass_pos := by simpa
    mass_le := by simp only [Rules.mass_shift]; grw [P.shape.mass_le]; exact mul_le_mul_of_nonneg_right (by linarith) pi.le
    energy_outer := en P.shape.open_outer io P.shape.energy_outer, energy_inner := en P.shape.open_inner le_rfl P.shape.energy_inner
    S, countable := cS, disjoint := dS, Y := F, measurable_Y := ?_, cellLawSupportedInIcc := q.surjective.forall.2 fun z => ?_
    mean_Y := q.surjective.forall.2 fun z => by simp [e, T.mean_avg mk, marking, (P.isMark_m _).2]
    on_Y := q.surjective.forall.2 fun z => e z ▸ T.on_avg mk t z fun ζ => ?_, cellSubbundle := q.surjective.forall.2 fun z => e z ▸ T.bundle_avg mk t z
    ht_Y := q.surjective.forall.2 fun z τ => ?_, free := Icc P.x P.y ∪ Ici P.ρ, mem_free f := .inr (exp_le_exp.1 (P.exp_le.trans (MR.trans f))) },
    ⟨{ B := P.B t, δ := P.δ, M := P.M, δ_pos := P.δ_pos, δ_le := hδ, inv_le := inv_le_of_inv_le₀ pM (by linarith), le_R := hR, counts := counts _
       top_le := top, cost_le := P.cost_farCell_bound_le_exp_neg t, on, free {i x ξ} p f n := ?_
       bddBelow := bddBelow_Icc.union bddBelow_Ici, doubling := ?_, Good := P.Good, nearly _ := P.nearly_good' fr _, sees {ξ u s} f hu ne ap h := ?_ }⟩,
    rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, subset_union_left⟩, rfl, rfl, e⟩
  · rw [Marks.real_window]
    refine (weighs zero_le_one le_rfl).trans (le_trans (le_of_pow_le_pow_left₀ four_ne_zero s1.le ?_) (by linarith))
    rw [mul_pow, ← exp_nat_mul, show (4 : ℕ) * (-ξ / 4) = -ξ by push_cast; ring, exp_neg]; grw [← f, ← hR]; field_simp; exact one_le_pow₀ one
  · borelize ↑(Sq (L.Sub Unit))
    have := stronglyMeasurable_iff_measurable_separable.1 (T.sqMeasurable_avg_comp mk (measurable_const (a := t)) measurable_id)
    rw [SqMeasurable, stronglyMeasurable_iff_measurable_separable, ← q.surjective.range_comp]
    simp only [id, ← e] at this
    exact ⟨fun U m => (q.measurePreserving.1.measurableSet_preimage_iff_of_surjective q.surjective).1 (this.1 m), this.2⟩
  · have c : Confined ({ζ : Z | |Z.pos ζ| ≤ P.ρ}.indicator fun _ => P.β) :=
      ⟨(BddReal.const _).indicator (measurableSet_le (by fun_prop) measurable_const), _, fun _ => mem_of_indicator_ne_zero⟩
    have l := T.total_le (f := {ζ : Z | |Z.pos ζ| ≤ P.ρ}.indicator fun _ => P.β) (fun ζ => (norm_indicator_le_norm_self (fun _ => P.β) ζ).trans (abs_of_pos pβ).le)
      pρ (fun _ => mem_of_indicator_ne_zero) z
    refine e z ▸ (T.avg_levels_mem_Icc mk c t z fun ζ => ?_).mono (Icc_subset_Icc (by linarith) (by linarith))
    by_cases k : ζ ∈ {ζ : Z | |Z.pos ζ| ≤ P.ρ}
    · rw [indicator_of_mem k]; exact (P.isMark_m _).1
    · rw [indicator_of_notMem k, not_not.1 (mt (P.support_marking q) k), lawSupportedIn_Icc_iff]; simp +contextual [Flag.zero_apply, not_le_of_gt]
  · unfold marking; obtain ⟨i, -, k⟩ | ⟨-, k⟩ := P.m_eq (q ζ)⁻¹ <;> rw [k]; exacts [on i, (isLat_class _).zero]
  · have a : Avg D (P.load (Z.pos z)) (exp (Z.pos z - t)) _ := ⟨P.load_nonneg _, exp_pos _, P.isMarks' parts (q z)⟩
    have d : (P.load (Z.pos z)).degree ≤ 4 * (Z.pos z + P.ρ - (Z.pos z - P.ρ)) + 4 := by
      rw [← loads_real_univ (D := D) a.1, loads_load, measureReal_restrict_apply_univ]
      exact ENNReal.toReal_le_of_le_ofReal (by linarith) ((weights_Icc_le ..).trans' (measure_mono fun ω m => ⟨by linarith [m.1.2], by linarith [m.1.1]⟩))
    grw [e, eq (ξ := Z.pos z) ⟨le_rfl, by linarith⟩, a.ht_step_le, a.integral_le (C := P.β) (fun _ => by simp)
      (.of_forall fun ω => by simpa [marking, fr] using P.norm_marking q (T.θ ω * z⁻¹)), d, q.pos_hom, mul_right_comm]
    gcongr; nlinarith
  · have := P.pos_mem p
    simp only [Y.pos_mul, Y.pos_inv, Y.pos_real, neg_neg, region] at this f n; clear * - this f n s1 s2; grind
  · refine le_trans (measure_mono ?_) (P.shape.doubling.trans (by simp))
    rintro _ ⟨x, a, y, b, rfl⟩
    exact ⟨(x⁻¹ * (Y.real (-t))⁻¹)⁻¹, by rwa [Set.inv_mem_inv], _, b, by
      simp only [mul_inv_rev, inv_inv]; rw [← mul_assoc, mul_assoc _ x, Y.real_comm, mul_inv_cancel_right]⟩
  · refine ⟨_, _, P.sees t (hR.trans f) ⟨hu.1, hu.2.trans ?_⟩ ne ap h (P.isMarks' parts), fun p m => ?_, fun g => ?_⟩
    · dsimp only; rw [inv_pow]; exact inv_anti₀ (by positivity) ((pow_le_pow_right₀ one (by norm_num)).trans hR)
    · grw [abs_sub_comm, abs_le.2 (region_subset le_rfl (P.mem_of_load (Finsupp.mem_support_iff.1 m)))]; linarith [add_one_le_exp P.ρ, P.exp_le]
    obtain ⟨z, k⟩ := q.surjective g
    have m := (h _ g.2).2
    rw [← k, q.pos_hom] at m
    have := T.d2_avg_unit mk (Z.pos z - (ξ - t)) t z
    rw [eq m, sub_sub_cancel] at this
    have n := T.total_nonneg (fun ζ => (P.marking q ζ).norm_nonneg) z
    dsimp only; grw [← k, e, Averages.dist_le_d2, this, show |_| ≤ P.δ ^ 2 from abs_le.2 (by constructor <;> linarith [m.1, m.2]), P.total_le', hb]
    have : P.δ * w ≤ ε := (le_div_iff₀ (by linarith)).1 (hδ.trans (pow_le_of_le_one (by positivity) (by linarith [div_le_self ε0.le w1]) (by norm_num)))
    nlinarith [mul_le_mul_of_nonneg_left this P.δ_pos.le, mul_le_mul_of_nonneg_left ε1 P.δ_pos.le, mul_le_mul_of_nonneg_left hw (sq_nonneg P.δ)]

end GaussianFoundations.SlidingFunctions.Cells.Build.BackgroundData
