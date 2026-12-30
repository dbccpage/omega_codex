import Gln.GaussianModel.FiniteCovers.InfinitePlace.LocalGroup
import Gln.GaussianModel.QuaternionForms.Position.QuotientsAndSubgroups.Places

namespace FiniteCoverTheory.Infinity
open QuaternionForms QuaternionForms.Cone QuaternionForms.Translations GaussianFoundations.Laurent MeasureTheory Set Function Filter
open GaussianFoundations (Flow)
open scoped ENNReal NNReal
variable {K : Type} [CField K] {α : Translations K Flow.line} {Z : Flow} {X : α.Extension Z} {κ : Measure Z}

theorem eq_zero_of_periods {p : Nat.Primes} {t : ℝ} (m : t ∈ Spot.periods p) (l : |t| < Real.log 2) : t = 0 := by
  obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 m
  have two : Real.log 2 ≤ Real.log p := Real.log_le_log two_pos (mod_cast p.2.two_le)
  rw [zsmul_eq_mul, abs_mul, abs_of_pos (log_prime_pos p)] at l
  simp [Int.abs_lt_one_iff.1 (show |n| < 1 from mod_cast (mul_lt_iff_lt_one_left (log_prime_pos p)).1 (l.trans_le two))]

theorem crossing_inertia_ne_top (lie : Z.Lie) {o : X.β.Place} {p : Nat.Primes} (h : o.IsOver p) (B : o.Completion) :
    B.disc.crossing (inertia o.D) ≠ ∞ := by
  have := (Spot.cyclic h).discrete
  have d := B.disc.descends_ram
  obtain ⟨V, n, small⟩ := lie
  obtain ⟨s, sub⟩ := exists_subset_nhds_of_isCompact (V := fun s => (B.disc.ram s : Set o.D)) (U := (↑) ⁻¹' V)
    (Antitone.directed_ge fun _ _ l => d.anti l) d.compact <| mem_nhdsSet_iff_forall.2 fun σ m => by
      obtain rfl := B.disc.eq_one_of_mem_ram (mem_iInter.1 m); exact continuous_subtype_val.continuousAt n
  have one {r σ} (l : s ≤ r) (m : σ ∈ B.disc.ram r) : σ = 1 :=
    Subtype.ext ((small ((B.disc.ram s).map o.D.subtype) (image_subset_iff.2 sub)).le ⟨σ, d.anti l m, rfl⟩)
  rw [← Measure.restrict_apply_univ, Ram.crossing_inertia, Measure.restrict_apply_univ, Measure.add_apply, d.spread_apply (by simp)]
  refine ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ne_top_of_le_ne_top ?_ (lintegral_mono (le_indicator (s := Iic s) (g := 1) (fun _ _ => prob_le_one)
    fun r l => le_of_eq ((Ram.ae_prob (d.compact r)).mono fun _ => one (le_of_not_ge l))))⟩
  simp [Iic_inter_Ioi]

theorem measure_zero_ne_top (lie : Z.Lie) (A : Arithmetic X.β κ)
    (un : ∀ᶠ p : Nat.Primes in cofinite, ∀ o : X.β.Place, o.IsOver p → ∀ σ ∈ o.D, Z.pos σ = 0 → σ = 1) : κ (Z.pos ⁻¹' {0}) ≠ ∞ := by
  choose o h using A.exists_place
  have C (v) := (A.nonempty_completion (o v)).some
  have S := A.splits h C
  have m : MeasurableSet (Z.pos ⁻¹' {0}) := Z.continuous_pos.measurable (.singleton 0)
  rw [← lintegral_indicator_one m, S.lintegral_eq (measurable_one.indicator m) fun x y => by simp [indicator, add_comm]]
  simp only [lintegral_indicator_one m]
  rw [tsum_eq_sum (s := (Finite.toFinset un).map .some)]
  · refine ENNReal.sum_ne_top.2 (Finset.forall_mem_map.2 fun p _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_)
    exact (Measure.map_apply measurable_subtype_coe m).trans_ne (crossing_inertia_ne_top lie (h p) _)
  rintro (_ | p) n
  · exact S.null 0
  exact measure_eq_zero_iff_ae_notMem.2 ((S.mem p).mono fun z k e =>
    n (Finset.mem_map_of_mem _ ((Finite.mem_toFinset _).2 fun u => k.2 (u _ (h p) z k.1 e))))

theorem AtInfinity.lintegral_le (I : AtInfinity X) (A : Arithmetic X.β κ) (fin : κ (Z.pos ⁻¹' {0}) ≠ ∞) (b : ℝ) :
    ∃ C : ℝ≥0, ∀ (f : Z → ℝ≥0∞) (M) (m : ℕ → ℝ≥0∞), (∀ z, |Z.pos z| ≤ b → f z ≤ M) →
      (∀ k g u, ‖u.1 - 1‖ ≤ 2⁻¹ ^ k → f (g * I.ι (toWeil u) * g⁻¹) ≤ m k) → ∫⁻ z in {z | |Z.pos z| ≤ b}, f z ∂κ ≤ C * (M + ∑' k, m k) := by
  obtain ⟨C, c, h⟩ := lintegral_weil_le I.w (fun σ => by simp [I.u]) b
  obtain ⟨D, μ, S, -, e⟩ := A.exists_splits I.above I.l.B
  let s := Icc (-b) b ∩ {t | t ≠ 0 ∧ |t| < Real.log 2}
  have ms : MeasurableSet s := by measurability
  have mz := Z.continuous_pos.measurable ms
  set B := {z | |Z.pos z| ≤ b}
  have rest : κ (B \ Z.pos ⁻¹' s) ≠ ∞ := by
    obtain ⟨_, ⟨_, k, -⟩, -⟩ := A.crossing
    refine ne_top_of_le_ne_top (measure_union_ne_top fin (k.finite (Z.isCompact_preimage_pos
      ((isCompact_Icc (a := -b) (b := b)).diff (Metric.isOpen_ball (x := 0) (ε := Real.log 2)))) (by simp [Real.log_pos])).ne) (measure_mono fun z m => ?_)
    exact or_iff_not_imp_left.2 fun n => ⟨abs_le.1 m.1, fun l => m.2 ⟨abs_le.1 m.1, n, by simpa using l⟩⟩
  refine ⟨(C + κ (B \ Z.pos ⁻¹' s)).toNNReal, fun f₀ M m le near => ?_⟩
  obtain ⟨f, mf, l, eq⟩ := exists_measurable_le_lintegral_eq (κ.restrict B) f₀
  rw [eq, ENNReal.coe_toNNReal (by finiteness), add_mul, ← lintegral_inter_add_sdiff f B mz]
  refine add_le_add ((lintegral_mono_set inter_subset_right).trans ?_)
    ((setLIntegral_mono (g := fun _ => M + ∑' k, m k) measurable_const fun z m => le_add_right ((l z).trans (le z m.1))).trans (by simp [mul_comm]))
  have := S.sigmaFinite none
  rw [S.restrict_eq ms (v := none), conjMean, lintegral_map mf (by fun_prop)]
  · refine (lintegral_prod_le _).trans ((lintegral_mono (g := fun _ => C * (M + ∑' k, m k)) fun g => ?_).trans (by simp))
    let r (σ) : Z := I.l.r σ
    have mr : Measurable r := measurable_subtype_coe.comp (map_continuous I.l.r).measurable
    have pre : r ⁻¹' (Z.pos ⁻¹' s) = pos ⁻¹' s := by ext; simp only [mem_preimage, r, I.pos_r]
    have sub : pos ⁻¹' s ⊆ {σ : I.T.M.G | pos σ ≠ 0} := fun _ m => m.2.1
    have big : μ none ≤ I.T.disc.crossing.map r := by
      rw [e, Place.Completion.measure, I.l.crossing I.T.disc, show Spot.vol none = 1 from rfl, ENNReal.ofReal_one, one_smul]
      exact (Measure.map_mono Measure.restrict_le_self measurable_subtype_coe).trans (Measure.map_map measurable_subtype_coe (map_continuous _).measurable).le
    refine (lintegral_mono' (Measure.restrict_mono le_rfl big) le_rfl).trans ?_
    rw [setLIntegral_map mz (by fun_prop) mr, pre, ← Measure.restrict_restrict_of_subset sub, I.T.obeys.crossing, Measure.restrict_restrict_of_subset sub,
      ← lintegral_indicator (QuaternionForms.measurable_pos ms), Shape.measure]
    refine (lintegral_withDensity_le_lintegral_mul _ (I.T.Y.measurable_density ..) _).trans ?_
    simp only [Pi.mul_apply, Shape.density, I.T.bot, newton_bot, one_mul, ← I.u]
    refine h _ M m (by simp [s]) (indicator_le fun σ m => ?_) fun k u d => (indicator_le_self _ _ _).trans ((l _).trans (near k g u d))
    rw [indicator_of_mem (s := pos ⁻¹' Icc (-b) b) m.1]
    exact (l _).trans (le _ (by simpa [r, I.pos_r] using abs_le.2 m.1))
  rintro (_ | p) n
  · exact (n rfl).elim
  exact measure_eq_zero_iff_ae_notMem.2 ((S.ae_pos p).mono fun z k m => m.2.1 (eq_zero_of_periods k m.2.2))

end FiniteCoverTheory.Infinity
