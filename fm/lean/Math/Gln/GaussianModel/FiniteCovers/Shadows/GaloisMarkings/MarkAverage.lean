import Gln.GaussianModel.FiniteCovers.Shadows.GaloisMarkings.Lattice
import Gln.GaussianModel.FiniteCovers.Averages.CalculusOverPlaces

noncomputable section
namespace FiniteCoverTheory.Shadows.Principle
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Places GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Filter Topology Set
open scoped ENNReal
variable {L : Lin} [World L]

theorem integrates_sq (y : L.SubspaceFlag) : Integrates (fun t => t * (rk (y t) - if t ≤ 0 then 1 else 0)) (‖y‖ ^ 2 / 2) := by
  have i (a b : ℝ) : Integrates ((Ioc a b).indicator id) (∫ t in Ioc a b, t) :=
    ⟨continuous_id.integrableOn_Ioc.integrable_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc⟩
  have h (x : ℝ) : Integrates (fun t => t * ((Ici t).indicator 1 x - if t ≤ 0 then 1 else 0)) (x ^ 2 / 2) :=
    ((i 0 x).sub (i x 0)).congr (fun t => by simp only [indicator_apply, Pi.one_apply, id]; grind) (integral_id.trans (by simp))
  refine (integrates_swap (P := y.law) (f := fun _ => 1) ?_ measurable_const ?_ h (by simpa using y.integrable_sq.div_const 2)).congr (fun t => ?_) ?_
  · exact measurable_snd.mul (.sub (.ite (measurableSet_le measurable_snd measurable_fst) measurable_const measurable_const)
      (.ite (measurableSet_le measurable_snd measurable_const) measurable_const measurable_const))
  · intro x t; simp only [indicator_apply, Pi.one_apply]; split_ifs <;> grind
  · simp only [one_mul]; rw [integral_const_mul, integral_sub ((integrable_const _).indicator measurableSet_Ici) (integrable_const _)]; simp
  · simp [integral_div, norm_sq]

theorem meanOn_sub_le (y : L.SubspaceFlag) (t X) : y.meanOn X - t * rk X ≤ y.meanOn (y t) - t * rk (y t) :=
  Nullstellensatz.IsShadow.max (P := fun _ => True) ⟨fun _ => trivial, fun _ => le_rfl, fun _ => rfl, by simp⟩ t trivial

theorem unifSq_of_moment {l : Filter ℕ} {y : ℕ → L.SubspaceFlag} {B} (h : ∀ n, (y n).MomentLE B) : UnifSq l y := by
  have p (n) : 0 ≤ᵐ[(y n).law] fun x : ℝ => x ^ 4 := .of_forall fun x => by dsimp; positivity
  refine .of_fourth (C := (ENNReal.ofReal B).toReal) (.of_forall fun n =>
    ⟨⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (p n)).2 (lt_of_le_of_lt (h n) (by simp))⟩, ?_⟩)
  rw [integral_eq_lintegral_of_nonneg_ae (p n) (by fun_prop)]; exact ENNReal.toReal_mono (by simp) (h n)

theorem tends_ind {L' : Lin} [World L'] {𝒰} {Λ : SubspaceLimitRule 𝒰 L L'} {X} {Y : L'.Sub Unit} (h : Λ.To X Y) : Λ.Tends (fun n => ind (X n)) (ind Y) := by
  refine ⟨unifSq_of_moment (B := 1) fun n => (lintegral_mono_ae (g := fun _ => 1) ?_).trans (by simp [← ofReal_measureReal]), .of_forall fun t => ?_⟩
  · exact (Nullstellensatz.Shadow.lawSupportedIn_ind _).mono fun x k => ENNReal.ofReal_le_one.2 (pow_le_one₀ k.1 k.2)
  · simp only [ind_apply]; split_ifs; exacts [Λ.to_top, h, Λ.to_bot]

variable [Sheaves L] [Places L] {α : Type} [Fintype α] {V : α → L.Div} {c : α → ℝ} {R : ℝ}

theorem resp_ind_left {V : L.Div} {m m' : L.SubspaceFlag} {ε} (n : 0 ≤ V) (d : d2 m m' ≤ ε) (X) : |resp V m (ind X) - resp V m' (ind X)| ≤ ddeg V * ε := by
  have l : ‖ind X‖ ≤ 1 := by simpa [norm_ind] using rk_le_one X
  exact (resp_left n ..).trans (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (d2_nonneg ..) l).trans d) (divisor_degree_nonneg n))

structure BoundsStrengths (V : α → L.Div) (c : α → ℝ) (R : ℝ) : Prop where
  nonneg (l) : 0 ≤ V l
  strength (l) : 0 ≤ c l
  pos : 0 < R
  le : ∀ᵐ v, ∑ l, (if order (V l) v = 0 then 0 else c l) ≤ R

theorem Apart.afford (h : Apart V) (p : 0 < R) (k : ∀ l, c l ∈ Icc 0 R) : BoundsStrengths V c R := by
  refine ⟨h.nonneg, fun l => (k l).1, p, (ae_all_iff.2 fun i => ae_all_iff.2 fun j => eventually_imp_distrib_left.2 (@h.out i j)).mono fun v d => ?_⟩
  by_cases! e : ∀ l, order (V l) v = 0
  · simp [e, p.le]
  · obtain ⟨l, e⟩ := e
    rw [Fintype.sum_eq_single l fun i n => by simp [(d i l n).resolve_right e]]; simp [e, (k l).2]

theorem BoundsStrengths.exists_measure_integral_eq_sum_ddeg (h : BoundsStrengths V c R) (m : α → L.SubspaceFlag) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (M : MarkedPlaceFamily L Ω) (j : Ω → α),
    BddFlags (m <| j ·) ∧ M.scale = R⁻¹ ∧ (∀ f : α → ℝ, ∫ ω, f (j ω) ∂M.μ = ∑ l, c l * (ddeg (V l) * f l)) ∧
      ∀ y, M.resp (m <| j ·) y = ∑ l, c l * resp (V l) (m l) y := by
  let _ : MeasurableSpace α := ⊤
  let μ : Measure (α × L.Place) := ∑ l, (c l).toNNReal • (weight (V l)).map (Prod.mk l)
  have o : Measurable fun ω : α × L.Place => order (V ω.1) ω.2 := measurable_from_prod_countable_right fun l => measurable_order (V l)
  have e {f} (b : BddReal f) : ∫ ω, f ω ∂μ = ∑ l, c l * ∫ v, f (l, v) ∂weight (V l) := by
    rw [integral_finsetSum_measure fun _ _ => b.integrable]; congr 1 with l
    rw [integral_smul_nnreal_measure, integral_map (by fun_prop) b.measurable.aestronglyMeasurable]; simp [NNReal.smul_def, h.strength]
  refine ⟨_, inferInstance, ⟨μ, Prod.snd, _, R⁻¹, inv_pos.2 h.pos, measurable_snd, o, ?_, fun {δ} d n i => ?_⟩, Prod.fst,
    (BddFlags.of_finite m).comp measurable_fst, rfl, fun f => ?_, fun y => e (((BddFlags.of_finite m).comp measurable_fst).response (.const y) measurable_snd o)⟩
  · refine ae_finsetSum_measure_iff.2 fun l _ => Measure.ae_smul_measure ((measurableEmbedding_prodMk_left l).ae_map_iff.2 (ae_weight.2 ?_)) _
    filter_upwards [law_ideal (h.nonneg l)] with v e p using ⟨HasOrder.regular ⟨h.nonneg l, p.le, e⟩ p, p⟩
  · have p := h.pos
    rw [div_inv_eq_mul, ← integral_mul_const, ofReal_integral_eq_lintegral_ofReal (i.mul_const _) (.of_forall fun v => mul_nonneg (n v) p.le)]
    have k (l) : ∫⁻ ω, .ofReal (δ ω.2 / order (V ω.1) ω.2) ∂((c l).toNNReal • (weight (V l)).map (Prod.mk l)) =
        ∫⁻ v, .ofReal (c l * (order (V l) v * (δ v / order (V l) v))) := by
      have := measurable_order (V l)
      rw [lintegral_smul_measure, (measurableEmbedding_prodMk_left l).lintegral_map, weight,
        lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by dsimp only; fun_prop)]
      simp only [ENNReal.ofReal_mul (h.strength l), ENNReal.ofReal_mul (order_nonneg ..)]; rw [lintegral_const_mul' _ _ (by simp)]; rfl
    simp only [μ, lintegral_finsetSum_measure, k]
    rw [← lintegral_finsetSum _ fun l _ => by have := measurable_order (V l); fun_prop]
    refine lintegral_mono_ae (h.le.mono fun v le => ?_)
    have : 0 ≤ δ v := n v
    rw [← ENNReal.ofReal_sum_of_nonneg fun l _ => by have := h.strength l; have := order_nonneg (V l) v; positivity]
    grw [← le, Finset.mul_sum]; refine le_of_eq ?_; congr 2 with l; split_ifs with z
    · simp [z]
    · field_simp
  · have b : BddReal f := ⟨.of_discrete, (finite_range (|f ·|)).bddAbove.imp fun _ k l => k ⟨l, rfl⟩⟩
    simp [e (b.comp measurable_fst), weight_univ (h.nonneg _)]

theorem BoundsStrengths.exists_average (h : BoundsStrengths V c R) {m : α → L.SubspaceFlag} {B K : ℝ} (k : ∀ l, (m l).MomentLE B) (p : 0 ≤ B) (le : ∑ l, c l * ddeg (V l) ≤ K) :
    ∃ Y, IsAverage (fun y => ∑ l, c l * resp (V l) (m l) y - R * y.height.toReal) Y ∧ Y.MomentLE (K ^ 4 * B) ∧
      Y.height.toReal ≤ R⁻¹ * (K * √(B + 1)) ^ 2 / 4 := by
  obtain ⟨Ω, _, M, j, b, s, e, r⟩ := h.exists_measure_integral_eq_sum_ddeg m
  have u : M.μ.real univ ≤ K := by simpa using (e 1).trans_le (by simpa using le)
  refine ⟨M.avg (m <| j ·), ?_, (M.momentLE b fun _ => k _).trans (by gcongr), (M.height_le b).trans ?_⟩
  · convert M.isAverage b using 2; simp [MarkedPlaceFamily.gain, r, s, mul_comm]
  · have := h.pos
    rw [s]; gcongr
    · exact integral_nonneg fun _ => Flag.norm_nonneg _
    · grw [← u, ← smul_eq_mul, ← integral_const]
      exact integral_mono b.norm.integrable (integrable_const _) fun ω => Real.le_sqrt_of_sq_le (by simpa [p] using SlidingFunctions.Averages.sq_norm_le (k (j ω)))

theorem BoundsStrengths.net_le (h : BoundsStrengths V c R) {m : α → L.SubspaceFlag} {A B : L.SubspaceFlag} (mean : A.mean = ∑ l, c l * (ddeg (V l) * (m l).mean))
    (le : ∀ t X, Bdl X → ∑ l, c l * resp (V l) (m l) (ind X) - R * ht X - t * rk X ≤ A.meanOn (A t) - t * rk (A t)) (f : B.height ≠ ∞) :
    2 * (∑ l, c l * resp (V l) (m l) B - R * B.height.toReal) - ‖B‖ ^ 2 ≤ ‖A‖ ^ 2 := by
  obtain ⟨Ω, _, M, j, b, -, e, r⟩ := h.exists_measure_integral_eq_sum_ddeg m
  have i := ((M.integrates_resp b B).sub ((integrates_ht f).mul R)).sub (integrates_sq B)
  have k := (integrates_pair A A).sub (integrates_sq A)
  simp only [r, e fun l => (m l).mean, ← mean] at i
  have := integral_mono_ae i.integrable k.integrable ((ae_finiteHeight f).mono fun t x => by linarith [le t _ x])
  rw [i.eq, k.eq, pair_self] at this; linarith

end FiniteCoverTheory.Shadows.Principle
