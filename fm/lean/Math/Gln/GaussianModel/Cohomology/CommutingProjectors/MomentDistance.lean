import Gln.GaussianModel.Cohomology.CommutingProjectors.CommutingIdempotents02
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
noncomputable section
namespace GaussianCohomology.Spin
open Set Function Filter Topology MeasureTheory GaussianFoundations.Laurent
variable {R : Type} [OpField R] {ι Ω : Type*} [MeasurableSpace Ω] {u u' u'' : Label R ℝ} {x y : R}

def unif : Measure ℝ := (2⁻¹ : ENNReal) • volume.restrict (Ioo (-1) 1)

instance : IsProbabilityMeasure unif := ⟨by norm_num [unif]; exact ENNReal.inv_mul_cancel (by simp) (by simp)⟩

theorem ae_unif {p : ℝ → Prop} : (∀ᵐ τ ∂unif, p τ) ↔ ∀ᵐ τ, τ ∈ Ioo (-1) 1 → p τ := by
  rw [unif, Measure.ae_ennreal_smul_measure_iff (by simp), ae_restrict_iff' measurableSet_Ioo]

def Small (u : Label R ℝ) : Prop := ∀ᵐ t ∂u.law, |t| ≤ 1

theorem small_map {P : Label R Ω} {f : Ω → ℝ} {m} : Small (P.map f m) ↔ ∀ᵐ t ∂P.law, |f t| ≤ 1 :=
  ae_map_iff m.aemeasurable (measurableSet_le (by fun_prop) (by fun_prop))

def moment (v : R) : List (Label R ℝ) → ℝ
  | [] => ‖v‖
  | u :: l => 2 * ∫ τ, moment (v * u (Ioi τ)) l ∂unif - moment v l

def gap (x : R) (u u' : Label R ℝ) : ℝ := ∫ τ, ‖u (Ioi τ) * x - x * u' (Ioi τ)‖ ∂unif

theorem tendsto_Ioi (u : Label R ℝ) {σ : ℕ → ℝ} {τ} (l : ∀ n, τ ≤ σ n) (t : Tendsto σ atTop (𝓝 τ)) :
    Tendsto (fun n => u (Ioi (σ n))) atTop (𝓝 (u (Ioi τ))) := by
  refine u.tendsto (fun _ => measurableSet_Ioi) measurableSet_Ioi (.of_forall fun s => ?_)
  by_cases h : τ < s
  · exact (t.eventually_lt_const h).mono (by simp [h])
  · exact .of_forall fun n => by have := l n; grind

@[fun_prop] theorem measurable_Ioi (u : Label R ℝ) : StronglyMeasurable fun τ => u (Ioi τ) := by
  refine stronglyMeasurable_of_tendsto atTop (f := fun (n : ℕ) (τ : ℝ) => u (Ioi (⌈τ * (n + 1)⌉ / (n + 1)))) (fun n => ?_) (tendsto_pi_nhds.2 fun τ => ?_)
  · exact (StronglyMeasurable.of_discrete (f := fun m : ℤ => u (Ioi (m / (n + 1))))).comp_measurable (Measurable.ceil (by fun_prop))
  have l (n : ℕ) : τ ≤ ⌈τ * (n + 1)⌉ / (n + 1) := (le_div_iff₀ (by positivity)).2 (Int.le_ceil _)
  refine tendsto_Ioi u l (tendsto_const_nhds.squeeze (add_zero τ ▸ tendsto_one_div_add_atTop_nhds_zero_nat.const_add τ :) l fun n => ?_)
  dsimp; grw [Int.ceil_lt_add_one]; field_simp; rfl

theorem integrable_rank {f : ℝ → R} (m : StronglyMeasurable f := by fun_prop) : Integrable (‖f ·‖) unif :=
  .of_bound m.norm.aestronglyMeasurable 1 (.of_forall (by simp [GaussianFoundations.Laurent.rank_le_one]))

private theorem integrable_lip {F : R → ℝ} {C : ℝ} (p : 0 ≤ C) (h : ∀ x y, |F x - F y| ≤ C * ‖x - y‖) (v : R) (u : Label R ℝ) :
    Integrable (fun τ => F (v * u (Ioi τ))) unif := by
  have c : Continuous F := (LipschitzWith.of_dist_le' (K := C) (by simpa [dist_eq_norm] using h)).continuous
  refine .of_bound (c.comp_stronglyMeasurable (by fun_prop)).aestronglyMeasurable (|F 0| + C) (.of_forall fun τ => ?_)
  have := h (v * u (Ioi τ)) 0
  grw [GaussianFoundations.Laurent.rank_le_one] at this; simp only [Real.norm_eq_abs]; grind

theorem moment_sub_le (l : List (Label R ℝ)) (x y : R) : |moment x l - moment y l| ≤ 3 ^ l.length * ‖x - y‖ := by
  induction l generalizing x y with
  | nil => simpa [moment] using abs_norm_sub_norm_le x y
  | cons u l h =>
    have i := integrable_lip (by positivity) h
    have := norm_integral_le_of_norm_le_const (μ := unif) (C := 3 ^ l.length * ‖x - y‖) (f := fun τ => moment (x * u (Ioi τ)) l - moment (y * u (Ioi τ)) l)
      (.of_forall fun τ => (h _ _).trans (by grw [← sub_mul, rank_mul_le_left]))
    rw [integral_sub (i _ _) (i _ _)] at this
    have k := h x y
    simp only [moment, List.length_cons, pow_succ, probReal_univ, Real.norm_eq_abs, abs_le] at *
    constructor <;> linarith [this.1, this.2, k.1, k.2]

theorem integrable_moment (v : R) (u : Label R ℝ) (l) : Integrable (fun τ => moment (v * u (Ioi τ)) l) unif :=
  integrable_lip (by positivity) (moment_sub_le l) v u

theorem gap_nonneg : 0 ≤ gap x u u' := integral_nonneg fun _ => norm_nonneg _

theorem gap_comm : gap 1 u u' = gap 1 u' u := by simp [gap, norm_sub_rev]

theorem gap_mul (u') : gap (x * y) u u'' ≤ gap x u u' + gap y u' u'' := by
  rw [gap, gap, gap, ← integral_add integrable_rank integrable_rank]
  refine integral_mono integrable_rank (Integrable.add integrable_rank integrable_rank) fun τ => ?_
  dsimp
  grw [← rank_mul_le_left (_ * x - _) y, ← rank_mul_le_right x (_ * y - y * _), ← norm_add_le]
  simp [sub_mul, mul_sub, mul_assoc]

theorem gap_left (u') : gap x u u'' ≤ gap 1 u u' + gap x u' u'' := by simpa using gap_mul (x := 1) u'
theorem gap_right (u') : gap x u u'' ≤ gap x u u' + gap 1 u' u'' := by simpa using gap_mul (y := 1) u'

@[simp] theorem gap_smul (g : Sym) : gap 1 (g • u) (g • u') = gap 1 u u' := by simp [gap, ← smul_sub]

theorem moment_near (u u' : ι → Label R ℝ) (l : List ι) (v : R) {δ : ℝ} (d : ∀ i, gap 1 (u i) (u' i) ≤ δ) :
    |moment v (l.map u) - moment v (l.map u')| ≤ 3 ^ l.length * l.length * δ := by
  induction l generalizing v with
  | nil => simp
  | cons i l h =>
    have j : Integrable (fun τ => 3 ^ l.length * ‖u i (Ioi τ) * 1 - 1 * u' i (Ioi τ)‖) unif := .const_mul integrable_rank _
    have := norm_integral_le_of_norm_le (j.add (integrable_const (3 ^ l.length * l.length * δ)))
      (f := fun τ => moment (v * u i (Ioi τ)) (l.map u) - moment (v * u' i (Ioi τ)) (l.map u')) (.of_forall fun τ => by
        refine (abs_sub_le _ (moment (v * u' i (Ioi τ)) (l.map u)) _).trans ?_
        grw [h, moment_sub_le, ← mul_sub, rank_mul_le_right]; simp)
    rw [integral_sub (integrable_moment ..) (integrable_moment ..), integral_add' j (integrable_const _), integral_const_mul, ← gap] at this
    grw [d] at this
    have k := h v
    have p : 0 ≤ 3 ^ l.length * δ := by have := gap_nonneg.trans (d i); positivity
    simp only [moment, List.map_cons, List.length_cons, pow_succ, integral_const, probReal_univ, one_smul, Real.norm_eq_abs, abs_le] at *
    push_cast
    constructor <;> linarith [this.1, this.2, k.1, k.2]

theorem layers {μ : Measure Ω} [IsFiniteMeasure μ] {f F : Ω → ℝ} (m : Measurable f) (b : ∀ᵐ ω ∂μ, |f ω| ≤ 1) (i : Integrable F μ) :
    ∫ τ, ∫ ω in f ⁻¹' Ioi τ, F ω ∂μ ∂unif = (∫ ω, f ω * F ω ∂μ + ∫ ω, F ω ∂μ) / 2 := by
  simp_rw [← integral_indicator (m measurableSet_Ioi)]
  rw [integral_integral_swap, ← integral_add (i.bdd_mul m.aestronglyMeasurable b) i, ← integral_div]
  · refine integral_congr_ae (b.mono fun ω l => ?_)
    refine (integral_indicator_const (μ := unif) (F ω) (measurableSet_Iio (a := f ω))).trans ?_
    have : Iio (f ω) ∩ Ioo (-1) 1 = Ioo (-1) (f ω) := by grind
    simp [unif, this, show 0 ≤ f ω + 1 by grind]; ring
  · exact (i.comp_snd unif).indicator (measurableSet_lt measurable_fst (m.comp measurable_snd))

theorem moment_map (P : Label R Ω) {f : ι → Ω → ℝ} (m : ∀ i, Measurable (f i)) (b : ∀ i, ∀ᵐ ω ∂P.law, |f i ω| ≤ 1) (l : List ι) {B} (mB : MeasurableSet B) :
    moment (P B) (l.map fun i => P.map (f i) (m i)) = ∫ ω in B, (l.map (f · ω)).prod ∂P.law := by
  have j (l : List ι) : Integrable (fun ω => (l.map (f · ω)).prod) P.law := by
    induction l with
    | nil => simp
    | cons i l h => exact h.bdd_mul (m i).aestronglyMeasurable (b i)
  induction l generalizing B with
  | nil => simp [moment, P.rank mB]
  | cons i l h =>
    have := layers (μ := P.law.restrict B) (m i) (ae_restrict_of_ae (b i)) (j l).restrict
    simp only [Measure.restrict_restrict' mB, inter_comm _ B] at this
    simp only [List.map_cons, moment, Label.map_apply _ measurableSet_Ioi, P.mul mB (m i measurableSet_Ioi), h mB, h (mB.inter (m i measurableSet_Ioi)), this, List.prod_cons]
    ring

theorem moment_ofFn (P : Label R Ω) {n} {f : Fin n → Ω → ℝ} (m : ∀ i, Measurable (f i)) (b : ∀ i, ∀ᵐ ω ∂P.law, |f i ω| ≤ 1) :
    moment 1 (.ofFn fun i => P.map (f i) (m i)) = ∫ ω, ∏ i, f i ω ∂P.law := by
  simpa [List.ofFn_eq_map, Fin.prod_univ_def] using moment_map P m b (List.finRange n) .univ

theorem gap_map (P : Label R Ω) {f h : Ω → ℝ} {m k} (a : ∀ ω, |f ω| ≤ 1) (b : ∀ ω, |h ω| ≤ 1) :
    gap 1 (P.map f m) (P.map h k) = (∫ ω, |f ω - h ω| ∂P.law) / 2 := by
  have L {f : Ω → ℝ} (m : Measurable f) (a : ∀ ω, |f ω| ≤ 1) : Integrable f P.law ∧ ∫ τ, ‖P.map f m (Ioi τ)‖ ∂unif = (∫ ω, f ω ∂P.law + 1) / 2 :=
    ⟨.of_bound m.aestronglyMeasurable 1 (.of_forall a), by simpa [P.rank (m measurableSet_Ioi)] using layers (μ := P.law) m (.of_forall a) (integrable_const 1)⟩
  obtain ⟨i, p⟩ := L (m.max k) fun ω => by have := a ω; have := b ω; grind
  obtain ⟨j, q⟩ := L (m.min k) fun ω => by have := a ω; have := b ω; grind
  have e τ : ‖P.map f m (Ioi τ) * 1 - 1 * P.map h k (Ioi τ)‖ = ‖P.map _ (m.max k) (Ioi τ)‖ - ‖P.map _ (m.min k) (Ioi τ)‖ := by
    have o : MeasurableSet (Ioi τ) := measurableSet_Ioi
    simp only [Label.map_apply _ o, mul_one, one_mul]
    rw [P.rank_sub (m o) (k o), P.rank (m.max k o), P.rank (m.min k o), ← measureReal_sdiff (by grind) (m.min k o)]
    congr 1; ext; simp [mem_symmDiff]; grind
  simp only [gap, e, ← max_sub_min_eq_abs']
  rw [integral_sub (integrable_rank (measurable_Ioi _)) (integrable_rank (measurable_Ioi _)), p, q, integral_sub i j]; ring

end GaussianCohomology.Spin
