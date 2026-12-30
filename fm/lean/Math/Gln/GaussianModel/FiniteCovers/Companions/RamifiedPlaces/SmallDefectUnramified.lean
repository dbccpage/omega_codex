import Gln.GaussianModel.FiniteCovers.Companions.RamifiedPlaces.Congruence
import Gln.GaussianModel.FiniteCovers.Companions.RamifiedPlaces.ArithmeticCurve
import Gln.GaussianModel.FiniteCovers.Companions.RamifiedPlaces.LiouvilleInequality
import Gln.GaussianModel.FiniteCovers.Averages.Values.BackgroundExistence

namespace FiniteCoverTheory.FrobeniusIntegralMatrices.Ramified
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter MeasureTheory Set Real
open GaussianFoundations.SlidingFunctions.Cells hiding Stage
open GaussianFoundations.SlidingFunctions.Cells.Build
open GaussianFoundations.Integers (placesOver window log_prime_pos)

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z Z' : Flow} (T : SlidingFunctions.Tower D Z)

def SmallDefectMovesLittle (q : Onto Z Z') (p : Nat.Primes) (σ : Z) (B ρ h δ ε : ℝ) : Prop := ∀ᶠ j : ℕ in atTop, ∀ m, IsMarking B ρ m →
  IsAlmostTranslationInvariantOn q (exp (-j)) (exp (-√j)) m → ∀ t, ∀ ξ ≥ log j ^ 2, (∀ ξ' ≥ ξ, ∃ᶠ P in atTop, Crossing.defect D (T.avg m t) T.θ (window D 1 P) h t ξ' ≤ δ) →
    ∃ ξ' ∈ Icc ξ (ξ + log p), ∫ z in unitBand Z ξ', dist (T.avg m t z) (T.avg m t (z * σ)) ≤ ε

theorem settles [Averaging L] (B₀ : ℝ) {ρ ε c : ℝ} (r : 0 ≤ ρ) (pε : 0 < ε) (pc : 0 < c) {I : ℕ} (pI : 0 < I) {h : ℝ} (ph : 0 < h) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ (Z' : Flow) [Linear Z'] (q : Onto Z Z') (C), IsCurveOf T.toFrobenius q Neutral C → ∀ Δ : Finset Z', Δ.card ≤ I →
      (∀ᵐ v ∂placesOver D p, Parted C.K p v Δ) → ∀ σ, Z.pos σ = 0 → (I : ℝ)⁻¹ ≤ (placesOver D p).real {v | Branches D C.K p v (q σ) c} →
        SmallDefectMovesLittle T q p σ B₀ ρ h ε (53 * ε) := by
  obtain ⟨B, four, lB, big⟩ := ((eventually_ge_atTop (4 : ℝ)).and ((eventually_ge_atTop B₀).and (eventually_ge_atTop (8 * (2 * ρ + 1) / ε)))).exists
  obtain ⟨b, hb⟩ : ∃ b, b = B ^ 3 * (8 * ρ + 4) := ⟨_, rfl⟩
  have pb : 0 < b := by rw [hb]; positivity
  obtain ⟨n, n₁, n₂⟩ := ((eventually_cast_ge 100).and (eventually_cast_ge (104 * b / ε))).exists
  obtain ⟨w, wide⟩ := exists_nat_ge (18 * b * n)
  obtain ⟨N, pN, long⟩ := ((eventually_gt_atTop 0).and (eventually_cast_ge (24 * b * n * I * w / h / ε))).exists
  have large (x : ℝ) : ∀ᶠ p : Nat.Primes in cofinite, x ≤ log p := Motives.eventually_primes_iff.2 ((eventually_log_ge x).mono fun _ h _ => h)
  filter_upwards [large (N + 1), large (8 * I * (B * (8 * ρ + 4)) ^ 2 / (h * c * ε))] with p p₁ p₂ Z' _ q C curve Δ card apart σ zero share
  filter_upwards [curve.exists_steady_background, eventually_sizes (w := w) (ε := ((n : ℝ) ^ 2)⁻¹) four r hb.ge (by nlinarith only [wide, pb, n₁])
    ⟨by positivity, by grw [← n₁]; norm_num⟩, eventually_cast_ge (2 * h), eventually_cast_ge h⁻¹, Crossing.eventually_pow_le 700,
    eventually_cast_ge ((8 / ε) ^ 2)] with j probes sizes j₁ j₂ far j₃ m marking steady t ξ f H
  replace marking := marking_mono marking lB le_rfl
  have marked := marking.marked
  obtain ⟨κ, all⟩ := probes (x := 1) (y := 0) (η := ε) sizes marking marking.neutral steady (by simp) (by
    grw [exp_neg, ← le_sqrt_of_sq_le j₃, ← show 8 / ε ≤ exp (8 / ε) by linarith [add_one_le_exp (8 / ε)], ← big]; field_simp; norm_num) countable_empty
  obtain ⟨A, M, ⟨eb, ew, eε, eR, -⟩, ⟨g, eC⟩, -⟩ := all t
  clear probes all
  have jR : j ≤ A.R := eR ▸ le_self_pow₀ sizes.one_le (by simp)
  have pl := log_prime_pos p
  obtain ⟨G⟩ := Crossing.exists_grid M.levels n₁ eε.le
  let loss (v : L.Place) (z : Z) := dist (T.avg m t z) (T.avg m t (z * σ)) -
    flagDist v (D.thick (h / 4 * c) (Z.pos z - t) (p, v)) (T.avg m t z) (T.avg m t (z * σ))
  have typical : Nearly (placesOver D p) (2 * I)⁻¹ fun v => ∑ k ∈ .range N, ∫ z in unitBand Z (ξ + (k : ℕ)), loss v z ≤ N * ε := by
    have int (ξ) : Integrable (Function.uncurry loss) ((placesOver D p).prod (onBand Z ξ)) := BddReal.integrable (by unfold Function.uncurry loss; fun_prop)
    refine .of_integral (integrable_finsetSum _ fun _ _ => (int _).integral_prod_left)
      (.of_forall fun _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sub_nonneg.2 (flagDist_le_dist ..)) (by positivity) ?_
    rw [integral_finsetSum (f := fun (k : ℕ) v => ∫ z in unitBand Z (ξ + k), loss v z) _ fun _ _ => (int _).integral_prod_left]
    refine (Finset.sum_le_card_nsmul _ _ (ε * (2 * I : ℝ)⁻¹) fun k _ => ?_).trans_eq (by simp [mul_assoc])
    rw [integral_integral_swap (int _)]
    refine (integral_mono (int _).integral_prod_right (integrable_const (ε * (2 * I : ℝ)⁻¹)) fun z => ?_).trans_eq (by simp)
    have ht := height_avg_le T.toFrobenius marking (by linarith) r t
    refine (integral_loss_le (Δ := h / 4 * c * log p * exp (Z.pos z - t)) p (by positivity) (by positivity) (ht z) (by simpa [zero] using ht (z * σ))).trans ?_
    rw [div_le_iff₀ (by positivity)] at p₂; field_simp; linarith
  obtain ⟨v, branch, few, o, apart⟩ : ∃ v, Branches D C.K p v (q σ) c ∧ ∑ k ∈ .range N, ∫ z in unitBand Z (ξ + (k : ℕ)), loss v z ≤ N * ε ∧
      LiesOver D p v ∧ Parted C.K p v Δ := by
    by_contra no
    have := share.trans ((measureReal_mono fun v a b => no ⟨v, a, b⟩).trans (typical.and (.of_ae ((ae_liesOver D p).and apart) le_rfl)))
    field_simp at this; linarith
  have near := Branches.congruent (A := A) (h := h) (d := 9 * ε) (Δ := Δ) (eC ▸ branch.perm g) (eC ▸ apart.perm g) o pc ((q.pos_hom _).trans zero) G
    ⟨inv_le_of_inv_le₀ ph (j₂.trans jR), by linarith⟩ (by rw [eR, ← pow_mul]; exact far ξ f) (by rwa [eb, ew]) p₁ fun ξ' l => (H ξ' l).mono fun P k => by
      linarith [neg_le_of_abs_le (Crossing.window_near M.models marked ph pε.le ξ' P)]
  have each (ξ) : ∫ z in unitBand Z ξ, dist (T.avg m t z) (T.avg m t (z * σ)) ≤ (∫ z in unitBand Z ξ, loss v z) +
      (∫ z in unitBand Z' ξ, flagDist v (D.thick (h / 4 * c) (Z'.pos z - A.t) (p, v)) (A.Y z) (A.Y (z * q σ))) + 2 * ε := by
    have := q.measurePreserving.measurable
    rw [← onBand, ← onBand, ← (preserving_onto q ξ).map_eq, integral_map this.aemeasurable (BddReal.measurable (by fun_prop)).aestronglyMeasurable]
    refine (integral_mono (g := fun z => loss v z + flagDist v (D.thick (h / 4 * c) (Z'.pos (q z) - A.t) (p, v)) (A.Y (q z)) (A.Y (q z * q σ)) +
      (d2 (A.Y (q z)) (T.avg m t z) + d2 (A.Y (q (z * σ))) (T.avg m t (z * σ)))) ?_ ?_ fun z => ?_).trans ?_; rotate_left 2
    · have := flagDist_le_add v (T.avg m t z) (T.avg m t (z * σ)) (Marks.thick_pos (ω := (p, v)) (h := h / 4 * c) o (by positivity) (Z.pos z - t))
        (A.Y (q z)) (A.Y (q (z * σ)))
      grw [dist_comm, Averages.dist_le_d2, dist_comm, Averages.dist_le_d2] at this
      simp only [loss, q.pos_hom, M.t_eq, map_mul] at this ⊢; linarith
    rw [integral_add, integral_add, integral_add, (preserving_mul σ ξ).integral_comp (measurableEmbedding_mulRight _) fun z => d2 (A.Y (q z)) (T.avg m t z)]
    · linarith [M.near ξ, M.near (ξ + Z.pos σ)]
    all_goals exact BddReal.integrable (by (try unfold loss); fun_prop)
  obtain ⟨k, lt, le⟩ := Finset.exists_le_of_sum_le (f := fun k : ℕ => ∫ z in unitBand Z (ξ + k), dist (T.avg m t z) (T.avg m t (z * σ))) (g := fun _ => 53 * ε)
    (Finset.nonempty_range_iff.2 pN.ne') (by
      grw [Finset.sum_le_sum fun k _ => each _, Finset.sum_add_distrib, Finset.sum_add_distrib, few, near, eb, ew, card,
        show 104 * (b / n) ≤ ε by grw [← n₂]; field_simp; rfl, (div_le_iff₀ pε).1 long]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; linarith)
  have : (k : ℝ) < N := mod_cast Finset.mem_range.1 lt
  exact ⟨_, ⟨by simp, by linarith⟩, le⟩

end FiniteCoverTheory.FrobeniusIntegralMatrices.Ramified
