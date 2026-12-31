import Gln.GaussianModel.FiniteCovers.Companions.Boxes.CompositumAverages
import Gln.GaussianModel.FiniteCovers.Companions.Boxes.Means
import Gln.GaussianModel.FiniteCovers.Averages.FineMixedMarkings
import Gln.GaussianModel.FiniteCovers.Averages.Values.ThickStrips

noncomputable section
namespace FiniteCoverTheory.FrobeniusIntegralMatrices.Box
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter Topology Matrix MeasureTheory Set Real
open Integers (HoldsForMostPlaces window placesOver PrimePlace)
open SlidingFunctions.Cells (Nearly onBand)
open GaussianFoundations.SlidingFunctions.Box

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {T : SlidingFunctions.Tower D Z} {ℓ : ℕ} [Fact ℓ.Prime]
  (B : Box T ℓ) [HasLieCurves T] {price h c ε : ℝ} (N k : ℕ) [NeZero N]

omit [HasLieCurves T] in
theorem isConstant_marks (n ζ) : IsConstant (B.R.site '' univ) gauss4 (B.marks N k n () ζ) :=
  ⟨B.constantMarks.neutral _ _, Rigid.liesOn_mark _ (dependsOn_univ _) (by simp), B.constantMarks.mean_eq .., B.constantMarks.moment ..⟩

omit [HasLieCurves T] in
variable (price) in
theorem exists_ordinary : ∃ (Z' : Flow) (_ : Linear Z') (q : Onto Z Z'), (∀ u, q u = 1 ↔ Z.pos u = 0 ∧ B.M.ρ u = 1 ∧ T.galois u ∈ B.level k) ∧
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ ξ : Fin 3 → ℝ, (∀ i, √n - 1 ≤ ξ i) → ∃ M, IsMarking gauss4 1 M ∧ FineOn q (n ^ 2) M ∧ ∀ i, ∀ x ∈ Icc (ξ i) (ξ i + 1),
      Nearly (onBand Z x) ε fun z => d2 (B.Y price N k n z) (max 1 price • T.avg M 0 z) ≤ ε := by
  obtain ⟨Z', lin, q, ker, fine⟩ := B.exists_fine k
  refine ⟨Z', lin, q, ker, fun ε p => ?_⟩
  filter_upwards [fine, eventually_ge_atTop N, eventually_pow (eventually_cast_ge price) 2, eventually_pow (T.exists_fineOn q 1) 2, eventually_far 2,
    tendsto_root.eventually_ge_atTop 2, eventually_pow ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const (show 0 < ε * ε / 12 by positivity)) 2]
    with n fine a b h far two small ξ l
  obtain ⟨M, picks, f, near⟩ := h _ _ _ (fine N a _ price le_rfl b) (Fin 3 × Fin 2) (fun _ => 0) (fun i => ξ i.1 + i.2.1) fun i => by
    linarith [l i.1, i.2.1.cast_nonneg (α := ℝ)]
  have := f.marked
  have one (i j) : Nearly (onBand Z (ξ i + (j : Fin 2).1)) (ε / 2) fun z => d2 (B.Y price N k n z) (max 1 price • T.avg M 0 z) ≤ ε :=
    .of_integral (BddReal.integrable (by fun_prop)) (.of_forall fun _ => d2_nonneg ..) p ((near (i, j)).trans (by grw [pow_one, small]; simp; linarith))
  exact ⟨M, picks.isMarking B.constantMarks fun _ _ _ h => abs_pos_le (mem_of_indicator_ne_zero (s := unitBand Z 0) (f := fun _ => (1 : ℝ)) h), f,
    fun i x m => (nearly_between (by simpa using one i 0) (by simpa using one i 1) m).le (by linarith)⟩

variable (price) in
theorem settles (q : 0 < h) (p : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ P ≥ √n,
    Nearly (onBand Z (-1)) ε fun x => ∃ r, Nearly (window D 1 P) ε (|reply T (B.Y price N k n) (B.marks N k n ()) h x · - r| ≤ ε) := by
  obtain ⟨Z', lin, f, -, near⟩ := B.exists_ordinary price N k
  have pp : 0 < max 1 price := by positivity
  have le : ε / 2 / max 1 price + ε / 2 ≤ ε := by grw [← le_max_left]; simp
  filter_upwards [near (min (ε / 2) (ε * ε / 16)) (by positivity), eventually_far 2,
    eventually_pow (LieThickStripFlagValues.settles (T := T) gauss4 1 (-1) f h q (ε / 2 / max 1 price) (by positivity)) 2] with n near far s P l
  obtain ⟨M, m, f, near⟩ := near (fun _ => -1 + P) fun _ => by linarith
  refine ((s M m f.steady 0 _ (countable_univ.image B.R.site) P (by linarith [sqrt_nonneg n])).and
    (nearly_translates T (η := ε / 2) (near 0) (half_pos p) (by grw [min_le_right]; linarith))).mono le fun x ⟨a, b⟩ => ?_
  obtain ⟨r, a⟩ := a _ (B.isConstant_marks N k n x⁻¹)
  refine ⟨max 1 price * r, (a.and b).mono le fun ω ⟨a, b⟩ => ?_⟩
  rw [sub_zero] at a
  grw [abs_sub_le _ (response ω.2 (D.thick h (Z.pos x) ω) (B.marks N k n () x⁻¹) (max 1 price • T.avg M 0 (x * T.θ ω))), abs_rampPairing_sub_right, b,
    B.norm_marks_le, rampPairing_smul_right _ _ _ _ pp.le, ← mul_sub, abs_mul, abs_of_pos pp, a, min_le_left]
  exacts [by field_simp; norm_num, Flag.norm_nonneg _]

variable (price) in
theorem knows (q : 0 < h) (pc : 0 < c) (p : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ ξ ≥ √n,
    98 * c ≤ ∫ z in unitBand Z ξ, T.respond ((unitBand Z 0).indicator fun _ => 1) (B.marks N k n ()) (-log h) z (B.Y price N k n z) →
      ∃ i : Fin 2, Knows T (B.Y price N k n) (B.marks N k n ()) h c ε (ξ + i.1) := by
  filter_upwards [B.settles price N k q (lt_min p pc)] with n s ξ far l
  have := l.trans (mean_respond_le T (B.bddFlags_Y measurable_id') (B.bddFlags_marks ()) q _)
  have one (P) (m : ξ ≤ P) (l) := (knows_of_mean T B.norm_Y_le (B.norm_marks_le ()) (lt_min p pc) (min_le_right ..) (s P (far.le.trans m)) l).mono T (min_le_left ..)
  obtain l | l := le_or_le_of_add_le_add ((show 49 * c + 49 * c = 98 * c by ring).trans_le this)
  exacts [⟨0, by simpa using one _ le_rfl l⟩, ⟨1, by simpa using one _ (by simp) l⟩]

omit [Sheaves L] [Places L] in
theorem momentLE_smul {y : L.SubspaceFlag} {K} (h : y.MomentLE K) (p : 0 ≤ c) : (c • y).MomentLE (c ^ 4 * K) := by
  rw [MomentLE, smul_eq _ p, law_comp, lintegral_map (by fun_prop) (by fun_prop)]
  simp only [mul_pow, ENNReal.ofReal_mul (pow_nonneg p 4), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; gcongr; exact h

open SlidingFunctions.Cells SlidingFunctions.Cells.Value SlidingFunctions.Cells.Build LieCells in
theorem thick (pε : 0 < ε) : ∃ δ > 0, ∀ᶠ K : ℕ in atTop, ∀ price ≥ 1, price ^ 4 * gauss4 ≤ K → ∀ (N k : ℕ) [NeZero N] (p : Nat.Primes),
    (∀ u ∈ T.inertia p, B.M.ρ u = 1 ∧ T.galois u ∈ B.level k) → ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, √n ≤ m * log p → ∀ P ≥ √n, ∀ᵐ v ∂placesOver D p,
      letI Y := B.Y price N k n; letI y := B.marks N k n (); letI h := K ^ 36 / price
      Nearly (onBand Z (-1)) ε fun x => letI z := x * T.θ (p, v) ^ m; ∀ r, Nearly (window D 1 P) 2⁻¹ (r ≤ reply T Y y h x ·) →
        Nearly (window D 1 √n) 2⁻¹ (fun ω => rampDist ω.2 (D.thick h (Z.pos z) ω) (Y z) (Y (z * T.θ ω)) ≤ δ) → ∃ a, r - ε ≤ response v a (Y z) (y x⁻¹) := by
  obtain ⟨G, big, BG⟩ := exists_ge_ge 6 (gauss4 + 2)
  obtain ⟨η, pη, small⟩ := exists_between (show 0 < min G⁻¹ (ε / (20 * G)) by positivity)
  rw [lt_min_iff, lt_inv_comm₀ pη (by positivity), lt_div_iff₀ (by positivity)] at small
  have η₁ : η ≤ 1 := (one_le_inv₀ pη).1 (by linarith)
  refine ⟨η, pη, ?_⟩
  filter_upwards [eventually_cast_ge 10000, eventually_cast_ge (2560 / η ^ 2)] with K B₁ B₃ price p₁ moment N k _ p good
  rw [div_le_iff₀ (by positivity)] at B₃
  have one : (1 : ℝ) ≤ K := by linarith
  have pp : 0 < price := by linarith
  have Bη : 2560 ≤ K * η := B₃.trans (by gcongr; exact pow_le_of_le_one pη.le η₁ two_ne_zero)
  obtain ⟨Z', lin, q, ker, ordinary⟩ := B.exists_ordinary price N k
  obtain ⟨C, curve, mem⟩ := HasLieCurves.out (T := T) q
  filter_upwards [ordinary (η / 80) (by positivity), eventually_far 2, eventually_pow (curve.exists_steady_background.and <|
    (eventually_sizes (N := K) (ρ := 1) (b := K ^ 4) (w := K ^ 15) (ε := ((K : ℝ) ^ 28)⁻¹) (by linarith) zero_le_one
      (by grw [show (8 * 1 + 4 : ℝ) ≤ K by linarith]; linarith) (by push_cast; field_simp; linarith [le_self_pow₀ (n := 11) one (by simp)])
      ⟨by positivity, by grw [← le_self_pow₀ one (by simp), ← B₁]; norm_num⟩).and <| (eventually_cast_ge (2 * (η * K ^ 36))).and <|
      (eventually_cast_ge (Real.exp 2)).and <| (eventually_log_ge 2000).and (tendsto_root.eventually_ge_atTop (price * K))) 2]
    with n ordinary far ⟨probes, sizes, jh, je, jK, jB⟩ m hm P hP
  have root := sqrt_nonneg n
  obtain ⟨M, marking, fine, close⟩ := ordinary ![-1 + P, -1 + m * log p, -1 + m * log p + √n] (by simp [Fin.forall_fin_succ]; grind)
  generalize n ^ 2 = j at *
  have scaled : IsMarking K 1 fun ζ => price • M ζ := ⟨SqMeasurable.smul marking.1 measurable_const, fun ζ => (marking.2 ζ).smul (isLat_class _) _,
    by simp [mean_smul _ pp.le, marking.3], fun ζ => (momentLE_smul (marking.4 ζ) pp.le).mono moment, fun h => marking.5 fun e => h (by simp [e])⟩
  obtain ⟨κ, all⟩ := probes (x := 1) (y := 0) (η := η / 2 * (η / 80)) (δ := (K : ℝ)⁻¹) sizes scaled scaled.neutral (by
    obtain ⟨e, i, s, l⟩ := fine.steady
    refine ⟨(price * e ·), i.const_mul _, ?_, fun ζ u d => by grw [d2_smul _ _ pp.le, l ζ u d]⟩
    grw [integral_const_mul, s, Real.exp_neg, ← show price * K ≤ Real.exp √j by linarith [add_one_le_exp √j]]; field_simp; rfl) (by simp)
      (by field_simp; linarith) (countable_univ.image B.R.site)
  obtain ⟨A, model, ⟨eb, ew, eε, eR, -⟩, ⟨g, eC⟩, -⟩ := all (log price)
  clear probes all ordinary
  filter_upwards [A.ae_at (p := p) (eC ▸ mem p fun u i => (ker u).2 ⟨T.pos_inertia p u i, good u i⟩)] with v o
  have h₁ : 1 ≤ η * K ^ 36 := by grw [← le_self_pow₀ one (by simp)]; linarith
  have jR : j ≤ A.R := eR ▸ le_self_pow₀ (by linarith) (by simp)
  have lowest {P} (f : √n ≤ P) : A.Allows (η * K ^ 36) (-2) P := ⟨⟨by linarith [A.inv_le, A.small], by linarith⟩,
    inv_le_of_inv_le₀ (exp_pos _) (by rw [← Real.exp_neg, neg_neg]; linarith), by
      rw [← log_le_iff_le_exp (pow_pos A.R_pos _), eR, log_pow, log_pow]; push_cast; nlinarith only [f, far, root, jK]⟩
  have allows {P} (f : √n ≤ P) := (lowest f).mono (show (-2 : ℝ) ≤ -1 by simp)
  have near (i x m) : Nearly (onBand Z x) (η / 40) fun z => d2 (A.Y (q z)) (B.Y price N k n z) ≤ η :=
    ((model.nearly scaled.marked (half_pos pη) le_rfl x).and (close i x m)).mono (by linarith) fun z ⟨a, b⟩ => by
      rw [T.avg_smul marking.marked _ _ pp, sub_self] at a
      rw [max_eq_right p₁, d2_comm] at b
      exact (d2_triangle ..).trans ((add_le_add a b).trans (by linarith))
  have c := (common (b := K ^ 4) (n := K ^ 9) (κ := ((K : ℝ) ^ 10)⁻¹) model.levels o eb.le (by simpa using one_le_pow₀ one) ⟨pη.le, η₁⟩
    (by push_cast; field_simp; linarith) (by rw [eε]; push_cast; field_simp; linarith) (by rw [eε]; gcongr; norm_num) (by push_cast; field_simp; linarith)
    (by rw [eb, ew]; push_cast; field_simp; linarith) (by rw [ew]; push_cast; field_simp; linarith) (allows hP) (allows le_rfl) m).onto q
  have pos : Z.pos (T.θ (p, v) ^ m) = m * log p := by simp [T.pos_θ]
  have low := nearly_translates T (ξ := -1) (P := P) (c := 0.1) (η := η) (near 0) (by norm_num) (by linarith)
  have high := (nearly_translates T (ξ := -1 + m * log p) (P := √n) (c := 0.1) (η := η) (near 2) (by norm_num) (by linarith)).and (near 1 _ (by simp))
  rw [← pos] at high
  refine (((c.le (η := η) (by push_cast; field_simp; linarith)).and low).and (high.mul _)).mono (by nlinarith only [small.2, big, pη])
    fun x ⟨⟨⟨Λ, c⟩, low⟩, high, here⟩ r a b => ?_
  rw [model.frob, ← map_pow, ← map_mul] at c
  have V := c.isValue (Y := B.Y price N k n) (B := gauss4) (G := G) model.frob model.subset (lowest hP) (lowest le_rfl) pη (by linarith) (by linarith)
    small.1.le (max_le eb.le (by grw [show η⁻¹ ≤ K by field_simp; linarith]; exact pow_le_pow_right₀ one (by simp))) le_rfl
    (fun z => (B.norm_Y_le z).trans (by linarith)) here low high (ε := ε / 2) (by linarith)
  have depth (ξ ω) : D.thick (η * K ^ 36 / η) (ξ - A.t) ω = D.thick (K ^ 36 / price) ξ ω := by
    simp only [model.t_eq, PrimeDivisors.thick, exp_sub, exp_log pp]; field_simp
  rw [Nearly.iff_le (by simp), ENNReal.ofReal_inv_of_pos two_pos] at a b
  have y := B.isConstant_marks N k n x⁻¹
  have := V.holds (r := r) y (by simpa only [depth, not_le, ENNReal.ofReal_ofNat] using a)
  exact (V.le_rampPairing_of_small_defect y (by simpa only [depth, not_le, ENNReal.ofReal_ofNat] using b)).exists.imp fun _ h => by linarith

end FiniteCoverTheory.FrobeniusIntegralMatrices.Box
