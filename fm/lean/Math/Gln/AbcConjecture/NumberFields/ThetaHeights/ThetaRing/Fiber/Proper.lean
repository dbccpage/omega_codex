module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Fiber.Algebraic
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Fiber.Bound
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Symmetry.SameType
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Series.Moment
import Gln.AbcConjecture.NumberFields.ThetaHeights.FrameJacobianBounds.TransversalUpperBound
import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaSeries.HalfPeriods
public import Gln.AbcConjecture.NumberFields.ThetaHeights.Level.GoodLevel

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open AbcNumberFields.Preliminaries₃

open Filter Topology

private theorem aeval_apply {σ : Type} (v : σ → BaseRing g) (P : MvPolynomial σ ℂ) (x : baseOpen g) :
    (MvPolynomial.aeval v P).1 x = MvPolynomial.eval (fun i => (v i).1 x) P := by
  change smoothRing.value x (MvPolynomial.aeval v P) = _
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  rfl

private theorem prod_apply' {ι : Type} (s : Finset ι) (F : ι → BaseRing g) (x : baseOpen g) :
    (∏ i ∈ s, F i).1 x = ∏ i ∈ s, (F i).1 x :=
  map_prod (smoothRing.value x) F s

private theorem isThetaSeries_of_mem_modularRingC {M : ℕ} (hM : 0 < M) {F : BaseRing g}
    (hF : F ∈ modularRingC g M) : IsThetaSeries ⊤ M F := by
  unfold modularRingC at hF
  induction hF using Algebra.adjoin_induction with
  | mem F hF => exact (isThetaSeries_of_mem_momentAlgebra hM (modularRing_le_momentAlgebra g M hF)).mono le_top
  | algebraMap r => exact isThetaSeries_algebraMap M (Subfield.mem_top r)
  | add F G _ _ hF hG => exact hF.add hG
  | mul F G _ _ hF hG => exact hF.mul hG

private theorem IsThetaSeries.apply_eq_of_shift {L : Subfield ℂ} {M : ℕ} (hM : M ≠ 0) {F : BaseRing g}
    (hF : IsThetaSeries L M F) {x y : baseOpen g} (h0 : y.1 none = x.1 none)
    (hs : ∀ p, ∃ n : ℤ, y.1 (some p) = x.1 (some p) + n * (M : ℂ) ^ 2) : F.1 y = F.1 x := by
  obtain ⟨ι, d, m, a, -, -, -, hF⟩ := hF
  choose n hn using hs
  have hM2 : (M : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hM)
  have ht : ∀ i, seriesTerm M (d i) (m i) y.1 = seriesTerm M (d i) (m i) x.1 := by
    intro i
    have hsum : ∑ p, (m i p : ℂ) * y.1 (some p) / (M : ℂ) ^ 2 =
        ∑ p, (m i p : ℂ) * x.1 (some p) / (M : ℂ) ^ 2 + ((∑ p, m i p * n p : ℤ) : ℂ) := by
      push_cast
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hn p]
      field_simp
    rw [seriesTerm, seriesTerm, h0, hsum, mul_add, exp_add,
      mul_comm (2 * (Real.pi : ℂ) * I) ((∑ p, m i p * n p : ℤ) : ℂ), exp_int_mul_two_pi_mul_I, mul_one]
  have h1 := (hF y).1
  simp only [ht] at h1
  exact h1.unique (hF x).1

private theorem ThetaSymmetry.exists_pullback_eq_of_mem {M : ℕ} (Γ : ThetaSymmetry g M) {F : BaseRing g}
    (hF : F ∈ modularRingC g M) : ∃ G ∈ modularRingC g M, Γ.pullback G = F := by
  unfold modularRingC at hF ⊢
  induction hF using Algebra.adjoin_induction with
  | mem F hF =>
    obtain ⟨S, hS, hSF⟩ := exists_finset_pullback_eq hF
    obtain ⟨G, hG, hGF⟩ := hSF Γ
    exact ⟨G, Algebra.subset_adjoin (hS G hG), hGF⟩
  | algebraMap r => exact ⟨algebraMap ℂ (BaseRing g) r, Subalgebra.algebraMap_mem _ r, Γ.pullback.commutes r⟩
  | add F G _ _ hF hG =>
    obtain ⟨F', hF', rfl⟩ := hF
    obtain ⟨G', hG', rfl⟩ := hG
    exact ⟨F' + G', add_mem hF' hG', map_add _ _ _⟩
  | mul F G _ _ hF hG =>
    obtain ⟨F', hF', rfl⟩ := hF
    obtain ⟨G', hG', rfl⟩ := hG
    exact ⟨F' * G', mul_mem hF' hG', map_mul _ _ _⟩

private theorem ThetaSymmetry.pullback_eq_of_typeKey_eq_of_mem {M : ℕ} (hM : 0 < M) {Γ Γ' : ThetaSymmetry g M}
    (h : Γ.typeKey = Γ'.typeKey) {F : BaseRing g} (hF : F ∈ modularRingC g M) :
    Γ.pullback F = Γ'.pullback F := by
  have hle : modularRingC g M ≤ Γ.pullback.equalizer Γ'.pullback :=
    Algebra.adjoin_le fun G hG => (AlgHom.mem_equalizer _ _ _).2 (Γ.pullback_eq_of_typeKey_eq hM h hG)
  exact (AlgHom.mem_equalizer _ _ _).1 (hle hF)

private theorem norm_levelRoot (M : ℕ) : ‖levelRoot M‖ = 1 := by
  have h : 2 * Real.pi * I / (8 * (M : ℂ) ^ 2) = ((2 * Real.pi / (8 * (M : ℝ) ^ 2) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [levelRoot, h, norm_exp_ofReal_mul_I]

private theorem norm_thetaNull_apply_eq {M : ℕ} (Γ : ThetaSymmetry g M) (x : baseOpen g) (a : Characteristic g M) :
    ‖(thetaNull M a).1 x‖ = ‖Γ.map x.1 none‖ * ‖thetaConstant M (Γ.act (baseMatrix x.1)) (Γ.perm a)‖ := by
  have h := congrArg (fun H : BaseRing g => H.1 x) (Γ.thetaNull_eq a)
  change (thetaNull M a).1 x = levelRoot M ^ Γ.exponent a * (thetaNull M (Γ.perm a)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩
    at h
  rw [h, thetaNull_apply, norm_mul, norm_mul, norm_pow, norm_levelRoot, one_pow, one_mul]
  change ‖Γ.map x.1 none‖ * ‖thetaConstant M (baseMatrix (Γ.map x.1)) (Γ.perm a)‖ = _
  rw [Γ.baseMatrix_map x]

private theorem map_im_baseMatrix_eq {x y : BaseIndex g → ℂ} (h : ∀ p, (y (some p)).im = (x (some p)).im) :
    (baseMatrix y).map Complex.im = (baseMatrix x).map Complex.im := by
  ext i j
  simp only [Matrix.map_apply, baseMatrix, siegelMatrix_apply]
  split_ifs <;> simp [h]

private theorem abs_im_le (v : BaseIndex g → ℂ) (p : SiegelIndex g) :
    |(v (some p)).im| ≤ |(baseMatrix v p.1.1 p.1.2).im| := by
  rw [baseMatrix, siegelMatrix_apply, dite_eq_left p.2]
  split_ifs with h
  · have hp : (⟨(p.1.2, p.1.1), h⟩ : SiegelIndex g) = p :=
      Subtype.ext (Prod.ext (le_antisymm h p.2) (le_antisymm h p.2).symm)
    rw [hp, Complex.add_im, ← two_mul, abs_mul, abs_two]
    linarith [abs_nonneg (v (some p)).im]
  · simp

private theorem abs_im_le_imTrace {c : ℝ} (hc : 0 < c) {v : BaseIndex g → ℂ} (hv : SiegelSet c (baseMatrix v))
    (p : SiegelIndex g) : |(v (some p)).im| ≤ imTrace (baseMatrix v) / c := by
  rw [le_div_iff₀ hc]
  calc |(v (some p)).im| * c ≤ |(baseMatrix v p.1.1 p.1.2).im| * c :=
        mul_le_mul_of_nonneg_right (abs_im_le v p) hc.le
    _ = c * |(baseMatrix v p.1.1 p.1.2).im| := mul_comm _ _
    _ ≤ (baseMatrix v p.1.1 p.1.1).im := hv.2.2.2 _ _
    _ ≤ imTrace (baseMatrix v) := Finset.single_le_sum (f := fun j => (baseMatrix v j j).im)
        (fun j _ => hc.le.trans (hv.2.2.1 j)) (Finset.mem_univ _)

private def siegelSetIm (c : ℝ) : Set (BaseIndex g → ℂ) :=
  {y | (∀ v : Fin g → ℝ, c * ∑ j, (baseMatrix y).map Complex.im j j * v j ^ 2 ≤
      v ⬝ᵥ (baseMatrix y).map Complex.im *ᵥ v) ∧ ∀ j, c ≤ (baseMatrix y).map Complex.im j j}

private theorem continuous_baseMatrix_apply (i j : Fin g) :
    Continuous fun y : BaseIndex g → ℂ => baseMatrix y i j := by
  simp only [baseMatrix, siegelMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

private theorem isClosed_siegelSetIm (c : ℝ) : IsClosed (siegelSetIm (g := g) c) := by
  simp only [siegelSetIm, Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_iInter fun v => isClosed_le ?_ ?_).inter
    (isClosed_iInter fun j => isClosed_le continuous_const ?_)
  · simp only [Matrix.map_apply]
    exact continuous_const.mul (continuous_finsetSum _ fun j _ =>
      (Complex.continuous_im.comp (continuous_baseMatrix_apply j j)).mul continuous_const)
  · have he : (fun y : BaseIndex g → ℂ => v ⬝ᵥ (baseMatrix y).map Complex.im *ᵥ v) =
        fun y => ∑ p, (y (some p)).im * (2 * (v p.1.1 * v p.1.2)) :=
      funext fun y => dotProduct_map_im_siegelMatrix_mulVec _ v
    rw [he]
    fun_prop
  · exact Complex.continuous_im.comp (continuous_baseMatrix_apply j j)

private theorem siegel_of_mem_siegelSetIm {c : ℝ} (hc : 0 < c) {y : BaseIndex g → ℂ} (hy : y ∈ siegelSetIm c) :
    Siegel (baseMatrix y) := by
  refine (siegel_siegelMatrix_iff _).2 fun v hv => ?_
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
  have hpos : 0 < ∑ i, v i ^ 2 := lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hj))) (Finset.single_le_sum
    (f := fun i => v i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j))
  have h1 : c * ∑ i, v i ^ 2 ≤ ∑ i, (baseMatrix y).map Complex.im i i * v i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hy.2 i) (sq_nonneg _)
  have h2 : 0 < v ⬝ᵥ (baseMatrix y).map Complex.im *ᵥ v :=
    (mul_pos hc (mul_pos hc hpos)).trans_le ((mul_le_mul_of_nonneg_left h1 hc.le).trans (hy.1 v))
  exact h2.trans_eq (dotProduct_map_im_siegelMatrix_mulVec _ v)

private def reduceReal (M : ℕ) (v : BaseIndex g → ℂ) : BaseIndex g → ℂ :=
  fun o => o.elim (v none) fun p => v (some p) - ((⌊(v (some p)).re / (M : ℝ) ^ 2⌋ * (M : ℝ) ^ 2 : ℝ) : ℂ)

private theorem reduceReal_im (M : ℕ) (v : BaseIndex g → ℂ) (p : SiegelIndex g) :
    (reduceReal M v (some p)).im = (v (some p)).im := by
  simp only [reduceReal, Option.elim_some, Complex.sub_im, Complex.ofReal_im, sub_zero]

private theorem reduceReal_shift (M : ℕ) (v : BaseIndex g → ℂ) (p : SiegelIndex g) :
    ∃ n : ℤ, reduceReal M v (some p) = v (some p) + n * (M : ℂ) ^ 2 :=
  ⟨-⌊(v (some p)).re / (M : ℝ) ^ 2⌋, by simp only [reduceReal, Option.elim_some]; push_cast; ring⟩

private theorem abs_re_reduceReal_le {M : ℕ} (hM : 0 < M) (v : BaseIndex g → ℂ) (p : SiegelIndex g) :
    |(reduceReal M v (some p)).re| ≤ (M : ℝ) ^ 2 := by
  have hP : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  have h1 := mul_le_mul_of_nonneg_right (Int.floor_le ((v (some p)).re / (M : ℝ) ^ 2)) hP.le
  have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((v (some p)).re / (M : ℝ) ^ 2)) hP
  have e : (v (some p)).re / (M : ℝ) ^ 2 * (M : ℝ) ^ 2 = (v (some p)).re := div_mul_cancel₀ _ hP.ne'
  have hre : (reduceReal M v (some p)).re =
      (v (some p)).re - ⌊(v (some p)).re / (M : ℝ) ^ 2⌋ * (M : ℝ) ^ 2 := by
    simp only [reduceReal, Option.elim_some, Complex.sub_re, Complex.ofReal_re]
  rw [hre, abs_le]
  constructor <;> nlinarith

private theorem reduceReal_mem (M : ℕ) {v : BaseIndex g → ℂ} (hv : v ∈ baseOpen g) :
    reduceReal M v ∈ baseOpen g := by
  have hv' : Siegel (baseMatrix v) := hv
  change Siegel (baseMatrix (reduceReal M v))
  exact ⟨isSymm_siegelMatrix _, by rw [map_im_baseMatrix_eq (reduceReal_im M v)]; exact hv'.2⟩

private theorem exists_eventually_le_norm {e : ℕ → ℕ → ℂ} {u : ℕ → ℂ} {E : ℕ → ℂ} {d : ℕ}
    (hrel : ∀ n, ∑ j ∈ Finset.range (d + 1), e n j * u n ^ j = 0)
    (he : ∀ j, Tendsto (fun n => e n j) atTop (𝓝 (E j))) (hE : E 0 ≠ 0) {R : ℝ}
    (hu : ∀ᶠ n in atTop, ‖u n‖ ≤ R) : ∃ L : ℝ, 0 < L ∧ ∀ᶠ n in atTop, L ≤ ‖u n‖ := by
  set R' := max R 0
  set K := ∑ j ∈ Finset.range d, (‖E (j + 1)‖ + 1) * R' ^ j + 1
  have hR' : 0 ≤ R' := le_max_right _ _
  have hK0 : 0 < K := by positivity
  have hE0 : 0 < ‖E 0‖ := norm_pos_iff.2 hE
  refine ⟨‖E 0‖ / 2 / K, by positivity, ?_⟩
  have hb : ∀ᶠ n in atTop, ∀ j ∈ Finset.range d, ‖e n (j + 1)‖ ≤ ‖E (j + 1)‖ + 1 :=
    (eventually_all_finset _).2 fun j _ =>
      ((he (j + 1)).norm.eventually_lt_const (lt_add_one _)).mono fun n h => h.le
  have h0 : ∀ᶠ n in atTop, ‖E 0‖ / 2 < ‖e n 0‖ := (he 0).norm.eventually_const_lt (by linarith)
  filter_upwards [hu, hb, h0] with n hun hbn h0n
  have hsplit := hrel n
  rw [Finset.sum_range_succ', pow_zero, mul_one] at hsplit
  have heq : e n 0 = -(u n * ∑ j ∈ Finset.range d, e n (j + 1) * u n ^ j) := by
    rw [Finset.mul_sum, eq_neg_iff_add_eq_zero, add_comm, ← hsplit]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have hsum : ‖∑ j ∈ Finset.range d, e n (j + 1) * u n ^ j‖ ≤ K := by
    calc _ ≤ ∑ j ∈ Finset.range d, ‖e n (j + 1)‖ * ‖u n‖ ^ j :=
          (norm_sum_le _ _).trans (le_of_eq (by simp only [norm_mul, norm_pow]))
      _ ≤ ∑ j ∈ Finset.range d, (‖E (j + 1)‖ + 1) * R' ^ j :=
          Finset.sum_le_sum fun j hj => mul_le_mul (hbn j hj)
            (pow_le_pow_left₀ (norm_nonneg _) (hun.trans (le_max_left _ _)) j) (by positivity) (by positivity)
      _ ≤ K := le_add_of_nonneg_right zero_le_one
  rw [div_le_iff₀ hK0]
  calc ‖E 0‖ / 2 ≤ ‖e n 0‖ := h0n.le
    _ = ‖u n‖ * ‖∑ j ∈ Finset.range d, e n (j + 1) * u n ^ j‖ := by rw [heq, norm_neg, norm_mul]
    _ ≤ ‖u n‖ * K := mul_le_mul_of_nonneg_left hsum (norm_nonneg _)


theorem ThetaNormalization.exists_proper_of_levelGood {M : ℕ} {c : ℝ} (hL : LevelGood g c M) :
    ∀ N : ThetaNormalization g M, ∃ δ₀ : MvPolynomial (BaseIndex g) ℂ, δ₀ ≠ 0 ∧
      ∀ w₀ : BaseIndex g → ℂ, MvPolynomial.eval w₀ δ₀ ≠ 0 → ∀ x : ℕ → baseOpen g,
        Filter.Tendsto (fun k i => (N.form i).1 (x k)) Filter.atTop (nhds w₀) →
        ∃ (x₀ : baseOpen g) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ F ∈ modularRingC g M,
          Filter.Tendsto (fun k => F.1 (x (φ k))) Filter.atTop (nhds (F.1 x₀)) := by
  have hc := hL.pos_c
  have hM0 := hL.pos
  have h4 := hL.four_dvd
  have hred : ReducesTo g M c := hL.reducesTo le_rfl
  have hdom := exists_le_norm_thetaConstant_of_analyticGood hM0 hL.analyticGood
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = 1 / 2 := ⟨_, rfl⟩
  have hc₀0 : 0 < c₀ := by rw [hc₀]; norm_num
  have halg := ThetaNormalization.isAlgebraic_of_mem_of_levelGood hL
  obtain ⟨Ct, c', hc', htr⟩ := exists_norm_transversalProduct_le g hc
  intro N
  obtain ⟨t₀, ht₀⟩ := nonempty_setOf_siegel (g := g)
  obtain ⟨σ₀, hσ₀, hσ₀0⟩ := exists_transversalProduct_ne_zero hM0 h4 ht₀
  obtain ⟨χ, hχ⟩ : ∃ χ : BaseRing g, χ = ∏ s, thetaNull M (σ₀ s) := ⟨_, rfl⟩
  have hχ0 : χ ≠ 0 := by
    obtain ⟨x₁, hx₁, hκ⟩ := exists_baseOpen ht₀ 1
    intro h0
    have h1 : χ.1 x₁ = transversalProduct M (siegelMatrix t₀) σ₀ := by
      rw [hχ, prod_apply', transversalProduct]
      refine Finset.prod_congr rfl fun s _ => ?_
      rw [thetaNull_apply, hκ, hx₁, one_mul]
    rw [h0] at h1
    exact hσ₀0 h1.symm
  have hχC : χ ∈ modularRingC g M :=
    hχ ▸ prod_mem fun s _ => Algebra.subset_adjoin (thetaNull_mem_modularRing M (σ₀ s))
  obtain ⟨q, hq0, hq⟩ := (halg N χ hχC).exists_nonzero_coeff_and_aeval_eq_zero
    (mem_nonZeroDivisors_of_ne_zero hχ0)
  have hP : ∀ j, ∃ P : MvPolynomial (BaseIndex g) ℂ, MvPolynomial.aeval N.form P = (q.coeff j : BaseRing g) := by
    intro j
    exact (AlgHom.mem_range _).1 ((Algebra.adjoin_range_eq_range_aeval ℂ N.form).le (q.coeff j).2)
  choose P hP using hP
  refine ⟨P 0, fun h0 => hq0 (Subtype.ext ?_), fun w₀ hw₀ x hx => ?_⟩
  · rw [← hP 0, h0, map_zero]
    rfl
  have hrel : ∀ n, ∑ j ∈ Finset.range (q.natDegree + 1),
      MvPolynomial.eval (fun i => (N.form i).1 (x n)) (P j) * χ.1 (x n) ^ j = 0 := by
    intro n
    have h1 : smoothRing.value (x n) (Polynomial.aeval χ q) = 0 := by rw [hq, map_zero]
    rw [Polynomial.aeval_eq_sum_range, map_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul, map_pow, ← hP j]
    change _ = (MvPolynomial.aeval N.form (P j)).1 (x n) * χ.1 (x n) ^ j
    rw [aeval_apply]
  have he : ∀ j, Tendsto (fun n => MvPolynomial.eval (fun i => (N.form i).1 (x n)) (P j)) atTop
      (𝓝 (MvPolynomial.eval w₀ (P j))) := fun j => ((MvPolynomial.continuous_eval (P j)).tendsto w₀).comp hx
  obtain ⟨Cθ, hCθ⟩ := N.exists_norm_thetaNull_le
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = max Cθ 0 * (‖w₀‖ + 1) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := hA ▸ mul_nonneg (le_max_right _ _) (by positivity)
  have hθ : ∀ᶠ n in atTop, ‖fun a => (thetaNull M a).1 (x n)‖ ≤ A :=
    (hx.norm.eventually_lt_const (lt_add_one _)).mono fun n hn => hA ▸
      (hCθ (x n)).trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hn.le (le_max_right _ _)))
  have hχle : ∀ y : baseOpen g,
      ‖χ.1 y‖ ≤ ‖fun a => (thetaNull M a).1 y‖ ^ Fintype.card (Characteristic g 2) := by
    intro y
    rw [hχ, prod_apply', norm_prod, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun s _ =>
      norm_le_pi_norm (fun a => (thetaNull M a).1 y) (σ₀ s)
  obtain ⟨L, hL, hLn⟩ := exists_eventually_le_norm (e := fun n j => MvPolynomial.eval (fun i => (N.form i).1 (x n)) (P j))
    (u := fun n => χ.1 (x n)) (E := fun j => MvPolynomial.eval w₀ (P j)) hrel he hw₀
    (hθ.mono fun n hn => (hχle (x n)).trans (pow_le_pow_left₀ (norm_nonneg _) hn _))
  choose Γs hΓs using fun n => hred _ (x n).2
  have hSn : ∀ n, SiegelSet c (baseMatrix ((Γs n).map (x n).1)) := fun n => by
    rw [(Γs n).baseMatrix_map (x n)]
    exact hΓs n
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (A / c₀) ^ Fintype.card (Characteristic g 2) * Ct := ⟨_, rfl⟩
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : ℝ, T₀ = -Real.log (L / K) / c' := ⟨_, rfl⟩
  have hgood : ∀ n, ‖fun a => (thetaNull M a).1 (x n)‖ ≤ A → L ≤ ‖χ.1 (x n)‖ →
      ‖(Γs n).map (x n).1 none‖ ≤ A / c₀ ∧ imTrace (baseMatrix ((Γs n).map (x n).1)) ≤ T₀ := by
    intro n hAn hLn
    obtain ⟨a, ha⟩ := hdom _ (hSn n)
    rw [← hc₀] at ha
    have hκ : ‖(Γs n).map (x n).1 none‖ ≤ A / c₀ := by
      rw [le_div_iff₀ hc₀0]
      have h1 := norm_thetaNull_apply_eq (Γs n) (x n) ((Γs n).perm.symm a)
      rw [Equiv.apply_symm_apply, ← (Γs n).baseMatrix_map (x n)] at h1
      calc ‖(Γs n).map (x n).1 none‖ * c₀ ≤
            ‖(Γs n).map (x n).1 none‖ * ‖thetaConstant M (baseMatrix ((Γs n).map (x n).1)) a‖ :=
            mul_le_mul_of_nonneg_left ha (norm_nonneg _)
        _ = ‖(thetaNull M ((Γs n).perm.symm a)).1 (x n)‖ := h1.symm
        _ ≤ ‖fun a => (thetaNull M a).1 (x n)‖ := norm_le_pi_norm (fun a => (thetaNull M a).1 (x n)) _
        _ ≤ A := hAn
    refine ⟨hκ, ?_⟩
    obtain ⟨σ', hσ'⟩ : ∃ σ' : Characteristic g 2 → Characteristic g M,
        σ' = fun s => (Γs n).perm (σ₀ ((Γs n).classPerm.symm s)) := ⟨_, rfl⟩
    have hσ'T : IsTransversal σ' := fun s => by
      have h1 := (Γs n).inQuarterClass _ _ (hσ₀ ((Γs n).classPerm.symm s))
      rw [Equiv.apply_symm_apply] at h1
      rw [hσ']
      exact h1
    have hχeq : ‖χ.1 (x n)‖ = ‖(Γs n).map (x n).1 none‖ ^ Fintype.card (Characteristic g 2) *
        ‖transversalProduct M (baseMatrix ((Γs n).map (x n).1)) σ'‖ := by
      rw [hχ, prod_apply', norm_prod, transversalProduct, norm_prod, (Γs n).baseMatrix_map (x n), hσ']
      simp only [norm_thetaNull_apply_eq (Γs n) (x n)]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      congr 1
      exact (Equiv.prod_comp (Γs n).classPerm.symm fun s =>
        ‖thetaConstant M ((Γs n).act (baseMatrix (x n).1)) ((Γs n).perm (σ₀ s))‖).symm
    have hLK : L ≤ K * Real.exp (-c' * imTrace (baseMatrix ((Γs n).map (x n).1))) := by
      calc L ≤ ‖χ.1 (x n)‖ := hLn
        _ = _ := hχeq
        _ ≤ (A / c₀) ^ Fintype.card (Characteristic g 2) *
              (Ct * Real.exp (-c' * imTrace (baseMatrix ((Γs n).map (x n).1)))) :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hκ _) (htr M hM0 h4 _ (hSn n) σ' hσ'T) (norm_nonneg _)
              (pow_nonneg (div_nonneg hA0 hc₀0.le) _)
        _ = _ := by rw [hK, mul_assoc]
    have hK0 : 0 < K := by
      by_contra hK0
      replace hK0 := not_lt.1 hK0
      nlinarith [Real.exp_pos (-c' * imTrace (baseMatrix ((Γs n).map (x n).1)))]
    have hlog : Real.log (L / K) ≤ -c' * imTrace (baseMatrix ((Γs n).map (x n).1)) := by
      rw [Real.log_le_iff_le_exp (div_pos hL hK0), div_le_iff₀ hK0, mul_comm]
      exact hLK
    rw [hT₀, le_div_iff₀ hc']
    calc imTrace (baseMatrix ((Γs n).map (x n).1)) * c' =
          -(-c' * imTrace (baseMatrix ((Γs n).map (x n).1))) := by ring
      _ ≤ -Real.log (L / K) := neg_le_neg hlog
  obtain ⟨y, hy⟩ : ∃ y : ℕ → BaseIndex g → ℂ, ∀ n, y n = reduceReal M ((Γs n).map (x n).1) :=
    ⟨_, fun _ => rfl⟩
  have hymem : ∀ n, y n ∈ baseOpen g := fun n => by
    rw [hy n]
    exact reduceReal_mem M ((Γs n).mapsTo (x n).2)
  obtain ⟨Rad, hRad⟩ : ∃ Rad : ℝ, Rad = A / c₀ + (M : ℝ) ^ 2 + |T₀| / c := ⟨_, rfl⟩
  have hAc : 0 ≤ A / c₀ := div_nonneg hA0 hc₀0.le
  have hTc : 0 ≤ |T₀| / c := div_nonneg (abs_nonneg _) hc.le
  have hyb : ∀ n, ‖fun a => (thetaNull M a).1 (x n)‖ ≤ A → L ≤ ‖χ.1 (x n)‖ →
      y n ∈ Metric.closedBall 0 Rad := by
    intro n hAn hLn
    obtain ⟨hκ, hT⟩ := hgood n hAn hLn
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by rw [hRad]; positivity)]
    intro o
    cases o with
    | none =>
      rw [hy n]
      calc ‖reduceReal M ((Γs n).map (x n).1) none‖ = ‖(Γs n).map (x n).1 none‖ := rfl
        _ ≤ A / c₀ := hκ
        _ ≤ Rad := by
          rw [hRad, add_assoc]
          exact le_add_of_nonneg_right (by positivity)
    | some p =>
      rw [hy n]
      calc ‖reduceReal M ((Γs n).map (x n).1) (some p)‖ ≤
            |(reduceReal M ((Γs n).map (x n).1) (some p)).re| +
              |(reduceReal M ((Γs n).map (x n).1) (some p)).im| := Complex.norm_le_abs_re_add_abs_im _
        _ ≤ (M : ℝ) ^ 2 + |T₀| / c := by
          refine add_le_add (abs_re_reduceReal_le hM0 _ p) ?_
          rw [reduceReal_im]
          exact (abs_im_le_imTrace hc (hSn n) p).trans
            (div_le_div_of_nonneg_right (hT.trans (le_abs_self _)) hc.le)
        _ ≤ Rad := by
          rw [hRad, add_assoc]
          exact le_add_of_nonneg_left hAc
  have : NeZero (8 * M ^ 2) := ⟨by positivity⟩
  obtain ⟨key, hkey⟩ := Finite.exists_infinite_fiber fun n => (Γs n).typeKey
  have hinf : {n | (Γs n).typeKey = key}.Infinite := Set.infinite_coe_iff.1 hkey
  obtain ⟨φ₁, hφ₁, hφ₁key⟩ := extraction_of_frequently_atTop (Nat.frequently_atTop_iff_infinite.2 hinf)
  have hsame : ∀ k, (Γs (φ₁ k)).typeKey = (Γs (φ₁ 0)).typeKey := fun k => (hφ₁key k).trans (hφ₁key 0).symm
  have hev : ∀ᶠ n in atTop, y n ∈ Metric.closedBall 0 Rad := (hθ.and hLn).mono fun n hn => hyb n hn.1 hn.2
  obtain ⟨y₀, -, ψ, hψ, hlim⟩ := tendsto_subseq_of_frequently_bounded (x := fun k => y (φ₁ k))
    Metric.isBounded_closedBall (hφ₁.tendsto_atTop.eventually hev).frequently
  have hyS : ∀ n, y n ∈ siegelSetIm c := by
    intro n
    have hS := hSn n
    have him : (baseMatrix (y n)).map Complex.im = (baseMatrix ((Γs n).map (x n).1)).map Complex.im :=
      map_im_baseMatrix_eq fun p => by rw [hy n, reduceReal_im]
    refine ⟨fun v => ?_, fun j => ?_⟩ <;> rw [him]
    · exact hS.2.1 v
    · exact hS.2.2.1 j
  have hy₀ : y₀ ∈ baseOpen g := siegel_of_mem_siegelSetIm hc
    ((isClosed_siegelSetIm c).mem_of_tendsto hlim (Eventually.of_forall fun k => hyS _))
  obtain ⟨x₀, hx₀, hmap⟩ := (Γs (φ₁ 0)).surjOn hy₀
  refine ⟨⟨x₀, hx₀⟩, φ₁ ∘ ψ, hφ₁.comp hψ, fun F hF => ?_⟩
  obtain ⟨F', hF'C, hF'⟩ := (Γs (φ₁ 0)).exists_pullback_eq_of_mem hF
  have hF'θ := isThetaSeries_of_mem_modularRingC hM0 hF'C
  have hval : ∀ k, F.1 (x ((φ₁ ∘ ψ) k)) = F'.1 ⟨y (φ₁ (ψ k)), hymem _⟩ := by
    intro k
    rw [← hF', ThetaSymmetry.pullback_eq_of_typeKey_eq_of_mem hM0 (hsame (ψ k)).symm hF'C]
    change F'.1 ⟨(Γs (φ₁ (ψ k))).map (x (φ₁ (ψ k))).1, (Γs (φ₁ (ψ k))).mapsTo (x (φ₁ (ψ k))).2⟩ = _
    refine (hF'θ.apply_eq_of_shift hM0.ne' ?_ fun p => ?_).symm
    · change y (φ₁ (ψ k)) none = _
      rw [hy]
      rfl
    · change ∃ n : ℤ, y (φ₁ (ψ k)) (some p) = _
      rw [hy]
      exact reduceReal_shift M _ p
  have hval₀ : F.1 ⟨x₀, hx₀⟩ = F'.1 ⟨y₀, hy₀⟩ := by
    rw [← hF']
    change F'.1 ⟨(Γs (φ₁ 0)).map x₀, (Γs (φ₁ 0)).mapsTo hx₀⟩ = _
    exact congrArg F'.1 (Subtype.ext hmap)
  rw [hval₀]
  refine (tendsto_congr hval).2 ?_
  exact ((smoothRing.continuous F').tendsto _).comp
    ((tendsto_subtype_rng (f := fun k => (⟨y (φ₁ (ψ k)), hymem _⟩ : baseOpen g)) (x := ⟨y₀, hy₀⟩)).2 hlim)


theorem ThetaNormalization.exists_proper (h : ExactReduction) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M →
    4 ∣ M → ∀ N : ThetaNormalization g M, ∃ δ₀ : MvPolynomial (BaseIndex g) ℂ, δ₀ ≠ 0 ∧
      ∀ w₀ : BaseIndex g → ℂ, MvPolynomial.eval w₀ δ₀ ≠ 0 → ∀ x : ℕ → baseOpen g,
        Filter.Tendsto (fun k i => (N.form i).1 (x k)) Filter.atTop (nhds w₀) →
        ∃ (x₀ : baseOpen g) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ F ∈ modularRingC g M,
          Filter.Tendsto (fun k => F.1 (x (φ k))) Filter.atTop (nhds (F.1 x₀)) := by
  obtain ⟨c, M₀, hM₀⟩ := exists_levelGood h g
  exact ⟨M₀, fun M hM hM0 h4 =>
    ThetaNormalization.exists_proper_of_levelGood (hM₀ M hM hM0 h4)⟩

end AbcNumberFields.ThetaHeights
