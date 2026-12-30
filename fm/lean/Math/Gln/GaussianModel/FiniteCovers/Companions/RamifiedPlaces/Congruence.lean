import Gln.GaussianModel.FiniteCovers.Companions.RamifiedPlaces.PolynomialJets
import Gln.GaussianModel.Foundations.SlidingFunctions.Values.Crossing.Congruence

namespace FiniteCoverTheory.FrobeniusIntegralMatrices.Ramified
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions GaussianFoundations.SlidingFunctions.Cells GaussianFoundations.SlidingFunctions.Cells.Crossing Filter MeasureTheory Set Real
open GaussianFoundations.Motives.Marks (MeanLE)

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {A : Cells.Stage D Z} {p : Nat.Primes} {v : L.Place}
  {Δ : Finset Z} {σ : Z} {h c ξ d : ℝ} {n N : ℕ}

theorem Branches.excess_le_of_ramified (b : Branches D A.C.K p v σ c) (o : LiesOver D p v) (pc : 0 < c) (zero : Z.pos σ = 0) (ph : 0 < h) (l : h ≤ A.R) (X z τ) :
    letI a := D.thick (h / 4 * c) (Z.pos z - A.t) (p, v)
    exc (redAt v a (A.Y z τ)) (redAt v a (A.Y (z * σ) τ)) ≤
      2 * (surplus A h z X (A.Y z τ) + surplus A h (z * σ) X (A.Y (z * σ) τ) + (rk (A.Y z τ) - filled A h X v a z)) := by
  have k : ReductionLE v (D.thick (h / 4 * c) (Z.pos z - A.t) (p, v)) (A.K h z) (A.K' (3 / 4 * h) (z * σ)) := by
    refine (b _ _ _ (A.isOpen_outer ph.le z) (A.isOpen_inner (by positivity) _) (A.fits l z) (A.fits' (by linarith) _) (h / 4 * exp (Z.pos z - A.t))
      (by positivity) fun x i => ?_).mono (le_of_eq (by unfold PrimeDivisors.thick; ring))
    simp only [Flow.shift, Pi.smul_apply, smul_eq_mul, mul_inv_rev, mul_assoc x] at i ⊢
    have one := A.outer_eq (pos_of_mul_pos_right i (by positivity))
    have := (A.pos_mem (one ▸ one_pos)).1
    grw [A.inner_le, one, Flow.exp, show Z.pos z - A.t ≤ Z.pos x by simp [zero] at this; linarith, mul_div_cancel_right₀ _ (exp_ne_zero _)]; linarith
  replace k := k.le o.regular (Marks.thick_pos (ω := (p, v)) o (by positivity) _)
  generalize D.thick _ _ (p, v) = a, z * σ = z' at k ⊢
  have e := (excess_redAt_le v a ..).trans ((excess_mono₃ le_rfl (sup_le_sup_left (A.K_le_K' (u := 3 / 4 * h) (by positivity) (by linarith) l z') _)).trans
    (exc_sup_eq_mul_surplus (X := X) ph l (A.on_Y z' τ)).le)
  have rN := A.rk_K' (h := 3 / 4 * h) (by positivity) (by linarith) z'; have oN := A.on_K' (3 / 4 * h) z'
  generalize A.K' _ z' = N at k e rN oN
  rw [redAt_sup_indep ⟨_, A.on_Y .., oN⟩] at e
  have lies (z) := on_redAt (v := v) (a := a) (A.on_Y z τ)
  have pμ := mul_pos ph A.μ_pos
  have one : exc (redAt v a (A.Y z τ)) (redAt _ _ X ⊔ redAt _ _ (A.K h z)) ≤
      h * A.μ * (surplus A h z X (A.Y z τ) + (rk (A.Y z τ) - filled A h X v a z)) := by
    grw [filled_eq ph l, surplus, share, exc, exc, exc, sup_left_comm, ← sup_assoc, (redAt _ _).sup_le X (A.Y z τ), (redAt _ _).sup_le (X ⊔ _)]
    simp only [Spec.rk_eq, A.rk_K ph.le l, sub_sub_cancel]; have := A.μ_pos; field_simp; linarith
  have t := excess_triangle₄ (redAt v a (A.Y z τ)) (redAt _ _ X ⊔ redAt _ _ (A.K h z)) (redAt _ _ (A.Y z' τ) ⊔ redAt _ _ N)
  grw [one, excess_sup_le₂, e, excess_eq_zero₂.2 (le_sup_of_le_right k), exc, ← sup_assoc, A.rk_sup_red ((On _).sup (lies z) (lies z')) oN, A.rk_sup_red (lies z') oN, rN] at t
  have two := mul_le_mul_of_nonneg_right (show A.μ ≤ 3 / 2 * A.μ' by nlinarith only [A.μ_le, A.small, A.μ'_pos])
    (exc_nonneg (redAt v a (A.Y z τ)) (redAt v a (A.Y z' τ)))
  unfold exc at two ⊢
  exact le_of_mul_le_mul_left (by linear_combination 2 * t + h * two) pμ

theorem sum_onBand_le {B : Set Z} {V : ℝ} (m : MeasurableSet B) (p : 0 ≤ V) (l : volume B ≤ .ofReal V) (ξ N) :
    ∑ k ∈ .range N, (onBand Z (ξ + (k : ℕ))).real B ≤ V := by
  have f := ne_top_of_le_ne_top ENNReal.ofReal_ne_top l
  simp only [measureReal_restrict_apply m]
  rw [← measureReal_biUnion_finset (fun i _ j _ n => disjoint_left.2 fun z a b => n ?_) (fun _ _ => m.inter (band_measurableSet ..))
    fun _ _ => measure_ne_top_of_subset inter_subset_left f]
  · exact (measureReal_mono (by simp) f).trans (ENNReal.toReal_le_of_le_ofReal p l)
  · have : (i : ℝ) < j + 1 ∧ (j : ℝ) < i + 1 := by constructor <;> linarith [a.2.1, a.2.2, b.2.1, b.2.2]
    norm_cast at this; lia

theorem Branches.congruent (b : Branches D A.C.K p v σ c) (apart : Parted A.C.K p v Δ) (o : LiesOver D p v) (pc : 0 < c) (zero : Z.pos σ = 0)
    (G : Crossing.Grid A n) (m : h ∈ Icc A.R⁻¹ (A.R / 2)) (f : A.R ^ 7 ≤ exp ξ) (wide : 18 * A.b * n ≤ A.w) (long : N + 1 ≤ log p)
    (H : ∀ ξ' ≥ ξ, ∃ᶠ P in atTop, defect D A.Y A.C.frob (Integers.window D 1 P) h A.t ξ' ≤ d) :
    ∑ k ∈ .range N, ∫ z in unitBand Z (ξ + (k : ℕ)), flagDist v (D.thick (h / 4 * c) (Z.pos z - A.t) (p, v)) (A.Y z) (A.Y (z * σ)) ≤
      N * (16 / 3 * d + 104 * (A.b / n)) + 24 * A.b * n * Δ.card * A.w / h := by
  have pn := G.pos; have := A.b_pos; have pε := A.ε_pos; have ph := (inv_pos.2 A.R_pos).trans_le m.1
  have l : h ≤ A.R := by linarith [m.2]
  have small : A.ε ≤ (3 * n : ℝ)⁻¹ := by grw [G.small]; field_simp; linarith [G.big]
  choose B sub meas vol using fun i => exists_measurable_superset volume
    {z | Z.pos z ∈ Icc ξ (ξ + log p - 1) ∧ share (Places.val v (A.K h z)) (Places.val v (G.X i)) < G.r i - 3 * (3 * n : ℝ)⁻¹}
  replace vol (i) := sum_onBand_le (meas i) (by positivity) ((vol i).trans_le (apart.fills (G.level i) ph l small (by field_simp; linarith) ξ)) ξ N
  suffices ∀ k ∈ Finset.range N, ∫ z in unitBand Z (ξ + (k : ℕ)), flagDist v (D.thick (h / 4 * c) (Z.pos z - A.t) (p, v)) (A.Y z) (A.Y (z * σ)) ≤
      16 / 3 * d + 104 * (A.b / n) + 8 * (A.b / n) * ∑ i ∈ .range n, (onBand Z (ξ + k)).real (B i) by
    grw [Finset.sum_le_sum this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm, Finset.sum_le_sum fun i _ => vol i]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; apply le_of_eq; field_simp; ring
  intro k lt
  have up : (k + 1 : ℝ) ≤ N := mod_cast Finset.mem_range.1 lt
  have j : ξ ≤ ξ + k := by simp
  have mean := G.mean_surplus (fun i => (G.level i).toLow) m (by linarith [m.1, A.le_pow 7, exp_le_exp.2 j]) (H _ j)
  have move := preserving_mul σ (ξ + k); rw [zero, add_zero] at move
  have rest (i) : MeanLE (onBand Z (ξ + k)) (2 / n + (onBand Z (ξ + k)).real (B i)) fun z =>
      rk (A.Y z (G.τ i)) - filled A h (G.X i) v (D.thick (h / 4 * c) (Z.pos z - A.t) (p, v)) z := by
    obtain ⟨S, s, u, e⟩ := ((G.level i).rk_eq (f.trans (exp_le_exp.2 j))).exists_set
    refine (((MeanLE.const _ (4 * (3 * n : ℝ)⁻¹)).add (.of ((integrable_const 1).indicator s))).add (.of ((integrable_const 1).indicator (meas i)))).mono ?_
      (ae_restrict_of_forall_mem (band_measurableSet ..) fun z mem => ?_)
    · grw [integral_indicator_const _ s, integral_indicator_const _ (meas i), smul_eq_mul, smul_eq_mul, u, probReal_univ, small]
      field_simp; linarith [G.big]
    have low : share (Places.val v (A.K h z)) (Places.val v (G.X i)) ≤ filled A h (G.X i) v (D.thick (h / 4 * c) (Z.pos z - A.t) (p, v)) z := by
      simp only [filled, share, exc, Spec.rk_eq]
      exact div_le_div_of_nonneg_right (sub_le_sub_right (o.regular.rk_val_sup_le (Marks.thick_pos (ω := (p, v)) o (by positivity) _) ..) _)
        (sub_nonneg.2 (rk_le_one _))
    have := (share_nonneg ..).trans low; have := rk_le_one (A.Y z (G.τ i))
    by_cases x : z ∈ S <;> by_cases y : z ∈ B i <;> simp only [indicator, x, y, reduceIte] <;> try linarith
    linarith [le_of_abs_le (e z x), not_lt.1 fun t => y (sub i ⟨⟨j.trans mem.1, by linarith [mem.2]⟩, t⟩)]
  refine MeanLE.integral_le (((((mean.add (meanLE_comp mean move)).add ((MeanLE.sum (.range n) rest).mul (c := A.b / n) (by positivity))).add
    (.const _ (A.b / n))).mul (c := 8) (by simp)).mono ?_ (.of_forall fun z => ?_)) (BddReal.integrable (by fun_prop))
  · rw [probReal_univ, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ pn.ne']; linarith
  have e := (abs_le.1 (G.flagDist_near o.regular (Marks.thick_pos (ω := (p, v)) (h := h / 4 * c) o (by positivity) (Z.pos z - A.t)) z (z * σ))).2
  grw [Finset.sum_le_sum fun i _ => b.excess_le_of_ramified o pc zero ph l (G.X i) z (G.τ i), ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib] at e
  linarith

end FiniteCoverTheory.FrobeniusIntegralMatrices.Ramified
