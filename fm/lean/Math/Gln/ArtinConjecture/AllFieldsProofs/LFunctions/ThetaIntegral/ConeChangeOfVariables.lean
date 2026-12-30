import Mathlib
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.ThetaDirichletSeries

def ker (a : ℂ) (r : ℝ) : ℝ → ℂ := (Set.Ioi 0).indicator fun t => (t : ℂ) ^ (a - 1) * Complex.exp (-(r * t))

theorem ker_norm (a : ℂ) (r t : ℝ) :
    ‖ker a r t‖ = (Set.Ioi 0).indicator (fun t => t ^ (a.re - 1) * Real.exp (-(r * t))) t := by
  rw [ker, Set.indicator_apply, Set.indicator_apply]
  split_ifs with h
  · rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos h, Complex.norm_exp]; simp
  · simp

theorem ker_int {a : ℂ} {r : ℝ} (ha : 0 < a.re) (hr : 0 < r) : Integrable (ker a r) := by
  have hm : Measurable (ker a r) := Measurable.indicator (by fun_prop) measurableSet_Ioi
  refine (integrable_norm_iff hm.aestronglyMeasurable).1 ?_
  rw [funext (ker_norm a r), integrable_indicator_iff measurableSet_Ioi]
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := a.re - 1) (b := r) (by linarith) one_pos hr
  simpa [neg_mul] using this

theorem ker_integral {a : ℂ} {r : ℝ} (ha : 0 < a.re) (hr : 0 < r) :
    ∫ t, ker a r t = (1 / r : ℂ) ^ a * Complex.Gamma a := by
  rw [ker, integral_indicator measurableSet_Ioi, ← Complex.integral_cpow_mul_exp_neg_mul_Ioi ha hr]

theorem ker_scale (a : ℂ) (r : ℝ) {b : ℝ} (hb : 0 < b) (t : ℝ) :
    ker a r (b * t) = (b : ℂ) ^ (a - 1) * ker a (r * b) t := by
  rw [ker, ker, Set.indicator_apply, Set.indicator_apply]
  simp only [Set.mem_Ioi, mul_pos_iff_of_pos_left hb]
  split_ifs with h
  · rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hb.le h.le]; push_cast; rw [mul_assoc, mul_assoc (r : ℂ)]
  · simp

variable {J : Type} [Fintype J]

def term (s : ℂ) (k : J → ℤ) (x h : J → ℝ) : ℂ := ∏ j, (x j : ℂ) ^ k j * ker (s + k j) (x j) (h j)

theorem term_int {s : ℂ} {k : J → ℤ} {x : J → ℝ} (hs : ∀ j, 0 < (s + k j).re) (hx : ∀ j, 0 < x j) :
    Integrable (term s k x) :=
  Integrable.fintype_prod (f := fun j t => (x j : ℂ) ^ k j * ker (s + k j) (x j) t) fun j =>
    (ker_int (hs j) (hx j)).const_mul _

theorem term_integral {s : ℂ} {k : J → ℤ} {x : J → ℝ} (hs : ∀ j, 0 < (s + k j).re) (hx : ∀ j, 0 < x j) :
    ∫ h, term s k x h = (∏ j, Complex.Gamma (s + k j)) * ∏ j, (x j : ℂ) ^ (-s) := by
  refine (integral_fintype_prod_volume_eq_prod (fun j t => (x j : ℂ) ^ k j * ker (s + k j) (x j) t)).trans ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have ne : (x j : ℂ) ≠ 0 := by exact_mod_cast (hx j).ne'
  rw [integral_const_mul, ker_integral (hs j) (hx j), one_div, Complex.inv_cpow _ _ (by
    rw [Complex.arg_ofReal_of_nonneg (hx j).le]; exact Real.pi_pos.ne), ← Complex.cpow_neg, ← mul_assoc,
    ← Complex.cpow_intCast, ← Complex.cpow_add _ _ ne]
  ring_nf

theorem term_scale {s : ℂ} {k : J → ℤ} {x b : J → ℝ} (hb : ∀ j, 0 < b j) (h1 : ∏ j, b j = 1) (h : J → ℝ) :
    term s k (b * x) h = term s k x (b * h) := by
  have e : ∀ T : Finset J, ∏ j ∈ T, (b j : ℂ) ^ (s - 1) = ((∏ j ∈ T, b j : ℝ) : ℂ) ^ (s - 1) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg (hb a).le (Finset.prod_nonneg fun j _ => (hb j).le)]
  have : ∀ j, (x j : ℂ) ^ k j * ker (s + k j) (x j) (b j * h j) =
      (b j : ℂ) ^ (s - 1) * (((b j * x j : ℝ) : ℂ) ^ k j * ker (s + k j) (b j * x j) (h j)) := by
    intro j
    have ne : (b j : ℂ) ≠ 0 := by exact_mod_cast (hb j).ne'
    rw [ker_scale _ _ (hb j), show s + (k j : ℂ) - 1 = (s - 1) + k j by ring, Complex.cpow_add _ _ ne,
      Complex.cpow_intCast, Complex.ofReal_mul, mul_zpow, mul_comm (x j) (b j)]
    ring
  simp only [term, Pi.mul_apply, this, Finset.prod_mul_distrib, e, h1, Complex.ofReal_one, Complex.one_cpow, one_mul]

def wedge (R : ℝ) : Set (J → ℝ) := {h | ∀ j j', h j ≤ R * h j'}

theorem wedge_bound {s : ℂ} {k : J → ℤ} {x : J → ℝ} (hs : ∀ j, 0 < (s + k j).re) (hx : ∀ j, 0 < x j)
    {R : ℝ} (hR : 0 < R) (j0 : J) :
    ∫ h, ‖(wedge R).indicator (term s k x) h‖ ≤
      (∏ j, (1 / (1 / (R * Fintype.card J))) ^ (s.re + k j) * Real.Gamma (s.re + k j)) *
        ∏ j, x j ^ k j * x j0 ^ (-(s.re + k j)) := by
  have : Nonempty J := ⟨j0⟩
  have cd : (0 : ℝ) < 1 / (R * Fintype.card J) := one_div_pos.2 (mul_pos hR (by exact_mod_cast Fintype.card_pos))
  set c := x j0 * (1 / (R * Fintype.card J)) with hc
  have c0 : 0 < c := mul_pos (hx j0) cd
  have hs' : ∀ j, 0 < s.re + k j := fun j => by simpa using hs j
  let b : (J → ℝ) → ℝ := fun h => ∏ j, x j ^ k j * ‖ker (s + k j) c (h j)‖
  have bi : Integrable b := Integrable.fintype_prod (f := fun j t => x j ^ k j * ‖ker (s + k j) c t‖)
    fun j => (ker_int (hs j) c0).norm.const_mul _
  have le : ∀ h, ‖(wedge R).indicator (term s k x) h‖ ≤ b h := by
    intro h
    have nn : 0 ≤ b h := Finset.prod_nonneg fun j _ => mul_nonneg (zpow_nonneg (hx j).le _) (norm_nonneg _)
    by_cases hw : h ∈ wedge R
    · rw [Set.indicator_of_mem hw]
      by_cases hp : ∀ j, 0 < h j
      · have e : ∀ r : J → ℝ, ∏ j, x j ^ k j * ‖ker (s + k j) (r j) (h j)‖ =
            (∏ j, x j ^ k j * h j ^ (s.re + k j - 1)) * Real.exp (-∑ j, r j * h j) := by
          intro r
          rw [← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [ker_norm, Set.indicator_of_mem (Set.mem_Ioi.2 (hp j))]; simp [mul_assoc]
        have nt : ‖term s k x h‖ = ∏ j, x j ^ k j * ‖ker (s + k j) (x j) (h j)‖ := by
          rw [term, norm_prod]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [norm_mul, norm_zpow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hx j)]
        show ‖term s k x h‖ ≤ ∏ j, x j ^ k j * ‖ker (s + k j) ((fun _ => c) j) (h j)‖
        rw [nt, e, e]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_))
          (Finset.prod_nonneg fun j _ => mul_nonneg (zpow_nonneg (hx j).le _) (Real.rpow_nonneg (hp j).le _))
        calc ∑ j, c * h j ≤ ∑ j : J, c * (R * h j0) := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hw j j0) c0.le
          _ = x j0 * h j0 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]; field_simp
          _ ≤ ∑ j, x j * h j := Finset.single_le_sum (f := fun j => x j * h j) (fun j _ => (mul_pos (hx j) (hp j)).le) (Finset.mem_univ _)
      · push Not at hp
        obtain ⟨j, hj⟩ := hp
        rw [term, Finset.prod_eq_zero (Finset.mem_univ j) (by simp [ker, not_lt.2 hj]), norm_zero]
        exact nn
    · rw [Set.indicator_of_notMem hw, norm_zero]; exact nn
  refine (integral_mono_of_nonneg (ae_of_all _ fun h => norm_nonneg _) bi (ae_of_all _ le)).trans (le_of_eq ?_)
  show ∫ h : J → ℝ, ∏ j, (fun j t => x j ^ k j * ‖ker (s + k j) c t‖) j (h j) = _
  refine (integral_fintype_prod_volume_eq_prod (fun j t => x j ^ k j * ‖ker (s + k j) c t‖)).trans ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [integral_const_mul, funext (ker_norm _ _), integral_indicator measurableSet_Ioi]
  simp only [Complex.add_re, Complex.intCast_re]
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (hs' j) c0, one_div c, hc, mul_inv, Real.mul_rpow (inv_nonneg.2 (hx j0).le) (inv_nonneg.2 cd.le),
    Real.rpow_neg (hx j0).le, Real.inv_rpow (hx j0).le, one_div (1 / (R * (Fintype.card J : ℝ)))]
  ring

theorem pos_meas : MeasurableSet {t : J → ℝ | ∀ i, 0 < t i} := by
  rw [Set.ext fun t => (by simp : t ∈ {t : J → ℝ | ∀ i, 0 < t i} ↔ t ∈ ⋂ i, (fun t : J → ℝ => t i) ⁻¹' Set.Ioi 0)]
  exact MeasurableSet.iInter fun i => measurable_pi_apply i measurableSet_Ioi

def cone (V : Matrix J J ℝ) : Set (J → ℝ) := {h | ∃ t : J → ℝ, (∀ i, 0 < t i) ∧ h = ∑ i, t i • V i}

theorem cone_wedge [Nonempty J] {V : Matrix J J ℝ} (hV : ∀ i j, 0 < V i j) :
    ∃ R > 0, cone V ⊆ wedge R := by
  refine ⟨∑ i, ∑ j, ∑ j', V i j / V i j', Finset.sum_pos (fun i _ => Finset.sum_pos (fun j _ => Finset.sum_pos
    (fun j' _ => div_pos (hV i j) (hV i j')) Finset.univ_nonempty) Finset.univ_nonempty) Finset.univ_nonempty, ?_⟩
  rintro h ⟨t, ht, rfl⟩ j j'
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (ht i).le
  rw [← div_le_iff₀ (hV i j')]
  have p : ∀ a b c, (0 : ℝ) ≤ V a b / V a c := fun a b c => (div_pos (hV a b) (hV a c)).le
  exact ((Finset.single_le_sum (f := fun c => V i j / V i c) (fun c _ => p _ _ _) (Finset.mem_univ j')).trans
    (Finset.single_le_sum (f := fun b => ∑ c, V i b / V i c) (fun b _ => Finset.sum_nonneg fun c _ => p _ _ _) (Finset.mem_univ j))).trans
    (Finset.single_le_sum (f := fun a => ∑ b, ∑ c, V a b / V a c) (fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => p _ _ _) (Finset.mem_univ i))

theorem cone_meas {V : Matrix J J ℝ} (h : V.det ≠ 0) : MeasurableSet (cone V) := by
  have inj : Function.Injective (Vᵀ.toLin') := fun a b e => by
    have : IsUnit Vᵀ := by rw [Matrix.isUnit_iff_isUnit_det, det_transpose]; exact isUnit_iff_ne_zero.2 h
    exact Matrix.mulVec_injective_iff_isUnit.2 this (by simpa [toLin'_apply] using e)
  have e : cone V = Vᵀ.toLin' '' {t | ∀ i, 0 < t i} := by
    ext h
    simp only [cone, Set.mem_setOf_eq, Set.mem_image, toLin'_apply, mulVec_eq_sum, op_smul_eq_smul, transpose_transpose,
      eq_comm (a := h)]
  rw [e]
  exact (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 inj)).measurableEmbedding.measurableSet_image.2
    pos_meas

theorem cone_change (V : Matrix J J ℝ) (g : (J → ℝ) → ℂ) :
    ∫ t in {t : J → ℝ | ∀ i, 0 < t i}, (V.det : ℂ) * g (∑ i, t i • V i) =
      ((SignType.sign V.det : ℤ) : ℂ) * ∫ h, (cone V).indicator g h := by
  by_cases hd : V.det = 0
  · simp [hd]
  have mp : MeasurableSet {t : J → ℝ | ∀ i, 0 < t i} :=
    pos_meas
  let L : (J → ℝ) →L[ℝ] (J → ℝ) := LinearMap.toContinuousLinearMap Vᵀ.toLin'
  have Le : ∀ t, L t = ∑ i, t i • V i := fun t => by simp [L, toLin'_apply, mulVec_eq_sum]
  have inj : Function.Injective L := fun a b e => by
    have : IsUnit Vᵀ := by rw [Matrix.isUnit_iff_isUnit_det, det_transpose]; exact isUnit_iff_ne_zero.2 hd
    exact Matrix.mulVec_injective_iff_isUnit.2 this (by simpa [L, toLin'_apply] using e)
  have im : cone V = L '' {t | ∀ i, 0 < t i} := by
    ext h; simp only [cone, Set.mem_setOf_eq, Set.mem_image, Le, eq_comm (a := h)]
  have dL : L.det = V.det := by
    show LinearMap.det Vᵀ.toLin' = _
    rw [LinearMap.det_toLin', det_transpose]
  rw [integral_indicator (cone_meas hd), im,
    integral_image_eq_integral_abs_det_fderiv_smul volume mp (fun t _ => L.hasFDerivAt.hasFDerivWithinAt) inj.injOn,
    dL, ← integral_const_mul]
  refine setIntegral_congr_fun mp fun t _ => ?_
  simp only [Le, Complex.real_smul, ← mul_assoc]
  congr 1
  rcases lt_or_gt_of_ne hd with h | h
  · simp [abs_of_neg h, sign_neg h]
  · simp [abs_of_pos h, sign_pos h]

end ArtinAllFieldsLemmas.ThetaDirichletSeries
