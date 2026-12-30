import Gln.GaussianModel.AllRanks.ThetaLift.ConstantTermZetaIntegrals
import Gln.GaussianModel.AllRanks.ThetaLift.WhittakerSupport

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Edge
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology
open MeasureTheory hiding integral
open RamanujanBound.Cusp.Bounded (Grows spread)
open Module (finrank)
open scoped ENNReal Classical
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {f : GA n E → ℂ} {Φ : Mat (n + 1) n E → ℂ}

theorem IsRapid.hasSum_mode (r : IsRapid Φ) (reg : ∀ v X, X.det = 0 → Φ (stack 0 v X) = 0) (ξ : Fin n → E) (h : GA n E) :
    HasSum (fun γ => power (-1) (global γ * h) * transform (fun v => Φ (stack 0 v (global γ * h).1)) ((global γ * h)⁻¹.1 *ᵥ rat ξ))
      (∫ x, theta Φ (unipotent 1 x) h * psi (rat ξ ⬝ᵥ (x 0 ∘ Fin.succ)) ∂box (n + 1) E) := by
  obtain ⟨b, s, l⟩ := r.dominated_box 1 h
  have a := hasSum_integral_of_le (μ := box (n + 1) E) (fun t => (r.measurable_box 1 (rationalMatrix t * h.1)).fun_mul
    (g := fun x : Box (n + 1) E => (psi (rat ξ ⬝ᵥ (x 0 ∘ Fin.succ)) : ℂ)) (Continuous.measurable (by fun_prop))) s
    (by simpa only [norm_mul, Circle.norm_coe, mul_one] using l)
  rw [← injective_stack.hasSum_iff] at a
  · simpa only [← r.tsum_row, theta, Function.comp_apply, rationalMatrix_mul₃, rationalMatrix_val, ← Units.val_mul, Matrix.mul_assoc, tsum_mul_right] using
      a.prod_fiberwise fun γ => (a.summable.prod_factor γ).hasSum
  intro t o
  obtain ⟨v, X, rfl⟩ := exists_stack 0 t
  have z : X.det = 0 := by_contra fun z => by
    obtain ⟨γ, rfl⟩ := isUnit_iff_det.2 z
    obtain ⟨y, rfl⟩ := vecMul_surjective_iff_isUnit.2 γ.isUnit v
    exact o ⟨(γ, y), by simp [stack_mul]⟩
  have : (rationalMatrix X * h.1).det = 0 := by rw [det_mul, show (rationalMatrix X).det = _ from ((algebraMap E (Adele E)).map_det X).symm, z, map_zero, zero_mul]
  simp only [rationalMatrix_stack, stack_mul, unipotent_one, reg _ _ this, zero_mul, integral_zero]

variable (n E) in
theorem exists_embedding : ∃ e : GA n E → GA (n + 1) E, Continuous e ∧ ∀ u v (X : Mat n n E), (e u)⁻¹.1 * stack 0 v X = stack 0 v (u⁻¹.1 * X) := by
  let e : Mat n n E →* Mat (n + 1) (n + 1) E :=
    { toFun X := of (vecCons (vecCons 1 0) fun i => vecCons 0 (X i))
      map_one' := Matrix.ext fun i j => by cases i using Fin.cases <;> cases j using Fin.cases <;> simp [one_apply, eq_comm]
      map_mul' X Y := Matrix.ext fun i j => by rw [Matrix.mul_apply]; cases i using Fin.cases <;> cases j using Fin.cases <;> simp [Fin.sum_univ_succ, Matrix.mul_apply] }
  refine ⟨Units.map e, Continuous.units_map _ (continuous_const.matrixVecCons (continuous_pi fun i => continuous_const.matrixVecCons (continuous_apply i))), fun u v X => ?_⟩
  rw [Units.coe_map_inv]; simp only [eq_stack, funext_iff, Matrix.mul_apply]; simp [e, Fin.sum_univ_succ]

variable [NeZero n]

theorem IsSmall.whittaker_of_lift (c : IsSmall f) (b : IsBalanced Φ) {s} (z : ∀ g, lift f Φ s g = 0) {J : GA n E → ℝ} (cont : Continuous J) (pos : ∀ x, 0 ≤ J x)
    {χ : Box (n + 1) E → Circle} (d : Continuous χ) {e : (Above n → Adele E) → GA (n + 1) E} (k : Continuous e)
    (sum : ∀ y h, HasSum (fun γ => (J ((upper y)⁻¹ * (global γ * h)) : ℂ)) (∫ x, theta Φ (unipotent 1 x * e y) h * χ x ∂box _ E)) :
    Integrable (fun x => power s x * whittaker 1 f x * J x) .haar ∧ ∫ x, power s x * whittaker 1 f x * J x ∂.haar = 0 := by
  have p := c.1.power s
  have m : Measurable fun x => (J x : ℂ) := Complex.measurable_ofReal.comp cont.measurable
  have norm (y h) := tsum_enorm_eq (fun _ => pos _) (sum y h)
  let K (y : Above n → Adele E) (x : GA n E) := power s (upper y * x) * f (upper y * x) * J x * adeleClassCharacter (1 : E) (-simple y)
  have null (y) : ∫ x, K y x ∂.haar = 0 := by
    have a := c.pairs_lift b s 1 (e y) d
    have u := (Pairs.unfold p (m.fun_comp (measurable_const_mul (upper y)⁻¹)) (by simpa only [norm, ← enorm_mul] using hasFiniteIntegral_iff_enorm.1 a.1.2)).eq
    simp only [(sum y _).tsum_eq, a.eq, z, zero_mul, integral_zero] at u
    rw [← integral_mul_left_eq_self _ (upper y)] at u
    simp only [inv_mul_cancel_left] at u
    simp only [K, integral_mul_const, ← u, zero_mul]
  have meas : Measurable (Function.uncurry K) := ((p.1.comp ((continuous_upper.measurable.comp measurable_fst).mul measurable_snd)).mul (m.comp measurable_snd)).mul
    ((continuous_additiveCharacter₆.comp continuous_simple.neg).measurable.comp measurable_fst)
  have i : Integrable (Function.uncurry K) ((cell E (Above n)).prod .haar) := by
    obtain ⟨C, cpt, sub⟩ := Series.exists_tile_subset n E
    obtain ⟨u, i, l⟩ := c.dominated_box b s 1 (cpt.image k)
    refine ⟨meas.aestronglyMeasurable, (lintegral_prod_le _).trans_lt (lt_of_le_of_lt (lintegral_le_const ?_) i.lintegral_lt_top)⟩
    rw [cell_eq]
    filter_upwards [ae_restrict_mem Series.measurable_tile] with y h
    rw [← lintegral_mul_left_eq_self _ (upper y)⁻¹, ← lintegral_unfold (by exact (meas.comp (measurable_prodMk_left.comp (measurable_const_mul (upper y)⁻¹))).enorm)]
    refine lintegral_mono fun g => ?_
    simp only [Function.uncurry, K, mul_inv_cancel_left, p.left, enorm_mul _ (adeleClassCharacter _ _), ← ofReal_norm (adeleClassCharacter _ _), norm_additiveCharacter₄, ENNReal.ofReal_one, mul_one,
      enorm_mul (_ * _), ENNReal.tsum_mul_left, norm]
    rw [← enorm_mul, ← integral_const_mul, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((norm_integral_le_of_norm_le_const (C := u g) (l.mono fun x l => ?_)).trans (by simp))
    rw [← mul_assoc, norm_mul, Circle.norm_coe, mul_one]; exact l _ ⟨y, sub h, rfl⟩ g
  have q (x) : power s x * whittaker 1 f x * J x = ∫ y, K y x ∂cell E (Above n) := by
    rw [whittaker, ← integral_const_mul, ← integral_mul_const]
    exact integral_congr_ae (.of_forall fun y => by simp only [K, power, detPos_mul, detPos_upper, zero_add]; ring)
  simp only [q]
  exact ⟨i.integral_prod_right, by simp only [← integral_integral_swap i, null, integral_zero]⟩

theorem IsSmall.exists_lift_ne (c : IsSmall f) (cont : Continuous f) (u : ∀ᶠ p in cofinite, IsUnramified p f) (ne : whittaker 1 f 1 ≠ 0) (s) :
    ∃ Φ : Mat (n + 1) n E → ℂ, IsBalanced Φ ∧ ¬∀ g, lift f Φ s g = 0 := by
  have := (AdeleRing.algebraMap_injective (𝓞 E) E).nontrivial
  let W (x : GA n E) := ((whittaker 1 f 1)⁻¹ * (power s x * whittaker 1 f x)).re
  have w : Continuous W := by have := continuous_whittaker (a := 1) cont; fun_prop
  have one : W 1 = 1 := by simp only [W, power, detPos_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, inv_mul_cancel₀ ne, Complex.one_re]
  have near := (eventually_comap.1 (eventually_narrow c.left u (w.tendsto' 1 1 one (Ici_mem_nhds one_pos)))).and
    ((continuous_id.matrix_det.tendsto' (1 : Mat n n E) 1 det_one).eventually_ne one_ne_zero)
  obtain ⟨F, a, p, i, small⟩ := exists_bump (a := fun p : Fin n × Fin n => (1 : Mat n n E) p.1 p.2)
    ((continuous_matrix (f := fun y : Fin n × Fin n → Adele E => of y.curry) fun i j => continuous_apply (i, j)).tendsto _ near)
  obtain ⟨G, b, q, j, narrow⟩ := exists_bump (a := Pi.single (0 : Fin n) (1 : Adele E)) (inter_mem (isOpen_ne (x := 0) |>.mem_nhds (by simp))
    (set_pi_mem_nhds Set.finite_univ fun i _ => isOpen_integral.mem_nhds (by rw [Pi.single_apply]; split <;> simp)))
  obtain ⟨φ, d, t⟩ := exists_transform b
  have reg (X : Mat n n E) (z : X.det = 0) : F (fun p => X p.1 p.2) = 0 := by_contra fun h => (small _ h).2 z
  obtain ⟨Φ, B, e⟩ := exists_balanced (F := fun X => F fun p => X p.1 p.2) 0 a d (by rw [reg 0 det_zero]; rfl)
    (by rw [t, Complex.ofReal_eq_zero]; exact by_contra fun h => (narrow 0 h).1 rfl)
  refine ⟨Φ, B, fun z => ?_⟩
  obtain ⟨ε, k, act⟩ := exists_embedding n E
  let J (x : GA n E) := Real.exp (detPos x) * (F (fun p => x.1 p.1 p.2) * G (x⁻¹.1 *ᵥ Pi.single 0 1))
  have pos (x) : 0 ≤ J x := mul_nonneg (Real.exp_nonneg _) (mul_nonneg (p _) (q _))
  have cont : Continuous J := continuous_detPos.rexp.mul (((Complex.continuous_re.comp a.continuous).comp (continuous_pi fun p => Units.continuous_val.matrix_elem p.1 p.2)).mul
    ((Complex.continuous_re.comp b.continuous).comp (Units.continuous_coe_inv.matrix_mulVec continuous_const)))
  obtain ⟨int, null⟩ := c.whittaker_of_lift B z cont pos (χ := fun x => psi (rat (Pi.single 0 1) ⬝ᵥ (x 0 ∘ Fin.succ))) (by fun_prop) (k.comp' continuous_upper) fun y h => by
    have fixed : (upper y)⁻¹.1 *ᵥ Pi.single 0 1 = Pi.single 0 1 := funext fun i => by simp [← upper_unipotentInv, upper_apply, Pi.single_apply]
    convert (B.1.rapid.left (ε (upper y))⁻¹).hasSum_mode (fun v X z => by rw [act, e, reg _ (by rw [det_mul, z, mul_zero])]; simp) (Pi.single 0 1) h using 1
    · funext γ; generalize global γ * h = x
      simp only [act, e, transform_const_mul, t, J, _root_.mul_inv_rev, Units.val_mul, ← mulVec_mulVec, ← upper_unipotentInv, rat_single]
      simp [power, show (upper y).1.col 0 = Pi.single 0 1 from funext fun i => by simp [upper_apply, Pi.single_apply]]
    · simp only [theta, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
  replace int := int.const_mul (whittaker 1 f 1)⁻¹
  have re (x) : RCLike.re ((whittaker 1 f 1)⁻¹ * (power s x * whittaker 1 f x * J x)) = W x * J x := by rw [← mul_assoc]; exact Complex.re_mul_ofReal ..
  refine (integral_pos_of_integrable_nonneg_nonzero (μ := .haar) (x := 1) (w.fun_mul cont) (by simpa only [re] using int.re) (fun x => ?_) (by simp [one, J, i, j, -mulVec_single])).ne' ?_
  · by_cases h : J x = 0
    · simp [h]
    by_cases o : whittaker 1 f x = 0
    · simp [W, o]
    obtain ⟨a, b⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul h)
    exact mul_nonneg ((small _ a).1 x rfl o fun i => by simpa using (narrow _ b).2 i trivial) (pos x)
  · simp only [← re]; rw [integral_re int, integral_const_mul, null, mul_zero, map_zero]

end Grand.Edge
