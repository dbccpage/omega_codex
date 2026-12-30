import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.Gradient

noncomputable section

namespace FormsAsCovers.Infinity.Polar

open MeasureTheory Set Filter Real FormsAsCovers.Infinity.Unit Topology
open scoped RealInnerProductSpace ComplexConjugate

variable {n : ℕ} {l R T u : ℝ} {t : Vec n} {y δ : Par n} {U : Set (Par n)}

def affine : Option (Fin n × Bool) → ℝ × Vec n
  | none => (1, 0)
  | some j => (0, Pi.single j.1 (if j.2 then 1 else .I))

abbrev basic (j : Option (Fin n × Bool)) : Vec n → ℝ := tilted (affine j).1 (affine j).2

def scaled (k : Atom n →+ ℤ) (l T : ℝ) (t : Vec n) (j : Option (Fin n × Bool)) (y : Par n) : ℝ := l ^ 2 * early (signOf k) (basic j) l t T y

theorem eventually_basic (n k : ℕ) : ∀ᶠ R : ℝ in atTop, ∀ j, Small k 1 R (basic (n := n) j) := eventually_all.2 fun j =>
  let ⟨C, _, s⟩ := exists_small (bump_tilted _ _) (radius_tilted (affine j).1 (affine j).2) k
  (eventually_ge_atTop C).mono fun _ => s.mono le_rfl le_rfl

variable (n) in
theorem exists_split : ∃ κ : ℕ, ∀ᶠ R : ℝ in atTop, ∀ {U l T t y} (k : Atom n →+ ℤ) (j), SingleAtomHypotheses U l R T t → exp T ≤ R → y ∈ U →
    ContDiffAt ℝ 2 (scaled k l T t j) y ∧ ∀ δ, |l ^ 2 * fderiv ℝ (shortestAtomIntegral (basic j) l t T) y δ| ≤ |fderiv ℝ (scaled k l T t j) y δ| + R ^ κ * ‖δ‖ := by
  classical
  obtain ⟨κ, hb⟩ := exists_ball n
  refine ⟨κ + 2, (eventually_basic n 3).mono fun R s U l T t y k j h e m => ?_⟩
  have b {τ} (b : τ ≤ T) := hb (a := fun s => if s = 0 then 0 else signOf k s) (s j) h.good ((exp_le_exp.2 b).trans e) h.offset.choose_spec.1
    (fun s => by split_ifs <;> simp [abs_signOf]) (by simp)
  obtain ⟨r, i⟩ := reg_before h.good.1 (fun τ x => (b x).1) fun _ => measurable_ball (s j).bump _
  obtain ⟨⟨C, r'⟩, i'⟩ := h.reg (affine j).1 (affine j).2
  have l0 := h.pos
  have rest : Reg U 3 (fun y => scaled k l T t j y - l ^ 2 * shortestAtomIntegral (basic j) l t T y) (R ^ (κ + 2)) :=
    ((r.smul (l ^ 2)).mono (by have := h.good.two; grw [abs_of_nonneg (sq_nonneg l), e]; exact le_of_eq (by field_simp; ring))).congr_on h.good.1 fun x u => by
      simp only [scaled, ← mul_sub, smul_eq_mul]; congr 1
      rw [sub_eq_iff_eq_add', shortestAtomIntegral, ← integral_add (i' x u) (i x u)]
      exact setIntegral_congr_fun measurableSet_Iic fun τ p => (ball_eq' (by convert (b p).2 x u)).trans (by simp)
  have all : Reg U 3 (scaled k l T t j) _ := (rest.add (r'.smul (l ^ 2))).congr (by simp)
  refine ⟨all.contDiffAt h.good.1 m, fun δ => ?_⟩
  have := ContinuousLinearMap.le_of_opNorm_le _ (rest.fderiv_le m) δ
  rw [((all.hasFDerivAt m).fun_sub ((r'.hasFDerivAt m).const_mul (l ^ 2))).fderiv] at this
  exact (norm_le_insert (fderiv ℝ (scaled k l T t j) y δ) _).trans (add_le_add le_rfl this)

namespace SingleAtomHypotheses

variable (h : SingleAtomHypotheses U l R T t) (m : y ∈ U) (u1 : exp 1 ≤ u) (ul : u ≤ l) (o : u * ‖outer l y t 0‖ ≤ 2⁻¹) (s : ‖side y t 0‖ ≤ 4⁻¹)
include h m u1 ul o s

theorem side_le {B : ℝ} {i} (one : y.2.2.1 i = 1) (zero : δ.2.1 i = 0) (b : ∀ j, |l ^ 2 * fderiv ℝ (shortestAtomIntegral (basic j) l t T) y δ| ≤ B) :
    ‖side δ t 0‖ ≤ 3 * (3 * n * B / (least * u ^ 2) + 2 * R * (n * ‖δ.2.2.1‖)) := by
  have u0 := (exp_pos 1).trans_le u1; have l0 := h.pos; have B0 := (abs_nonneg _).trans (b none); have R2 := h.good.two; have := least_pos
  have low : least * u ^ 2 ≤ l ^ 2 * shortestAtomIntegral (tilted 1 0) l t T y :=
    le_of_eq_of_le (by field_simp) (mul_le_mul_of_nonneg_left (h.window m u1 ul o s zero_le_one ((h.reg 1 0).2 y m) (fun _ => term_nonneg) (by simp)) (sq_nonneg l))
  have key (c : Vec n) (k : c ⬝ᵥ y.2.2.1 = 0) (c1 : ‖c‖ ≤ 1) : (c ⬝ᵥ side δ t 0).re ≤ 3 * n * B / (least * u ^ 2) + 2 * R * (n * ‖δ.2.2.1‖) := by
    let w (j : Fin n × Bool) := if j.2 then (c j.1).re else (c j.1).im
    have d := (HasFDerivAt.fun_sum (u := .univ) fun j _ => (h.deriv (affine (some j)).1 (affine (some j)).2 m).const_mul (w j)).congr_of_eventuallyEq
      (f₁ := shortestAtomIntegral (tilted 0 c) l t T) (eventually_of_mem (h.good.1.mem_nhds m) fun x mx => by
        show h.linear mx (0, c) = ∑ j, w j • h.linear mx (affine (some j))
        simp only [← map_smul, ← map_sum]; congr 1
        ext <;> simp [affine, w, Prod.fst_sum, Prod.snd_sum, Fintype.sum_prod_type, Pi.single_apply, Finset.sum_add_distrib])
    have b₁ : l ^ 2 * fderiv ℝ (shortestAtomIntegral (tilted 0 c) l t T) y δ ≤ n * 2 * B := by
      rw [d.fderiv, ContinuousLinearMap.sum_apply, Finset.mul_sum]
      refine (Finset.sum_le_card_nsmul _ _ B fun j _ => ?_).trans (by simp)
      have : |w j| ≤ 1 := le_trans (by simp only [w]; split_ifs; exacts [Complex.abs_re_le_norm _, Complex.abs_im_le_norm _]) ((norm_le_pi_norm c j.1).trans c1)
      show l ^ 2 * (w j * _) ≤ _
      rw [mul_left_comm]; exact (le_abs_self _).trans (by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) this).trans (b _))
    have b₂ : |(c ⬝ᵥ side y t 0).re * (l ^ 2 * fderiv ℝ (shortestAtomIntegral (tilted 1 0) l t T) y δ)| ≤ n * (1 * 1) * B := by
      rw [abs_mul]; gcongr; exacts [by grw [Complex.abs_re_le_norm, norm_dot_le, c1, s]; gcongr; norm_num, b none]
    have a := mul_le_mul_of_nonneg_left (h.across m k c1 δ) (sq_nonneg l)
    rw [← sub_le_iff_le_add]
    refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) (by positivity) low)
    rw [le_div_iff₀ (lt_of_lt_of_le (by positivity) low)]; linarith [(abs_le.1 b₂).1]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  obtain ⟨w, w1, e⟩ := Complex.exists_norm_eq_mul_self (side δ t 0 j)
  have := key ((w / 3) • (Pi.single j 1 - Pi.single i (y.2.2.1 j))) (by simp [one]) (by
    grw [norm_smul, norm_sub_le, Pi.norm_single, Pi.norm_single, norm_le_pi_norm y.2.2.1 j, h.good.dir y m]; norm_num [w1])
  rw [smul_dotProduct, sub_dotProduct, single_dotProduct, single_dotProduct, show side δ t 0 i = 0 by simp [side, zero], mul_zero, sub_zero, one_mul,
    smul_eq_mul, div_mul_eq_mul_div, ← e] at this
  simp only [Complex.div_ofNat_re, Complex.ofReal_re] at this; linarith

theorem growth_le (δ : Par n) : |growth y δ t| ≤ 2 * R / l * ‖δ.1 ⬝ᵥ t‖ +
    |l ^ 2 * fderiv ℝ (shortestAtomIntegral (tilted 1 0) l t T) y (δ.1, 0, 0, δ.2.2.2)| / (2 * π * exp (-1) ^ 2 * least * u ^ 4) := by
  have u0 := (exp_pos 1).trans_le u1; have l0 := h.pos; have := least_pos
  have key (δ : Par n) (a : δ.2.1 = 0) (b : δ.2.2.1 = 0) : -growth y δ t - 2 * R / l * ‖δ.1 ⬝ᵥ t‖ ≤
      |l ^ 2 * fderiv ℝ (shortestAtomIntegral (tilted 1 0) l t T) y δ| / (2 * π * exp (-1) ^ 2 * least * u ^ 4) := by
    obtain z | p := le_or_gt (-growth y δ t - 2 * R / l * ‖δ.1 ⬝ᵥ t‖) 0
    · exact z.trans (by positivity)
    grw [← le_abs_self, ← h.steep m u1 ul o s a b p (by linarith)]; exact le_of_eq (by field_simp)
  have a := key (δ.1, 0, 0, δ.2.2.2) rfl rfl
  have b := key (-(δ.1, 0, 0, δ.2.2.2)) neg_zero neg_zero
  rw [map_neg, mul_neg, abs_neg] at b
  simp only [growth, Prod.fst_neg, Prod.snd_neg, neg_dotProduct, inner_neg_right, norm_neg] at a b ⊢
  exact abs_le.2 ⟨by linarith, by linarith⟩

end SingleAtomHypotheses

def tilt (j i : Fin n) : Vec n := Pi.single i 1 + Pi.single j 2

theorem norm_tilt (j i : Fin n) : ‖tilt j i‖ ≤ 3 := (norm_add_le ..).trans (by norm_num [Pi.norm_single])

theorem offset_of {t : Vec n} (R6 : 6 ≤ R) (u1 : 1 ≤ u) (t3 : ‖t‖ ≤ 3) (h : ∀ y ∈ U, 1 ≤ R * ‖y.2.2.2 ⬝ᵥ t‖) : Offset U (R ^ 3 * u) ((R ^ 2 * u)⁻¹ • t) := by
  have p : 0 ≤ (R ^ 2 * u)⁻¹ := by positivity
  refine ⟨?_, fun y m => (h y m).trans_eq ?_⟩
  · grw [norm_smul, Real.norm_of_nonneg p, t3, ← u1, ← R6]; norm_num
  · rw [dotProduct_smul, norm_smul, Real.norm_of_nonneg p]; field_simp

variable (n) in
theorem exists_scale : ∃ κ : ℕ, ∀ᶠ R : ℝ in atTop, ∀ {U l T t y δ u B i} {k : Atom n →+ ℤ}, Good U l 1 R → 0 ≤ T → exp T ≤ R → R ≤ u → u ^ 3 ≤ l →
    ‖t‖ ≤ 3 → (∀ y ∈ U, 1 ≤ R * ‖y.2.2.2 ⬝ᵥ t‖) → y ∈ U → ‖y‖ ≤ R → y.2.2.1 i = 1 → δ.2.1 i = 0 → ‖δ‖ ≤ B → ‖δ.2.2.1‖ ≤ B / l →
    (∀ j, |fderiv ℝ (scaled k l T ((R ^ 2 * u)⁻¹ • t) j) y δ| ≤ B) →
    ‖side δ t 0‖ ≤ R ^ κ * B / u ∧ |growth y δ t| ≤ R ^ κ * B / u + u ^ κ * max ‖δ.2.1‖ ‖δ.2.2.1‖ := by
  obtain ⟨κ, split⟩ := exists_split n
  obtain ⟨κ', hc⟩ := exists_shortestAtomIntegral n
  have lp := least_pos
  refine ⟨κ + 4 * κ' + 7, ?_⟩
  filter_upwards [split, eventually_basic n 3, eventually_ge_atTop 6, eventually_ge_atTop (exp 1), eventually_ge_atTop (12 * (n : ℝ)),
    eventually_ge_atTop (9 * n / least), eventually_ge_atTop (2 * π * exp (-1) ^ 2 * least)⁻¹] with R split sm R6 Re Rn Ra Rb
  intro U l T t y δ u B i k g T0 eT Ru ul t3 large m yR one zero δB δq le
  have R1 : 1 ≤ R := by linarith
  have u1 := R1.trans Ru; have B0 := (norm_nonneg _).trans δB; have l1 := g.one
  have off := offset_of R6 u1 t3 large
  have h : SingleAtomHypotheses U l R T _ := ⟨g, T0, _, off⟩
  have ul' : u ≤ l := (le_self_pow₀ u1 three_ne_zero).trans ul
  have nt : n * (R * ‖(R ^ 2 * u)⁻¹ • t‖) ≤ 4⁻¹ / u := by
    grw [norm_smul, Real.norm_of_nonneg (by positivity), t3, show (n : ℝ) ≤ R / 12 by linarith]; exact le_of_eq (by field_simp; norm_num)
  have o : u * ‖outer l y ((R ^ 2 * u)⁻¹ • t) 0‖ ≤ 2⁻¹ := by
    rw [outer, zero_div, sub_zero]; grw [norm_dots_le, yR, nt]; field_simp; norm_num
  have s : ‖side y ((R ^ 2 * u)⁻¹ • t) 0‖ ≤ 4⁻¹ := by
    grw [norm_side_le, yR]; exact le_of_eq_of_le (by simp only [norm_zero]; ring) (nt.trans (div_le_self (by norm_num) u1))
  have b (j) : |l ^ 2 * fderiv ℝ (shortestAtomIntegral (basic j) l ((R ^ 2 * u)⁻¹ • t) T) y δ| ≤ R * (R ^ κ * B) := by
    grw [(split k j h eT m).2, le, δB]; nlinarith only [le_mul_of_one_le_left B0 (one_le_pow₀ (n := κ) R1), B0, R6]
  have fin {a : ℕ} (p : a ≤ κ + 6) : R ^ a * B / u ≤ R ^ (κ + 4 * κ' + 7) * B / u / 2 := calc
    _ = R ^ a * 2 * B / u / 2 := by ring
    _ ≤ _ := by rw [pow_succ]; gcongr <;> linarith
  constructor
  · have := h.side_le m (Re.trans Ru) ul' o s one zero b
    rw [show side δ ((R ^ 2 * u)⁻¹ • t) 0 = (R ^ 2 * u)⁻¹ • side δ t 0 by ext; simp [side], norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ (by positivity)] at this
    grw [this, δq, ← ul]
    calc _ = 9 * n / least * R ^ (κ + 3) * B / u + 6 * n * R ^ 3 * B / (u * u) := by field_simp; ring
      _ ≤ R * R ^ (κ + 3) * B / u + R * R ^ 3 * B / (1 * u) := by gcongr; linarith
      _ ≤ _ := by rw [← pow_succ', ← pow_succ', one_mul]; linarith [fin (a := κ + 3 + 1) (by omega), fin (a := 3 + 1) (by omega)]
  have D := ((hc (sm none) (g.mono (R' := u ^ 4) (Ru.trans (le_self_pow₀ u1 (by simp)))) (eT.trans (Ru.trans (le_self_pow₀ u1 (by simp))))
    (off.mono (by rw [pow_succ u]; gcongr))).1.fderiv_le m)
  have D := ContinuousLinearMap.le_of_opNorm_le _ D (0, δ.2.1, δ.2.2.1, 0)
  rw [show ‖((0, δ.2.1, δ.2.2.1, 0) : Par n)‖ = max ‖δ.2.1‖ ‖δ.2.2.1‖ by simp] at D
  have E0 : 0 ≤ max ‖δ.2.1‖ ‖δ.2.2.1‖ := by positivity
  generalize max ‖δ.2.1‖ ‖δ.2.2.1‖ = E at D E0
  have b' : |l ^ 2 * fderiv ℝ (shortestAtomIntegral (basic none) l ((R ^ 2 * u)⁻¹ • t) T) y (δ.1, 0, 0, δ.2.2.2)| ≤ R * (R ^ κ * B) + R ^ 2 * u ^ (4 * κ') * E := by
    rw [show (δ.1, 0, 0, δ.2.2.2) = δ - (0, δ.2.1, δ.2.2.1, 0) by ext <;> simp, map_sub, mul_sub]
    grw [abs_sub, b, abs_mul, ← Real.norm_eq_abs (fderiv ℝ _ _ _), D, eT, abs_of_nonneg (sq_nonneg l), pow_mul]; exact le_of_eq (by field_simp)
  have := (h.growth_le m (Re.trans Ru) ul' o s δ).trans (add_le_add le_rfl (div_le_div_of_nonneg_right b' (by positivity)))
  rw [show growth y δ ((R ^ 2 * u)⁻¹ • t) = ((R ^ 2 * u) ^ 2)⁻¹ * growth y δ t by
    simp only [growth, dotProduct_smul, real_inner_smul_left, real_inner_smul_right]; ring, abs_mul, abs_of_nonneg (by positivity),
    inv_mul_le_iff₀ (by positivity)] at this
  grw [this, norm_dot_le, off.le, (norm_parts δ).1, δB, ← ul]
  calc _ = n * R ^ 5 * B / u + (2 * π * exp (-1) ^ 2 * least)⁻¹ * R ^ (κ + 5) * B / (u * u) +
        (2 * π * exp (-1) ^ 2 * least)⁻¹ * R ^ 6 * u ^ (4 * κ') / (u * u) * E := by field_simp; ring
    _ ≤ R * R ^ 5 * B / u + R * R ^ (κ + 5) * B / (1 * u) + u * u ^ 6 * u ^ (4 * κ') / (1 * 1) * E := by gcongr <;> linarith
    _ ≤ _ := by
      simp only [← pow_succ', one_mul, div_one, ← pow_add]
      refine add_le_add (by linarith [fin (a := κ + 5 + 1) (by omega), fin (a := 5 + 1) (by omega)]) ?_
      gcongr _ ^ ?_ * _; omega

def tangent (l : ℝ) (y : Par n) (a b : Vec n × Vec n) : Par n := (b.2, fun i j => b.1 i * y.2.2.2 j - a.1 i * y.1 j, l⁻¹ • a.1, a.2)

theorem norm_le_of_tilt {v : Vec n} {j} {e : ℝ} (h : ∀ i, ‖v ⬝ᵥ tilt j i‖ ≤ e) : ‖v‖ ≤ 2 * e := by
  have e0 := (norm_nonneg _).trans (h j)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [show v i = v ⬝ᵥ tilt j i - 2 / 3 * v ⬝ᵥ tilt j j by simp [tilt]; ring]
  grw [norm_sub_le, norm_mul, h, h]; norm_num; linarith

theorem quaternion_le {A Θ x w : ℂ} {e : ℝ} (h : ∀ c : ℂ, ‖c‖ = 1 → ⟪A, conj c * x⟫ + ⟪Θ, c * w⟫ ≤ e ∧ ⟪A, conj c * w⟫ + ⟪Θ, c * -x⟫ ≤ e) :
    ‖A‖ * ‖x‖ ≤ 2 * e := by
  have key {x w : ℂ} (h : ∀ c : ℂ, ‖c‖ = 1 → ⟪A, conj c * x⟫ + ⟪Θ, c * w⟫ ≤ e) : ‖A * conj x + conj Θ * w‖ ≤ e := by
    obtain ⟨c, c1, eq⟩ := Complex.exists_norm_eq_mul_self (A * conj x + conj Θ * w)
    refine le_of_eq_of_le ((congrArg Complex.re eq).trans ?_) (h c c1)
    simp; ring
  have a := key fun c k => (h c k).1; have b := key fun c k => (h c k).2
  have e0 := (norm_nonneg _).trans a
  have : ((‖A‖ ^ 2 + ‖Θ‖ ^ 2 : ℝ) : ℂ) * x = A * conj (A * conj x + conj Θ * w) - Θ * (A * conj w + conj Θ * -x) := by
    push_cast; simp only [← Complex.mul_conj', map_add, map_mul, Complex.conj_conj]; ring
  have l : (‖A‖ ^ 2 + ‖Θ‖ ^ 2) * ‖x‖ ≤ ‖A‖ * e + ‖Θ‖ * e := by
    have := congrArg norm this
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
    grw [this, norm_sub_le, norm_mul, norm_mul, Complex.norm_conj, a, b]
  obtain z | p := (norm_nonneg A).eq_or_lt
  · simp [← z, e0]
  refine le_of_mul_le_mul_left (a := ‖A‖ ^ 2 + ‖Θ‖ ^ 2) ?_ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left l p.le, mul_nonneg e0 (sq_nonneg (‖A‖ - ‖Θ‖)), mul_nonneg e0 (mul_nonneg p.le (norm_nonneg Θ))]

set_option maxHeartbeats 800000 in
variable (n) in
theorem exists_sees : ∃ (κ : Bool → ℕ) (L : ℕ), ∀ᶠ R : ℝ in atTop, ∀ {U l T y i j M} {k : Atom n →+ ℤ} {a b : Vec n × Vec n}, Good U l 1 R → 0 ≤ T →
    exp T ≤ R → R ^ L ≤ l → (∀ m, ∀ y ∈ U, 1 ≤ R * ‖y.2.2.2 ⬝ᵥ tilt j m‖) → y ∈ U → ‖y‖ ≤ R → y.2.2.1 i = 1 → a.1 i = 0 → b.1 i = 0 →
    (∀ s m o, ∀ c : ℂ, ‖c‖ = 1 → |fderiv ℝ (scaled k l T ((R ^ 2 * R ^ κ s)⁻¹ • tilt j m) o) y (tangent l y (conj c • a) (c • b))| ≤ M ∧
      |fderiv ℝ (scaled k l T ((R ^ 2 * R ^ κ s)⁻¹ • tilt j m) o) y (tangent l y (conj c • b) (c • -a))| ≤ M) → ‖(a, b)‖ ≤ M := by
  obtain ⟨κ, scale⟩ := exists_scale n
  refine ⟨fun s => κ + 3 + if s then (κ + 3) * κ else 0, (κ + 3 + (κ + 3) * κ) * 3, ?_⟩
  filter_upwards [scale, eventually_ge_atTop 48] with R scale R48
  intro U l T y i j M k a b g T0 eT Rl large m yR one a0 b0 le
  have R1 : 1 ≤ R := by linarith
  have l1 := g.one
  have M0 := (abs_nonneg _).trans (le true i none 1 (by simp)).1
  obtain ⟨S, hS⟩ : ∃ S, S = ‖(a, b)‖ := ⟨_, rfl⟩
  have S0 : 0 ≤ S := hS ▸ norm_nonneg _
  obtain ⟨B, hB⟩ : ∃ B, B = M + 2 * (R * S) := ⟨_, rfl⟩
  have RS := le_mul_of_one_le_left S0 R1
  have B0 : 0 ≤ B := by linarith
  have key {a b : Vec n × Vec n} (aS : ‖a‖ ≤ S) (bS : ‖b‖ ≤ S) (a0 : a.1 i = 0) (b0 : b.1 i = 0) (le : ∀ (s : Bool) m o,
      |fderiv ℝ (scaled k l T ((R ^ 2 * R ^ (κ + 3 + if s then (κ + 3) * κ else 0))⁻¹ • tilt j m) o) y (tangent l y a b)| ≤ M) :
      ‖(tangent l y a b).2.1‖ ≤ 2 * (B / R ^ 3) ∧ ∀ m, growth y (tangent l y a b) (tilt j m) ≤ 3 * (B / R ^ 3) := by
    have q : ‖(tangent l y a b).2.2.1‖ ≤ B / l := by
      show ‖l⁻¹ • a.1‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]; gcongr; linarith [norm_fst_le a]
    have d : ‖tangent l y a b‖ ≤ B := max_le (show ‖b.2‖ ≤ _ by linarith [norm_snd_le b]) <| max_le
      ((pi_norm_le_iff_of_nonneg B0).2 fun r => (pi_norm_le_iff_of_nonneg B0).2 fun s => by
        show ‖b.1 r * y.2.2.2 s - a.1 r * y.1 s‖ ≤ _
        grw [norm_sub_le, norm_mul, norm_mul, norm_le_pi_norm b.1, norm_le_pi_norm a.1, norm_le_pi_norm y.1, norm_le_pi_norm y.2.2.2, (norm_parts y).1,
          (norm_parts y).2.2.2, yR, norm_fst_le a, norm_fst_le b, aS, bS]; linarith) <|
      max_le (q.trans (div_le_self B0 l1)) (show ‖a.2‖ ≤ _ by linarith [norm_snd_le a])
    have w0 : (tangent l y a b).2.1 i = 0 := by ext; simp [tangent, a0, b0]
    have u₁ (s : Bool) : R ≤ R ^ (κ + 3 + if s then (κ + 3) * κ else 0) := le_self_pow₀ R1 (by omega)
    have u₂ (s : Bool) : (R ^ (κ + 3 + if s then (κ + 3) * κ else 0)) ^ 3 ≤ l :=
      le_trans (by rw [← pow_mul]; exact pow_le_pow_right₀ R1 (by split_ifs <;> omega)) Rl
    have each (s : Bool) (r) := scale (k := k) g T0 eT (u₁ s) (u₂ s) (norm_tilt j r) (large r) m yR one w0 d q fun o => (le s r o).trans (by linarith)
    have P1 : 1 ≤ R ^ ((κ + 3) * κ) := one_le_pow₀ R1
    have W : ‖(tangent l y a b).2.1‖ ≤ 2 * (B / R ^ 3 / R ^ ((κ + 3) * κ)) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun r =>
      norm_le_of_tilt (j := j) fun s => le_of_eq_of_le (by simp [side]) (((norm_le_pi_norm _ r).trans (each true s).1).trans_eq (by
        simp only [↓reduceIte, pow_add]; field_simp))
    refine ⟨W.trans (by grw [div_le_self (by positivity) P1]), fun r => (le_abs_self _).trans ((each false r).2.trans ?_)⟩
    grw [max_le W (q.trans (le_trans (by rw [div_div, ← pow_add]; gcongr; exact le_trans (pow_le_pow_right₀ R1 (by omega)) Rl)
      (le_mul_of_one_le_left (by positivity) one_le_two)))]
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero, ← pow_mul]; rw [pow_add R κ]; exact le_of_eq (by field_simp; ring)
  have half {a b : Vec n × Vec n} (aS : ‖a‖ ≤ S) (bS : ‖b‖ ≤ S) (a0 : a.1 i = 0) (b0 : b.1 i = 0) (le : ∀ (s : Bool) m o, ∀ c : ℂ, ‖c‖ = 1 →
      |fderiv ℝ (scaled k l T ((R ^ 2 * R ^ (κ + 3 + if s then (κ + 3) * κ else 0))⁻¹ • tilt j m) o) y (tangent l y (conj c • a) (c • b))| ≤ M ∧
      |fderiv ℝ (scaled k l T ((R ^ 2 * R ^ (κ + 3 + if s then (κ + 3) * κ else 0))⁻¹ • tilt j m) o) y (tangent l y (conj c • b) (c • -a))| ≤ M) :
      ‖a‖ ≤ 12 * R * (B / R ^ 3) := by
    have k₁ (c : ℂ) (c1 : ‖c‖ = 1) := key (by simpa [norm_smul, c1]) (by simpa [norm_smul, c1]) (by simp [a0]) (by simp [b0]) fun s m o => (le s m o c c1).1
    have k₂ (c : ℂ) (c1 : ‖c‖ = 1) := key (by simpa [norm_smul, c1]) (by simpa [norm_smul, c1]) (by simp [b0]) (by simp [a0]) fun s m o => (le s m o c c1).2
    refine max_le ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun r => ?_) ((norm_le_of_tilt (j := j) (e := R * (2 * (3 * (B / R ^ 3)))) fun r => ?_).trans_eq (by ring))
    · have w (c : ℂ) (c1 : ‖c‖ = 1) := (norm_le_pi_norm _ j).trans ((norm_le_pi_norm (tangent l y (conj c • b) (c • -a)).2.1 r).trans (k₂ c c1).1)
      have : y.2.2.2 ⬝ᵥ tilt j j * a.1 r = 3 / 2 * (.I * (tangent l y (conj Complex.I • b) (Complex.I • -a)).2.1 r j -
          (tangent l y (conj (1 : ℂ) • b) ((1 : ℂ) • -a)).2.1 r j) := by simp [tangent, tilt]; ring_nf; simp; ring
      grw [le_mul_of_one_le_left (norm_nonneg (a.1 r)) (large j y m), mul_assoc, ← norm_mul, this, norm_mul, norm_sub_le, norm_mul, w _ (by simp), w _ (by simp)]
      norm_num; linarith [show 0 ≤ R * (B / R ^ 3) by positivity]
    grw [le_mul_of_one_le_left (norm_nonneg (a.2 ⬝ᵥ tilt j r)) (large r y m), mul_assoc]
    refine mul_le_mul_of_nonneg_left (quaternion_le (Θ := y.1 ⬝ᵥ tilt j r) (w := b.2 ⬝ᵥ tilt j r) fun c c1 => ?_) (by linarith)
    simpa only [growth, tangent, Prod.smul_snd, Prod.snd_neg, smul_dotProduct, neg_dotProduct, smul_eq_mul] using And.intro ((k₁ c c1).2 r) ((k₂ c c1).2 r)
  have aS : ‖a‖ ≤ S := hS ▸ le_max_left ..
  have bS : ‖b‖ ≤ S := hS ▸ le_max_right ..
  have : S ≤ 12 * R * (B / R ^ 3) := hS ▸ max_le (half aS bS a0 b0 le) (half (b := -a) bS (by rwa [norm_neg]) b0 (by simp [a0]) fun s m o c c1 =>
    ⟨(le s m o c c1).2, by simpa only [map_neg, neg_smul, smul_neg] using (le s m o (-c) (by simpa)).1⟩)
  have l : 12 * R * (B / R ^ 3) ≤ 12 * M / 48 ^ 2 + 24 * S / 48 := calc
    _ = 12 * M / R ^ 2 + 24 * S / R := by rw [hB]; field_simp; ring
    _ ≤ _ := by gcongr
  linarith

end FormsAsCovers.Infinity.Polar
