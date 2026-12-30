import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.MirabolicEmbeddings
import Gln.Functoriality.SmallRank.PadicGroups.Decompositions.IwasawaIntegration
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.LatticeSums
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormSeparation.LocalLemmas
import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.SquareIntegrableGeneric
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.HarrisTaylorStatement
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.MirabolicRankinSelberg
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.G1 WhittakerFunctionals SymplecticTransfer.E2
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
theorem auxiliarySquare (μ : Fin n → ℤ) : δnh v μ ^ 2 = qv v ^ (-∑ i : Fin n, ((n : ℤ) - 1 - 2 * i) * μ i) := by
  rw [LC.δnh_eq, ← Real.rpow_mul_natCast (residueCard_pos₃ v).le, ← Real.rpow_intCast, Finset.sum_mul]
  congr 1; push_cast
  rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
theorem exists_isModulus_unipotent (μ : Fin n → ℤ) : ∃ c, IsMod (UpperUnipotentGroup n v) (tμ n v μ) c ∧ (c : ℝ) = δnh v μ ^ 2 := by
  let R : Fin n → Fin n → Prop := fun a b => a < b
  let j : ({p : Fin n × Fin n // R p.1 p.2} → Fv F v) →+ Matrix (Fin n) (Fin n) (Fv F v) :=
    { toFun := fun X => of fun a b => if h : R a b then X ⟨(a, b), h⟩ else 0
      map_zero' := by ext a b; simp
      map_add' := fun X Y => by ext a b; by_cases h : R a b <;> simp [h] }
  have jv : ∀ X a b, j X a b = if h : R a b then X ⟨(a, b), h⟩ else 0 := fun _ _ _ => rfl
  have jp : ∀ X, j X ∈ Pat _ R := fun X a b h => by rw [jv, dif_neg h]
  have hV : ∀ g : Matrix (Fin n) (Fin n) (Fv F v), Rad (fun a : Fin n => -(a : ℤ)) g ↔ g - 1 ∈ Pat _ R := fun g =>
    forall₂_congr fun a b => by simp [R, sub_eq_zero]
  obtain ⟨c, h1, h2⟩ := isMod_chart (UpperUnipotentGroup n v) (Units.coeHom _) Units.val_injective
    Units.continuous_val (fun m hm => by
      have := (isClosed_unitriangularGroup (ι := Fin n)).isClosedEmbedding_subtypeVal.isCompact_preimage (principalCongruenceSubgroupGL_compact (v := v) m)
      exact (Set.ext fun x => mem_principalCongruenceSubgroupGL_pos hm : _ = {x : UpperUnipotentGroup n v | Cong v m x.1.val}) ▸ this)
    (fun g h => ((mem_principalCongruenceSubgroupGL_pos one_pos).2 h).2.integralMatrix_of_congruent) (R := R) (fun a b c h h' => h.trans h')
    (fun g => (isUnitriangular_iff_radical (fun a b h => by simpa using h)).trans (hV _)) j jp (fun r X hr => ⟨fun h p => by
      have := h p.1.1 p.1.2; rwa [jv, dif_pos p.2] at this, fun h a b => by
      rw [jv]; split_ifs; exacts [h _, by simpa using hr]⟩)
    (fun X W h _ => ⟨GeneralLinearGroup.mkOfDetNeZero (cQ (j X) * W) (by
      have : (cQ (j X)).det = 1 := Rad.det ((hV _).2 (by
        rw [cQ, add_sub_cancel_left]; exact (Pat _ R).smul_mem _ (jp X)))
      rw [det_mul, this, one_mul]
      exact (isUnit_det_of_right_inverse h).ne_zero), rfl⟩)
    (fun g Y hY _ => ⟨fun p => Y p.1.1 p.1.2, by
      refine Matrix.ext fun a b => ?_; rw [jv]; split_ifs with h; exacts [rfl, (hY a b h).symm]⟩)
    (tμ n v μ) (fun a => unif v ^ μ a) rfl (fun p => μ p.1.1 - μ p.1.2) (fun X => by
      refine Matrix.ext fun a b => ?_
      simp only [Units.coeHom_apply, tμ, diagonalGL_val, diagonal_mul, mul_diagonal, jv]
      split_ifs
      · rw [mul_right_comm, ← Units.val_mul, ← _root_.zpow_add, sub_add_cancel]
      · simp)
  refine ⟨c, h1, ?_⟩
  rw [h2, auxiliarySquare, ← Finset.sum_subtype (p := fun p : Fin n × Fin n => R p.1 p.2) (Finset.univ.filter fun p => R p.1 p.2)
    (by simp) (fun p => μ p.1 - μ p.2), Finset.sum_sub_distrib, Finset.sum_filter, Finset.sum_filter,
    Fintype.sum_prod_type, Fintype.sum_prod_type_right, ← Finset.sum_sub_distrib]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [R, ← Finset.sum_filter, Finset.filter_lt_eq_Ioi, Finset.filter_gt_eq_Iio, Finset.sum_const, Fin.card_Ioi,
    Fin.card_Iio, nsmul_eq_mul]
  have := i.2
  rw [show ((n - 1 - i : ℕ) : ℤ) = n - 1 - i by omega]; ring
def mN (n : ℕ) (v : Pl F) : Measure (GG n v) := Measure.sum fun μ : Fin n → ℤ =>
  ((δnh v μ ^ 2)⁻¹).toNNReal • (normalizedHaar (IntegralGLSubgroup v (Fin n)) Set.univ).map fun k => tμ n v μ * k.1
theorem mt (μ) : Measurable fun k : IntegralGLSubgroup v (Fin n) => tμ n v μ * k.1 := Continuous.measurable (by fun_prop)
theorem lm (φ : GG n v → ℝ≥0∞) (hφ : Measurable φ) : ∫⁻ y, φ y ∂mN n v =
    ∑' μ, ENNReal.ofReal (δnh v μ ^ 2)⁻¹ * ∫⁻ k : IntegralGLSubgroup v (Fin n), φ (tμ n v μ * k.1) ∂normalizedHaar _ Set.univ := by
  rw [mN, lintegral_sum_measure]
  exact tsum_congr fun μ => by rw [lintegral_smul_measure, lintegral_map hφ (mt μ)]; rfl
theorem quotientIntegral_eq_integral₂ {f : GG n v → ℂ} (h : Integrable f (mN n v)) (hf : Continuous f) : AutomorphicRepresentationsGL.intN f = ∫ g, f g ∂mN n v := by
  rw [mN, integral_sum_measure h]
  refine tsum_congr fun μ => ?_
  rw [integral_smul_nnreal_measure, integral_map (mt μ).aemeasurable hf.aestronglyMeasurable,
    NNReal.smul_def, Real.coe_toNNReal _ (by positivity), Complex.real_smul]
theorem lintegral_mN_mul_right {f : GG n v → ℝ≥0∞} (hf : Measurable f) (hN : ∀ u, UniT u → ∀ g, f (u * g) = f g) (g) :
    ∫⁻ y, f (y * g) ∂mN n v = ∫⁻ y, f y ∂mN n v := by
  let ν := haarAny (UpperUnipotentGroup n v)
  have : ν.IsMulRightInvariant := haar_right_uni isClosed_unitriangularGroup (fun _ h => h) ν
  obtain ⟨c, c0, c1, hc⟩ := iwasawa_integration_formula (haarAny (GG n v)) ν (normalizedHaar (IntegralGLSubgroup v (Fin n)) Set.univ) isClosed_unitriangularGroup
    integralGLSubgroup_compact integralGLSubgroup_open (tμ n v) (fun μ => ENNReal.ofReal (δnh v μ ^ 2)⁻¹) (fun μ => by
      obtain ⟨c, h1, h2⟩ := exists_isModulus_unipotent (v := v) μ
      have p := pow_pos (Sph.δnh_pos (v := v) μ) 2
      erw [isMod_any h1 ν integralGLSubgroup_open.measurableSet]
      rw [← mul_assoc, ← ENNReal.ofReal_coe_nnreal, h2,
        ← ENNReal.ofReal_mul (inv_pos.2 p).le, inv_mul_cancel₀ p.ne', ENNReal.ofReal_one, one_mul]; rfl)
    (fun g => let ⟨x, μ, k, a, b, e⟩ := iwasawa_GL g; ⟨μ, x, b, k, a, e⟩)
    (fun a b x hx k hk e => iwasawa_unique UniT.one hx (one_mem _) hk (by simpa using e))
  have := quot_inv (haarAny (GG n v)) ν isClosed_unitriangularGroup
    (fun Φ => c * ∑' μ, ENNReal.ofReal (δnh v μ ^ 2)⁻¹ * ∫⁻ k : IntegralGLSubgroup v (Fin n), Φ (tμ n v μ * k.1) ∂normalizedHaar _ Set.univ)
    (fun φ hφ => by simpa only [mul_assoc] using hc φ hφ) _ hf hN g
  rw [lm (fun y => f (y * g)) (hf.comp (measurable_mul_const g)), lm f hf]
  exact (ENNReal.mul_right_inj c0 c1).1 this
theorem int_inv {f : GG n v → ℂ} (hf : Continuous f) (hN : ∀ u, UniT u → ∀ g, f (u * g) = f g) (g) :
    ∫ y, f (y * g) ∂mN n v = ∫ y, f y ∂mN n v := by
  have hg : Continuous fun y => f (y * g) := hf.comp (continuous_mul_const g)
  rw [← integral_map (f := fun z => z) hg.measurable.aemeasurable aestronglyMeasurable_id,
    ← integral_map (f := fun z => z) hf.measurable.aemeasurable aestronglyMeasurable_id]
  congr 1
  ext s hs
  rw [map_apply hg.measurable hs, map_apply hf.measurable hs,
    ← lintegral_indicator_one (hg.measurable hs), ← lintegral_indicator_one (hf.measurable hs)]
  exact lintegral_mN_mul_right (f := fun y => s.indicator 1 (f y)) ((measurable_one.indicator hs).comp hf.measurable)
    (fun u hu y => by rw [hN u hu]) g
def lR : Filter ℂ := comap Complex.re atTop
instance : lR.NeBot := comap_neBot fun t ht => let ⟨x, hx⟩ := Filter.nonempty_of_mem ht; ⟨x, hx⟩
theorem ev_lR {p : ℂ → Prop} : (∀ᶠ s in lR, p s) ↔ ∃ x₀ : ℝ, ∀ s : ℂ, x₀ < s.re → p s :=
  ⟨fun h => let ⟨x, hx⟩ := eventually_atTop.1 (eventually_comap.1 h); ⟨x, fun s a => hx _ a.le s rfl⟩,
    fun ⟨x, h⟩ => eventually_comap.2 ((eventually_gt_atTop x).mono fun _ a s e => h s (e ▸ a))⟩
def Cv (f : GG n v → ℂ) : Prop := Continuous f ∧ (∀ u, UniT u → ∀ g, f (u * g) = f g) ∧
  ∃ (L : ℕ) (C A : ℝ), 1 ≤ A ∧ ∀ μ, ∀ k ∈ IntegralGLSubgroup v (Fin n),
    (f (tμ n v μ * k) ≠ 0 → ∀ i, -(L : ℤ) ≤ μ i) ∧ ‖f (tμ n v μ * k)‖ ≤ C * A ^ ∑ i, (μ i).natAbs
theorem continuous_normDetPow (s : ℂ) : Continuous (nd s : GG n v → ℂ) := (fSmooth_nd s).isLocallyConstant.continuous
theorem Cv.int {f : GG n v → ℂ} (h : Cv f) (c : ℂ) : ∀ᶠ s in lR, Integrable (fun g => f g * nd (s - c) g) (mN n v) := by
  obtain ⟨hc, -, L, C, A, A1, h⟩ := h
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt A (one_lt_residueCard₇ v)
  refine ev_lR.2 ⟨c.re + b + n + 1, fun s hs => ⟨(hc.mul (continuous_normDetPow _)).aestronglyMeasurable, ?_⟩⟩
  set σ := (s - c).re with hσ
  have hσ' : b + n + 1 < σ := by rw [hσ, Complex.sub_re]; linarith
  have q := residueCard_pos₃ v
  let D := |C| * qv v ^ (n * ((σ + b + n + 1) * L))
  rw [hasFiniteIntegral_iff_enorm, lm (fun g => ‖f g * nd (s - c) g‖ₑ) (hc.mul (continuous_normDetPow _)).measurable.enorm]
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum (g := fun μ => ENNReal.ofReal D *
    ENNReal.ofReal (halfPowMulPoly 0 (∑ i, |(μ i : ℝ)|))) fun μ => ?_) (by
      rw [ENNReal.tsum_mul_left]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (tsum_halfPowMulPoly_ne_top₂ 0 n).lt_top)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (lintegral_mono (g := fun _ => _) fun k => ?_).trans (by rw [lintegral_const, measure_univ, mul_one])
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases z : f (tμ n v μ * k) = 0
  · rw [z, zero_mul, norm_zero, mul_zero]; exact mul_nonneg (by positivity) (halfPowMulPoly_nonneg _ (by positivity))
  have h1 := (h μ k k.2).1 z
  have h2 : ‖f (tμ n v μ * k)‖ ≤ |C| * qv v ^ (b * ∑ i, |(μ i : ℝ)|) := (h μ k k.2).2.trans (by
    rw [Real.rpow_natCast_mul q.le, show ∑ i, |(μ i : ℝ)| = ((∑ i, (μ i).natAbs : ℕ) : ℝ) by simp [Nat.cast_natAbs],
      Real.rpow_natCast]
    gcongr; exact le_abs_self C)
  have h3 : ‖nd (s - c) (tμ n v μ * k.1)‖ = qv v ^ (-(σ * ∑ i, (μ i : ℝ))) := by
    rw [normDetPow_mul, normDetPow_of_mem_integralGL _ k.2, mul_one, nd, norm_det_tμ, Complex.norm_cpow_eq_rpow_re_of_pos (zpow_pos q _),
      ← Real.rpow_intCast, ← Real.rpow_mul q.le]
    congr 1; push_cast; ring
  rw [norm_mul, h3, auxiliarySquare, ← _root_.zpow_neg, neg_neg, ← Real.rpow_intCast]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)).trans ?_
  have h4 : qv v ^ (-∑ i, |(μ i : ℝ)|) ≤ halfPowMulPoly 0 (∑ i, |(μ i : ℝ)|) := by
    rw [halfPowMulPoly, pow_zero, mul_one, Real.rpow_neg q.le, one_div, Real.inv_rpow zero_le_two]
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow zero_le_two (two_le_residueCard₃ v) (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 (by positivity))
  rw [mul_assoc, mul_assoc, mul_left_comm, ← Real.rpow_add q, ← Real.rpow_add q, ← Real.rpow_add q]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (one_lt_residueCard₇ v).le ?_) (abs_nonneg _)
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, show n * ((σ + b + n + 1) * L) = ∑ _i : Fin n, (σ + b + n + 1) * L by simp,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have x1 : -(L : ℝ) ≤ μ i := by exact_mod_cast h1 i
  have x2 : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.2
  have x3 : (0 : ℝ) ≤ i := by positivity
  have x4 : (0 : ℝ) ≤ b := by positivity
  have x5 : (0 : ℝ) ≤ L := by positivity
  rcases le_total 0 (μ i : ℝ) with e | e
  · rw [abs_of_nonneg e]; nlinarith
  · rw [abs_of_nonpos e]; nlinarith
def QuotientZetaIntegral (c : ℂ) (f : GG n v → ℂ) (s : ℂ) : ℂ := AutomorphicRepresentationsGL.intN fun g => f g * nd (s - c) g
theorem Cv.rt {f : GG n v → ℂ} (h : Cv f) (c : ℂ) : ∀ᶠ s in lR, QuotientZetaIntegral c f s = ∫ g, f g * nd (s - c) g ∂mN n v :=
  (h.int c).mono fun s e => quotientIntegral_eq_integral₂ e (h.1.mul (continuous_normDetPow _))
theorem Zt_linear_quasi_invariant {f1 f2 f3 : GG n v → ℂ} (h1 : Cv f1) (h2 : Cv f2) (h3 : Cv f3) (a b c : ℂ) (x : GG n v)
    (e : ∀ g, f1 g = a * f2 g + b * f3 (g * x)) :
    ∀ᶠ s in lR, QuotientZetaIntegral c f1 s = a * QuotientZetaIntegral c f2 s + b * nd (c - s) x * QuotientZetaIntegral c f3 s := by
  filter_upwards [h1.rt c, h2.rt c, h3.rt c, h1.int c, h2.int c] with s r1 r2 r3 i1 i2
  rw [r1, r2, r3, ← int_inv (f := fun g => f3 g * nd (s - c) g) (h3.1.mul (continuous_normDetPow _)) (fun u hu g => by
    simp only [h3.2.1 u hu, normDetPow_mul, show nd (s - c) u = 1 by simp [nd, hu.det], one_mul]) x,
    ← integral_const_mul, ← integral_const_mul, ← sub_eq_iff_eq_add', ← integral_sub i1 (i2.const_mul a)]
  congr 1; funext g
  have : nd (c - s) x * nd (s - c) x = 1 := by rw [← normDetPow_add]; simp [normDetPow_zero]
  rw [e, normDetPow_mul]
  linear_combination (-b * f3 (g * x) * nd (s - c) g) * this
theorem exists_Zt_eventually_const {f : GG n v → ℂ} (h : Cv f) (G : f 1 = 1 ∧ ∀ g, f g = 0 ∨ f g = 1 ∧ ‖g.val.det‖ = 1) (c : ℂ) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ᶠ s in lR, QuotientZetaIntegral c f s = a := by
  let S := f ⁻¹' {0}ᶜ
  have o : IsOpen S := isOpen_compl_singleton.preimage h.1
  have e : ∀ s, (fun g => f g * nd (s - c) g) = S.indicator 1 := fun s => funext fun g => by
    rcases G.2 g with z | z <;> simp [S, z, nd]
  obtain ⟨s, hs⟩ := (h.int c).exists
  rw [e, integrable_indicator_iff o.measurableSet] at hs
  refine ⟨(mN n v).real S, ?_, (h.rt c).mono fun s r => by
    rw [r, e, show (1 : GG n v → ℂ) = fun _ => 1 from rfl, integral_indicator_const _ o.measurableSet]; simp⟩
  have fin : mN n v S ≠ ⊤ := ((integrableOn_const_iff (C := (1 : ℂ))).1 hs).resolve_left (by simp) |>.ne
  refine Complex.ofReal_ne_zero.2 (ENNReal.toReal_ne_zero.2 ⟨fun z => ?_, fin⟩)
  have := (Measure.le_sum _ 0 S).trans z.le
  rw [Measure.smul_apply, map_apply (mt 0) o.measurableSet, Sph.δnh_zero] at this
  exact ((o.preimage (f := fun k : IntegralGLSubgroup v (Fin n) => tμ n v 0 * k.1) (by fun_prop)).measure_pos
    (normalizedHaar _ Set.univ) ⟨1, by simp [S, G.1]⟩).ne' (by simpa using this)
end LocalHarmonicAnalysis.MirabolicRankinSelberg
end
end
section
open NumberField IsDedekindDomain Filter Topology Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.MirabolicRankinSelberg
open SymplecticTransfer AdelicSymplecticBasics AutomorphicRepresentationsGL
def IsLaurentPolynomialIn₂ (x e : ℂ → ℂ) : Prop := ∃ (p : ℂ[X]) (N : ℕ), ∀ s, e s * x s ^ N = p.eval (x s)
section
variable {x y e e' : ℂ → ℂ}
theorem IsLaurentPolynomialIn₂.symm (h : IsLaurentPolynomialIn₂ x e) (i : ∀ s, x s * y s = 1) : IsLaurentPolynomialIn₂ y e := by
  obtain ⟨p, N, h⟩ := h
  refine ⟨p.reverse * X ^ N, p.natDegree, fun s => ?_⟩
  let _ : Invertible (x s) := ⟨y s, by rw [mul_comm, i], i s⟩
  have := eval₂_reverse_mul_pow (RingHom.id ℂ) (x s) p
  rw [eval₂_id, eval₂_id, ← h, show ⅟(x s) = y s from rfl] at this
  have a : ∀ k : ℕ, x s ^ k * y s ^ k = 1 := fun k => by rw [← mul_pow, i, one_pow]
  rw [eval_mul, eval_pow, eval_X]
  linear_combination (-(e s * y s ^ p.natDegree)) * a N - y s ^ N * y s ^ p.natDegree * this +
    eval (y s) p.reverse * y s ^ N * a p.natDegree
theorem IsLaurentPolynomialIn₂.add (h : IsLaurentPolynomialIn₂ x e) (h' : IsLaurentPolynomialIn₂ x e') : IsLaurentPolynomialIn₂ x (e + e') :=
  let ⟨p, N, a⟩ := h; let ⟨p', N', b⟩ := h'
  ⟨p * X ^ N' + p' * X ^ N, N + N', fun s => by simp [← a, ← b]; ring⟩
theorem IsLaurentPolynomialIn₂.mul (h : IsLaurentPolynomialIn₂ x e) (h' : IsLaurentPolynomialIn₂ x e') : IsLaurentPolynomialIn₂ x (e * e') :=
  let ⟨p, N, a⟩ := h; let ⟨p', N', b⟩ := h'
  ⟨p * p', N + N', fun s => by simp [← a, ← b]; ring⟩
theorem isLaurentPolynomialIn_eval (p : ℂ[X]) : IsLaurentPolynomialIn₂ x fun s => p.eval (x s) := ⟨p, 0, by simp⟩
theorem isLaurentPolynomialIn_const (c : ℂ) : IsLaurentPolynomialIn₂ x fun _ => c := by simpa using isLaurentPolynomialIn_eval (C c)
end
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {e e' Ψ : ℂ → ℂ} {P : ℂ[X]}
def Xs (v : Pl F) (s : ℂ) : ℂ := (qv v : ℂ) ^ (-s)
theorem qc0 : (qv v : ℂ) ≠ 0 := by exact_mod_cast residueCard_ne_zero₄ v
theorem residueCard_cpow_mul_negPow (s : ℂ) : (qv v : ℂ) ^ s * Xs v s = 1 := by rw [Xs, ← Complex.cpow_add _ _ qc0]; simp
theorem residueCardNegPow_ne_zero (s : ℂ) : Xs v s ≠ 0 := right_ne_zero_of_mul_eq_one (residueCard_cpow_mul_negPow s)
abbrev La (v : Pl F) := IsLaurentPolynomialIn₂ (Xs v)
theorem quot_iff : Quot v P Ψ e ↔ La v e ∧ ∀ᶠ s in lR, e s = Ψ s * P.eval (Xs v s) :=
  and_congr ⟨fun h => IsLaurentPolynomialIn₂.symm h residueCard_cpow_mul_negPow, fun h => h.symm fun s => by rw [mul_comm, residueCard_cpow_mul_negPow]⟩ ev_lR.symm
theorem isLaurentInNegPow_residueCard_cpow : La v fun s => (qv v : ℂ) ^ s := ⟨1, 1, fun s => by simp [residueCard_cpow_mul_negPow]⟩
theorem La.pow (h : La v e) (k : ℕ) : La v (e ^ k) := by
  induction k with
  | zero => exact isLaurentPolynomialIn_const 1
  | succ k ih => rw [pow_succ]; exact ih.mul h
theorem La.sub (h : La v e) (h' : La v e') : La v (e - e') := by
  rw [show e - e' = e + (fun _ => -1) * e' from funext fun _ => by simp [sub_eq_add_neg]]
  exact h.add ((isLaurentPolynomialIn_const _).mul h')
theorem La.refl (h : La v e) : La v fun s => e (1 - s) := by
  obtain ⟨p, N, h⟩ := h.symm (y := fun s => (qv v : ℂ) ^ s) fun s => by rw [mul_comm, residueCard_cpow_mul_negPow]
  refine ⟨C (((qv v : ℂ) ^ N)⁻¹) * p.comp (C (qv v : ℂ) * X), N, fun s => ?_⟩
  have := h (1 - s)
  beta_reduce at this
  rw [sub_eq_add_neg, Complex.cpow_add _ _ qc0, Complex.cpow_one, mul_pow] at this
  simp only [eval_mul, eval_C, eval_comp, eval_X, Xs, ← this, sub_eq_add_neg]
  have := pow_ne_zero N (qc0 (v := v)); field_simp
theorem tendsto_Xs_nhdsNE_zero : Tendsto (Xs v) lR (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_zero_iff_norm_tendsto_zero.2 ?_, .of_forall residueCardNegPow_ne_zero⟩
  simp only [Xs, Complex.norm_cpow_eq_rpow_re_of_pos (residueCard_pos₃ v), Complex.neg_re]
  exact (tendsto_rpow_atBot_of_base_gt_one _ (one_lt_residueCard₇ v)).comp (tendsto_neg_atTop_atBot.comp tendsto_comap)
theorem poly_ev (h : P ≠ 0) : ∀ᶠ s in lR, P.eval (Xs v s) ≠ 0 :=
  (tendsto_Xs_nhdsNE_zero.mono_right (nhdsNE_le_cofinite 0)).eventually (P.eventually_cofinite_not_isRoot h)
theorem La.zero (h : La v e) (z : ∃ᶠ s in lR, e s = 0) : e = 0 := by
  obtain ⟨p, N, h⟩ := h
  obtain rfl : p = 0 := by_contra fun c => (z.and_eventually (poly_ev (v := v) c)).exists.elim fun s a =>
    a.2 (by rw [← h, a.1, zero_mul])
  exact funext fun s => (mul_eq_zero.1 ((h s).trans eval_zero)).resolve_right (pow_ne_zero _ (residueCardNegPow_ne_zero s))
theorem La.ext (h : La v e) (h' : La v e') (z : ∀ᶠ s in lR, e s = e' s) : e = e' :=
  sub_eq_zero.1 ((h.sub h').zero (z.mono fun s => sub_eq_zero.2).frequently)
theorem La.ev (h : La v e) (z : e ≠ 0) : ∀ᶠ s in lR, e s ≠ 0 := by
  by_contra c; exact z (h.zero (by simpa using c))
theorem quot_uniq (h : Quot v P Ψ e) (h' : Quot v P Ψ e') : e = e' :=
  (quot_iff.1 h).1.ext (quot_iff.1 h').1 (((quot_iff.1 h).2.and (quot_iff.1 h').2).mono fun _ a => a.1.trans a.2.symm)
theorem quot_congr {Ψ'} (h : Quot v P Ψ e) (a : ∀ᶠ s in lR, Ψ' s = Ψ s) : Quot v P Ψ' e :=
  quot_iff.2 ⟨(quot_iff.1 h).1, ((quot_iff.1 h).2.and a).mono fun _ b => by rw [b.1, b.2]⟩
theorem exists_lFactor_generator {𝓘 : Set (ℂ → ℂ)} {Q : ℂ[X]} (Q0 : Q ≠ 0) (h1 : ∀ Ψ ∈ 𝓘, ∃ e, Quot v Q Ψ e)
    (h2 : ∃ Ψ ∈ 𝓘, ∃ a ≠ 0, ∀ᶠ s in lR, Ψ s = a)
    (h3 : ∀ Ψ ∈ 𝓘, ∃ Ψ' ∈ Submodule.span ℂ 𝓘, ∀ᶠ s in lR, Ψ' s = Xs v s * Ψ s) : ∃ P, GeneratesLFactorIdeal v 𝓘 P := by
  simp only [GeneratesLFactorIdeal, quot_iff] at *
  let A : Ideal ℂ[X] :=
    { carrier := {p | ∀ Ψ ∈ 𝓘, ∃ e, La v e ∧ ∀ᶠ s in lR, e s = Ψ s * p.eval (Xs v s)}
      zero_mem' := fun _ _ => ⟨_, isLaurentPolynomialIn_const 0, by simp⟩
      add_mem' := fun a b Ψ h => let ⟨_, a1, a2⟩ := a Ψ h; let ⟨_, b1, b2⟩ := b Ψ h
        ⟨_, a1.add b1, (a2.and b2).mono fun s c => by simp [c.1, c.2, mul_add]⟩
      smul_mem' := fun c _ a Ψ h => let ⟨_, a1, a2⟩ := a Ψ h
        ⟨_, (isLaurentPolynomialIn_eval c).mul a1, a2.mono fun s c => by simp [c, mul_left_comm]⟩ }
  obtain ⟨p, hp⟩ := (IsPrincipalIdealRing.principal A).principal
  have mA : ∀ r, r ∈ A ↔ p ∣ r := fun r => by rw [hp]; exact Ideal.mem_span_singleton
  have p0 : p ≠ 0 := by rintro rfl; exact Q0 (zero_dvd_iff.1 ((mA Q).1 h1))
  have mn : ∀ r d, p = d * r → r ∈ A → IsUnit d := fun r d e h => by
    obtain ⟨t, ht⟩ := (mA r).1 h
    exact IsUnit.of_mul_eq_one t (mul_right_cancel₀ p0 (by linear_combination (-1) * e - d * ht))
  have pA := (mA p).2 dvd_rfl
  have c0 : p.eval 0 ≠ 0 := fun z => by
    obtain ⟨r, hr⟩ := X_dvd_iff.2 ((coeff_zero_eq_eval_zero p).trans z)
    refine not_isUnit_X (mn r X hr fun Ψ h => ?_)
    obtain ⟨e, a, b⟩ := pA Ψ h
    refine ⟨_, a.mul isLaurentInNegPow_residueCard_cpow, b.mono fun s c => ?_⟩
    rw [Pi.mul_apply, c, hr, eval_mul, eval_X]; linear_combination Ψ s * eval (Xs v s) r * residueCard_cpow_mul_negPow (v := v) s
  have sX : ∀ Ψ ∈ Submodule.span ℂ 𝓘, ∃ Ψ' ∈ Submodule.span ℂ 𝓘, ∀ᶠ s in lR, Ψ' s = Xs v s * Ψ s := fun Ψ h => by
    induction h using Submodule.span_induction with
    | mem x h => exact h3 x h
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add x y _ _ a b =>
      obtain ⟨_, a1, a2⟩ := a; obtain ⟨_, b1, b2⟩ := b
      exact ⟨_, add_mem a1 b1, (a2.and b2).mono fun s c => by simp [c.1, c.2, mul_add]⟩
    | smul c x _ a => obtain ⟨_, a1, a2⟩ := a; exact ⟨_, Submodule.smul_mem _ c a1, a2.mono fun s c => by simp [c, mul_left_comm]⟩
  have sP : ∀ r : ℂ[X], ∀ Ψ ∈ Submodule.span ℂ 𝓘, ∃ Ψ' ∈ Submodule.span ℂ 𝓘,
      ∀ᶠ s in lR, Ψ' s = r.eval (Xs v s) * Ψ s := fun r Ψ h => by
    induction r using Polynomial.induction_on with
    | C a => exact ⟨_, Submodule.smul_mem _ a h, by simp⟩
    | add x y a b =>
      obtain ⟨_, a1, a2⟩ := a; obtain ⟨_, b1, b2⟩ := b
      exact ⟨_, add_mem a1 b1, (a2.and b2).mono fun s c => by simp [c.1, c.2, add_mul]⟩
    | monomial k a b =>
      obtain ⟨_, a1, a2⟩ := b; obtain ⟨_, b1, b2⟩ := sX _ a1
      exact ⟨_, b1, (a2.and b2).mono fun s c => by simp [c.1, c.2]; ring⟩
  let J : Ideal ℂ[X] :=
    { carrier := {r | ∃ Ψ ∈ Submodule.span ℂ 𝓘, ∀ᶠ s in lR, r.eval (Xs v s) = Ψ s * p.eval (Xs v s)}
      zero_mem' := ⟨0, zero_mem _, by simp⟩
      add_mem' := fun ⟨_, a1, a2⟩ ⟨_, b1, b2⟩ => ⟨_, add_mem a1 b1, (a2.and b2).mono fun s c => by simp [c.1, c.2, add_mul]⟩
      smul_mem' := fun c _ ⟨_, a1, a2⟩ => let ⟨_, b1, b2⟩ := sP c _ a1
        ⟨_, b1, (a2.and b2).mono fun s c => by simp [c.1, c.2, mul_assoc]⟩ }
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal J).principal
  have mJ : ∀ r, r ∈ J ↔ d ∣ r := fun r => by rw [hd]; exact Ideal.mem_span_singleton
  obtain ⟨Ψ0, i0, a, a0, ha⟩ := h2
  obtain ⟨r, hr⟩ := (mJ p).1 ⟨a⁻¹ • Ψ0, Submodule.smul_mem _ _ (Submodule.subset_span i0),
    ha.mono fun s c => by simp [c, a0]⟩
  have u := mn r d hr fun Ψ h => by
    obtain ⟨e, ⟨t, N, a⟩, b⟩ := pA Ψ h
    obtain ⟨_, b1, b2⟩ := sP (X ^ N) Ψ (Submodule.subset_span h)
    obtain ⟨w, hw⟩ := (mJ t).1 ⟨_, b1, (b.and b2).mono fun s c => by simp [← a, c.1, c.2]; ring⟩
    refine ⟨_, (isLaurentPolynomialIn_eval w).mul (La.pow isLaurentInNegPow_residueCard_cpow N), (b.and (poly_ev (v := v) (left_ne_zero_of_mul (hr ▸ p0)))).mono
      fun s c => mul_left_cancel₀ c.2 ?_⟩
    have := a s
    have z : ((qv v : ℂ) ^ s) ^ N * Xs v s ^ N = 1 := by rw [← mul_pow, residueCard_cpow_mul_negPow, one_pow]
    rw [c.1, hw, hr, eval_mul, eval_mul] at this
    simp only [Pi.mul_apply, Pi.pow_apply]
    linear_combination (-((qv v : ℂ) ^ s) ^ N) * this + Ψ s * (eval (Xs v s) d * eval (Xs v s) r) * z
  obtain ⟨Ψ1, b1, b2⟩ := (mJ 1).2 u.dvd
  refine ⟨C (p.eval 0)⁻¹ * p, by simp [c0], A.mul_mem_left _ pA, p.eval 0 • Ψ1, Submodule.smul_mem _ _ b1,
    isLaurentPolynomialIn_const 1, b2.mono fun s c => ?_⟩
  simp only [eval_one, eval_mul, eval_C, Pi.smul_apply, smul_eq_mul, Pi.one_apply] at c ⊢
  rw [c]; field_simp
def nt (t : (Fv F v)ˣ) (z : ℂ) : ℂ := ((‖t.val‖ : ℝ) : ℂ) ^ z
theorem nt_map_mul (t t' : (Fv F v)ˣ) (z) : nt (t * t') z = nt t z * nt t' z := by
  rw [nt, Units.val_mul, norm_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _)]; rfl
theorem nt_eq_one_of_norm_eq_one {t : (Fv F v)ˣ} (h : ‖t.val‖ = 1) (z) : nt t z = 1 := by simp [nt, h]
theorem nt_eq_zpow_of_norm_eq {t : (Fv F v)ˣ} {k : ℤ} (h : ‖t.val‖ = qv v ^ k) (z) : nt t z = ((qv v : ℂ) ^ z) ^ k := by
  rw [nt, h, ← Real.rpow_intCast, ← Complex.cpow_mul_ofReal_nonneg (residueCard_pos₃ v).le, ← Complex.cpow_mul_int, mul_comm]; simp
theorem La_nt_sub (t : (Fv F v)ˣ) (c : ℂ) : La v fun s => nt t (c - s) := by
  obtain ⟨k, hk⟩ := exists_norm_zpow t.ne_zero
  simp only [nt_eq_zpow_of_norm_eq hk, sub_eq_add_neg, Complex.cpow_add _ _ qc0, mul_zpow]
  refine (isLaurentPolynomialIn_const _).mul ?_
  obtain ⟨N, rfl | rfl⟩ := k.eq_nat_or_neg
  · simpa [Xs] using isLaurentPolynomialIn_eval (x := Xs v) (X ^ N)
  · convert La.pow (isLaurentInNegPow_residueCard_cpow (v := v)) N using 2 with s
    simp [Complex.cpow_neg]
end LocalHarmonicAnalysis.MirabolicRankinSelberg
end
end
section
open NumberField IsDedekindDomain Filter Topology Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.MirabolicRankinSelberg
open SymplecticTransfer AdelicSymplecticBasics AutomorphicRepresentationsGL
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {X : Type}
abbrev Rel (v : Pl F) (X : Type) := X → X → X → ℂ → ℂ → (Fv F v)ˣ → Prop
def Sat {E : Type} [AddCommGroup E] [Module ℂ E] (R : Rel v X) (τ : (Fv F v)ˣ →* Module.End ℂ E) (B : X → E) : Prop :=
  ∀ x1 x2 x3 a b t, R x1 x2 x3 a b t → B x1 = a • B x2 + b • τ t (B x3)
def Un (R : Rel v X) (x0 : X) (Q : ℂ[X]) : Prop := ∀ (E : Type) [AddCommGroup E] [Module ℂ E] τ (B : X → E),
  Unr τ → Sat R τ B → B x0 = 0 → ∀ x, aeval (τ (unif v)) Q (B x) = 0
def SatisfiesLinearRelations (R : Rel v X) (ν : (Fv F v)ˣ → ℂ → ℂ) (Ψ : X → ℂ → ℂ) : Prop :=
  ∀ x1 x2 x3 a b t, R x1 x2 x3 a b t → ∀ᶠ s in lR, Ψ x1 s = a * Ψ x2 s + b * ν t s * Ψ x3 s
variable {R : Rel v X} {x0 : X} {Q P Pd : ℂ[X]} {Ψ Ψd : X → ℂ → ℂ} {c : ℂ}
theorem isLaurentInNegPow_eval_and_ne_zero (Q0 : Q ≠ 0) (c : ℂ) : La v (fun s => Q.eval (nt (unif v) (c - s))) ∧
    (fun s => Q.eval (nt (unif v) (c - s))) ≠ 0 := by
  have e : ∀ s, nt (unif v) (c - s) = (qv v : ℂ) ^ (-c) * (qv v : ℂ) ^ s := fun s => by
    rw [nt_eq_zpow_of_norm_eq (k := -1) (by rw [norm_unif, _root_.zpow_neg_one]), _root_.zpow_neg_one, ← Complex.cpow_neg,
      ← Complex.cpow_add _ _ qc0]; congr 1; ring
  have q : (qv v : ℂ) ^ (-c) ≠ 0 := residueCardNegPow_ne_zero c
  refine ⟨?_, fun z => ?_⟩
  · obtain ⟨p, N, h⟩ := (isLaurentPolynomialIn_eval (x := fun s => (qv v : ℂ) ^ s) (Q.comp (C ((qv v : ℂ) ^ (-c)) * Polynomial.X))).symm residueCard_cpow_mul_negPow
    exact ⟨p, N, fun s => by rw [← h]; beta_reduce; rw [e, eval_comp, eval_mul, eval_C, eval_X]⟩
  · obtain ⟨s, hs⟩ := (poly_ev (v := v) Q0).exists
    have := congrFun z (c - s)
    rw [e, ← Complex.cpow_add _ _ qc0, show -c + (c - s) = -s by ring] at this
    exact hs this
theorem rat (Q0 : Q ≠ 0) (U : Un R x0 Q) (h : SatisfiesLinearRelations R (fun t s => nt t (c - s)) Ψ) {a} (h0 : ∀ᶠ s in lR, Ψ x0 s = a) :
    ∃ Q', Q' ≠ 0 ∧ ∀ x, ∃ e, Quot v Q' (Ψ x) e := by
  let S : Submodule ℂ (ℂ → ℂ) :=
    { carrier := {f | ∃ e, La v e ∧ ∀ᶠ s in lR, f s = e s}
      zero_mem' := ⟨_, isLaurentPolynomialIn_const 0, by simp⟩
      add_mem' := fun ⟨_, a1, a2⟩ ⟨_, b1, b2⟩ => ⟨_, a1.add b1, (a2.and b2).mono fun s c => by simp [c.1, c.2]⟩
      smul_mem' := fun c _ ⟨_, a1, a2⟩ => ⟨_, (isLaurentPolynomialIn_const c).mul a1, a2.mono fun s c => by simp [c]⟩ }
  let τ0 : Representation ℂ (Fv F v)ˣ (ℂ → ℂ) :=
    { toFun := fun t => Algebra.lmul ℂ _ fun s => nt t (c - s)
      map_one' := by ext f s; simp [nt]
      map_mul' := fun a b => by ext f s; simp [nt_map_mul, mul_assoc] }
  have i : Jac.Inv τ0 S := fun t _ ⟨_, a1, a2⟩ => ⟨_, (La_nt_sub t c).mul a1, a2.mono fun s c => by simp [τ0, c]⟩
  obtain ⟨⟨p, N, r⟩, r0⟩ := isLaurentInNegPow_eval_and_ne_zero (v := v) Q0 c
  refine ⟨p, fun z => r0 (funext fun s => (mul_eq_zero.1 ((r s).trans (by rw [z, eval_zero]))).resolve_right
    (pow_ne_zero _ (residueCardNegPow_ne_zero s))), fun x => ?_⟩
  have := U _ (Jac.quo τ0 S i) (fun x => S.mkQ (Ψ x)) (fun t e => by
      refine LinearMap.ext fun z => ?_
      obtain ⟨f, rfl⟩ := S.mkQ_surjective z
      exact congrArg S.mkQ (funext fun s => by simp [τ0, nt_eq_one_of_norm_eq_one e]))
    (fun x1 x2 x3 a b t e => (Submodule.Quotient.eq S (y := a • Ψ x2 + b • τ0 t (Ψ x3))).2
      ⟨_, isLaurentPolynomialIn_const 0, (h _ _ _ _ _ _ e).mono fun s c => by simp [τ0, c, mul_assoc]⟩)
    ((Submodule.Quotient.mk_eq_zero S).2 ⟨_, isLaurentPolynomialIn_const a, h0⟩) x
  rw [← map_aeval_of_intertwining S.mkQ (a := τ0 (unif v)) (fun _ => rfl)] at this
  obtain ⟨e, a1, a2⟩ := (Submodule.Quotient.mk_eq_zero S).1 this
  refine ⟨_, quot_iff.2 ⟨a1.mul (isLaurentPolynomialIn_eval (Polynomial.X ^ N)), a2.mono fun s c' => ?_⟩⟩
  have := map_aeval_of_intertwining (LinearMap.proj s : (ℂ → ℂ) →ₗ[ℂ] ℂ) (a := τ0 (unif v))
    (b := algebraMap ℂ _ (nt (unif v) (c - s))) (fun _ => by simp [τ0]) Q (Ψ x)
  rw [aeval_algebraMap_apply, coe_aeval_eq_eval] at this
  simp only [LinearMap.proj_apply, Module.algebraMap_end_apply, smul_eq_mul] at this
  rw [Pi.mul_apply, ← c', this, ← r]; simp; ring
theorem rel_exact {ν} (hν : ∀ t, La v (ν t)) (h : SatisfiesLinearRelations R ν Ψ) {e : X → ℂ → ℂ} (he : ∀ x, Quot v P (Ψ x) (e x))
    {x1 x2 x3 a b t} (r : R x1 x2 x3 a b t) (s) : e x1 s = a * e x2 s + b * ν t s * e x3 s := by
  simp only [quot_iff] at he
  refine congrFun ((he x1).1.ext (((isLaurentPolynomialIn_const a).mul (he x2).1).add (((isLaurentPolynomialIn_const b).mul (hν t)).mul (he x3).1)) ?_) s
  filter_upwards [h _ _ _ _ _ _ r, (he x1).2, (he x2).2, (he x3).2] with s p q1 q2 q3
  simp only [Pi.add_apply, Pi.mul_apply, q1, q2, q3, p]; ring
theorem fe (Q0 : Q ≠ 0) (U : Un R x0 Q) (h : SatisfiesLinearRelations R (fun t s => nt t (c - s)) Ψ)
    (hd : SatisfiesLinearRelations R (fun t s => nt t (s + c - 1)) Ψd) {a} (a0 : a ≠ 0) (h0 : ∀ᶠ s in lR, Ψ x0 s = a)
    (G : GeneratesLFactorIdeal v (Set.range Ψ) P) (Gd : ∀ x, ∃ e, Quot v Pd (Ψd x) e) :
    ∃ ε : ℂ → ℂ, ∀ x e e', Quot v P (Ψ x) e → Quot v Pd (Ψd x) e' → ∀ s, e' (1 - s) = ε s * e s := by
  choose e he using fun x => G.2.1 _ (Set.mem_range_self x)
  choose e' he' using Gd
  have l := fun x => (quot_iff.1 (he x)).1
  have l' := fun x => (quot_iff.1 (he' x)).1.refl
  have nd : ∀ t, La v fun s => nt t (s + c - 1) := fun t => by
    convert (La_nt_sub (v := v) t c).refl using 3; ring
  have k0 : ∀ x, (fun s => e' x (1 - s)) * e x0 = (fun s => e' x0 (1 - s)) * e x := fun x =>
    La.ext ((l' x).mul (l x0)) ((l' x0).mul (l x)) (((isLaurentInNegPow_eval_and_ne_zero (v := v) Q0 c).1.ev (isLaurentInNegPow_eval_and_ne_zero Q0 c).2).mono fun s hs => by
      let τ : (Fv F v)ˣ →* Module.End ℂ ℂ :=
        { toFun := fun t => algebraMap ℂ _ (nt t (c - s))
          map_one' := by simp [nt]
          map_mul' := fun a b => by rw [nt_map_mul, map_mul] }
      have := U ℂ τ (fun x => e' x (1 - s) * e x0 s - e' x0 (1 - s) * e x s) (fun t e => by simp [τ, nt_eq_one_of_norm_eq_one e])
        (fun x1 x2 x3 a b t r => by
          beta_reduce
          rw [rel_exact (La_nt_sub · c) h he r, rel_exact nd hd he' r, show 1 - s + c - 1 = c - s by ring]
          simp [τ]; ring) (sub_self _) x
      rw [show τ (unif v) = algebraMap ℂ _ (nt (unif v) (c - s)) from rfl, aeval_algebraMap_apply, coe_aeval_eq_eval,
        Module.algebraMap_end_apply, smul_eq_mul, mul_eq_zero, sub_eq_zero] at this
      exact this.resolve_left hs)
  have e0 : ∀ᶠ s in lR, e x0 s ≠ 0 := by
    filter_upwards [(quot_iff.1 (he x0)).2, h0, poly_ev (v := v) (P := P) (fun z => by simpa [z] using G.1)] with s p q r
    rw [p, q]; exact mul_ne_zero a0 r
  have k1 : ∀ x y, (fun s => e' x (1 - s)) * e y = (fun s => e' y (1 - s)) * e x := fun x y =>
    La.ext ((l' x).mul (l y)) ((l' y).mul (l x)) (e0.mono fun s hs => mul_right_cancel₀ hs (by
      have p := congrFun (k0 x) s
      have q := congrFun (k0 y) s
      simp only [Pi.mul_apply] at *
      linear_combination e y s * p - e x s * q))
  have k2 : ∀ Φ ∈ Submodule.span ℂ (Set.range Ψ), ∃ f ε : ℂ → ℂ, Quot v P Φ f ∧
      ∀ x s, e' x (1 - s) * f s = ε s * e x s := fun Φ hΦ => by
    simp only [quot_iff]
    induction hΦ using Submodule.span_induction with
    | mem _ m => obtain ⟨y, rfl⟩ := m; exact ⟨e y, _, quot_iff.1 (he y), fun x => congrFun (k1 x y)⟩
    | zero => exact ⟨_, 0, ⟨isLaurentPolynomialIn_const 0, by simp⟩, by simp⟩
    | add _ _ _ _ a b =>
      obtain ⟨f, ε, a, p⟩ := a; obtain ⟨f', ε', b, q⟩ := b
      exact ⟨_, ε + ε', ⟨a.1.add b.1, (a.2.and b.2).mono fun s c => by simp [c.1, c.2, add_mul]⟩,
        fun x s => by simp [mul_add, add_mul, p, q]⟩
    | smul r _ _ a =>
      obtain ⟨f, ε, a, p⟩ := a
      exact ⟨_, r • ε, ⟨(isLaurentPolynomialIn_const r).mul a.1, a.2.mono fun s c => by simp [c, mul_assoc]⟩,
        fun x s => by simp [mul_left_comm _ r, p, mul_assoc]⟩
  obtain ⟨Φ, p, q⟩ := G.2.2
  obtain ⟨f, ε, r, k⟩ := k2 Φ p
  obtain rfl := quot_uniq q r
  refine ⟨ε, fun x g g' p q s => ?_⟩
  rw [quot_uniq p (he x), quot_uniq q (he' x)]; simpa using k x s
theorem exists_lFactor_generator_range (Q0 : Q ≠ 0) (U : Un R x0 Q) (h : SatisfiesLinearRelations R (fun t s => nt t (c - s)) Ψ) {a} (a0 : a ≠ 0)
    (h0 : ∀ᶠ s in lR, Ψ x0 s = a) (hR : ∀ x, ∃ x1 t, ‖t.val‖ = qv v ^ (1 : ℤ) ∧ R x1 x x 0 1 t) :
    ∃ P, GeneratesLFactorIdeal v (Set.range Ψ) P := by
  obtain ⟨Q', p, q⟩ := rat Q0 U h h0
  refine exists_lFactor_generator p (by rintro _ ⟨x, rfl⟩; exact q x) ⟨_, ⟨x0, rfl⟩, a, a0, h0⟩ ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨x1, t, e, r⟩ := hR x
  refine ⟨Xs v c • Ψ x1, Submodule.smul_mem _ _ (Submodule.subset_span ⟨x1, rfl⟩), (h _ _ _ _ _ _ r).mono fun s p => ?_⟩
  beta_reduce at p
  rw [Pi.smul_apply, p, nt_eq_zpow_of_norm_eq e, zpow_one, sub_eq_add_neg, Complex.cpow_add _ _ qc0, smul_eq_mul, show (qv v : ℂ) ^ (-s) = Xs v s from rfl]
  linear_combination Xs v s * Ψ x s * residueCard_cpow_mul_negPow (v := v) c
abbrev GroupLinearRelation (v : Pl F) (m : ℕ) (X : Type) := X → X → X → ℂ → ℂ → GG m v → Prop
def GroupLinearRelation.r {m : ℕ} (R : GroupLinearRelation v m X) : Rel v X := fun x1 x2 x3 a b t =>
  ∃ g, t = Matrix.GeneralLinearGroup.det g ∧ R x1 x2 x3 a b g
theorem nd_eq_nt_det {m : ℕ} (g : GG m v) (z) : E2.nd z g = nt (Matrix.GeneralLinearGroup.det g) z := by
  rw [nt, Matrix.GeneralLinearGroup.val_det_apply]; rfl
theorem quotientZetaIntegral_satisfies_relations {m : ℕ} {R : GroupLinearRelation v m X} {f : X → GG m v → ℂ} (hf : ∀ x, Cv (f x))
    (h : ∀ x1 x2 x3 a b g, R x1 x2 x3 a b g → ∀ k, f x1 k = a * f x2 k + b * f x3 (k * g)) :
    SatisfiesLinearRelations R.r (fun t s => nt t (c - s)) fun x => QuotientZetaIntegral c (f x) := by
  rintro x1 x2 x3 a b _ ⟨g, rfl, r⟩
  simpa only [nd_eq_nt_det] using Zt_linear_quasi_invariant (hf x1) (hf x2) (hf x3) a b c g (h _ _ _ _ _ _ r)
theorem nd_invT_eq_nd_neg {m : ℕ} (g : GG m v) (z) : E2.nd z (invTranspose g) = E2.nd (-z) g := by
  have : E2.nd z (invTranspose g) = E2.nd z g⁻¹ := congrArg (fun x : Fv F v => ((‖x‖ : ℝ) : ℂ) ^ z) (Matrix.det_transpose _)
  refine mul_right_cancel₀ (E2.normDetPow_ne_zero z g) ?_
  rw [this, ← E2.normDetPow_mul, ← E2.normDetPow_add, inv_mul_cancel, neg_add_cancel, E2.normDetPow_zero, E2.normDetPow_of_mem_integralGL _ (one_mem _)]
theorem quotientZetaIntegral_satisfies_dual_relations {m : ℕ} {R : GroupLinearRelation v m X} {f : X → GG m v → ℂ} (hf : ∀ x, Cv (f x))
    (h : ∀ x1 x2 x3 a b g, R x1 x2 x3 a b g → ∀ k, f x1 k = a * f x2 k + b * E2.nd (2 * c - 1) g * f x3 (k * invTranspose g)) :
    SatisfiesLinearRelations R.r (fun t s => nt t (s + c - 1)) fun x => QuotientZetaIntegral c (f x) := by
  rintro x1 x2 x3 a b _ ⟨g, rfl, r⟩
  refine (Zt_linear_quasi_invariant (hf x1) (hf x2) (hf x3) a _ c _ (h _ _ _ _ _ _ r)).mono fun s e => ?_
  beta_reduce
  rw [e, nd_invT_eq_nd_neg, mul_assoc b, ← E2.normDetPow_add, nd_eq_nt_det]; congr 4; ring
end LocalHarmonicAnalysis.MirabolicRankinSelberg
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.MirabolicRankinSelberg
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m : ℕ} {ψ : AddChar (Fv F v) Circle} {c : ℤ}
  {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  {ρ : Representation ℂ (GG n v) V} {ρ' : Representation ℂ (GG m v) V'} {Λ : V →ₗ[ℂ] ℂ} {Λ' : V' →ₗ[ℂ] ℂ}
structure WhittakerFunctionalData (ρ : Representation ℂ (GG n v) V) (ψ : AddChar (Fv F v) Circle) (Λ : V →ₗ[ℂ] ℂ) : Prop where
  c : Continuous ψ
  c1 : ψ ≠ 1
  s : Smooth ρ
  i : Irred ρ
  w : IsWhittakerFunctionalGL ρ ψ Λ
  ne : Λ ≠ 0
def Wf (ρ : Representation ℂ (GG n v) V) (Λ : V →ₗ[ℂ] ℂ) (y : V) (g : GG n v) : ℂ := Λ (ρ g y)
theorem WhittakerFunctionalData.one (S : WhittakerFunctionalData ρ ψ Λ) : ∃ y, Λ y = 1 := by
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 S.ne
  exact ⟨(Λ y)⁻¹ • y, by rw [map_smul]; exact inv_mul_cancel₀ hy⟩
theorem WhittakerFunctionalData.wh {ρ : AutomorphicComparison.Rp (GG n v)} {Λ} (S : WhittakerFunctionalData ρ.π ψ Λ) {W} : W ∈ Wh ρ ψ ↔ ∃ y, W = Wf ρ.π Λ y :=
  ⟨fun ⟨l, a, y, e⟩ => let ⟨c, hc⟩ := whittaker_functional_unique S.c S.c1 S.s S.i S.w a S.ne
    ⟨c • y, e.trans (funext fun g => by simp [hc, Wf])⟩, fun ⟨y, e⟩ => ⟨Λ, S.w, y, e⟩⟩
theorem WhittakerFunctionalData.cont (S : WhittakerFunctionalData ρ ψ Λ) (y) : Continuous (Wf ρ Λ y) := ((orb_lc S.s y).comp Λ).continuous
theorem WhittakerFunctionalData.uni (S : WhittakerFunctionalData ρ ψ Λ) {u} (hu : UniT u) (y g) : Wf ρ Λ y (u * g) = ψ (supA u.val) * Wf ρ Λ y g := by
  rw [Wf, pi_mul, S.w u hu]; rfl
theorem WhittakerFunctionalData.gauge (S : WhittakerFunctionalData ρ ψ Λ) (y) : Gauge (Wf ρ Λ y) :=
  let ⟨_, h⟩ := exists_conductor ψ S.c S.c1; MirabolicRankinSelberg.gauge h (admissible_of_smooth_irreducible_GL v ρ S.s S.i) S.w y
theorem exists_whittakerFunctionalData_of_generic {ρ : AutomorphicComparison.Rp (GG n v)} (hc : Continuous ψ) (h1 : ψ ≠ 1) (g : ρ.Good) (h : Generic ρ ψ) :
    ∃ Λ, WhittakerFunctionalData ρ.π ψ Λ := by
  obtain ⟨_, ⟨Λ, a, y, rfl⟩, b⟩ := h
  exact ⟨Λ, hc, h1, g.1, g.2, a, by rintro rfl; exact b rfl⟩
theorem WhittakerFunctionalData.flip (S : WhittakerFunctionalData ρ ψ Λ) : WhittakerFunctionalData ρ ψ⁻¹ (Λ ∘ₗ ρ (dSign n _)) :=
  ⟨cont_inv S.c, inv_ne_one.2 S.c1, S.s, S.i, fun u hu y => by
    rw [LinearMap.comp_apply, ← pi_mul, ← inv_mul_cancel_right (dSign n _ * u) (dSign n _), pi_mul,
      S.w (dSign n _ * u * (dSign n _)⁻¹) (hu.conj_diagonalGL _), superdiagonalSum_signDiagonal_conj, AddChar.inv_apply]; rfl, fun e => S.ne (by
    ext y; simpa [Jac.pi_inv'] using LinearMap.congr_fun e (ρ (dSign n _)⁻¹ y))⟩
def iT (n : ℕ) (v : Pl F) : GG n v ≃* GG n v where
  toFun := invTranspose
  invFun := invTranspose
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' a b := Units.ext (by simp only [invTranspose, _root_.mul_inv_rev, Units.val_mul, transpose_mul])
theorem inverseTranspose_mul₃ (a b : GG n v) : invTranspose (a * b) = invTranspose a * invTranspose b := (iT n v).map_mul a b
theorem inverseTranspose_one₃ : invTranspose (1 : GG n v) = 1 := (iT n v).map_one
theorem toGL_eq {M} {g : GG n v} (h : g.val = M) : AutomorphicRepresentationsGL.toGL M = g :=
  Units.ext ((Classical.epsilon_spec (p := fun x : GG n v => x.val = M) ⟨g, h⟩).trans h.symm)
def tρ (ρ : Representation ℂ (GG n v) V) : Representation ℂ (GG n v) V := ρ.comp (iT n v).toMonoidHom
theorem tρ_app (g) : tρ ρ g = ρ (invTranspose g) := rfl
theorem tρ_app' (g) : ρ g = tρ ρ (invTranspose g) := rfl
def tΛ (ρ : Representation ℂ (GG n v) V) (Λ : V →ₗ[ℂ] ℂ) : V →ₗ[ℂ] ℂ := Λ ∘ₗ ρ (Jn n _)
theorem tilde_Wf (y) : tilde (Wf ρ Λ y) = Wf (tρ ρ) (tΛ ρ Λ) y := funext fun g => by
  rw [tilde, toGL_eq (M := (g⁻¹).valᵀ) (g := invTranspose g) rfl, Wf, pi_mul]; rfl
theorem rt_Wf_eq_Wf_apply (y g) : rt g (Wf ρ Λ y) = Wf ρ Λ (ρ g y) := funext fun h => by simp [rt, Wf]
theorem WhittakerFunctionalData.tilde_whittakerData (S : WhittakerFunctionalData ρ ψ Λ) : WhittakerFunctionalData (tρ ρ) ψ⁻¹ (tΛ ρ Λ) :=
  ⟨cont_inv S.c, inv_ne_one.2 S.c1, Jac.smooth_comp S.s _ (Units.continuous_iff.2
    ⟨Units.continuous_coe_inv.matrix_transpose, Units.continuous_val.matrix_transpose⟩), GelfandKazhdan.irred_comp _ S.i,
    fun u hu y => by
      rw [tΛ, LinearMap.comp_apply, tρ_app, ← pi_mul, show Jn n _ * invTranspose u = starGL u * Jn n _ by
        rw [starGL_eq, mul_assoc _ (Jn n _), Jn_mul_self_eq_one, mul_one], pi_mul, S.w _ hu.star, superdiagonalSum_starGL hu,
        AddChar.inv_apply]; rfl, fun e => S.ne (by
    ext y; simpa [tΛ, Jac.pi_inv'] using LinearMap.congr_fun e (ρ (Jn n _)⁻¹ y))⟩
theorem chain {ν : Fin n → ℤ} {c : ℕ} (h : ∀ i j : Fin n, j.val = i + 1 → ν j - c ≤ ν i) (d : ℕ) :
    ∀ i j : Fin n, j.val = i + d → ν j - c * d ≤ ν i := by
  induction d with
  | zero => intro i j e; rw [show j = i from Fin.ext e]; simp
  | succ d ih =>
    intro i j e
    have := ih i ⟨i + d, by omega⟩ rfl
    have := h ⟨i + d, by omega⟩ j (by simp; omega)
    push_cast; linarith
theorem emb_K (h : m ≤ n) {k : GG m v} (hk : k ∈ IntegralGLSubgroup v (Fin m)) : emb h k ∈ IntegralGLSubgroup v (Fin n) :=
  mem_integralGL_iff_norm_det.2 ⟨fun a b => by
    rw [emb_val, upperLeftEmbedMatrix_apply]; split_ifs
    · exact (mem_integralGLSubgroup.1 hk).1 _ _
    · exact IsIntegralMatrix₃.one a b, by rw [emb_det, norm_det_integralGLSubgroup hk]⟩
def ext (n : ℕ) (μ : Fin m → ℤ) (a : Fin n) : ℤ := if h : a.val < m then μ ⟨a, h⟩ else 0
theorem emb_t (h : m ≤ n) (μ : Fin m → ℤ) : emb h (tμ m v μ) = tμ n v (ext n μ) := Units.ext (Matrix.ext fun a b => by
  rw [emb_val, upperLeftEmbedMatrix_apply]
  simp only [tμ, diagonalGL_val, diagonal_apply, one_apply, ext, Fin.ext_iff]
  split_ifs <;> first | rfl | omega)
theorem ext_sum (h : m ≤ n) (μ : Fin m → ℤ) : ∑ a, (ext n μ a).natAbs = ∑ i, (μ i).natAbs :=
  (Finset.sum_of_injOn (Fin.castLE h) (Fin.castLE_injective h).injOn (by simp) (fun a _ e => by
    rw [ext, dif_neg fun c => e ⟨⟨a, c⟩, by simp, rfl⟩]; rfl) fun a _ => by simp [ext]).symm
theorem bd_mul {a b C C' A A' : ℝ} {N : ℕ} (h : a ≤ C * A ^ N) (h' : b ≤ C' * A' ^ N) (a0 : 0 ≤ a) (b0 : 0 ≤ b) :
    a * b ≤ C * C' * (A * A') ^ N :=
  (mul_le_mul h h' b0 (a0.trans h)).trans_eq (by rw [mul_pow]; ring)
def f0 (ρ : Representation ℂ (GG n v) V) (Λ : V →ₗ[ℂ] ℂ) (ρ' : Representation ℂ (GG m v) V') (Λ' : V' →ₗ[ℂ] ℂ)
    (h : m ≤ n) (x : V × V') (g : GG m v) : ℂ := Wf ρ Λ x.1 (emb h g) * Wf ρ' Λ' x.2 g
theorem convergent_f0 (S : WhittakerFunctionalData ρ ψ Λ) (S' : WhittakerFunctionalData ρ' ψ⁻¹ Λ') (h : m < n) (x) : Cv (f0 ρ Λ ρ' Λ' h.le x) := by
  obtain ⟨c, C, A, A1, a⟩ := S.gauge x.1
  obtain ⟨c', C', A', A1', a'⟩ := S'.gauge x.2
  refine ⟨((S.cont _).comp (emb_cont _)).mul (S'.cont _), fun u hu g => ?_, c * m, C * C', A * A',
    one_le_mul_of_one_le_of_one_le A1 A1', fun μ k hk => ⟨fun z i => ?_, ?_⟩⟩
  · rw [f0, map_mul, S.uni (emb_uni _ hu), S'.uni hu, emb_sup, mul_mul_mul_comm, mul_comm (ψ _ : ℂ), inv_mul_val,
      one_mul]; rfl
  · have := chain ((a _ _ (emb_K h.le hk)).1 (by rw [← emb_t h.le, ← map_mul]; exact left_ne_zero_of_mul z))
      (m - i) (i.castLE h.le) ⟨m, h⟩ (by simp)
    have l : c * (m - i) ≤ c * m := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    simp only [ext, lt_irrefl, dif_neg, not_false_eq_true, Fin.val_castLE, i.2, dif_pos, ← Nat.cast_mul] at this
    exact le_trans (by omega) this
  · rw [f0, norm_mul, map_mul, emb_t]
    exact bd_mul (ext_sum h.le μ ▸ (a _ _ (emb_K h.le hk)).2) (a' μ k hk).2 (norm_nonneg _) (norm_nonneg _)
def fE (ρ : Representation ℂ (GG n v) V) (Λ : V →ₗ[ℂ] ℂ) (ρ' : Representation ℂ (GG n v) V') (Λ' : V' →ₗ[ℂ] ℂ)
    (x : V × V' × SchwartzBruhatSpace n v) (g : GG n v) : ℂ := Wf ρ Λ x.1 g * Wf ρ' Λ' x.2.1 g * x.2.2.1 (eA n _ ᵥ* g.val)
theorem convergent_fE {ρ : Representation ℂ (GG (n + 1) v) V} {ρ' : Representation ℂ (GG (n + 1) v) V'}
    (S : WhittakerFunctionalData ρ ψ Λ) (S' : WhittakerFunctionalData ρ' ψ⁻¹ Λ') (x) : Cv (fE ρ Λ ρ' Λ' x) := by
  obtain ⟨c, C, A, A1, a⟩ := S.gauge x.1
  obtain ⟨c', C', A', A1', a'⟩ := S'.gauge x.2.1
  obtain ⟨l, hl⟩ := exists_bound_support_SB x.2.2
  obtain ⟨B, hB⟩ := x.2.2.2.1.continuous.bounded_above_of_compact_support x.2.2.2.2
  refine ⟨((S.cont _).mul (S'.cont _)).mul (x.2.2.2.1.continuous.comp
    (continuous_const.matrix_vecMul Units.continuous_val)), fun u hu g => ?_, c * n + l.toNat, C * C' * B, A * A' * 1,
    by rw [mul_one]; exact one_le_mul_of_one_le_of_one_le A1 A1', fun μ k hk => ⟨fun z i => ?_, ?_⟩⟩
  · rw [fE, S.uni hu, S'.uni hu, mul_mul_mul_comm, mul_comm (ψ _ : ℂ), inv_mul_val, one_mul, Units.val_mul,
      ← vecMul_vecMul, SymplecticTransfer.lastBasisVector_vecMul hu]; rfl
  · have := chain ((a _ _ hk).1 (left_ne_zero_of_mul (left_ne_zero_of_mul z))) (n - i) i (Fin.last n)
      (by have := i.2; simp; omega)
    have l1 : c * (n - i) ≤ c * n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have l2 := not_lt.1 fun e => right_ne_zero_of_mul z (hl _ e)
    rw [Units.val_mul, ← vecMul_vecMul, norm_vecMul_K hk] at l2
    have l3 := (norm_le_pi_norm _ (Fin.last n)).trans l2
    rw [lastBasisVector_vecMul₂, tμ, diagonalGL_val, diagonal_apply_eq, norm_unif_zpow, zpow_le_zpow_iff_right₀ (one_lt_residueCard₇ v)] at l3
    simp only [← Nat.cast_mul] at this
    omega
  · rw [fE, norm_mul, norm_mul]
    exact bd_mul (bd_mul (a μ k hk).2 (a' μ k hk).2 (norm_nonneg _) (norm_nonneg _))
      (by rw [one_pow, mul_one]; exact hB _) (by positivity) (norm_nonneg _)
theorem sgn_ne {ρ : AutomorphicComparison.Rp (GG n v)} (g : ρ.Good) : centralCharacterNegOne ρ ≠ 0 := fun z => by
  obtain ⟨c, hc⟩ := GelfandKazhdan.schur (admissible_of_smooth_irreducible_GL v _ g.1 g.2) g.2 (ρ.π (GeneralLinearGroup.scalar _ (-1))) fun a x => by
    rw [← pi_mul, ← pi_mul, GeneralLinearGroup.scalar_commute]
  have : ρ.π (GeneralLinearGroup.scalar _ (-1)) = centralCharacterNegOne ρ • 1 := Classical.epsilon_spec
    (p := fun c : ℂ => ρ.π (GeneralLinearGroup.scalar _ (-1)) = c • 1)
    ⟨c, by ext x; simpa using hc x⟩
  rw [z, zero_smul] at this
  have n := g.2.1
  obtain ⟨y, hy⟩ := exists_ne (0 : ρ.Y)
  exact hy (Jac.pi_eq_zero.1 (LinearMap.congr_fun this y))
end LocalHarmonicAnalysis.MirabolicRankinSelberg
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Set
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Ms
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.MirabolicRankinSelberg
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin n) (Fv F v)) V} {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}
  {Λ : V →ₗ[ℂ] ℂ}
theorem exists_rankOne_perturbation_norm_det_eq_one {c : Fin n} (i : Fin c) (hi : (i : ℕ) + 1 = c) {s} (hs : s ∈ 𝓝 (1 : GL (Fin n) (Fv F v))) :
    ∃ j : ℕ, 0 < j ∧ ∀ l : Fin c → Fv F v, ‖l‖ ≤ qv v ^ (-j : ℤ) → ∃ k ∈ s, MM c k ∧ ‖k.val.det‖ = 1 ∧
      ∃ a : GL (Fin c) (Fv F v), (∀ u, k * xc c u = xc c (u ᵥ* a.val) * k) ∧ ‖a.val.det‖ = 1 ∧
        a.val *ᵥ Pi.single i 1 = Pi.single i 1 + l ∧
        ∀ u, u ᵥ* a.val = u + (u ⬝ᵥ l) • (Pi.single i 1 : Fin c → Fv F v) := by
  obtain ⟨M, hM⟩ := exists_principalCongruenceSubgroupGL hs
  refine ⟨M + 1, M.succ_pos, fun l hl => ?_⟩
  rw [_root_.zpow_neg, zpow_natCast, ← inv_pow] at hl
  obtain ⟨k, hk, e⟩ := Cong.exists_gl (v := v) (Nat.succ_pos M)
    (g := 1 + vecMulVec (Pi.single (Fin.castLE c.2.le i) 1) (xt c l)) fun a b => by
      rw [add_sub_cancel_left, vecMulVec_apply, norm_mul, xt, Pi.single_apply]
      have := (pow_pos (inv_residueCard_pos₂ v) (M + 1)).le
      split_ifs <;> simp only [norm_one, norm_zero, one_mul, zero_mul, mul_zero, this]
      exact (norm_le_pi_norm l _).trans hl
  have mk : MM c k := fun a b z => by
    rw [e, Matrix.add_apply, vecMulVec_apply]
    rcases z with z | z
    · rw [Pi.single_eq_of_ne (by rintro rfl; simp at z; omega)]; simp
    · rw [xt_eq_zero_of_le z]; simp
  obtain ⟨a, a1, a2, a3⟩ := mk.res
  have n1 := norm_det_K (principalCongruenceSubgroupGL_le₄ _ hk)
  have ea : a.val = 1 + vecMulVec l (Pi.single i 1) := Matrix.ext fun x y => by
    simp [a1, e, vecMulVec_apply, xt, one_apply, Pi.single_apply, eq_comm, mul_comm]
  exact ⟨k, hM k (principalCongruenceSubgroupGL_anti M.le_succ hk), mk, n1, a, a3, a2 ▸ n1,
    by rw [ea, add_mulVec, vecMulVec_mulVec, one_mulVec]; simp, fun u => by simp [ea, vecMul_add, vecMul_vecMulVec]⟩
theorem sum_mul_fundamentalCoweight {c : ℕ} (h : c ≤ n) (f : ℕ → ℤ) : ∑ a : Fin n, f a * om n c a = ∑ a ∈ Finset.range c, f a := by
  simp only [om, mul_ite, mul_one, mul_zero]
  rw [Fin.sum_univ_eq_sum_range (fun a => if a < c then f a else 0), ← Finset.sum_filter]
  congr 1; ext; simp; omega
theorem sum_w (c : ℕ) : ∑ a ∈ Finset.range c, ((n : ℤ) - 2 - 2 * a) = c * (n - 1 - c) := by
  induction c with
  | zero => simp
  | succ c ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
def wt (v : Pl F) (μ : Fin n → ℤ) : ℝ := qv v ^ ∑ a : Fin n, ((n : ℤ) - 2 - 2 * (a : ℕ)) * μ a
theorem wt_pos (μ : Fin n → ℤ) : 0 < wt v μ := zpow_pos (residueCard_pos₃ v) _
theorem wt_add (μ : Fin n → ℤ) (m : ℤ) {c : ℕ} (h : c ≤ n) :
    wt v (m • om n c + μ) = wt v μ * qv v ^ (m * (c * ((n : ℤ) - 1 - c))) := by
  rw [wt, wt, ← zpow_add₀ (residueCard_ne_zero₄ v), ← sum_w, ← sum_mul_fundamentalCoweight h fun a => (n : ℤ) - 2 - 2 * a, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun a _ => by simp; ring
def Y (n r : ℕ) : Set (Fin n → ℤ) :=
  {μ | (∀ a b : Fin n, (a : ℕ) < r → (b : ℕ) < r → μ a = μ b) ∧ ∀ a : Fin n, (a : ℕ) + 1 = n → μ a = 0}
structure WhittakerDescentStage (ψ : AddChar (Fv F v) Circle) (π : Representation ℂ (GL (Fin n) (Fv F v)) V) (Λ : V →ₗ[ℂ] ℂ) (r : ℕ)
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) : Prop where
  psd : IsPositiveSemidefiniteForm B
  inv : ∀ g, IsIdentityOutsideCorner r g → ∀ y y', B (π g y) (π g y') = (‖g.val.det‖ ^ (n - r) : ℝ) * B y y'
  eq : ∀ h, IsUnipotentTrivialOnFirstColumns r h → ∀ w y, B w (π h y) = ψ (supA h.val) * B w y
  ker : ∀ z, B z z = 0 → Λ z = 0
  fin : ∀ y, ∑' μ : Y n r, ENNReal.ofReal (wt v μ.1 * (B (π (tμ n v μ) y) (π (tμ n v μ) y)).re) < ⊤
theorem WhittakerDescentStage.step (W : WhittakerFunctionalData π ψ Λ) {c : Fin n} (c1 : 1 ≤ (c : ℕ)) (H : WhittakerDescentStage ψ π Λ (c + 1) B) : ∃ B', WhittakerDescentStage ψ π Λ c B' := by
  have mq : ∀ g : GL (Fin n) (Fv F v), MM c g → IsIdentityOutsideCorner (c + 1) g := fun g h a b k => h a b (by omega)
  have S : SemidefiniteFourierData ψ π B (xc c) := ⟨W.c, W.c1, W.s, continuous_columnUnipotent₃ c, fun u w => Units.ext (one_add_vecMulVec_extendByZero_mul c u w).symm, H.psd, fun u y y' => by
    rw [H.inv _ (fun a b k => ?_), (uniT_xc c u).det]; · simp
    rw [columnUnipotent_val]; split_ifs with e
    · rw [xt_eq_zero_of_le (show (c : ℕ) ≤ a by subst e; omega), add_zero]
    · simp⟩
  let i : Fin c := ⟨c - 1, by omega⟩
  have hi : (i : ℕ) + 1 = c := by simp only [i]; omega
  have cj : ∀ {k a}, MM c k → ‖k.val.det‖ = 1 → (∀ u, k * xc c u = xc c (u ᵥ* a.val) * k) → IsScalingConjugation₂ π B (xc c) k a 1 :=
    fun mk n1 a3 => ⟨a3, fun y y' => by simp [H.inv _ (mq _ mk), n1]⟩
  have T : Tr π B (xc c) (Pi.single i 1) := fun s hs => by
    obtain ⟨j, -, h⟩ := exists_rankOne_perturbation_norm_det_eq_one i hi hs
    filter_upwards [normClosedBall_mem_nhds (zpow_pos (residueCard_pos₃ v) (-j : ℤ))] with l hl
    obtain ⟨k, a, b, c, d, e, f⟩ := h l hl
    exact ⟨k, a, d, cj b c e, f⟩
  obtain ⟨B', p, D⟩ := S.der T
  refine ⟨B', p, fun g hg y y' => ?_, fun h hh w y => ?_, fun z hz => ?_, fun y => ?_⟩
  · have mg : MM c g := fun a b k => hg a b (by omega)
    obtain ⟨a, a1, a2, a3⟩ := mg.res
    rw [S.der_conj D ⟨a3, H.inv g (mq g mg)⟩ (funext fun j => by
      simp [a1, hg _ _ (.inl (show (c : ℕ) ≤ (Fin.castLE c.2.le i : Fin n) + 1 from hi.ge)), one_apply, Pi.single_apply,
        eq_comm]), a2, ← pow_succ, show n - (c + 1) + 1 = n - c by have := c.2; omega]
  · obtain ⟨u, h', a1, rfl, -⟩ := IsUnipotentTrivialOnFirstColumns.dec hh
    rw [map_mul, Module.End.mul_apply, S.der_tr D, S.der_eq D (H.eq h' a1), superdiagonalSum_mul (uniT_xc c u) a1.1, supA_xc_eq_dotProduct i hi,
      AddChar.map_add_eq_mul, Circle.coe_mul, mul_assoc]
  · obtain ⟨R, a, b⟩ := ((D 1 z z).and (eventually_gt_atTop 0)).exists
    obtain ⟨z1, e1, e2⟩ := S.sq (ξ := Pi.single i 1) R z
    rw [Lat_one] at a
    rw [← a, hz, mul_zero] at e2
    obtain ⟨z2, h2⟩ := ex_int (φ := fun u => (ψ (u ⬝ᵥ Pi.single i 1) : ℂ)⁻¹ • π (xc c u) z)
      (((S.lψ (f := (· ⬝ᵥ Pi.single i 1)) (by fun_prop)).prodMk (S.lc z)).comp fun p => p.1 • p.2) (integralVectorHaar c v)
      (vec_ball_compact R)
    have := H.ker z2 (by rw [← S.psd.rad e2 z2, e1, h2]; simp [GelfandKazhdan.FormFourierCoefficient, NormClosedBall])
    rw [h2, show (fun u => _) = fun _ => Λ z from funext fun u => by
      rw [map_smul, W.w _ (uniT_xc c u), supA_xc_eq_dotProduct i hi, smul_eq_mul, inv_mul_cancel_left₀ (Circle.coe_ne_zero _)],
      setIntegral_const, Complex.real_smul] at this
    exact (mul_eq_zero.1 this).resolve_left (vol_pos (normClosedBall_mem_nhds b) (vec_ball_compact R))
  obtain ⟨j, j0, hj⟩ := exists_rankOne_perturbation_norm_det_eq_one i hi (Jac.smooth_iff.1 W.s y)
  have q := residueCard_pos₃ v
  have dt : ∀ m : ℤ, ‖(tμ n v (m • om n c)).val.det‖ = qv v ^ (-(c * m : ℤ)) := fun m => by
    have := sum_mul_fundamentalCoweight c.2.le fun _ => m
    rw [norm_det_tμ]; simp only [Pi.smul_apply, smul_eq_mul, this]; simp
  obtain ⟨C, hC⟩ := bessel S D (by simp [Pi.norm_single]) j0 (z := fun m => tμ n v (m • om n c))
    (θ := fun m => (qv v ^ (m * (c * ((n : ℤ) - 1 - c))))⁻¹) (fun m => by positivity) fun m => by
      have mt : MM c (tμ n v (m • om n c)) := fun a b z => by
        by_cases e : a = b
        · subst e; simp [tμ, diagonalGL_val, show om n c a = 0 from if_neg (by omega)]
        · simp [tμ, diagonalGL_val, e]
      obtain ⟨a, a1, a2, a3⟩ := mt.res
      refine ⟨a, ⟨a3, fun y y' => ?_⟩, funext fun k => ?_, a2 ▸ dt m⟩
      · rw [H.inv _ (mq _ mt), dt, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_neg]
        have := c.2
        congr 3; rw [show ((n - (c + 1) : ℕ) : ℤ) = n - 1 - c by omega]; ring
      · have : om n c (Fin.castLE c.2.le i) = 1 := if_pos i.2
        simp [a1, tμ, diagonalGL_val, diagonal_apply, Pi.single_apply, eq_comm, this]
  let f : Y n (c + 1) × ℤ → Y n c := fun p => ⟨p.2 • om n c + p.1.1, fun a b x y => by
    simp [om, x, y, p.1.2.1 a b (by omega) (by omega)], fun a x => by
      have := c.2
      simp [om, show ¬ (a : ℕ) < c by omega, p.1.2.2 a x]⟩
  have fs : Function.Surjective f := fun μ => by
    let i' := Fin.castLE c.2.le i
    refine ⟨⟨⟨μ.1 - (μ.1 i' - μ.1 c) • om n c, fun a b x y => ?_, fun a x => ?_⟩, μ.1 i' - μ.1 c⟩,
      Subtype.ext (by simp [f])⟩
    · have : ∀ a : Fin n, (a : ℕ) < c + 1 → (μ.1 - (μ.1 i' - μ.1 c) • om n c) a = μ.1 c := fun a x => by
        by_cases e : (a : ℕ) < c
        · simp [om, e, μ.2.1 a i' e i.2]
        · rw [show a = c from Fin.ext (by omega)]; simp [om]
      rw [this a x, this b y]
    · have := c.2
      simp [om, show ¬ (a : ℕ) < c by omega, μ.2.2 a x]
  refine (ENNReal.tsum_le_tsum_comp_of_surjective fs _).trans_lt ?_
  rw [ENNReal.tsum_prod']
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun μ => ?_) (lt_of_eq_of_lt ENNReal.tsum_mul_left
    (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := |C|)) (H.fin y)))
  refine ENNReal.summable.tsum_le_of_sum_le fun s => ?_
  have := hC (π (tμ n v μ) y) (fun l hl => by
    obtain ⟨k, a, b, c', d, e, f⟩ := hj l hl
    refine ⟨k, d, cj b c' e, ?_, f⟩
    rw [← LB.pi_mul, show k * tμ n v μ = tμ n v μ * k from Units.ext (Matrix.ext fun x y => ?_), LB.pi_mul,
      show π k y = y from a]
    simp only [Units.val_mul, tμ, diagonalGL_val, mul_diagonal, diagonal_mul]
    by_cases z : (c : ℕ) ≤ x ∨ (c : ℕ) ≤ y
    · rw [b x y z, one_apply]; split_ifs with e <;> simp [*]
    · rw [μ.2.1 x y (by omega) (by omega), mul_comm]) s
  rw [← ENNReal.ofReal_sum_of_nonneg fun m _ => mul_nonneg (wt_pos _).le (p.pos _), ← ENNReal.ofReal_mul (abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [f, wt_add _ _ c.2.le, tμ_add, LB.pi_mul, mul_assoc, ← Finset.mul_sum, inv_inv] at this ⊢
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (this.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (H.psd.pos _))) (wt_pos _).le
theorem sq_fin (hn : 0 < n) (W : WhittakerFunctionalData π ψ Λ) (p : IsPositiveSemidefiniteForm B) (pd : ∀ z, B z z = 0 → z = 0)
    (inv : ∀ g y y', B (π g y) (π g y') = B y y') (y) :
    ∑' μ : Y n 1, ENNReal.ofReal (wt v μ.1 * ‖Λ (π (tμ n v μ) y)‖ ^ 2) < ⊤ := by
  have : ∀ k, k ≤ n - 1 → ∃ B, WhittakerDescentStage ψ π Λ (n - k) B := fun k => by
    induction k with
    | zero =>
      have : Subsingleton (Y n (n - 0)) := ⟨fun a b => Subtype.ext (funext fun i => by
        rw [a.2.1 i ⟨n - 1, by omega⟩ i.2 (by simp; omega), b.2.1 i ⟨n - 1, by omega⟩ i.2 (by simp; omega),
          a.2.2 _ (by simp; omega), b.2.2 _ (by simp; omega)])⟩
      have := Fintype.ofFinite (Y n (n - 0))
      exact fun _ => ⟨B, p, fun g _ y y' => by simp [inv], fun h hh w y => by
        rw [show h = 1 from Units.ext (Matrix.ext fun a b => hh.2 a b b.2)]; simp, fun z h => by simp [pd z h],
        fun y => by rw [tsum_fintype]; exact ENNReal.sum_lt_top.2 fun _ _ => ENNReal.ofReal_lt_top⟩
    | succ k ih =>
      intro hk
      obtain ⟨B, H⟩ := ih (by omega)
      exact WhittakerDescentStage.step W (c := ⟨n - (k + 1), by omega⟩) (by simp; omega)
        (by rwa [show n - k = n - (k + 1) + 1 by omega] at H)
  obtain ⟨B, H⟩ := this _ le_rfl
  rw [show n - (n - 1) = 1 by omega] at H
  choose c hc using fun w => whittaker_functional_unique W.c W.c1 W.s W.i W.w (l' := B w)
    (fun u hu y => H.eq u ⟨hu, fun a b l => hu a b (by show (b : ℕ) ≤ a; omega)⟩ w y) W.ne
  obtain ⟨y0, h0⟩ := W.one
  have e0 : B y0 y0 = c y0 := by simp [hc y0, h0]
  have e1 : ∀ z, (B z z).re = (B y0 y0).re * ‖Λ z‖ ^ 2 := fun z => by
    have a := H.psd.symm y0 z
    have b := H.psd.symm y0 y0
    rw [hc z, hc y0] at a
    simp only [LinearMap.smul_apply, h0, smul_eq_mul, mul_one, map_mul, ← e0, ← b] at a
    rw [hc z, LinearMap.smul_apply, smul_eq_mul, a, mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.re_mul_ofReal]
  have p0 : (B y0 y0).re ≠ 0 := fun z => by
    have := H.ker y0 (Complex.ext z (Complex.conj_eq_iff_im.1 (H.psd.symm y0 y0).symm))
    simp [h0] at this
  have p1 := (H.psd.pos y0).lt_of_ne p0.symm
  have := H.fin y
  generalize (B y0 y0).re = r at e1 p1
  simp only [e1, mul_left_comm _ r, ENNReal.ofReal_mul p1.le, ENNReal.tsum_mul_left] at this
  exact ENNReal.lt_top_of_mul_ne_top_right this.ne (by simpa using p1)
end LocalHarmonicAnalysis.Ms
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.MirabolicRankinSelberg
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m : ℕ} {ψ : AddChar (Fv F v) Circle} {c : ℤ}
  {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {Λ : V →ₗ[ℂ] ℂ} {Λ' : V' →ₗ[ℂ] ℂ}
def mkL (f : V → V') (h : ∀ (a b : ℂ) x y, f (a • x + b • y) = a • f x + b • f y) : V →ₗ[ℂ] V' where
  toFun := f
  map_add' x y := by simpa using h 1 1 x y
  map_smul' a x := by simpa using h a 0 x x
theorem exists_norm_det_eq_qv (hm : 0 < m) : ∃ g : GG m v, ‖(GeneralLinearGroup.det g).val‖ = qv v ^ (1 : ℤ) :=
  ⟨tμ m v (Pi.single ⟨0, hm⟩ (-1)), by rw [GeneralLinearGroup.val_det_apply, norm_det_tμ]; simp⟩
variable (ρ : Representation ℂ (GG n v) V) (ρ' : Representation ℂ (GG n v) V') in
def EqualRankLinearRelation : GroupLinearRelation v n (V × V' × SchwartzBruhatSpace n v) := fun x1 x2 x3 a b g =>
  g = 1 ∧ (x1 = (a • x2.1 + b • x3.1, x2.2) ∧ x3.2 = x2.2 ∨
    x1 = (x2.1, a • x2.2.1 + b • x3.2.1, x2.2.2) ∧ x3.1 = x2.1 ∧ x3.2.2 = x2.2.2 ∨
    x1 = (x2.1, x2.2.1, a • x2.2.2 + b • x3.2.2) ∧ x3.1 = x2.1 ∧ x3.2.1 = x2.2.1) ∨
  a = 0 ∧ b = 1 ∧ x1 = (ρ g x3.1, ρ' g x3.2.1, opM g x3.2.2)
variable {ρ : Representation ℂ (GG (n + 1) v) V} {ρ' : Representation ℂ (GG (n + 1) v) V'}
theorem equalRank_integral_satisfies_relations (S : WhittakerFunctionalData ρ ψ Λ) (S' : WhittakerFunctionalData ρ' ψ⁻¹ Λ') :
    SatisfiesLinearRelations (EqualRankLinearRelation ρ ρ').r (fun t s => nt t (0 - s)) fun x => QuotientZetaIntegral 0 (fE ρ Λ ρ' Λ' x) := by
  refine quotientZetaIntegral_satisfies_relations (convergent_fE S S') ?_
  rintro _ ⟨y, y', φ⟩ ⟨z, z', χ⟩ a b g (⟨rfl, ⟨rfl, e⟩ | ⟨rfl, e, e'⟩ | ⟨rfl, e, e'⟩⟩ | ⟨rfl, rfl, rfl⟩) k
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e; simp [fE, Wf]; ring
  · simp only at e e'; simp [fE, Wf, e, e']; ring
  · simp only at e e'; simp [fE, Wf, e, e']; ring
  · simp [fE, Wf, leviOperator_apply]
theorem core_eq (S : WhittakerFunctionalData ρ ψ Λ) (S' : WhittakerFunctionalData ρ' ψ⁻¹ Λ') : ∃ x0 Q a, Q ≠ 0 ∧ Un (EqualRankLinearRelation ρ ρ').r x0 Q ∧ a ≠ 0 ∧
    (∀ᶠ s in lR, QuotientZetaIntegral 0 (fE ρ Λ ρ' Λ' x0) s = a) ∧ ∃ P, GeneratesLFactorIdeal v (Set.range fun x => QuotientZetaIntegral 0 (fE ρ Λ ρ' Λ' x)) P := by
  obtain ⟨c, h⟩ := exists_conductor ψ S.c S.c1
  obtain ⟨y1, e⟩ := S.one
  obtain ⟨y1', e'⟩ := S'.one
  obtain ⟨y0, φ0, Q, Q0, G, K⟩ := res_top S.s S.i S'.s S'.i S.w S'.w
    (res_all h S.c S.c1 S.s S.i S'.s S'.i S.w S'.w e e' n _ _)
  obtain ⟨a, a0, ha⟩ := exists_Zt_eventually_const (convergent_fE S S' (y0, y1', φ0)) G 0
  have U : Un (EqualRankLinearRelation ρ ρ').r (y0, y1', φ0) Q := fun E _ _ τ B u s z x => by
    have l : ∀ x1 x2 x3 a b, EqualRankLinearRelation ρ ρ' x1 x2 x3 a b 1 → B x1 = a • B x2 + b • B x3 := fun x1 x2 x3 a b r => by
      simpa using s _ _ _ _ _ _ ⟨1, rfl, r⟩
    exact K E τ (mkL (fun y => mkL (fun y' => mkL (fun φ => B (y, y', φ))
      fun a b p q => l _ _ _ _ _ (.inl ⟨rfl, .inr (.inr ⟨rfl, rfl, rfl⟩)⟩))
      fun a b p q => LinearMap.ext fun φ => l _ (_, _, φ) (_, _, φ) _ _ (.inl ⟨rfl, .inr (.inl ⟨rfl, rfl, rfl⟩)⟩))
      fun a b p q => LinearMap.ext₂ fun y' φ => l _ (_, y', φ) (_, y', φ) _ _ (.inl ⟨rfl, .inl ⟨rfl, rfl⟩⟩))
      ⟨S.s, S'.s, u, fun g y y' φ => by
        simpa [mkL] using s _ (y, y', φ) (y, y', φ) _ _ _ ⟨g, rfl, .inr ⟨rfl, rfl, rfl⟩⟩⟩ z x.1 x.2.1 x.2.2
  obtain ⟨g, hg⟩ := exists_norm_det_eq_qv (v := v) (Nat.succ_pos n)
  exact ⟨_, Q, a, Q0, U, a0, ha, exists_lFactor_generator_range Q0 U (equalRank_integral_satisfies_relations S S') a0 ha fun x => ⟨_, _, hg, g, rfl, .inr ⟨rfl, rfl, rfl⟩⟩⟩
theorem equalRank_integral_eq_quotientZetaIntegral (y y') (φ : SchwartzBruhatSpace (n + 1) v) : PsiE (Wf ρ Λ y) (Wf ρ' Λ' y') φ.1 = QuotientZetaIntegral 0 (fE ρ Λ ρ' Λ' (y, y', φ)) :=
  funext fun s => by simp only [QuotientZetaIntegral, sub_zero]; rfl
theorem le_eq {ρ ρ' : AutomorphicComparison.Rp (GG (n + 1) v)} {Λ Λ'} (S : WhittakerFunctionalData ρ.π ψ Λ) (S' : WhittakerFunctionalData ρ'.π ψ⁻¹ Λ') :
    ∃ P Pd ε, LEpsilonFactorsOfEq ρ ρ' ψ P Pd ε := by
  obtain ⟨c, h⟩ := exists_conductor ψ S.c S.c1
  obtain ⟨x0, Q, a, Q0, U, a0, ha, P, G⟩ := core_eq S S'
  obtain ⟨-, -, -, -, -, -, -, Pd, Gd⟩ := core_eq S.tilde_whittakerData S'.tilde_whittakerData
  let H : SchwartzBruhatEnd (n + 1) v := ((selfDualVolume₂ ψ ^ (n + 1) : ℝ) : ℂ) • Cond.W h
  have hH : ∀ φ : SchwartzBruhatSpace (n + 1) v, hat ψ φ.1 = (H φ).1 := fun _ => rfl
  obtain ⟨ε, hε⟩ := fe Q0 U (equalRank_integral_satisfies_relations S S') (Pd := Pd)
    (Ψd := fun x => QuotientZetaIntegral 0 (fE (tρ ρ.π) (tΛ ρ.π Λ) (tρ ρ'.π) (tΛ ρ'.π Λ') (x.1, x.2.1, H x.2.2)))
    (quotientZetaIntegral_satisfies_dual_relations (fun x => convergent_fE S.tilde_whittakerData S'.tilde_whittakerData _) (by
      rintro _ ⟨y, y', φ⟩ ⟨z, z', χ⟩ a b g (⟨rfl, ⟨rfl, e⟩ | ⟨rfl, e, e'⟩ | ⟨rfl, e, e'⟩⟩ | ⟨rfl, rfl, rfl⟩) k
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e; simp [fE, Wf, inverseTranspose_one₃, E2.nd]; ring
      · simp only at e e'; simp [fE, Wf, e, e', inverseTranspose_one₃, E2.nd]; ring
      · simp only at e e'; simp [fE, Wf, e, e', inverseTranspose_one₃, E2.nd]; ring
      · have := LinearMap.congr_fun (Cond.weylOperator_mul_leviOperator h g) χ
        simp only [Module.End.mul_apply, LinearMap.smul_apply] at this
        simp only [fE, Wf, tρ_app' (ρ := ρ.π) g, tρ_app' (ρ := ρ'.π) g, H, LinearMap.smul_apply, this, pi_mul,
          Submodule.coe_smul, Pi.smul_apply, leviOperator_apply, Units.val_mul, vecMul_vecMul, smul_eq_mul, E2.nd,
          mul_zero, zero_sub, Complex.cpow_neg_one, Complex.ofReal_inv]
        ring)) a0 ha G fun x => Gd.2.1 _ ⟨_, rfl⟩
  have sg := pow_ne_zero (n + 1 - 1) (sgn_ne ⟨S'.s, S'.i⟩)
  refine ⟨P, Pd, fun s => ε s / centralCharacterNegOne ρ' ^ (n + 1 - 1), ?_, ?_, fun W hW W' hW' Φ hΦ e e' p q s => ?_⟩
  · convert G; ext Ψ
    simp only [S.wh, S'.wh, Set.mem_ofPred_eq, Set.mem_range]
    exact ⟨by rintro ⟨_, ⟨y, rfl⟩, _, ⟨y', rfl⟩, Φ, hΦ, rfl⟩; exact ⟨_, (equalRank_integral_eq_quotientZetaIntegral y y' ⟨Φ, hΦ⟩).symm⟩,
      by rintro ⟨⟨y, y', φ⟩, rfl⟩; exact ⟨_, ⟨y, rfl⟩, _, ⟨y', rfl⟩, _, φ.2, (equalRank_integral_eq_quotientZetaIntegral y y' φ).symm⟩⟩
  · convert Gd; ext Ψ
    simp only [S.wh, S'.wh, Set.mem_ofPred_eq, Set.mem_range]
    exact ⟨by rintro ⟨_, ⟨y, rfl⟩, _, ⟨y', rfl⟩, Φ, hΦ, rfl⟩; exact ⟨_, by
        rw [tilde_Wf, tilde_Wf]; exact (equalRank_integral_eq_quotientZetaIntegral y y' ⟨Φ, hΦ⟩).symm⟩,
      by rintro ⟨⟨y, y', φ⟩, rfl⟩; exact ⟨_, ⟨y, rfl⟩, _, ⟨y', rfl⟩, _, φ.2, by
        rw [tilde_Wf, tilde_Wf]; exact (equalRank_integral_eq_quotientZetaIntegral y y' φ).symm⟩⟩
  · obtain ⟨y, rfl⟩ := S.wh.1 hW
    obtain ⟨y', rfl⟩ := S'.wh.1 hW'
    rw [tilde_Wf, tilde_Wf, hH ⟨Φ, hΦ⟩, equalRank_integral_eq_quotientZetaIntegral] at q
    rw [mul_div_cancel₀ _ sg]
    exact hε (y, y', ⟨Φ, hΦ⟩) e e' (equalRank_integral_eq_quotientZetaIntegral y y' ⟨Φ, hΦ⟩ ▸ p) q s
end LocalHarmonicAnalysis.MirabolicRankinSelberg
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.MirabolicRankinSelberg
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL
section alg
variable {A : Type} [CommRing A] {j m n : ℕ}
def ShiftedInclusionMatrix (A : Type) [CommRing A] (n m j : ℕ) : Matrix (Fin n) (Fin j) A := of fun a i => if (a : ℕ) = m + i then 1 else 0
theorem shiftedInclusionMatrix_mul_apply {κ : Type} (X : Matrix (Fin j) κ A) (a : Fin n) (b) :
    (ShiftedInclusionMatrix A n m j * X) a b = if h : m ≤ a.val ∧ a.val - m < j then X ⟨a - m, h.2⟩ b else 0 := by
  simp only [mul_apply, ShiftedInclusionMatrix, of_apply, ite_mul, one_mul, zero_mul]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨a - m, h.2⟩ (fun i _ e => if_neg fun c => e (Fin.ext (by simp; omega))) (by simp),
      if_pos (by simp; omega)]
  · exact Finset.sum_eq_zero fun i _ => if_neg (by have := i.2; omega)
theorem PtQ (h : m ≤ n) : (LeadingInclusionMatrix A n m)ᵀ * ShiftedInclusionMatrix A n m j = 0 := Matrix.ext fun a b => by
  rw [leadingInclusionMatrix_transpose_mul_apply h]; exact if_neg (by have := a.2; simp; omega)
def lM (n : ℕ) (x : Matrix (Fin j) (Fin m) A) : Matrix (Fin n) (Fin n) A := ShiftedInclusionMatrix A n m j * x * (LeadingInclusionMatrix A n m)ᵀ
theorem lowerBlockMatrix_apply (x : Matrix (Fin j) (Fin m) A) (a b : Fin n) : lM n x a b =
    if h : b.val < m ∧ m ≤ a.val ∧ a.val - m < j then x ⟨a - m, h.2.2⟩ ⟨b, h.1⟩ else 0 := by
  rw [lM, mul_leadingInclusionMatrix_transpose_apply]
  by_cases e : b.val < m
  · rw [dif_pos e, shiftedInclusionMatrix_mul_apply]; simp [e]
  · simp [e]
theorem lowerBlockMatrix_add (x y : Matrix (Fin j) (Fin m) A) : lM n (x + y) = lM n x + lM n y := by
  simp [lM, Matrix.mul_add, Matrix.add_mul]
theorem one_add_lowerBlockMatrix_mul (h : m ≤ n) (x y : Matrix (Fin j) (Fin m) A) : (1 + lM n x) * (1 + lM n y) = 1 + lM n (x + y) := by
  have : lM n x * lM n y = 0 := by
    rw [lM, lM, Matrix.mul_assoc, Matrix.mul_assoc _ y, ← Matrix.mul_assoc _ (ShiftedInclusionMatrix A n m j), PtQ h]; simp
  rw [mul_add, add_mul, add_mul, this, lowerBlockMatrix_add]; simp; abel
def lw (h : m ≤ n) (x : Matrix (Fin j) (Fin m) A) : GL (Fin n) A :=
  ⟨1 + lM n x, 1 + lM n (-x), by rw [one_add_lowerBlockMatrix_mul h]; simp [lM], by rw [one_add_lowerBlockMatrix_mul h]; simp [lM]⟩
theorem lowerUnipotent_val₃ (h : m ≤ n) (x : Matrix (Fin j) (Fin m) A) : (lw h x).val = 1 + lM n x := rfl
theorem lowerUnipotent_add₃ (h : m ≤ n) (x y : Matrix (Fin j) (Fin m) A) : lw h (x + y) = lw h x * lw h y :=
  Units.ext (one_add_lowerBlockMatrix_mul h x y).symm
theorem lowerUnipotent_zero₃ (h : m ≤ n) : lw h (0 : Matrix (Fin j) (Fin m) A) = 1 := Units.ext (by simp [lowerUnipotent_val₃, lM])
theorem embed_mul_lowerUnipotent_val (h : m ≤ n) (g : GL (Fin m) A) (x : Matrix (Fin j) (Fin m) A) :
    (emb h g * lw h x).val = upperLeftEmbedMatrix n g.val + lM n x := by
  rw [Units.val_mul, emb_val, lowerUnipotent_val₃, mul_add, mul_one, upperLeftEmbedMatrix, add_mul, one_mul, lM, Matrix.mul_assoc _ (LeadingInclusionMatrix A n m)ᵀ,
    Matrix.mul_assoc (ShiftedInclusionMatrix A n m j), ← Matrix.mul_assoc (LeadingInclusionMatrix A n m)ᵀ, PtQ h]; simp
theorem lw_mul_emb (h : m ≤ n) (g : GL (Fin m) A) (x : Matrix (Fin j) (Fin m) A) :
    lw h x * emb h g = emb h g * lw h (x * g.val) := Units.ext (by
  have : (LeadingInclusionMatrix A n m)ᵀ * upperLeftEmbedMatrix n g.val = g.val * (LeadingInclusionMatrix A n m)ᵀ := by
    rw [upperLeftEmbedMatrix, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, PtP h]; simp [Matrix.sub_mul]
  rw [embed_mul_lowerUnipotent_val, Units.val_mul, lowerUnipotent_val₃, emb_val, add_mul, one_mul, lM, lM, Matrix.mul_assoc, this]
  simp only [Matrix.mul_assoc])
theorem emb_mul_lw_mul_eq_mul_emb_mul_lw (h : m ≤ n) {N : GL (Fin n) A} {B : Matrix (Fin j) (Fin j) A} (h1 : (LeadingInclusionMatrix A n m)ᵀ * N.val = (LeadingInclusionMatrix A n m)ᵀ)
    (h2 : N.val * LeadingInclusionMatrix A n m = LeadingInclusionMatrix A n m) (h3 : N.val * ShiftedInclusionMatrix A n m j * B = ShiftedInclusionMatrix A n m j) (g : GL (Fin m) A)
    (x : Matrix (Fin j) (Fin m) A) : emb h g * lw h x * N = N * (emb h g * lw h (B * x)) := Units.ext (by
  rw [Units.val_mul, Units.val_mul N, embed_mul_lowerUnipotent_val, embed_mul_lowerUnipotent_val]
  simp only [upperLeftEmbedMatrix, lM, add_mul, mul_add, one_mul, mul_one, Matrix.mul_assoc, h1]
  simp only [← Matrix.mul_assoc, h2, h3])
end alg
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m j k : ℕ}
theorem blk_eq (h : m ≤ n) (g : GG m v) (x : Fin j → Fin m → Fv F v) : blk n g x = emb h g * lw h (of x) :=
  toGL_eq (Matrix.ext fun a b => by
    rw [embed_mul_lowerUnipotent_val, Matrix.add_apply, upperLeftEmbedMatrix_apply, lowerBlockMatrix_apply]
    simp only [of_apply, one_apply, Fin.ext_iff]
    split_ifs <;> first | omega | simp)
theorem continuous_lowerUnipotent₃ (h : m ≤ n) : Continuous fun x : Fin j → Fin m → Fv F v => lw h (of x) :=
  have c : Continuous fun x : Matrix (Fin j) (Fin m) (Fv F v) => 1 + lM n x := by unfold lM; fun_prop
  Units.continuous_iff.2 ⟨c, c.comp (continuous_neg (G := Matrix (Fin j) (Fin m) (Fv F v)))⟩
instance mfB : BorelSpace (Fin j → Fin m → Fv F v) := ⟨rfl⟩
def MatrixNormBall (v : Pl F) (j m : ℕ) (k : ℤ) : Set (Fin j → Fin m → Fv F v) := {x | ∀ a b, ‖x a b‖ ≤ qv v ^ k}
theorem matrixNormBall_eq_closedBall (k : ℤ) : MatrixNormBall v j m k = Metric.closedBall 0 (qv v ^ k) := Set.ext fun x => by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (residueCard_zpow_pos _).le]
  exact forall_congr' fun a => (pi_norm_le_iff_of_nonneg (residueCard_zpow_pos _).le).symm
theorem isCompact_matrixNormBall (k : ℤ) : IsCompact (MatrixNormBall v j m k) := matrixNormBall_eq_closedBall (v := v) k ▸ isCompact_closedBall _ _
theorem isOpen_matrixNormBall (k : ℤ) : IsOpen (MatrixNormBall v j m k) := matrixNormBall_eq_closedBall (v := v) k ▸ IsUltrametricDist.isOpen_closedBall _ (residueCard_zpow_pos k).ne'
def mM (v : Pl F) (j m : ℕ) : Measure (Fin j → Fin m → Fv F v) := normalizedAddHaar _ {x | ∀ a b, ‖x a b‖ ≤ 1}
theorem isAddHaarMeasure_and_matrixNormBall_zero : (mM v j m).IsAddHaarMeasure ∧ mM v j m (MatrixNormBall v j m 0) = 1 := by
  have := normalizedAddHaar_spec (isCompact_matrixNormBall (v := v) (j := j) (m := m) 0) le_rfl (by
    rw [(isOpen_matrixNormBall 0).interior_eq]; exact ⟨0, fun a b => norm_zero.le.trans (residueCard_zpow_pos _).le⟩)
  rwa [show normalizedAddHaar _ (MatrixNormBall v j m 0) = mM v j m by rw [MatrixNormBall, zpow_zero]; rfl] at this
instance : (mM v j m).IsAddHaarMeasure := isAddHaarMeasure_and_matrixNormBall_zero.1
theorem mM_Bx_eq_pow_mul (k : ℤ) : mM v j m (MatrixNormBall v j m k) = ENNReal.ofReal (qv v ^ (j * m * k)) * mM v j m (MatrixNormBall v j m 0) := by
  let e : (Fin j → Fin m → Fv F v) ≃+ (Fin (j * m) → Fv F v) :=
    { toFun := fun x i => x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
      invFun := fun x a b => x (finProdFinEquiv (a, b))
      left_inv := fun x => by funext a b; simp only [Equiv.symm_apply_apply]
      right_inv := fun x => by funext i; simp only [Prod.mk.eta, Equiv.apply_symm_apply]
      map_add' := fun _ _ => rfl }
  have c : Continuous e := continuous_pi fun i => by
    show Continuous fun x : Fin j → Fin m → Fv F v => x _ _
    fun_prop
  have := e.isAddHaarMeasure_map (mM v j m) c (continuous_pi fun a => continuous_pi fun b => continuous_apply _)
  have p : ∀ k : ℤ, e ⁻¹' {x | ‖x‖ ≤ qv v ^ k} = MatrixNormBall v j m k := fun k => Set.ext fun x =>
    (pi_norm_le_iff_of_nonneg (residueCard_zpow_pos _).le).trans ⟨fun h a b => by
      have := h (finProdFinEquiv (a, b))
      rwa [show e x (finProdFinEquiv (a, b)) = x a b from congrFun (congrFun (e.symm_apply_apply x) a) b] at this,
      fun h i => h _ _⟩
  have := vec_ball ((mM v j m).map e) k
  rwa [← zpow_zero (qv v), Measure.map_apply c.measurable (meas_ball _), Measure.map_apply c.measurable (meas_ball _),
    p, p, Nat.cast_mul] at this
theorem int_scale (T : GG k v → (Fin j → Fin m → Fv F v) →+ (Fin j → Fin m → Fv F v)) (hc : ∀ g, Continuous (T g))
    (h1 : ∀ x, T 1 x = x) (hm : ∀ g h x, T (g * h) x = T g (T h x))
    (hK : ∀ κ ∈ IntegralGLSubgroup v (Fin k), ∀ x ∈ MatrixNormBall v j m 0, T κ x ∈ MatrixNormBall v j m 0) (d l : ℤ) (hd : (k : ℤ) * d = j * m * l)
    (ht : ∀ x, T (tμ k v fun _ => 1) x = (unif v ^ l).val • x) (g : GG k v) (f : _ → ℂ) :
    ∫ x, f (T g x) ∂mM v j m = ((‖g.val.det‖ ^ d)⁻¹ : ℝ) * ∫ x, f x ∂mM v j m :=
  integral_of_map
    { toFun := T g, invFun := T g⁻¹, continuous_toFun := hc g, continuous_invFun := hc _
      left_inv := fun x => by rw [← hm, inv_mul_cancel, h1]
      right_inv := fun x => by rw [← hm, mul_inv_cancel, h1] } (by positivity)
    (gl_scale (mM v j m) T hc h1 hm (isOpen_matrixNormBall 0).measurableSet (by rw [isAddHaarMeasure_and_matrixNormBall_zero.2]; simp) (by rw [isAddHaarMeasure_and_matrixNormBall_zero.2]; simp)
      hK d (by
        rw [hd, ← mM_Bx_eq_pow_mul]; congr 1; ext x
        refine forall₂_congr fun a b => ?_
        rw [ht, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, norm_mul, norm_unif_zpow, zpow_zero, _root_.zpow_neg,
          inv_mul_le_one₀ (residueCard_zpow_pos _)]) g) f
theorem t1_val (l : ℤ) : (tμ k v fun _ => l).val = (unif v ^ l).val • (1 : Matrix (Fin k) (Fin k) (Fv F v)) := by
  rw [tμ, diagonalGL_val, smul_one_eq_diagonal]
theorem int_right (g : GG m v) (f : Matrix (Fin j) (Fin m) (Fv F v) → ℂ) :
    ∫ x, f (of x * g.val) ∂mM v j m = ((‖g.val.det‖ ^ j)⁻¹ : ℝ) * ∫ x, f (of x) ∂mM v j m := by
  have := int_scale (v := v) (j := j) (m := m)
    (fun g => AddMonoidHom.mk' (fun x => of.symm (of x * (g⁻¹).val : Matrix (Fin j) (Fin m) (Fv F v))) fun x y => Matrix.add_mul (of x) (of y) _)
    (fun g => by
      show Continuous fun x : Matrix (Fin j) (Fin m) (Fv F v) => x * (g⁻¹).val
      fun_prop) (fun x => by
      show of x * ((1 : GG m v)⁻¹).val = of x
      rw [inv_one, Units.val_one, Matrix.mul_one])
    (fun g h x => by
      show of x * ((g * h)⁻¹).val = of x * (h⁻¹).val * (g⁻¹).val
      rw [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc])
    (fun κ hκ x hx a b => by
      exact (norm_mul_entry_le_nonarchimedean (g := of x) (residueCard_zpow_pos (v := v) 0).le zero_le_one hx (mem_integralGLSubgroup.1 hκ).2 a b).trans_eq (mul_one _))
    (-j) (-1) (by ring) (fun x => by
      show of x * ((tμ m v fun _ => 1)⁻¹).val = _
      rw [← tμ_neg, show (-fun _ => 1 : Fin m → ℤ) = fun _ => -1 from rfl, t1_val, Matrix.mul_smul, Matrix.mul_one]; rfl)
    g⁻¹ fun x => f (of x)
  refine Eq.trans this ?_
  congr 3; simp
theorem int_left (g : GG j v) (hg : ‖g.val.det‖ = 1) (f : Matrix (Fin j) (Fin m) (Fv F v) → ℂ) :
    ∫ x, f (g.val * of x) ∂mM v j m = ∫ x, f (of x) ∂mM v j m := by
  have := int_scale (v := v) (j := j) (m := m)
    (fun g => AddMonoidHom.mk' (fun x => of.symm (g.val * of x : Matrix (Fin j) (Fin m) (Fv F v))) fun x y => Matrix.mul_add _ (of x) (of y))
    (fun g => by
      show Continuous fun x : Matrix (Fin j) (Fin m) (Fv F v) => g.val * x
      fun_prop) (fun x => by
      show (1 : GG j v).val * of x = of x
      rw [Units.val_one, Matrix.one_mul])
    (fun g h x => Matrix.mul_assoc _ _ (of x))
    (fun κ hκ x hx a b => by
      exact (norm_mul_entry_le_nonarchimedean (h := of x) zero_le_one (residueCard_zpow_pos (v := v) 0).le (mem_integralGLSubgroup.1 hκ).1 hx a b).trans_eq (one_mul _))
    m 1 (by ring) (fun x => by
      show (tμ j v fun _ => 1).val * of x = _
      rw [t1_val, Matrix.smul_mul, Matrix.one_mul]; rfl) g fun x => f (of x)
  rw [hg] at this
  exact this.trans (by simp)
end LocalHarmonicAnalysis.MirabolicRankinSelberg
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.MirabolicRankinSelberg
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m j : ℕ} {χ : AddChar (Fv F v) Circle}
  {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GG n v) V} {Λ : V →ₗ[ℂ] ℂ}
theorem embed_lowerUnipotent {c : ℕ} (h : m ≤ c) (h' : c ≤ n) {x : Matrix (Fin j) (Fin m) (Fv F v)}
    (e : ∀ a : Fin j, c ≤ m + a → x a = 0) : emb h' (lw h x) = lw (h.trans h') x := Units.ext (Matrix.ext fun a b => by
  rw [emb_val, upperLeftEmbedMatrix_apply, lowerUnipotent_val₃, lowerUnipotent_val₃, Matrix.add_apply]
  by_cases p : a.val < c ∧ b.val < c
  · rw [dif_pos p, Matrix.add_apply, lowerBlockMatrix_apply, lowerBlockMatrix_apply]; simp only [one_apply, Fin.ext_iff]
  · rw [dif_neg p, lowerBlockMatrix_apply]
    split_ifs with q
    · rw [e _ (by simp; omega)]; exact (add_zero _).symm
    · exact (add_zero _).symm)
theorem row_bd (S : WhittakerFunctionalData ρ χ Λ) (hm : m ≤ n) {r : Fin j} (hr : m + r + 1 < n) (y : V) : ∃ R : ℤ, ∀ g (x : Fin j → Fin m → Fv F v),
    (∀ a : Fin j, r.val + 1 ≤ a → x a = 0) → Wf ρ Λ y (emb hm g * lw hm (of x)) ≠ 0 → ‖x r‖ ≤ qv v ^ R := by
  obtain ⟨c, h⟩ := exists_conductor χ S.c S.c1
  have hc : m ≤ m + r + 1 := by omega
  have lc : IsLocallyConstant fun w : Fin m → Fv F v => ρ (xk hr (LeadingInclusionMatrix (Fv F v) _ m *ᵥ w)) y :=
    ((XD_xk_of_smooth hr S.s).lc y).comp_continuous (continuous_const.matrix_mulVec continuous_id)
  obtain ⟨ε, hε, e⟩ := Metric.eventually_nhds_iff.1 (lc.eventually_eq 0)
  obtain ⟨k, hk⟩ := exists_residueCard_zpow_le (v := v) (half_pos hε)
  refine ⟨c - k, fun g x hx z => not_lt.1 fun l => ?_⟩
  obtain ⟨w, w1, w2⟩ := Cond.exists_dot h l
  have := e (y := w) (by rw [dist_zero_right]; exact (w1.trans hk).trans_lt (half_lt_self hε))
  rw [mulVec_zero, xk_map_zero, map_one, Module.End.one_apply] at this
  have p : emb hm g * lw hm (of x) = emb hr.le (emb hc g * lw hc (of x)) := by
    rw [map_mul, emb_emb, embed_lowerUnipotent hc hr.le (x := of x) fun a l => hx a (by omega)]
  have q := S.uni (uniT_xk hr ((emb hc g * lw hc (of x)).val *ᵥ (LeadingInclusionMatrix (Fv F v) _ m *ᵥ w))) y (emb hr.le (emb hc g * lw hc (of x)))
  rw [← embed_mul_columnUnipotent, Wf, pi_mul, this, ← p, supA_xk_eq_dotProduct, dotProduct_comm, dotProduct_mulVec, dotProduct_mulVec, vecMul_vecMul,
    show eA (m + r + 1) (Fv F v) ᵥ* ((emb hc g * lw hc (of x)).val * LeadingInclusionMatrix (Fv F v) (m + r + 1) m) = x r from funext fun i => by
      have := i.2
      rw [lastBasisVector_vecMul₂, mul_leadingInclusionMatrix_apply hc, embed_mul_lowerUnipotent_val, Matrix.add_apply, upperLeftEmbedMatrix_apply, lowerBlockMatrix_apply, dif_neg (by simp),
        dif_pos (by simp), one_apply_ne (by simp [Fin.ext_iff]; omega), zero_add]
      simp, dotProduct_comm] at q
  exact w2 (Circle.coe_eq_one.1 ((mul_eq_right₀ z).1 q.symm))
theorem x_supp (S : WhittakerFunctionalData ρ χ Λ) (hm : m ≤ n) (hj : m + j < n) (r : ℕ) : ∀ y : V, ∀ᶠ R : ℤ in atTop,
    ∀ g (x : Fin j → Fin m → Fv F v), (∀ a : Fin j, r ≤ a → x a = 0) →
      Wf ρ Λ y (emb hm g * lw hm (of x)) ≠ 0 → x ∈ MatrixNormBall v j m R := by
  induction r with
  | zero =>
    refine fun y => .of_forall fun R g x h _ a b => ?_
    rw [h a (Nat.zero_le _)]; exact norm_zero.le.trans (residueCard_zpow_pos _).le
  | succ r ih =>
    intro y
    by_cases l : r < j
    swap; · exact (ih y).mono fun R h g x _ => h g x fun a e => absurd a.2 (by omega)
    obtain ⟨R1, h1⟩ := row_bd S hm (r := ⟨r, l⟩) (by simp; omega) y
    have fin := Jac.orb_fin S.s ((isCompact_matrixNormBall (j := j) R1).image (continuous_lowerUnipotent₃ hm)) y
    filter_upwards [(eventually_all_finite fin).2 fun y _ => ih y, eventually_ge_atTop R1] with R h2 h3 g x hx z
    have b := h1 g x hx z
    have s : ∀ a, ‖x ⟨r, l⟩ a‖ ≤ qv v ^ R1 := fun a => (norm_le_pi_norm _ a).trans b
    have := h2 _ ⟨_, ⟨Pi.single ⟨r, l⟩ (x ⟨r, l⟩), fun a b => by
      by_cases e : a = ⟨r, l⟩
      · rw [e, Pi.single_eq_same]; exact s b
      · rw [Pi.single_eq_of_ne e]; exact norm_zero.le.trans (residueCard_zpow_pos _).le, rfl⟩, rfl⟩ g (Function.update x ⟨r, l⟩ 0)
      (fun a e => by
        by_cases p : a = ⟨r, l⟩
        · rw [p, Function.update_self]
        · rw [Function.update_of_ne p, hx a (by have : a.val ≠ r := fun c => p (Fin.ext c); omega)]) (by
      rwa [Wf, ← pi_mul, mul_assoc, ← lowerUnipotent_add₃, show of (Function.update x ⟨r, l⟩ 0) + of (Pi.single ⟨r, l⟩ (x ⟨r, l⟩)) =
        of x from funext fun a => by
          show Function.update x ⟨r, l⟩ 0 a + Pi.single (M := fun _ => Fin m → Fv F v) ⟨r, l⟩ (x ⟨r, l⟩) a = x a
          by_cases p : a = ⟨r, l⟩
          · rw [p, Function.update_self, Pi.single_eq_same, zero_add]
          · rw [Function.update_of_ne p, Pi.single_eq_of_ne p, add_zero]])
    intro a b
    by_cases p : a = ⟨r, l⟩
    · rw [p]; exact (s b).trans (residueCard_zpow_mono h3)
    · have := this a b; rwa [Function.update_of_ne p] at this
variable (ρ Λ j) in
def LowerUnipotentIntegral (hm : m ≤ n) (y : V) (g : GG m v) : ℂ := ∫ x, Wf ρ Λ y (emb hm g * lw hm (of x)) ∂mM v j m
theorem psi_eq_quotientZetaIntegral_lowerUnipotentIntegral (ψ) (hm : m ≤ n) (y) (W' : GG m v → ℂ) : PsiJ ψ j (Wf ρ Λ y) W' =
    QuotientZetaIntegral (((n : ℂ) - m) / 2) fun g => (selfDualVolume₂ ψ ^ (j * m) : ℝ) * LowerUnipotentIntegral j ρ Λ hm y g * W' g := funext fun s => by
  simp only [PsiJ, blk_eq hm]; rfl
theorem IJ_zero_eq_Wf (hm : m ≤ n) (y g) : LowerUnipotentIntegral 0 ρ Λ hm y g = Wf ρ Λ y (emb hm g) := by
  have : mM v 0 m Set.univ = 1 := by
    rw [← (isAddHaarMeasure_and_matrixNormBall_zero (v := v) (j := 0) (m := m)).2]; congr 1; exact (Set.eq_univ_of_forall fun x a => a.elim0).symm
  simp only [LowerUnipotentIntegral, show ∀ x : Fin 0 → Fin m → Fv F v, of x = 0 from fun x => funext fun a => a.elim0, lowerUnipotent_zero₃, mul_one,
    integral_const, Measure.real, this]
  simp
theorem lowerUnipotentIntegral_eq_whittakerFunction (S : WhittakerFunctionalData ρ χ Λ) (hm : m ≤ n) (hj : m + j < n) (y) :
    (∃ z, ∀ g, LowerUnipotentIntegral j ρ Λ hm y g = Wf ρ Λ z (emb hm g)) ∧
    ∀ g, Integrable (fun x => Wf ρ Λ y (emb hm g * lw hm (of x))) (mM v j m) := by
  obtain ⟨R, h⟩ := (x_supp S hm hj j y).exists
  replace h := fun g x => h g x fun a e => absurd a.2 (by omega)
  obtain ⟨z, hz⟩ := GelfandKazhdan.ex_int ((orb_lc S.s y).comp_continuous (continuous_lowerUnipotent₃ (j := j) hm)) (mM v j m) (isCompact_matrixNormBall R)
  refine ⟨⟨z, fun g => ?_⟩, fun g => ((S.cont y).comp (continuous_const.mul (continuous_lowerUnipotent₃ hm))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_matrixNormBall R) (h g))⟩
  rw [LowerUnipotentIntegral, ← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by_contra fun c => hx (h g x c)]
  simpa only [Wf, pi_mul, LinearMap.comp_apply, Function.comp] using (hz (Λ ∘ₗ ρ (emb hm g))).symm
theorem lowerUnipotentIntegral_smul_add_smul (S : WhittakerFunctionalData ρ χ Λ) (hm : m ≤ n) (hj : m + j < n) (a b : ℂ) (y y' g) :
    LowerUnipotentIntegral j ρ Λ hm (a • y + b • y') g = a * LowerUnipotentIntegral j ρ Λ hm y g + b * LowerUnipotentIntegral j ρ Λ hm y' g := by
  rw [LowerUnipotentIntegral, LowerUnipotentIntegral, LowerUnipotentIntegral, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (((lowerUnipotentIntegral_eq_whittakerFunction S hm hj y).2 g).const_mul a) (((lowerUnipotentIntegral_eq_whittakerFunction S hm hj y').2 g).const_mul b)]
  simp [Wf]
theorem IJ_apply_emb (hm : m ≤ n) (a y g) :
    LowerUnipotentIntegral j ρ Λ hm (ρ (emb hm a) y) g = ((‖a.val.det‖ ^ j)⁻¹ : ℝ) * LowerUnipotentIntegral j ρ Λ hm y (g * a) := by
  rw [LowerUnipotentIntegral, LowerUnipotentIntegral, ← int_right a fun x => Wf ρ Λ y (emb hm (g * a) * lw hm x)]
  simp only [Wf, ← pi_mul, mul_assoc, lw_mul_emb, map_mul (emb hm)]
theorem IJ_apply_lw (hm : m ≤ n) (x0 : Fin j → Fin m → Fv F v) (y g) :
    LowerUnipotentIntegral j ρ Λ hm (ρ (lw hm (of x0)) y) g = LowerUnipotentIntegral j ρ Λ hm y g := by
  rw [LowerUnipotentIntegral, LowerUnipotentIntegral, ← integral_add_right_eq_self (fun x => Wf ρ Λ y (emb hm g * lw hm (of x))) x0]
  simp only [Wf, ← pi_mul, mul_assoc, ← lowerUnipotent_add₃]; rfl
theorem lowerUnipotentIntegral_unipotent_equivariant (S : WhittakerFunctionalData ρ χ Λ) (hm : m ≤ n) {N : GG n v} (hN : UniT N) (B : GG j v) (hB : ‖B.val.det‖ = 1)
    (h1 : (LeadingInclusionMatrix (Fv F v) n m)ᵀ * N.val = (LeadingInclusionMatrix (Fv F v) n m)ᵀ) (h2 : N.val * LeadingInclusionMatrix (Fv F v) n m = LeadingInclusionMatrix (Fv F v) n m)
    (h3 : N.val * ShiftedInclusionMatrix (Fv F v) n m j * B.val = ShiftedInclusionMatrix (Fv F v) n m j) (y g) :
    LowerUnipotentIntegral j ρ Λ hm (ρ N y) g = χ (supA N.val) * LowerUnipotentIntegral j ρ Λ hm y g := by
  rw [LowerUnipotentIntegral, LowerUnipotentIntegral, ← int_left B hB fun x => Wf ρ Λ y (emb hm g * lw hm x), ← integral_const_mul]
  congr 1; funext x
  rw [← S.uni hN, ← emb_mul_lw_mul_eq_mul_emb_mul_lw hm h1 h2 h3, Wf, Wf, pi_mul _ N]
def sg (hm : m ≤ n) : Equiv.Perm (Fin n) := Function.Involutive.toPerm
  (fun a => if h : a.val < m then a else ⟨n + m - 1 - a, by omega⟩) fun a => by
    have := a.2
    by_cases h : a.val < m
    · simp [h]
    · simp only [h, dif_neg, not_false_eq_true]; rw [dif_neg (by omega)]; exact Fin.ext (by simp; omega)
theorem tailReversal_val (hm : m ≤ n) (a : Fin n) : (sg hm a).val = if a.val < m then a.val else n + m - 1 - a := by
  show (if h : a.val < m then a else ⟨n + m - 1 - a, _⟩ : Fin n).val = _
  split_ifs <;> rfl
theorem weylElement_eq_inv_tailReversal (hm : m ≤ n) : partialLongWeylElement₂ n m v = (permGL _ (sg hm))⁻¹ := toGL_eq (Matrix.ext fun a b => by
  have := permGL_inv_mul (sg hm) (1 : GG n v) a b
  have := a.2
  have := b.2
  simp only [mul_one, Units.val_one, one_apply, Fin.ext_iff, tailReversal_val, of_apply] at *
  rw [‹((permGL _ _)⁻¹).val a b = _›]
  split_ifs <;> first | rfl | omega)
theorem w_conj (hm : m ≤ n) (g : GG n v) (a b) :
    (partialLongWeylElement₂ n m v * g * (partialLongWeylElement₂ n m v)⁻¹).val a b = g.val (sg hm a) (sg hm b) := by
  rw [weylElement_eq_inv_tailReversal hm, inv_inv, mul_permGL, permGL_inv_mul]
theorem w_emb (hm : m ≤ n) (g : GG m v) : partialLongWeylElement₂ n m v * emb hm g = emb hm g * partialLongWeylElement₂ n m v :=
  mul_inv_eq_iff_eq_mul.1 (Units.ext (Matrix.ext fun a b => by
    have := a.2
    have := b.2
    rw [w_conj hm, emb_val, upperLeftEmbedMatrix_apply, upperLeftEmbedMatrix_apply]
    by_cases p : a.val < m ∧ b.val < m
    · simp only [tailReversal_val, p, if_true, and_self, dif_pos]
    · rw [dif_neg p, dif_neg (by simp only [tailReversal_val]; split_ifs <;> omega)]
      simp only [one_apply, EmbeddingLike.apply_eq_iff_eq]))
theorem inverseTranspose_embed (hm : m ≤ n) (g : GG m v) : invTranspose (emb hm g) = emb hm (invTranspose g) := Units.ext (by
  show (upperLeftEmbedMatrix n (g⁻¹).val)ᵀ = upperLeftEmbedMatrix n (g⁻¹).valᵀ
  simp [upperLeftEmbedMatrix, Matrix.mul_assoc, -coe_units_inv])
theorem weylElement_mul_inverseTranspose_transvection (hm : m ≤ n) {a b : Fin n} (h : a ≠ b) (t : Fv F v) : partialLongWeylElement₂ n m v * invTranspose (WhittakerFunctionals.tv h t) =
    WhittakerFunctionals.tv ((sg hm).injective.ne h.symm) (-t) * partialLongWeylElement₂ n m v :=
  mul_inv_eq_iff_eq_mul.1 (Units.ext (Matrix.ext fun p q => by
    rw [w_conj hm, show (invTranspose (WhittakerFunctionals.tv h t)).val _ _ = (WhittakerFunctionals.tv h (-t)).val (sg hm q) (sg hm p) from rfl, WhittakerFunctionals.transvectionGL_val_apply,
      WhittakerFunctionals.transvectionGL_val_apply]
    have i : ∀ x y, x = sg hm y ↔ sg hm x = y := fun x y => by
      rw [← Equiv.symm_apply_eq]; rfl
    simp only [one_apply, EmbeddingLike.apply_eq_iff_eq, i a, i b, eq_comm (a := q), and_comm]))
theorem lowerUnipotentIntegral_transvection₂ (S : WhittakerFunctionalData ρ χ Λ) (hm : m < n) {p q : Fin n} (h : p ≠ q) (h1 : m ≤ p.val) (h2 : p.val + 1 < n)
    (h3 : q.val < m ∨ p < q) (t y g) : LowerUnipotentIntegral (n - m - 1) ρ Λ hm.le (ρ (WhittakerFunctionals.tv h t) y) g =
      χ (supA (WhittakerFunctionals.tv h t).val) * LowerUnipotentIntegral (n - m - 1) ρ Λ hm.le y g := by
  have := q.2
  rcases h3 with l | l
  · rw [GelfandKazhdan.supA_tv_eq_ite_mul, if_neg (by omega), zero_mul, AddChar.map_zero_eq_one, Circle.coe_one, one_mul,
      ← IJ_apply_lw hm.le (Pi.single ⟨p - m, by omega⟩ (Pi.single ⟨q, l⟩ t)) y g]
    congr 3
    refine Units.ext (Matrix.ext fun a b => ?_)
    rw [WhittakerFunctionals.transvectionGL_val_apply, lowerUnipotent_val₃, Matrix.add_apply, lowerBlockMatrix_apply]
    simp only [of_apply, Pi.single_apply, Fin.ext_iff, ite_apply, Pi.zero_apply]
    congr 1; split_ifs <;> first | rfl | omega
  have l' : p.val < q.val := l
  have e1 : ((LeadingInclusionMatrix (Fv F v) n m)ᵀ * (WhittakerFunctionals.tv h t).val : Matrix (Fin m) (Fin n) (Fv F v)) = (LeadingInclusionMatrix (Fv F v) n m)ᵀ := Matrix.ext fun a b => by
    have := a.2
    rw [leadingInclusionMatrix_transpose_mul_apply hm.le, WhittakerFunctionals.transvectionGL_val_apply, if_neg (by simp [Fin.ext_iff]; omega), add_zero]; simp [LeadingInclusionMatrix, one_apply, Fin.ext_iff, eq_comm]
  have e2 : ((WhittakerFunctionals.tv h t).val * LeadingInclusionMatrix (Fv F v) n m : Matrix (Fin n) (Fin m) (Fv F v)) = LeadingInclusionMatrix (Fv F v) n m := Matrix.ext fun a b => by
    have := b.2
    rw [mul_leadingInclusionMatrix_apply hm.le, WhittakerFunctionals.transvectionGL_val_apply, if_neg (by simp [Fin.ext_iff]; omega), add_zero]; simp [LeadingInclusionMatrix, one_apply, Fin.ext_iff]
  have e3 : ∀ a b, ((WhittakerFunctionals.tv h t).val * ShiftedInclusionMatrix (Fv F v) n m (n - m - 1) : Matrix (Fin n) (Fin (n - m - 1)) (Fv F v)) a b =
      (WhittakerFunctionals.tv h t).val a ⟨m + b, by omega⟩ := fun a b => by
    rw [mul_apply, Finset.sum_eq_single ⟨m + b, by omega⟩ (fun i _ e => by
      rw [ShiftedInclusionMatrix, of_apply, if_neg fun c => e (Fin.ext c), mul_zero]) (by simp), ShiftedInclusionMatrix, of_apply, if_pos rfl, mul_one]
  by_cases c : q.val + 1 < n
  · have ne : (⟨p - m, by omega⟩ : Fin (n - m - 1)) < ⟨q - m, by omega⟩ := by simp; omega
    refine lowerUnipotentIntegral_unipotent_equivariant S hm.le (GelfandKazhdan.unitriangular_transvection l t) (WhittakerFunctionals.tv ne.ne t)⁻¹ (by rw [(GelfandKazhdan.unitriangular_transvection ne t).inv.det, norm_one]) e1 e2 ?_ y g
    rw [show ((WhittakerFunctionals.tv h t).val * ShiftedInclusionMatrix (Fv F v) n m (n - m - 1) : Matrix (Fin n) (Fin (n - m - 1)) (Fv F v)) =
      ShiftedInclusionMatrix (Fv F v) n m (n - m - 1) * (WhittakerFunctionals.tv ne.ne t).val from
      Matrix.ext fun a b => ?_, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
    have := b.2
    rw [e3, shiftedInclusionMatrix_mul_apply]
    simp only [WhittakerFunctionals.transvectionGL_val_apply, one_apply, Fin.ext_iff]
    split_ifs <;> first | rfl | omega | exact add_zero _
  · refine lowerUnipotentIntegral_unipotent_equivariant S hm.le (GelfandKazhdan.unitriangular_transvection l t) 1 (by simp) e1 e2 (Matrix.ext fun a b => ?_) y g
    have := b.2
    rw [Units.val_one, Matrix.mul_one, e3, WhittakerFunctionals.transvectionGL_val_apply, if_neg (by simp [Fin.ext_iff]; omega), add_zero]
    simp [ShiftedInclusionMatrix, one_apply, Fin.ext_iff]
end LocalHarmonicAnalysis.MirabolicRankinSelberg
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.MirabolicRankinSelberg
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m k : ℕ} {ψ : AddChar (Fv F v) Circle}
  {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {Λ : V →ₗ[ℂ] ℂ} {Λ' : V' →ₗ[ℂ] ℂ}
theorem xk_single_eq_tv (h : k < n) (i : Fin k) (t : Fv F v) : xk h (Pi.single i t) =
    WhittakerFunctionals.tv (show i.castLE h.le < ⟨k, h⟩ from i.2).ne t := Units.ext (Matrix.ext fun a b => by
  have := i.2
  rw [xk_val_eq_xM, xM_apply_eq_dite, WhittakerFunctionals.transvectionGL_val_apply]
  simp only [Pi.single_apply, one_apply, Fin.ext_iff, Fin.val_castLE]
  split_ifs <;> first | omega | simp)
theorem isUnipotentTrivialColumns_induction (p : GG n v → Prop) (p1 : p 1) (pm : ∀ a b, UniT a → UniT b → p a → p b → p (a * b))
    (pt : ∀ (a b : Fin n) (h : a < b) t, k ≤ b.val → p (WhittakerFunctionals.tv h.ne t)) {w} (hw : IsUnipotentTrivialColumns k w) : p w := by
  have : ∀ d c, c + d = n → k ≤ c → ∀ w, IsUnipotentTrivialColumns c w → p w := fun d => by
    induction d with
    | zero => intro c e _ w h; rwa [eq_one_of_Yk_of_le h (by omega)]
    | succ d ih =>
      intro c e l w h
      have hc : c < n := by omega
      obtain ⟨u, w', a, rfl, -⟩ := exists_xk_mul_Yk_succ hc h
      refine pm _ _ (uniT_xk _ _) a.1 ?_ (ih _ (by omega) (by omega) _ a)
      rw [← Finset.univ_sum_single u]
      exact Finset.sum_induction _ (fun u => p (xk hc u))
        (fun a b x y => columnUnipotent_add hc a b ▸ pm _ _ (uniT_xk _ _) (uniT_xk _ _) x y) (xk_map_zero (A := Fv F v) hc ▸ p1)
        fun i _ => xk_single_eq_tv hc i (u i) ▸ pt _ _ (show i.castLE hc.le < ⟨c, hc⟩ from i.2) _ l
  rcases le_total k n with l | l
  · exact this (n - k) k (by omega) le_rfl w hw
  · rwa [eq_one_of_Yk_of_le hw l]
variable (ψ) (ρ : Representation ℂ (GG n v) V) (ρ' : Representation ℂ (GG m v) V') in
def LowerRankLinearRelation (hm : m < n) : GroupLinearRelation v m (V × V') := fun x1 x2 x3 a b g =>
  g = 1 ∧ (x1 = (a • x2.1 + b • x3.1, x2.2) ∧ x3.2 = x2.2 ∨ x1 = (x2.1, a • x2.2 + b • x3.2) ∧ x3.1 = x2.1 ∨
    b = 0 ∧ ∃ (p q : Fin n) (h : p < q) (t : Fv F v), m + 1 ≤ q.val ∧ a = ψ (supA (WhittakerFunctionals.tv h.ne t).val) ∧
      x1 = (ρ (WhittakerFunctionals.tv h.ne t) x2.1, x2.2)) ∨
  a = 0 ∧ b = 1 ∧ x1 = (ρ (emb hm.le g) x3.1, ρ' g x3.2)
variable {ρ : Representation ℂ (GG n v) V} {ρ' : Representation ℂ (GG m v) V'}
theorem whittakerFunctionOfVector_transvection (S : WhittakerFunctionalData ρ ψ Λ) (hm : m ≤ n) {p q : Fin n} (h : p < q) (t) (l : m + 1 ≤ q.val) (y g) :
    Wf ρ Λ (ρ (WhittakerFunctionals.tv h.ne t) y) (emb hm g) = ψ (supA (WhittakerFunctionals.tv h.ne t).val) * Wf ρ Λ y (emb hm g) := by
  obtain ⟨q, hq⟩ := q
  obtain ⟨c, rfl⟩ : ∃ c, q = c + 1 := ⟨q - 1, by simp only at l; omega⟩
  have hc : m ≤ c := Nat.le_of_succ_le_succ l
  rw [show WhittakerFunctionals.tv h.ne t = xk hq (Pi.single ⟨p, h⟩ t) from (xk_single_eq_tv hq ⟨p, h⟩ t).symm, Wf, ← pi_mul,
    ← emb_emb hq.le (hc.trans (Nat.le_succ c)), embed_mul_columnUnipotent, pi_mul, S.w _ (uniT_xk _ _), supA_xk_eq_dotProduct, supA_xk_eq_dotProduct, dotProduct_comm,
    dotProduct_mulVec, ← emb_emb (Nat.le_succ c) hc, eA_vecMul_emb, dotProduct_comm]; rfl
theorem lowerRank_integral_satisfies_relations (S : WhittakerFunctionalData ρ ψ Λ) (S' : WhittakerFunctionalData ρ' ψ⁻¹ Λ') (hm : m < n) (c) :
    SatisfiesLinearRelations (LowerRankLinearRelation ψ ρ ρ' hm).r (fun t s => nt t (c - s)) fun x => QuotientZetaIntegral c (f0 ρ Λ ρ' Λ' hm.le x) := by
  refine quotientZetaIntegral_satisfies_relations (convergent_f0 S S' hm) ?_
  rintro _ ⟨y, y'⟩ ⟨z, z'⟩ a b g (⟨rfl, ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, p, q, h, t, l, rfl, rfl⟩⟩ | ⟨rfl, rfl, rfl⟩) k
  · simp only at e; simp [f0, Wf, e]; ring
  · simp only at e; simp [f0, Wf, e]; ring
  · simp only [f0, whittakerFunctionOfVector_transvection S hm.le h t l]; ring
  · simp [f0, Wf]
theorem core_lt (S : WhittakerFunctionalData ρ ψ Λ) (S' : WhittakerFunctionalData ρ' ψ⁻¹ Λ') (hm : m < n) (m0 : 0 < m) (c) : ∃ x0 Q a, Q ≠ 0 ∧
    Un (LowerRankLinearRelation ψ ρ ρ' hm).r x0 Q ∧ a ≠ 0 ∧ (∀ᶠ s in lR, QuotientZetaIntegral c (f0 ρ Λ ρ' Λ' hm.le x0) s = a) ∧
    ∃ P, GeneratesLFactorIdeal v (Set.range fun x => QuotientZetaIntegral c (f0 ρ Λ ρ' Λ' hm.le x)) P := by
  obtain ⟨c0, h⟩ := exists_conductor ψ S.c S.c1
  obtain ⟨y1, e⟩ := S.one
  obtain ⟨y1', e'⟩ := S'.one
  obtain ⟨y0, Q, Q0, G, K⟩ := res_all h S.c S.c1 S.s S.i S'.s S'.i S.w S'.w e e' m hm le_rfl
  simp only [emb_self] at G
  obtain ⟨a, a0, ha⟩ := exists_Zt_eventually_const (convergent_f0 S S' hm (y0, y1')) G c
  have U : Un (LowerRankLinearRelation ψ ρ ρ' hm).r (y0, y1') Q := fun E _ _ τ B u s z x => by
    have l : ∀ x1 x2 x3 a b, LowerRankLinearRelation ψ ρ ρ' hm x1 x2 x3 a b 1 → B x1 = a • B x2 + b • B x3 := fun x1 x2 x3 a b r => by
      simpa using s _ _ _ _ _ _ ⟨1, rfl, r⟩
    refine K E τ (mkL (fun y => mkL (fun y' => B (y, y'))
      fun a b p q => l _ _ _ _ _ (.inl ⟨rfl, .inr (.inl ⟨rfl, rfl⟩)⟩))
      fun a b p q => LinearMap.ext fun y' => l _ (_, y') (_, y') _ _ (.inl ⟨rfl, .inl ⟨rfl, rfl⟩⟩))
      ⟨u, fun g y y' => ?_, fun w hw => ?_, fun w hw y y' => by simp [eq_one_of_Yk_of_le hw (Nat.le_succ m)],
        fun h => absurd h (lt_irrefl m)⟩ z x.1 x.2
    · simpa [mkL, emb_self] using s _ (y, y') (y, y') _ _ _ ⟨g, rfl, .inr ⟨rfl, rfl, rfl⟩⟩
    · refine isUnipotentTrivialColumns_induction (fun w => ∀ y y', B (ρ w y, y') = (ψ (supA w.val) : ℂ) • B (y, y')) (by simp)
        (fun a b ua ub p q y y' => ?_) (fun p q h t i y y' => ?_) hw
      · rw [pi_mul, p, q, superdiagonalSum_mul ua ub, AddChar.map_add_eq_mul, Circle.coe_mul, mul_smul]
      · simpa using l _ (y, y') (y, y') _ _ (.inl ⟨rfl, .inr (.inr ⟨rfl, p, q, h, t, i, rfl, rfl⟩)⟩)
  obtain ⟨g, hg⟩ := exists_norm_det_eq_qv (v := v) m0
  exact ⟨_, Q, a, Q0, U, a0, ha, exists_lFactor_generator_range Q0 U (lowerRank_integral_satisfies_relations S S' hm c) a0 ha fun x =>
    ⟨_, _, hg, g, rfl, .inr ⟨rfl, rfl, rfl⟩⟩⟩
theorem psi_zero_eq_quotientZetaIntegral (χ) (hm : m ≤ n) (y y') : PsiJ χ 0 (Wf ρ Λ y) (Wf ρ' Λ' y') =
    QuotientZetaIntegral (((n : ℂ) - m) / 2) (f0 ρ Λ ρ' Λ' hm (y, y')) := by
  rw [psi_eq_quotientZetaIntegral_lowerUnipotentIntegral χ hm]; congr 1; funext g; simp [IJ_zero_eq_Wf, f0]
theorem le_lt {ρ : AutomorphicComparison.Rp (GG n v)} {ρ' : AutomorphicComparison.Rp (GG m v)} {Λ Λ'} (S : WhittakerFunctionalData ρ.π ψ Λ) (S' : WhittakerFunctionalData ρ'.π ψ⁻¹ Λ')
    (hm : m < n) (m0 : 0 < m) : ∃ P Pd ε, LEpsilonFactorsOfLt ρ ρ' ψ P Pd ε := by
  obtain ⟨x0, Q, a, Q0, U, a0, ha, P, G⟩ := core_lt S S' hm m0 (((n : ℂ) - m) / 2)
  obtain ⟨-, -, -, -, -, -, -, Pd, Gd⟩ := core_lt S.tilde_whittakerData S'.tilde_whittakerData hm m0 (((n : ℂ) - m) / 2)
  have hj : m + (n - m - 1) < n := by omega
  let fd : ρ.Y × ρ'.Y → GG m v → ℂ := fun x g => (selfDualVolume₂ ψ ^ ((n - m - 1) * m) : ℝ) *
    LowerUnipotentIntegral (n - m - 1) (tρ ρ.π) (tΛ ρ.π Λ) hm.le (tρ ρ.π (partialLongWeylElement₂ n m v) x.1) g * Wf (tρ ρ'.π) (tΛ ρ'.π Λ') x.2 g
  have red : ∀ x, ∃ x', fd x = f0 (tρ ρ.π) (tΛ ρ.π Λ) (tρ ρ'.π) (tΛ ρ'.π Λ') hm.le x' := fun x => by
    obtain ⟨z, hz⟩ := (lowerUnipotentIntegral_eq_whittakerFunction S.tilde_whittakerData hm.le hj (tρ ρ.π (partialLongWeylElement₂ n m v) x.1)).1
    exact ⟨(((selfDualVolume₂ ψ ^ ((n - m - 1) * m) : ℝ) : ℂ) • z, x.2), funext fun g => by
      simp only [fd, hz, f0, Wf, map_smul, smul_eq_mul]⟩
  obtain ⟨ε, hε⟩ := fe Q0 U (lowerRank_integral_satisfies_relations S S' hm _) (Pd := Pd) (Ψd := fun x => QuotientZetaIntegral _ (fd x))
    (quotientZetaIntegral_satisfies_dual_relations (fun x => let ⟨_, e⟩ := red x; e ▸ convergent_f0 S.tilde_whittakerData S'.tilde_whittakerData hm _) (by
      rintro _ ⟨y, y'⟩ ⟨z, z'⟩ a b g (⟨rfl, ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, p, q, h, t, l, rfl, rfl⟩⟩ | ⟨rfl, rfl, rfl⟩) k
      · simp only at e
        simp only [fd, e, map_add, map_smul, lowerUnipotentIntegral_smul_add_smul S.tilde_whittakerData hm.le hj, inverseTranspose_one₃, mul_one, E2.normDetPow_of_mem_integralGL _ (one_mem _)]; ring
      · simp only at e
        simp only [fd, e, Wf, map_add, map_smul, inverseTranspose_one₃, mul_one, E2.normDetPow_of_mem_integralGL _ (one_mem _), smul_eq_mul]; ring
      · have := p.2
        have := q.2
        have h' : p.val < q.val := h
        simp only [fd]
        rw [tρ_app' (ρ := ρ.π) (WhittakerFunctionals.tv _ _), ← pi_mul, weylElement_mul_inverseTranspose_transvection hm.le, pi_mul, lowerUnipotentIntegral_transvection₂ S.tilde_whittakerData hm _
          (by rw [tailReversal_val]; split_ifs <;> omega) (by rw [tailReversal_val]; split_ifs <;> omega)
          (by rw [Fin.lt_def, tailReversal_val, tailReversal_val]; split_ifs <;> omega), GelfandKazhdan.supA_tv_eq_ite_mul, GelfandKazhdan.supA_tv_eq_ite_mul, AddChar.inv_apply,
          if_congr (show (sg hm.le p).val = (sg hm.le q).val + 1 ↔ q.val = p.val + 1 by
            rw [tailReversal_val, tailReversal_val]; split_ifs <;> omega) rfl rfl, mul_neg, neg_neg]
        ring
      · simp only [fd]
        rw [tρ_app' (ρ := ρ.π) (emb _ _), tρ_app' (ρ := ρ'.π) g, inverseTranspose_embed, ← pi_mul, w_emb, pi_mul, IJ_apply_emb,
          show 2 * (((n : ℂ) - m) / 2) - 1 = ((n - m - 1 : ℕ) : ℂ) by
            rw [Nat.cast_sub (by omega), Nat.cast_sub hm.le]; push_cast; ring, ← neg_neg ((n - m - 1 : ℕ) : ℂ),
          ← nd_invT_eq_nd_neg, E2.nd, Complex.cpow_neg, Complex.cpow_natCast]
        simp only [Wf, pi_mul]; push_cast; ring)) a0 ha G
    fun x => let ⟨x', e⟩ := red x; Gd.2.1 _ ⟨x', congrArg _ e.symm⟩
  have sg := pow_ne_zero (n - 1) (sgn_ne ⟨S'.s, S'.i⟩)
  refine ⟨P, Pd, fun s => ε s / centralCharacterNegOne ρ' ^ (n - 1), ?_, ?_, fun W hW W' hW' e e' p q s => ?_⟩
  · convert G; ext Ψ
    simp only [S.wh, S'.wh, Set.mem_ofPred_eq, Set.mem_range]
    exact ⟨by rintro ⟨_, ⟨y, rfl⟩, _, ⟨y', rfl⟩, rfl⟩; exact ⟨_, (psi_zero_eq_quotientZetaIntegral ψ hm.le y y').symm⟩,
      by rintro ⟨⟨y, y'⟩, rfl⟩; exact ⟨_, ⟨y, rfl⟩, _, ⟨y', rfl⟩, (psi_zero_eq_quotientZetaIntegral ψ hm.le y y').symm⟩⟩
  · convert Gd; ext Ψ
    simp only [S.wh, S'.wh, Set.mem_ofPred_eq, Set.mem_range]
    exact ⟨by rintro ⟨_, ⟨y, rfl⟩, _, ⟨y', rfl⟩, rfl⟩; exact ⟨_, by
        rw [tilde_Wf, tilde_Wf]; exact (psi_zero_eq_quotientZetaIntegral ψ hm.le y y').symm⟩,
      by rintro ⟨⟨y, y'⟩, rfl⟩; exact ⟨_, ⟨y, rfl⟩, _, ⟨y', rfl⟩, by
        rw [tilde_Wf, tilde_Wf]; exact (psi_zero_eq_quotientZetaIntegral ψ hm.le y y').symm⟩⟩
  · obtain ⟨y, rfl⟩ := S.wh.1 hW
    obtain ⟨y', rfl⟩ := S'.wh.1 hW'
    rw [tilde_Wf, tilde_Wf, rt_Wf_eq_Wf_apply, psi_eq_quotientZetaIntegral_lowerUnipotentIntegral ψ hm.le] at q
    rw [mul_div_cancel₀ _ sg]
    exact hε (y, y') e e' (psi_zero_eq_quotientZetaIntegral ψ hm.le y y' ▸ p) q s
end LocalHarmonicAnalysis.MirabolicRankinSelberg
end
end
section
open NumberField
noncomputable section
namespace LocalHarmonicAnalysis
open AdelicSymplecticBasics AutomorphicRepresentationsGL
theorem MirabolicRankinSelberg.exists_LE {F : Type} [Field F] [NumberField F] {v : Pl F} {n m : ℕ} (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) v))
    (ρ' : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin m) v)) (ψ : AddChar (Fv F v) Circle) (hn : 0 < n) (hm : 0 < m) (g : ρ.Good)
    (g' : ρ'.Good) (hc : Continuous ψ) (h1 : ψ ≠ 1) (e : Generic ρ ψ) (e' : Generic ρ' ψ) :
    ∃ P Pd ε, HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε := by
  obtain ⟨Λ, S⟩ := MirabolicRankinSelberg.exists_whittakerFunctionalData_of_generic hc h1 g e
  obtain ⟨Λ', S'⟩ := MirabolicRankinSelberg.exists_whittakerFunctionalData_of_generic hc h1 g' e'
  rcases lt_trichotomy m n with l | rfl | l
  · obtain ⟨P, Pd, ε, h⟩ := MirabolicRankinSelberg.le_lt S S'.flip l hm
    exact ⟨P, Pd, ε, .inl ⟨l, h⟩⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    obtain ⟨P, Pd, ε, h⟩ := MirabolicRankinSelberg.le_eq S S'.flip
    exact ⟨P, Pd, ε, .inr (.inr ⟨rfl, h⟩)⟩
  · obtain ⟨P, Pd, ε, h⟩ := MirabolicRankinSelberg.le_lt S' S.flip l hn
    exact ⟨P, Pd, ε, .inr (.inl ⟨l, h⟩)⟩
theorem rankinSelbergLocalFactors_holds : AutomorphicRepresentationsGL.JPSSRankinSelbergLocalFactors := fun _ _ _ ρ ρ' ψ hn hm g g' h e e' => MirabolicRankinSelberg.exists_LE ρ ρ' ψ hn hm g g' h.1 h.2 e e'
end LocalHarmonicAnalysis
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocalHarmonicAnalysis.RankinSelbergGammaFactors
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL MirabolicRankinSelberg
variable {A : Type} [CommRing A] {j k l n o o' p : ℕ} {κ : Type}
theorem leadingInclusion_eq_shiftedInclusion : LeadingInclusionMatrix A n k = ShiftedInclusionMatrix A n 0 k := Matrix.ext fun a b => by simp [LeadingInclusionMatrix, ShiftedInclusionMatrix]
theorem mul_shiftedInclusion_transpose_apply (X : Matrix κ (Fin k) A) (a) (b : Fin n) : (X * (ShiftedInclusionMatrix A n o k)ᵀ) a b =
    if h : o ≤ b.val ∧ b.val - o < k then X a ⟨b - o, h.2⟩ else 0 := by
  rw [← transpose_apply (X * _), transpose_mul, transpose_transpose, shiftedInclusionMatrix_mul_apply]; rfl
theorem shiftedInclusion_transpose_mul_apply (h : o + k ≤ n) (X : Matrix (Fin n) κ A) (a) (b) :
    ((ShiftedInclusionMatrix A n o k)ᵀ * X) a b = X ⟨o + a, by omega⟩ b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨o + a, by omega⟩] <;> simp +contextual [ShiftedInclusionMatrix, Fin.ext_iff]
theorem mul_Q (h : o + k ≤ n) (X : Matrix κ (Fin n) A) (a) (b) :
    (X * ShiftedInclusionMatrix A n o k) a b = X a ⟨o + b, by omega⟩ := by
  rw [← transpose_apply (X * _), transpose_mul, shiftedInclusion_transpose_mul_apply h]; rfl
theorem transpose_shiftedInclusion_mul_self (h : o + k ≤ n) : (ShiftedInclusionMatrix A n o k)ᵀ * ShiftedInclusionMatrix A n o k = 1 := Matrix.ext fun a b => by
  rw [shiftedInclusion_transpose_mul_apply h]; simp [ShiftedInclusionMatrix, one_apply, Fin.ext_iff]
theorem transpose_shiftedInclusion_mul_eq_zero (h : o + j ≤ o' ∨ o' + k ≤ o) : (ShiftedInclusionMatrix A n o' k)ᵀ * ShiftedInclusionMatrix A n o j = 0 := Matrix.ext fun a b => by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have := a.2; have := b.2
  simp only [ShiftedInclusionMatrix, transpose_apply, of_apply]; split_ifs <;> first | omega | simp
theorem transpose_shiftedInclusion_mul_cancel (h : o + k ≤ n) (X : Matrix (Fin k) κ A) : (ShiftedInclusionMatrix A n o k)ᵀ * (ShiftedInclusionMatrix A n o k * X) = X := by
  rw [← Matrix.mul_assoc, transpose_shiftedInclusion_mul_self h, Matrix.one_mul]
theorem transpose_shiftedInclusion_mul_mul_eq_zero (h : o + j ≤ o' ∨ o' + k ≤ o) (X : Matrix (Fin j) κ A) : (ShiftedInclusionMatrix A n o' k)ᵀ * (ShiftedInclusionMatrix A n o j * X) = 0 := by
  rw [← Matrix.mul_assoc, transpose_shiftedInclusion_mul_eq_zero h, Matrix.zero_mul]
theorem QQc (h : o' + j ≤ k) : ShiftedInclusionMatrix A n o k * ShiftedInclusionMatrix A k o' j = ShiftedInclusionMatrix A n (o + o') j := Matrix.ext fun a b => by
  rw [mul_Q h]; simp [ShiftedInclusionMatrix, add_assoc]
theorem Q_self : ShiftedInclusionMatrix A n 0 n = 1 := Matrix.ext fun a b => by simp [ShiftedInclusionMatrix, one_apply, Fin.ext_iff]
def bm (n o o' : ℕ) (X : Matrix (Fin j) (Fin k) A) : Matrix (Fin n) (Fin n) A := ShiftedInclusionMatrix A n o j * (X * (ShiftedInclusionMatrix A n o' k)ᵀ)
theorem placedBlock_apply (X : Matrix (Fin j) (Fin k) A) (a b : Fin n) : bm n o o' X a b =
    if h : (o ≤ a.val ∧ a.val - o < j) ∧ o' ≤ b.val ∧ b.val - o' < k then X ⟨a - o, h.1.2⟩ ⟨b - o', h.2.2⟩ else 0 := by
  rw [bm, shiftedInclusionMatrix_mul_apply]; simp only [mul_shiftedInclusion_transpose_apply]; split_ifs <;> tauto
def uu (n o o' : ℕ) (X : Matrix (Fin j) (Fin k) A) : GL (Fin n) A :=
  if h : o + j ≤ o' ∨ o' + k ≤ o then ⟨1 + bm n o o' X, 1 - bm n o o' X,
    by simp [bm, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_assoc, transpose_shiftedInclusion_mul_mul_eq_zero h],
    by simp [bm, Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc, transpose_shiftedInclusion_mul_mul_eq_zero h]⟩ else 1
theorem blockUnipotent_val₂ (h : o + j ≤ o' ∨ o' + k ≤ o) (X : Matrix (Fin j) (Fin k) A) :
    (uu n o o' X).val = 1 + ShiftedInclusionMatrix A n o j * (X * (ShiftedInclusionMatrix A n o' k)ᵀ) := by rw [uu, dif_pos h]; rfl
theorem blockUnipotent_add₂ (X Y : Matrix (Fin j) (Fin k) A) : uu n o o' (X + Y) = uu n o o' X * uu n o o' Y := by
  by_cases h : o + j ≤ o' ∨ o' + k ≤ o
  · exact Units.ext (by simp [blockUnipotent_val₂ h, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, transpose_shiftedInclusion_mul_mul_eq_zero h, add_assoc])
  · simp [uu, h]
theorem blockUnipotent_zero₃ : uu n o o' (0 : Matrix (Fin j) (Fin k) A) = 1 := (mul_eq_left (a := uu n o o' 0)).1 (by rw [← blockUnipotent_add₂, add_zero])
theorem blockUnipotent_inv₂ (X : Matrix (Fin j) (Fin k) A) : (uu n o o' X)⁻¹ = uu n o o' (-X) :=
  inv_eq_of_mul_eq_one_right (by rw [← blockUnipotent_add₂, add_neg_cancel, blockUnipotent_zero₃])
theorem blockUnipotent_unitriangular (h : o + j ≤ o') (X : Matrix (Fin j) (Fin k) A) : UniT (uu n o o' X) := fun a b l => by
  have : b.val ≤ a.val := l
  rw [blockUnipotent_val₂ (.inl h), Matrix.add_apply, ← bm, placedBlock_apply, dif_neg (by omega), add_zero]
theorem superdiagonalSum_blockUnipotent (h : o + j ≤ o') (X : Matrix (Fin j) (Fin k) A) : supA (uu n o o' X).val =
    if e : (0 < j ∧ 0 < k) ∧ o + j = o' ∧ o' < n then X ⟨j - 1, by omega⟩ ⟨0, e.1.2⟩ else 0 := by
  rw [superdiagonalSum_eq_sum, blockUnipotent_val₂ (.inl h)]
  simp only [Matrix.add_apply, ← bm.eq_1, placedBlock_apply]
  split_ifs with e
  · rw [Finset.sum_eq_single ⟨o' - 1, by omega⟩ (fun a _ c => ?_) (by simp)]
    · rw [dif_pos (by simp; omega), dif_pos (by simp; omega), one_apply_ne (by simp [Fin.ext_iff]), zero_add]
      congr 1 <;> simp [Fin.ext_iff] <;> omega
    · have : a.val ≠ o' - 1 := fun x => c (Fin.ext x)
      split_ifs with p q
      · exact absurd q (by omega)
      · exact (add_zero _).trans (one_apply_ne (by simp [Fin.ext_iff]))
      · rfl
  · refine Finset.sum_eq_zero fun a _ => ?_
    split_ifs with p q
    · exact absurd q (by omega)
    · exact (add_zero _).trans (one_apply_ne (by simp [Fin.ext_iff]))
    · rfl
theorem supA_uu_eq_zero (h : o + j < o') (X : Matrix (Fin j) (Fin k) A) : supA (uu n o o' X).val = 0 := by
  rw [superdiagonalSum_blockUnipotent h.le, dif_neg (by omega)]
theorem det_blockUnipotent₂ (X : Matrix (Fin j) (Fin k) A) : (uu n o o' X).val.det = 1 := by
  by_cases h : o + j ≤ o' ∨ o' + k ≤ o
  · rw [blockUnipotent_val₂ h, det_one_add_mul_comm, Matrix.mul_assoc, transpose_shiftedInclusion_mul_eq_zero h]; simp
  · simp [uu, h]
def eb (n o : ℕ) : GL (Fin k) A →* GL (Fin n) A := if h : o + k ≤ n then Units.map
  { toFun := fun g => 1 + bm n o o (g - 1)
    map_one' := by simp [bm]
    map_mul' := fun g g' => by
      simp [bm, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, transpose_shiftedInclusion_mul_cancel h]; abel } else 1
theorem blockEmbed_val (h : o + k ≤ n) (g : GL (Fin k) A) :
    (eb n o g).val = 1 + ShiftedInclusionMatrix A n o k * ((g.val - 1) * (ShiftedInclusionMatrix A n o k)ᵀ) := by rw [eb, dif_pos h]; rfl
theorem emb_eq_eb_zero (h : k ≤ n) (g : GL (Fin k) A) : emb h g = eb n 0 g :=
  Units.ext (by rw [blockEmbed_val (by omega), emb_val, upperLeftEmbedMatrix, leadingInclusion_eq_shiftedInclusion, Matrix.mul_assoc])
theorem lw_eq_uu (h : k ≤ n) (x : Matrix (Fin j) (Fin k) A) : lw h x = uu n k 0 x :=
  Units.ext (by rw [blockUnipotent_val₂ (by omega), lowerUnipotent_val₃, lM, leadingInclusion_eq_shiftedInclusion, Matrix.mul_assoc])
theorem eb_zero_eq_self (g : GL (Fin n) A) : eb n 0 g = g := by rw [← emb_eq_eb_zero le_rfl, emb_self]
theorem det_blockEmbed (h : o + k ≤ n) (g : GL (Fin k) A) : (eb n o g).val.det = g.val.det := by
  rw [blockEmbed_val h, det_one_add_mul_comm, Matrix.mul_assoc, transpose_shiftedInclusion_mul_self h]; simp
theorem blockEmbed_apply (h : o + k ≤ n) (g : GL (Fin k) A) (a b : Fin n) : (eb n o g).val a b =
    if h : (o ≤ a.val ∧ a.val - o < k) ∧ o ≤ b.val ∧ b.val - o < k then g.val ⟨a - o, h.1.2⟩ ⟨b - o, h.2.2⟩
    else (1 : Matrix _ _ A) a b := by
  rw [blockEmbed_val h, Matrix.add_apply, ← bm, placedBlock_apply]
  split_ifs with e
  · simp only [Matrix.sub_apply, one_apply, Fin.ext_iff]
    rw [if_congr (show a.val = b.val ↔ a.val - o = b.val - o by omega) rfl rfl]; ring
  · exact add_zero _
theorem blockEmbed_blockEmbed (h : o + k ≤ n) (h' : o' + j ≤ k) (g : GL (Fin j) A) : eb n o (eb k o' g) = eb n (o + o') g :=
  Units.ext (by
    rw [blockEmbed_val h, blockEmbed_val h', blockEmbed_val (by omega), add_sub_cancel_left, ← QQc h', transpose_mul]
    simp only [Matrix.mul_assoc])
theorem eb_uu_eq_uu_add (h : o + k ≤ n) {a b} (h1 : a + j ≤ k) (h2 : b + l ≤ k) (h3 : a + j ≤ b ∨ b + l ≤ a)
    (X : Matrix (Fin j) (Fin l) A) : eb n o (uu k a b X) = uu n (o + a) (o + b) X := Units.ext (by
  rw [blockEmbed_val h, blockUnipotent_val₂ h3, blockUnipotent_val₂ (by omega), add_sub_cancel_left, ← QQc h1, ← QQc h2, transpose_mul]
  simp only [Matrix.mul_assoc])
theorem uniT_eb (h : o + k ≤ n) {g : GL (Fin k) A} (hg : UniT g) : UniT (eb n o g) := fun a b l => by
  have : b.val ≤ a.val := l
  rw [blockEmbed_apply h]; split_ifs with e
  · rw [hg _ _ (by simp [Fin.le_def]; omega)]; simp only [one_apply, Fin.ext_iff]; exact if_congr (by omega) rfl rfl
  · rfl
theorem supA_eb (h : o + k ≤ n) (g : GL (Fin k) A) : supA (eb n o g).val = supA g.val := by
  rw [superdiagonalSum_eq_sum, superdiagonalSum_eq_sum]
  refine (Finset.sum_of_injOn (fun a : Fin k => (⟨o + a, by omega⟩ : Fin n)) (fun a _ b _ e => by
    simpa [Fin.ext_iff] using e) (by simp) (fun a _ e => ?_) fun a _ => ?_).symm
  · split_ifs with p
    · rw [blockEmbed_apply h, dif_neg, one_apply_ne (by simp [Fin.ext_iff])]
      rintro ⟨q, -⟩; exact e ⟨⟨a - o, q.2⟩, by simp, by simp [Fin.ext_iff]; omega⟩
    · rfl
  · have := a.2
    simp only [Fin.val_mk]
    split_ifs with p q q
    · rw [blockEmbed_apply h, dif_pos (by dsimp only; omega)]; exact congrArg₂ _ (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
    · omega
    · rw [blockEmbed_apply h, dif_neg (by dsimp only; omega), one_apply_ne (by simp [Fin.ext_iff])]
    · rfl
theorem eb_mul_eb_comm (h : o + k ≤ n) (h' : o' + j ≤ n) (d : o + k ≤ o' ∨ o' + j ≤ o) (g : GL (Fin k) A) (g' : GL (Fin j) A) :
    eb n o g * eb n o' g' = eb n o' g' * eb n o g := Units.ext (by
  simp (disch := omega) only [Units.val_mul, blockEmbed_val, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, transpose_shiftedInclusion_mul_mul_eq_zero, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_zero, add_zero]; abel)
theorem eb_mul_uu_eq_uu_mul_left (h : o + k ≤ n) (d : o + k ≤ o' ∨ o' + j ≤ o) (g : GL (Fin k) A) (X : Matrix (Fin k) (Fin j) A) :
    eb n o g * uu n o o' X = uu n o o' (g.val * X) * eb n o g := Units.ext (by
  simp (disch := omega) only [Units.val_mul, blockEmbed_val, blockUnipotent_val₂, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, transpose_shiftedInclusion_mul_mul_eq_zero, transpose_shiftedInclusion_mul_cancel,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.sub_mul, Matrix.mul_sub]; abel)
theorem uu_mul_eb_eq_eb_mul_uu_right (h : o + k ≤ n) (d : o + k ≤ o' ∨ o' + j ≤ o) (g : GL (Fin k) A) (X : Matrix (Fin j) (Fin k) A) :
    uu n o' o X * eb n o g = eb n o g * uu n o' o (X * g.val) := Units.ext (by
  simp (disch := omega) only [Units.val_mul, blockEmbed_val, blockUnipotent_val₂, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, transpose_shiftedInclusion_mul_mul_eq_zero, transpose_shiftedInclusion_mul_cancel,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.sub_mul, Matrix.mul_sub]; abel)
theorem eb_mul_uu_comm (h : o + k ≤ n) {a b} (d : o + k ≤ a ∨ a + j ≤ o) (d' : o + k ≤ b ∨ b + l ≤ o) (g : GL (Fin k) A)
    (X : Matrix (Fin j) (Fin l) A) : eb n o g * uu n a b X = uu n a b X * eb n o g := by
  by_cases e : a + j ≤ b ∨ b + l ≤ a
  swap; · simp [uu, e]
  exact Units.ext (by
    simp (disch := omega) only [Units.val_mul, blockEmbed_val, blockUnipotent_val₂, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, transpose_shiftedInclusion_mul_mul_eq_zero,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero]; abel)
theorem blockUnipotent_comm {a b a' b' j' l'} (d : b + l ≤ a' ∨ a' + j' ≤ b) (d' : b' + l' ≤ a ∨ a + j ≤ b') (X : Matrix (Fin j) (Fin l) A)
    (Y : Matrix (Fin j') (Fin l') A) : uu n a b X * uu n a' b' Y = uu n a' b' Y * uu n a b X := by
  by_cases e : a + j ≤ b ∨ b + l ≤ a
  swap; · simp [uu, e]
  by_cases e' : a' + j' ≤ b' ∨ b' + l' ≤ a'
  swap; · simp [uu, e']
  exact Units.ext (by
    simp (disch := omega) only [Units.val_mul, blockUnipotent_val₂, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, transpose_shiftedInclusion_mul_mul_eq_zero,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero]; abel)
theorem uu_mul_uu_heisenberg {a b c} (h : b + k ≤ n) (d1 : a + j ≤ b ∨ b + k ≤ a) (d2 : b + k ≤ c ∨ c + l ≤ b) (d3 : a + j ≤ c ∨ c + l ≤ a)
    (X : Matrix (Fin j) (Fin k) A) (Y : Matrix (Fin k) (Fin l) A) :
    uu n a b X * uu n b c Y = uu n a c (X * Y) * (uu n b c Y * uu n a b X) := Units.ext (by
  simp (disch := omega) only [Units.val_mul, blockUnipotent_val₂, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, transpose_shiftedInclusion_mul_mul_eq_zero, transpose_shiftedInclusion_mul_cancel,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero]; abel)
def sh (n p : ℕ) : Equiv.Perm (Fin n) := if h : p ≤ n then
  { toFun := fun b => ⟨if b.val < p then b + n - p else b - p, by split_ifs <;> omega⟩
    invFun := fun b => ⟨if b.val < n - p then b + p else b + p - n, by split_ifs <;> omega⟩
    left_inv := fun b => by
      have := b.2; apply Fin.ext; dsimp only; split_ifs <;> omega
    right_inv := fun b => by
      have := b.2; apply Fin.ext; dsimp only; split_ifs <;> omega } else 1
theorem sh_val (h : p ≤ n) (b : Fin n) : (sh n p b).val = if b.val < p then b + n - p else b - p := by
  rw [sh, dif_pos h]; rfl
variable (A) in
def om (n p : ℕ) : GL (Fin n) A := permGL A (sh n p)
theorem cyclicShift_mul_apply (X : Matrix (Fin n) κ A) (a b) : ((om A n p).val * X) (sh n p a) b = X a b := by
  simp [om, permGL, mul_apply, one_apply]
theorem cyclicShift_inv_val : ((om A n p)⁻¹).val = (om A n p).valᵀ := Matrix.ext fun a b => by
  simp only [om, permGL, Units.inv_mk, submatrix_apply, transpose_apply, one_apply, id, eq_comm]
theorem om_mul_Qm (hp : p ≤ n) (h : o + k ≤ n) (d : p ≤ o ∧ o' = o - p ∨ o + k ≤ p ∧ o' = o + n - p) :
    (om A n p).val * ShiftedInclusionMatrix A n o k = ShiftedInclusionMatrix A n o' k := Matrix.ext fun a b => by
  obtain ⟨a, rfl⟩ := (sh n p).surjective a
  have := a.2; have := b.2
  rw [cyclicShift_mul_apply]; simp only [ShiftedInclusionMatrix, of_apply, sh_val hp]
  exact if_congr (by split_ifs <;> omega) rfl rfl
theorem cyclicShift_mul_eq_of_conj {g g' : GL (Fin n) A} (h : g'.val = (om A n p).val * g.val * (om A n p).valᵀ) : om A n p * g = g' * om A n p :=
  (mul_inv_eq_iff_eq_mul.1 (Units.ext (by rw [h, ← cyclicShift_inv_val]; rfl)))
theorem om_mul_transpose : (om A n p).val * (om A n p).valᵀ = 1 := by rw [← cyclicShift_inv_val]; simp
theorem om_mul_eb (hp : p ≤ n) (h : o + k ≤ n) (d : p ≤ o ∧ o' = o - p ∨ o + k ≤ p ∧ o' = o + n - p) (g : GL (Fin k) A) :
    om A n p * eb n o g = eb n o' g * om A n p := cyclicShift_mul_eq_of_conj (by
  rw [blockEmbed_val h, blockEmbed_val (by omega), ← om_mul_Qm hp h d]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, om_mul_transpose, transpose_mul, Matrix.mul_assoc])
theorem om_mul_uu (hp : p ≤ n) {a b a' b'} (h : a + j ≤ n) (h' : b + k ≤ n) (e : a + j ≤ b ∨ b + k ≤ a)
    (d : p ≤ a ∧ a' = a - p ∨ a + j ≤ p ∧ a' = a + n - p) (d' : p ≤ b ∧ b' = b - p ∨ b + k ≤ p ∧ b' = b + n - p)
    (X : Matrix (Fin j) (Fin k) A) : om A n p * uu n a b X = uu n a' b' X * om A n p := cyclicShift_mul_eq_of_conj (by
  rw [blockUnipotent_val₂ e, blockUnipotent_val₂ (by omega), ← om_mul_Qm hp h d, ← om_mul_Qm hp h' d']
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, om_mul_transpose, transpose_mul, Matrix.mul_assoc])
theorem cyclicShift_mul_cyclicShift (h : p + o ≤ n) : om A n o * om A n p = om A n (p + o) := Units.ext (Matrix.ext fun a b => by
  obtain ⟨a, rfl⟩ := (sh n o).surjective a
  have := a.2; have := b.2
  rw [Units.val_mul, cyclicShift_mul_apply]
  simp only [om, permGL, submatrix_apply, one_apply, id, Fin.ext_iff, sh_val h, sh_val (show o ≤ n by omega),
    sh_val (show p ≤ n by omega)]
  exact if_congr (by split_ifs <;> omega) rfl rfl)
theorem cyclicShift_self : om A n n = 1 := Units.ext (Matrix.ext fun a b => by
  simp [om, permGL, one_apply, Fin.ext_iff, sh_val])
theorem uu_eq_mul_split_rows {a b} (d : a + (j + k) ≤ b ∨ b + l ≤ a) (X : Matrix (Fin (j + k)) (Fin l) A) :
    uu n a b X = uu n a b (X.submatrix (Fin.castAdd k) id) * uu n (a + j) b (X.submatrix (Fin.natAdd j) id) := Units.ext (by
  simp (disch := omega) only [Units.val_mul, blockUnipotent_val₂, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, transpose_shiftedInclusion_mul_mul_eq_zero,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, add_assoc]
  congr 1; ext r s
  simp only [Matrix.add_apply, ← bm.eq_1, placedBlock_apply, submatrix_apply, id]
  split_ifs <;> first | omega | (simp; done) | (simp; congr 1; simp [Fin.ext_iff]; omega))
theorem uu_eq_mul_split_cols {a b} (d : a + l ≤ b ∨ b + (j + k) ≤ a) (X : Matrix (Fin l) (Fin (j + k)) A) :
    uu n a b X = uu n a b (X.submatrix id (Fin.castAdd k)) * uu n a (b + j) (X.submatrix id (Fin.natAdd j)) := Units.ext (by
  simp (disch := omega) only [Units.val_mul, blockUnipotent_val₂, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, transpose_shiftedInclusion_mul_mul_eq_zero,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, add_assoc]
  congr 1; ext r s
  simp only [Matrix.add_apply, ← bm.eq_1, placedBlock_apply, submatrix_apply, id]
  split_ifs <;> first | omega | (simp; done) | (simp; congr 1; simp [Fin.ext_iff]; omega))
variable [TopologicalSpace A] [IsTopologicalRing A]
theorem continuous_blockUnipotent₂ : Continuous (uu n o o' : Matrix (Fin j) (Fin k) A → _) := by
  by_cases h : o + j ≤ o' ∨ o' + k ≤ o
  · have c : Continuous fun X : Matrix (Fin j) (Fin k) A => (uu n o o' X).val := by
      simp only [blockUnipotent_val₂ h]; fun_prop
    exact Units.continuous_iff.2 ⟨c, by simp only [blockUnipotent_inv₂]; exact c.comp continuous_neg⟩
  · exact (continuous_const (y := 1)).congr fun X => by rw [uu, dif_neg h]
theorem continuous_eb : Continuous (eb n o : GL (Fin k) A → _) := by
  by_cases h : o + k ≤ n
  · have c : Continuous fun g : GL (Fin k) A => (eb n o g).val := by
      simp only [blockEmbed_val h]; have := Units.continuous_val (M := Matrix (Fin k) (Fin k) A); fun_prop
    exact Units.continuous_iff.2 ⟨c, by simp only [← map_inv]; exact c.comp continuous_inv⟩
  · rw [eb, dif_neg h]; exact continuous_const
end LocalHarmonicAnalysis.RankinSelbergGammaFactors
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.RankinSelbergGammaFactors
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL MirabolicRankinSelberg E2
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m t r : ℕ}
def vd (g : GG n v) : ℤ := -(exists_norm_zpow g.det_ne_zero).choose
theorem norm_det_eq_zpow_neg_detValuation (g : GG n v) : ‖g.val.det‖ = qv v ^ (-vd g) := by
  rw [vd, neg_neg]; exact (exists_norm_zpow g.det_ne_zero).choose_spec
theorem detValuation_eq_of_norm_det {g : GG n v} {k : ℤ} (h : ‖g.val.det‖ = qv v ^ (-k)) : vd g = k :=
  neg_injective (zpow_right_injective₀ (residueCard_pos₃ v) (one_lt_residueCard₇ v).ne' ((norm_det_eq_zpow_neg_detValuation g).symm.trans h))
def Sh : Module.End ℂ (ℤ → ℂ) := LinearMap.funLeft ℂ ℂ (· - 1)
def Zs (f : GG n v → ℂ) (k : ℤ) : ℂ := ∫ g, (if vd g = k then f g else 0) ∂mN n v
def LeftSideUnipotentIntegral (j : ℕ) (W : GG n v → ℂ) (h : GG m v) : ℂ := ∫ x, W (eb n 0 h * uu n m 0 (of x)) ∂mM v j m
def PartialUnipotentIntegral (j : ℕ) (W : GG n v → ℂ) (h : GG m v) : ℂ := ∫ z, W (om _ n m * eb n 0 h * uu n 0 (n - j) (of z)) ∂mM v m j
variable (ψ : AddChar (Fv F v) Circle)
def aS (j : ℕ) (W : GG n v → ℂ) (W' : GG m v → ℂ) : ℤ → ℂ :=
  Zs fun h => (selfDualVolume₂ ψ ^ (j * m) : ℝ) * LeftSideUnipotentIntegral j W h * W' h * nd (-(((n : ℂ) - m) / 2)) h
def bS (j : ℕ) (W : GG n v → ℂ) (W' : GG m v → ℂ) : ℤ → ℂ :=
  Zs fun h => (selfDualVolume₂ ψ ^ (j * m) : ℝ) * PartialUnipotentIntegral j W h * W' h * nd (((n : ℂ) - m) / 2 - 1) h
def e1 (n : ℕ) (v : Pl F) : Fin n → Fv F v := fun i => if i.val = 0 then 1 else 0
def aE (W W' : GG n v → ℂ) (φ : (Fin n → Fv F v) → ℂ) : ℤ → ℂ := Zs fun g => W g * W' g * φ (eA n _ ᵥ* g.val)
def bE (W W' : GG n v → ℂ) (φ : (Fin n → Fv F v) → ℂ) : ℤ → ℂ :=
  Zs fun g => W g * W' g * hat ψ φ ((g⁻¹).val *ᵥ e1 n v) * nd (-1) g
def FEl (𝒲 : Set (GG n v → ℂ)) (𝒲' : Set (GG m v → ℂ)) (j j' : ℕ) (A B : ℂ[X]) : Prop :=
  ∀ W ∈ 𝒲, ∀ W' ∈ 𝒲', aeval Sh A (bS ψ j' W W') = aeval Sh B (aS ψ j W W')
def EqualRankFunctionalEquation (𝒲 𝒲' : Set (GG n v → ℂ)) (A B : ℂ[X]) : Prop :=
  ∀ W ∈ 𝒲, ∀ W' ∈ 𝒲', ∀ φ ∈ SchwartzBruhatSpace n v, aeval Sh A (bE ψ W W' φ) = aeval Sh B (aE W W' φ)
def FormalFunctionalEquation (ρ : Rp (GG n v)) (τ : Rp (GG m v)) (A B : ℂ[X]) : Prop :=
  (m < n ∧ FEl ψ (Wh ρ ψ) (Wh τ ψ⁻¹) 0 (n - m - 1) A B) ∨
  ∃ h : m = n, EqualRankFunctionalEquation ψ (Wh ρ ψ) (Wh (h ▸ τ : Rp (GG n v)) ψ⁻¹) A B
def IsRationalGammaFactor (ρ : Rp (GG n v)) (τ : Rp (GG m v)) (γ : RatFunc ℂ) : Prop := ∃ A B : ℂ[X], A ≠ 0 ∧ B ≠ 0 ∧ FormalFunctionalEquation ψ ρ τ A B ∧
  γ = RatFunc.C (centralCharacterNegOne τ ^ (n - 1)) * algebraMap _ _ B / algebraMap _ _ A
def IsIrreducibleGeneric (ρ : Rp (GG n v)) : Prop := 0 < n ∧ ρ.Good ∧ Generic ρ ψ
def IsOfWhittakerType (ρ : Rp (GG n v)) : Prop := Admis ρ.π ∧ Jac.IsFinitelyGeneratedRep ρ.π ∧ ∃ Λ ≠ 0, IsWhittakerFunctionalGL ρ.π ψ Λ ∧ ∀ Λ', IsWhittakerFunctionalGL ρ.π ψ Λ' → ∃ c : ℂ, Λ' = c • Λ
def AxA : Prop := ∀ (n m : ℕ) (ρ : Rp (GG n v)) (β : Blocks m) (π : ∀ i, Rp (GLv (β.B i) v)) (A B : Fin β.r → ℂ[X]),
  m < n → 0 < m → Smooth ρ.π → (∀ i, (π i).Good) →
  (∀ i, FEl ψ (Wh ρ ψ) (Wh (reindexToFin (π i)) ψ⁻¹) 0 (n - Fintype.card (β.B i) - 1) (A i) (B i)) →
  FEl ψ (Wh ρ ψ) (Wh (parabolicProduct β π) ψ⁻¹) 0 (n - m - 1) (∏ i, A i) (∏ i, B i)
structure AxP (Pad : ∀ t, Rp (GG t v) → Rp (GG (t + 1) v) → Prop) : Prop where
  ex : ∀ t σ, IsIrreducibleGeneric ψ σ → ∃ π, Pad t σ π
  ig : ∀ t σ π, IsIrreducibleGeneric ψ σ → Pad t σ π → IsIrreducibleGeneric ψ π ∧ centralCharacterNegOne π = centralCharacterNegOne σ
  a : ∀ t σ π (n : ℕ) (ρ : Rp (GG n v)) A B A' B', IsIrreducibleGeneric ψ σ → Pad t σ π → t + 1 < n → Smooth ρ.π → FormalFunctionalEquation ψ ρ σ A B →
    FormalFunctionalEquation ψ ρ (triv (GG 1 v)) A' B' → FormalFunctionalEquation ψ ρ π (A * A') (B * B')
  c : ∀ t σ π t' σ' π' (r : ℕ) (τ : Rp (GG r v)) γ δ γ' δ', IsIrreducibleGeneric ψ σ → IsIrreducibleGeneric ψ σ' → IsIrreducibleGeneric ψ τ → Pad t σ π → Pad t' σ' π' →
    r ≤ t → r ≤ t' → IsRationalGammaFactor ψ σ τ γ → IsRationalGammaFactor ψ π τ δ → IsRationalGammaFactor ψ σ' τ γ' → IsRationalGammaFactor ψ π' τ δ' → δ * γ' = δ' * γ
  one : ∀ π γ δ, Pad 1 (triv _) π → IsRationalGammaFactor ψ (triv (GG 1 v)) (triv (GG 1 v)) γ → IsRationalGammaFactor ψ π (triv (GG 1 v)) δ → δ = γ * γ
end LocalHarmonicAnalysis.RankinSelbergGammaFactors
end
end
