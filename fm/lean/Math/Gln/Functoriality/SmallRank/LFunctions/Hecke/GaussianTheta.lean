import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.Statement
import Gln.Functoriality.SmallRank.LFunctions.Hecke.PoissonSummation
section
open MeasureTheory Set Complex NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Real Classical
noncomputable section
namespace ClassFieldsTheory.Th
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
variable {K : Type} [Field K] [NumberField K]
abbrev ComplexPlace₃ (K : Type) [Field K] : Type := {w : InfinitePlace K // w.IsComplex}
def GG (p : Finset (RealInfinitePlace₂ K)) (u : InfinitePlace K → ℝ) (x : mixedSpace K) : ℂ :=
  (∏ w : RealInfinitePlace₂ K, gR (w ∈ p) (u w) (x.1 w)) * ∏ w : ComplexPlace₃ K, gC (u w) (x.2 w)
def nu (u : InfinitePlace K → ℝ) : ℝ := ∑ w : RealInfinitePlace₂ K, u w + ∑ w : ComplexPlace₃ K, 2 * u w
def tr (x : mixedSpace K) : ℝ := ∑ w, x.1 w + ∑ w, 2 * (x.2 w).re
lemma nu_eq (u : InfinitePlace K → ℝ) : nu u = ∑ w, mult w * u w := by
  rw [sum_eq_sum_add_sum]; simp [nu]
lemma tr_emb (a : K) : tr (mixedEmbedding K a) = (Algebra.trace ℚ K a : ℚ) := by
  have h := trace_eq_sum_embeddings (K := ℚ) (L := K) ℂ (x := a)
  rw [← (RingHom.equivRatAlgHom K ℂ).sum_comp, ← (indexEquiv K).sum_comp] at h
  apply ofReal_injective
  rw [ofReal_ratCast, ← eq_ratCast (algebraMap ℚ ℂ), h]
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, tr, add_conj]
lemma prod_ite_p (p : Finset (RealInfinitePlace₂ K)) (f : RealInfinitePlace₂ K → ℂ) : ∏ w, (if w ∈ p then f w else 1) = ∏ w ∈ p, f w := by
  rw [Finset.prod_ite_mem, Finset.univ_inter]
lemma G_four (p : Finset (RealInfinitePlace₂ K)) (u) (y : mixedSpace K) :
    ∫ x, GG p u x * cexp (2 * π * I * tr (x * y)) =
      I ^ p.card * (2⁻¹ ^ nrComplexPlaces K) * Real.exp (-nu u) * GG p (-u) y := by
  have e (x : mixedSpace K) : GG p u x * cexp (2 * π * I * tr (x * y)) =
      (∏ w : RealInfinitePlace₂ K, gR (w ∈ p) (u w) (x.1 w) * cexp (2 * π * I * (x.1 w * y.1 w : ℝ))) *
      ∏ w : ComplexPlace₃ K, gC (u w) (x.2 w) * cexp (2 * π * I * (2 * (x.2 w * y.2 w).re : ℝ)) := by
    simp only [GG, tr, Finset.prod_mul_distrib, ← Complex.exp_sum, ← Finset.mul_sum, ← ofReal_sum, ofReal_add, mul_add,
      Complex.exp_add, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply]
    ring
  simp only [e]
  rw [Measure.volume_eq_prod, integral_prod_mul (fun x : RealInfinitePlace₂ K → ℝ => ∏ w : RealInfinitePlace₂ K, gR (w ∈ p) (u w) (x w) *
    cexp (2 * π * I * (x w * y.1 w : ℝ))) (fun x : ComplexPlace₃ K → ℂ => ∏ w : ComplexPlace₃ K, gC (u w) (x w) *
    cexp (2 * π * I * (2 * (x w * y.2 w).re : ℝ))),
    integral_fintype_prod_volume_eq_prod (fun (w : RealInfinitePlace₂ K) (x : ℝ) => gR (w ∈ p) (u w) x * cexp (2 * π * I * (x * y.1 w : ℝ))),
    integral_fintype_prod_volume_eq_prod (fun (w : ComplexPlace₃ K) (x : ℂ) => gC (u w) x * cexp (2 * π * I * (2 * (x * y.2 w).re : ℝ)))]
  simp only [fourier_realGaussian₂, fourier_complexGaussian₂]
  simp only [Finset.prod_mul_distrib, prod_ite_p, Finset.prod_const, GG, nu, ← ofReal_prod, ← Real.exp_sum,
    neg_add, Real.exp_add, Finset.sum_neg_distrib, Pi.neg_apply, ofReal_mul, one_div, Finset.card_univ]
  ring
def c0 (K : Type) [Field K] [NumberField K] : ℂ := (1 / 2) ^ nrRealPlaces K * (1 / 4) ^ nrComplexPlaces K
lemma c0_ne : c0 K ≠ 0 := by simp [c0]
lemma prod_cpow {ι : Type} (S : Finset ι) (f : ι → ℝ) (h : ∀ i, 0 ≤ f i) (z : ℂ) :
    ∏ i ∈ S, (f i : ℂ) ^ z = ((∏ i ∈ S, f i : ℝ) : ℂ) ^ z := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, ofReal_mul,
      mul_cpow_ofReal_nonneg (h a) (Finset.prod_nonneg fun i _ => h i)]
lemma Gam_eq (p : Finset (RealInfinitePlace₂ K)) (s : ℂ) : Gam p s =
    Gammaℂ s ^ nrComplexPlaces K * ∏ w : RealInfinitePlace₂ K, Gammaℝ (s + if w ∈ p then 1 else 0) := by
  unfold Gam; congr!
lemma G_gam (p : Finset (RealInfinitePlace₂ K)) {x : K} (hx : x ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    ∫ u, GG p u (mixedEmbedding K x) * cexp (s * nu u) =
      c0 K * Gam p s * (sgn p x * ((|(Algebra.norm ℚ x : ℚ)| : ℝ) : ℂ) ^ (-s)) := by
  let f : InfinitePlace K → ℝ → ℂ := fun w t => if h : w.IsReal then
    gR (⟨w, h⟩ ∈ p) t (embedding_of_isReal h x) * cexp (s * t) else gC t (w.embedding x) * cexp (s * (2 * t : ℝ))
  have f1 (w : RealInfinitePlace₂ K) : f w = fun t => gR (w ∈ p) t (embedding_of_isReal w.2 x) * cexp (s * t) := by
    ext t; simp only [f, dif_pos w.2]
  have f2 (w : ComplexPlace₃ K) : f w = fun t => gC t (w.1.embedding x) * cexp (s * (2 * t : ℝ)) := by
    ext t; simp only [f, dif_neg (not_isReal_iff_isComplex.2 w.2)]
  have e (u) : GG p u (mixedEmbedding K x) * cexp (s * nu u) = ∏ w, f w (u w) := by
    rw [prod_eq_prod_mul_prod]
    simp only [f1, f2, GG, nu, Finset.prod_mul_distrib, ← Complex.exp_sum, ← Finset.mul_sum, ← ofReal_sum, ofReal_add, mul_add,
      Complex.exp_add, mixedEmbedding_apply_isReal, mixedEmbedding_apply_isComplex]
    ring
  simp only [e]
  rw [integral_fintype_prod_volume_eq_prod f, prod_eq_prod_mul_prod]
  have n : (|(Algebra.norm ℚ x : ℚ)| : ℝ) = (∏ w : RealInfinitePlace₂ K, |embedding_of_isReal w.2 x|) * ∏ w : ComplexPlace₃ K, ‖w.1.embedding x‖ ^ 2 := by
    have := prod_eq_abs_norm x
    rw [prod_eq_prod_mul_prod, Rat.cast_abs] at this
    rw [← this]; simp only [← Real.norm_eq_abs, norm_embedding_of_isReal, norm_embedding_eq]; simp
  simp only [f1, f2, mellin_realGaussian_eq_realGammaFactor _ ((map_ne_zero _).2 hx) hs, mellin_complexGaussian_eq_complexGammaFactor ((map_ne_zero _).2 hx) hs, Finset.prod_mul_distrib,
    prod_ite_p, Finset.prod_const, Finset.card_univ, c0, Gam_eq, sgn]
  rw [n, ofReal_mul, mul_cpow_ofReal_nonneg (by positivity) (by positivity), prod_cpow _ _ (fun _ => by positivity),
    prod_cpow _ _ (fun _ => by positivity)]
  ring
def lg (e : K) : InfinitePlace K → ℝ := fun w => Real.log (w e)
lemma G_unit (p : Finset (RealInfinitePlace₂ K)) (u) {e : K} (he : e ≠ 0) (x : mixedSpace K) :
    GG p u (mixedEmbedding K e * x) = sgn p e * GG p (u + lg e) x := by
  have h (w : InfinitePlace K) : Real.exp ((u + lg e) w) = Real.exp (u w) * w e := by
    simp [lg, Real.exp_add, Real.exp_log (pos_iff.2 he)]
  rw [GG, GG, sgn, ← prod_ite_p p, ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    have : w.1 e = |embedding_of_isReal w.2 e| := by rw [← Real.norm_eq_abs, norm_embedding_of_isReal]
    simp only [gR, h, this, Prod.fst_mul, Pi.mul_apply, mixedEmbedding_apply_isReal, mul_pow, sq_abs]
    have h0 : embedding_of_isReal w.2 e ≠ 0 := (map_ne_zero _).2 he
    generalize embedding_of_isReal w.2 e = y at *
    rw [← mul_assoc (ite _ _ _)]; congr 1
    · split_ifs
      · rcases lt_or_gt_of_ne h0 with h | h
        · simp [h, abs_of_neg h]; ring
        · simp [h, abs_of_pos h]; ring
      · simp
    · congr 3; ring
  · refine Finset.prod_congr rfl fun w _ => ?_
    simp only [gC, h, Prod.snd_mul, Pi.mul_apply, mixedEmbedding_apply_isComplex, norm_mul, norm_embedding_eq]
    congr 3; ring
lemma G_zero (p : Finset (RealInfinitePlace₂ K)) (u) : GG p u 0 = if p = ∅ then 1 else 0 := by
  simp only [GG, gR, gC, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Finset.prod_mul_distrib, prod_ite_p]
  split_ifs with h
  · simp [h]
  · simp [h]
lemma G_cont (p : Finset (RealInfinitePlace₂ K)) : Continuous fun z : (InfinitePlace K → ℝ) × mixedSpace K => GG p z.1 z.2 := by
  unfold GG gR gC
  refine (continuous_finsetProd _ fun w _ => ?_).mul (by fun_prop)
  split_ifs <;> fun_prop
lemma norm_realGaussian_le₂ (o : Prop) [Decidable o] (u x : ℝ) : ‖gR o u x‖ ≤ Real.exp (-(Real.exp u * |x|) ^ 2) := by
  have p3 := Real.pi_gt_three
  rw [gR, norm_mul, ← ofReal_neg, ← ofReal_exp, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    show π * x ^ 2 * Real.exp u ^ 2 = π * (Real.exp u * |x|) ^ 2 by rw [mul_pow, sq_abs]; ring]
  have : ‖(if o then ((Real.exp u * x : ℝ) : ℂ) else 1)‖ ≤ Real.exp ((Real.exp u * |x|) ^ 2) := by
    split_ifs
    · rw [norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      generalize Real.exp u * |x| = y
      nlinarith [Real.add_one_le_exp (y ^ 2), sq_nonneg (y - 1 / 2)]
    · simpa using by positivity
  refine (mul_le_mul_of_nonneg_right this (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]; nlinarith [sq_nonneg (Real.exp u * |x|)]
lemma norm_complexGaussian_le₂ (u : ℝ) (x : ℂ) : ‖gC u x‖ ≤ Real.exp (-(Real.exp u * ‖x‖) ^ 2) := by
  have p3 := Real.pi_gt_three
  rw [gC, ← ofReal_neg, ← ofReal_exp, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  nlinarith [sq_nonneg (Real.exp u * ‖x‖)]
lemma G_le (p : Finset (RealInfinitePlace₂ K)) {u} {a : ℝ} (ha : 0 ≤ a) (h : ∀ w, a ≤ Real.exp (u w)) (x : mixedSpace K) :
    ‖GG p u x‖ ≤ Real.exp (-(a * ‖x‖) ^ 2) := by
  have : ‖GG p u x‖ ≤ Real.exp (-∑ w, (Real.exp (u w) * normAtPlace w x) ^ 2) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum, prod_eq_prod_mul_prod, GG, norm_mul, norm_prod, norm_prod]
    gcongr with w _ w _
    · rw [normAtPlace_apply_of_isReal w.2]; exact norm_realGaussian_le₂ _ _ _
    · rw [normAtPlace_apply_of_isComplex w.2]; exact norm_complexGaussian_le₂ _ _
  refine this.trans (Real.exp_le_exp.2 (neg_le_neg ?_))
  obtain ⟨w, -, hw⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun w => normAtPlace w x
  rw [norm_eq_sup'_normAtPlace, hw]
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ w))
  have := normAtPlace_nonneg w x
  gcongr; exact h w
end ClassFieldsTheory.Th
end
end
section
open MeasureTheory Set Complex NumberField NumberField.InfinitePlace NumberField.mixedEmbedding WeilDeligneTheory.F
open scoped Real Classical
noncomputable section
namespace ClassFieldsTheory.Th
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
variable {K : Type} [Field K] [NumberField K]
def Good (Φ : K → ℂ) : Prop := (∃ D : ℕ, 0 < D ∧ ∀ x, Φ x ≠ 0 → ∃ a : 𝓞 K, (a : K) = D * x) ∧ ∃ M, ∀ x, ‖Φ x‖ ≤ M
lemma summable_norm_mixedEmbedding_rpow_neg₂ {b : ℝ} (hb : Module.finrank ℚ K < b) : Summable fun a : 𝓞 K => ‖mixedEmbedding K a‖ ^ (-b) := by
  have h := ZLattice.summable_norm_rpow (mixedEmbedding.integerLattice K) (-b) (by
    rw [ZLattice.rank ℝ, mixedEmbedding.finrank]; linarith)
  let φ : 𝓞 K → mixedEmbedding.integerLattice K := fun a => ⟨mixedEmbedding K a, a, rfl⟩
  exact h.comp_injective (i := φ) fun a a' e => by
    exact_mod_cast mixedEmbedding_injective K (congrArg Subtype.val e)
lemma Good.sum {Φ : K → ℂ} (h : Good Φ) {b : ℝ} (hb : Module.finrank ℚ K < b) :
    Summable fun x : K => ‖Φ x‖ * ‖mixedEmbedding K x‖ ^ (-b) := by
  obtain ⟨⟨D, D0, hD⟩, M, hM⟩ := h
  have D1 : (D : K) ≠ 0 := by exact_mod_cast D0.ne'
  have inj : Function.Injective fun a : 𝓞 K => (a : K) / D := fun a a' e => by
    exact_mod_cast (div_left_inj' D1).1 e
  rw [← inj.summable_iff fun x hx => ?_]
  · refine .of_nonneg_of_le (fun _ => by simp only [Function.comp]; positivity) (fun a => ?_)
      ((summable_norm_mixedEmbedding_rpow_neg₂ hb).mul_left (M * (D : ℝ)⁻¹ ^ (-b)))
    have : mixedEmbedding K ((a : K) / D) = (D : ℝ)⁻¹ • mixedEmbedding K a := by
      rw [eq_inv_smul_iff₀ (by exact_mod_cast D0.ne'), Nat.cast_smul_eq_nsmul, ← map_nsmul, nsmul_eq_mul,
        mul_div_cancel₀ _ D1]
    simp only [Function.comp, this, _root_.norm_smul, norm_inv, Real.norm_natCast]
    rw [Real.mul_rpow (by positivity) (by positivity), mul_assoc]
    gcongr; exact hM _
  · by_contra h0
    obtain ⟨a, ha⟩ := hD x (by rintro e; simp [e] at h0)
    exact hx ⟨a, by simp only [ha]; field_simp⟩
lemma exp_le {y b : ℝ} (hy : 0 < y) (hb : 0 ≤ b) : Real.exp (-y ^ 2) ≤ Real.exp (b ^ 2) * y ^ (-b) := by
  rw [Real.rpow_def_of_pos hy, ← Real.exp_add, Real.exp_le_exp]
  have := Real.log_le_sub_one_of_pos hy
  nlinarith [sq_nonneg (y - b), mul_le_mul_of_nonneg_left this hb]
lemma Good.rho {Φ : K → ℂ} (h : Good Φ) {b : ℝ} (hb : Module.finrank ℚ K < b) : ∃ ρ : K → ℝ, Summable ρ ∧
    (∀ x, 0 ≤ ρ x) ∧ ∀ x ≠ 0, ∀ a > 0, ‖Φ x‖ * Real.exp (-(a * ‖mixedEmbedding K x‖) ^ 2) ≤ ρ x * a ^ (-b) := by
  refine ⟨_, (h.sum hb).mul_left (Real.exp (b ^ 2)), fun _ => by positivity, fun x hx a ha => ?_⟩
  have : 0 < ‖mixedEmbedding K x‖ := norm_pos_iff.2 ((map_ne_zero _).2 hx)
  have e := exp_le (mul_pos ha this) ((Nat.cast_nonneg _).trans hb.le)
  rw [Real.mul_rpow ha.le this.le] at e
  refine (mul_le_mul_of_nonneg_left e (norm_nonneg _)).trans_eq (by ring)
lemma Good.summable_norm_mul_exp_neg_sq {Φ : K → ℂ} (h : Good Φ) {a : ℝ} (ha : 0 < a) :
    Summable fun x : K => ‖Φ x‖ * Real.exp (-(a * ‖mixedEmbedding K x‖) ^ 2) := by
  obtain ⟨ρ, h1, -, h2⟩ := h.rho (lt_add_one _)
  refine .of_norm_bounded_eventually (h1.mul_right (a ^ (-((Module.finrank ℚ K : ℝ) + 1)))) ?_
  filter_upwards [(finite_singleton (0 : K)).compl_mem_cofinite] with x hx
  rw [Real.norm_of_nonneg (by positivity)]; exact h2 x hx a ha
lemma exp_norm (u : InfinitePlace K → ℝ) (w) : Real.exp (-‖u‖) ≤ Real.exp (u w) :=
  Real.exp_le_exp.2 (neg_le_of_abs_le (norm_le_pi_norm u w))
lemma Good.summable_mul_mixedGaussian {Φ : K → ℂ} (h : Good Φ) (p u) : Summable fun x : K => Φ x * GG p u (mixedEmbedding K x) :=
  .of_norm_bounded (h.summable_norm_mul_exp_neg_sq (Real.exp_pos (-‖u‖))) fun x => by
    rw [norm_mul]; gcongr; exact G_le p (Real.exp_pos _).le (exp_norm u) _
lemma sum_inj {κ : Type} {φ : κ → K} (hφ : Function.Injective φ) {D : ℕ} (D0 : 0 < D)
    (hD : ∀ k, ∃ a : 𝓞 K, (a : K) = D * φ k) {a : ℝ} (ha : 0 < a) :
    Summable fun k => Real.exp (-(a * ‖mixedEmbedding K (φ k)‖) ^ 2) := by
  have : Good (indicator (range φ) fun _ => (1 : ℂ)) := ⟨⟨D, D0, fun x hx => by
    obtain ⟨k, rfl⟩ := mem_of_indicator_ne_zero hx; exact hD k⟩, 1, fun x => by
      by_cases h : x ∈ range φ <;> simp [h]⟩
  simpa [Function.comp_def] using (this.summable_norm_mul_exp_neg_sq ha).comp_injective hφ
lemma G_int (p : Finset (RealInfinitePlace₂ K)) (u) : Integrable (GG p u) := by
  have h := G_four p u 1
  have : Integrable fun x => GG p u x * cexp (2 * π * I * tr (x * 1)) := .of_integral_ne_zero (by
    rw [h]; simp [GG, gR, gC, Finset.prod_eq_zero_iff]; intro _ _; split_ifs <;> simp)
  have c : Continuous (fun x => GG p u x) := (G_cont p).comp₂ continuous_const continuous_id
  refine this.mono c.aestronglyMeasurable (.of_forall fun x => ?_)
  simp [norm_exp]
abbrev IntegralBasisIndex₂ (K : Type) [Field K] [NumberField K] := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
def dl (k : IntegralBasisIndex₂ K → ℤ) : K := (integralBasis K).traceDual.equivFun.symm fun i => (k i : ℚ)
lemma dualLatticeElement_injective : Function.Injective (dl (K := K)) := fun k l e => funext fun i => by
  exact_mod_cast congrFun ((LinearEquiv.injective _) e) i
lemma trace_integralBasis_mul_dualLatticeElement (k i) : Algebra.trace ℚ K (integralBasis K i * dl k) = k i := by
  rw [mul_comm, ← Algebra.traceForm_apply, ← Module.Basis.traceDual_repr_apply, ← Module.Basis.equivFun_apply, dl,
    LinearEquiv.apply_symm_apply]
lemma mem_range_dualLatticeElement_iff (y : K) : y ∈ range dl ↔ ∀ a : 𝓞 K, eT (a * y) = 1 := by
  simp only [eT_eq_one]
  constructor
  · rintro ⟨k, rfl⟩ a
    refine ⟨∑ i, (RingOfIntegers.basis K).repr a i * k i, ?_⟩
    conv_lhs => rw [← (integralBasis K).sum_repr (a : K)]
    simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, trace_integralBasis_mul_dualLatticeElement]
    simp [integralBasis_repr_apply, RingOfIntegers.coe_eq_algebraMap]
  · intro h
    choose k hk using fun i => h (RingOfIntegers.basis K i)
    refine ⟨k, (LinearEquiv.symm_apply_eq _).2 (funext fun i => ?_)⟩
    rw [Module.Basis.equivFun_apply, Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply, mul_comm,
      integralBasis_apply, ← hk]
lemma exists_denominator_dualLatticeElement : ∃ D : ℕ, 0 < D ∧ ∀ k, ∃ a : 𝓞 K, (a : K) = D * dl k := by
  obtain ⟨⟨_, d, d0, rfl⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (Algebra.algebraMapSubmonoid (𝓞 K) (nonZeroDivisors ℤ)) (S := K) (integralBasis K).traceDual
  choose c hc using h
  refine ⟨d.natAbs, Int.natAbs_pos.2 (nonZeroDivisors.ne_zero d0), fun k => ⟨d.sign * ∑ i, k i * c i, ?_⟩⟩
  have : ((d.natAbs : ℕ) : K) = d.sign * d := by rw [← Int.cast_mul, Int.sign_mul_self_eq_natAbs, Int.cast_natCast]
  rw [this, dl, mul_assoc]
  simp only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_sum, map_intCast, hc, Module.Basis.equivFun_symm_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Algebra.smul_def]; ring_nf; simp
def trL : mixedSpace K →ₗ[ℝ] ℝ where
  toFun := tr
  map_add' x y := by simp [tr, mul_add, Finset.sum_add_distrib]; ring
  map_smul' c x := by simp [tr, mul_add, Finset.mul_sum, mul_left_comm]
lemma torusChar_eq_exp_trace_dualLatticeElement (k) (x : mixedSpace K) : ch k ((latticeBasis K).equivFun x) =
    cexp (2 * π * I * tr (x * mixedEmbedding K (dl k))) := by
  unfold ch; congr 3
  conv_rhs => rw [← (latticeBasis K).sum_repr x]
  change _ = trL _
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, latticeBasis_apply, ← map_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = _ * tr _
  rw [tr_emb, trace_integralBasis_mul_dualLatticeElement, mul_comm]; simp
def oz (k : IntegralBasisIndex₂ K → ℤ) : 𝓞 K := (RingOfIntegers.basis K).equivFun.symm k
lemma latticeBasis_symm_intCast_eq_mixedEmbedding₂ (k) : (latticeBasis K).equivFun.symm (fun i => (k i : ℝ)) = mixedEmbedding K (oz k) := by
  simp [oz, integralBasis_apply, RingOfIntegers.coe_eq_algebraMap, Int.cast_smul_eq_zsmul]
lemma emb_nat (N : ℕ) (x : K) : mixedEmbedding K (N * x) = (N : ℝ) • mixedEmbedding K x := by
  rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, nsmul_eq_mul]
lemma four_shift (p : Finset (RealInfinitePlace₂ K)) (u) {N : ℕ} (N0 : 0 < N) (z y : K) :
    ∫ x, GG p u (mixedEmbedding K z + (N : ℝ) • x) * cexp (2 * π * I * tr (x * mixedEmbedding K (N * y))) =
      ((N : ℝ) ^ Module.finrank ℚ K)⁻¹ * (eT (z * y) : ℂ) *
      (I ^ p.card * (2⁻¹ ^ nrComplexPlaces K) * Real.exp (-nu u) * GG p (-u) (mixedEmbedding K y)) := by
  let F : mixedSpace K → ℂ := fun x => GG p u x * cexp (2 * π * I * tr (x * mixedEmbedding K y))
  have e (x) : GG p u (mixedEmbedding K z + (N : ℝ) • x) * cexp (2 * π * I * tr (x * mixedEmbedding K (N * y))) =
      (eT (z * y) : ℂ) * F (mixedEmbedding K z + (N : ℝ) • x) := by
    have : tr ((mixedEmbedding K z + (N : ℝ) • x) * mixedEmbedding K y) =
        (Algebra.trace ℚ K (z * y) : ℚ) + tr (x * mixedEmbedding K (N * y)) := by
      rw [add_mul, ← map_mul, ← tr_emb, emb_nat, smul_mul_assoc, mul_smul_comm]; exact trL.map_add _ _
    simp only [F, this, eT, AddChar.coe_mk, Circle.coe_exp]
    rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
  simp only [e]
  rw [integral_const_mul, Measure.integral_comp_smul volume (fun x => F (mixedEmbedding K z + x)),
    integral_add_left_eq_self, G_four, mixedEmbedding.finrank, abs_of_pos (by positivity), real_smul]
  push_cast; ring
theorem coset (p : Finset (RealInfinitePlace₂ K)) (u) {N : ℕ} (N0 : 0 < N) (z : K) :
    (Summable fun k => (eT (z * (dl k / N)) : ℂ) * GG p (-u) (mixedEmbedding K (dl k / N))) ∧
    ∑' a : 𝓞 K, GG p u (mixedEmbedding K (z + N * a)) = I ^ p.card * Real.exp (-nu u) *
      ((√|(discr K : ℝ)| * (N : ℝ) ^ Module.finrank ℚ K)⁻¹ : ℝ) *
      ∑' k, (eT (z * (dl k / N)) : ℂ) * GG p (-u) (mixedEmbedding K (dl k / N)) := by
  have N1 : (N : K) ≠ 0 := by exact_mod_cast N0.ne'
  obtain ⟨D, D0, hD⟩ := exists_denominator_dualLatticeElement (K := K)
  have S : Summable fun k => (eT (z * (dl k / N)) : ℂ) * GG p (-u) (mixedEmbedding K (dl k / N)) := by
    refine .of_norm_bounded (sum_inj (φ := fun k => dl k / (N : K)) (fun k l e => dualLatticeElement_injective ((div_left_inj' N1).1 e))
      (mul_pos D0 N0) (fun k => ?_) (Real.exp_pos (-‖-u‖))) fun k => ?_
    · obtain ⟨a, ha⟩ := hD k; exact ⟨a, by rw [ha]; push_cast; field_simp⟩
    · rw [norm_mul, Circle.norm_coe, one_mul]; exact G_le p (Real.exp_pos _).le (exp_norm _) _
  refine ⟨S, ?_⟩
  have hc (k) : ∫ x, GG p u (mixedEmbedding K z + (N : ℝ) • x) * ch k ((latticeBasis K).equivFun x) =
      (((N : ℝ) ^ Module.finrank ℚ K)⁻¹ * (I ^ p.card * (2⁻¹ ^ nrComplexPlaces K) * Real.exp (-nu u))) *
      ((eT (z * (dl k / N)) : ℂ) * GG p (-u) (mixedEmbedding K (dl k / N))) := by
    have := four_shift p u N0 z (dl k / N)
    rw [mul_div_cancel₀ _ N1] at this
    simp only [torusChar_eq_exp_trace_dualLatticeElement, this]; ring
  have P := poisson (latticeBasis K) volume (f := fun x => GG p u (mixedEmbedding K z + (N : ℝ) • x))
    ((G_cont p).comp₂ continuous_const (by fun_prop))
    (((G_int p u).comp_add_left _).comp_smul (by exact_mod_cast N0.ne')) (fun C hC => ?_)
    (by simp only [hc]; exact S.mul_left _)
  · simp only [hc, latticeBasis_symm_intCast_eq_mixedEmbedding₂, ← emb_nat, ← map_add] at P
    rw [tsum_mul_left, Measure.real, volume_fundamentalDomain_latticeBasis] at P
    rw [← (RingOfIntegers.basis K).equivFun.symm.toEquiv.tsum_eq]
    have d0 : (√|(discr K : ℝ)| : ℂ) ≠ 0 := by
      have : (discr K : ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero K
      exact_mod_cast (show 0 < √|(discr K : ℝ)| by positivity).ne'
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (nrComplexPlaces K) (inv_ne_zero two_ne_zero)) d0)
    convert P using 1
    · simp [oz, Int.norm_eq_abs]
    · push_cast; field_simp
  · obtain ⟨R, hR⟩ := (hC.image (f := fun x => mixedEmbedding K z + (N : ℝ) • x) (by fun_prop)).isBounded.exists_norm_le
    set a := Real.exp (-‖u‖)
    have a0 : 0 < a := Real.exp_pos _
    refine ⟨_, (sum_inj (φ := fun k => (N : K) * (oz (K := K) k : K)) (fun k l e => ?_) one_pos (fun k => ⟨(N : 𝓞 K) * oz k, by simp⟩)
      (half_pos a0)).mul_left (Real.exp ((a * R) ^ 2)), fun x hx k => ?_⟩
    · exact (RingOfIntegers.basis K).equivFun.symm.injective (RingOfIntegers.ext (mul_left_cancel₀ N1 e))
    · refine (G_le p a0.le (exp_norm u) _).trans ?_
      rw [latticeBasis_symm_intCast_eq_mixedEmbedding₂, smul_add, ← emb_nat, ← add_assoc, ← Real.exp_add, Real.exp_le_exp]
      have h1 := hR _ ⟨x, hx, rfl⟩
      simp only at h1
      generalize mixedEmbedding K z + (N : ℝ) • x = v at *
      generalize mixedEmbedding K (N * oz k) = l
      have h2 : ‖l‖ ≤ ‖v + l‖ + R := (norm_le_add_norm_add' v l).trans (by linarith)
      have h3 : a * ‖l‖ ≤ a * ‖v + l‖ + a * R := by nlinarith
      have h4 : (a * ‖l‖) ^ 2 ≤ (a * ‖v + l‖ + a * R) ^ 2 := by gcongr
      nlinarith [sq_nonneg (a * ‖v + l‖ - a * R), sq_nonneg (a * ‖v + l‖), sq_nonneg (a * R)]
end ClassFieldsTheory.Th
end
end
section
open MeasureTheory Set Complex NumberField NumberField.InfinitePlace NumberField.mixedEmbedding WeilDeligneTheory.F
open scoped Real Classical
noncomputable section
namespace ClassFieldsTheory.Th
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
variable {K : Type} [Field K] [NumberField K]
abbrev IntegersModSquare₂ (K : Type) [Field K] (N : ℕ) := 𝓞 K ⧸ Ideal.span {(N : 𝓞 K) ^ 2}
lemma finite_integersModSquare₂ {N : ℕ} (N0 : 0 < N) : Finite (IntegersModSquare₂ K N) := Ideal.finiteQuotientOfFreeOfNeBot _ (by
  rw [Ne, Ideal.span_singleton_eq_bot]; exact pow_ne_zero _ (by exact_mod_cast N0.ne'))
lemma red {N : ℕ} (N0 : 0 < N) (a : 𝓞 K) : ∃ c : 𝓞 K,
    ((Quotient.out (Ideal.Quotient.mk _ a : IntegersModSquare₂ K N) : 𝓞 K) : K) / N = a / N + N * c := by
  have N1 : (N : K) ≠ 0 := by exact_mod_cast N0.ne'
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 (Ideal.Quotient.mk_out (Ideal.Quotient.mk _ a : IntegersModSquare₂ K N)))
  refine ⟨c, ?_⟩
  rw [eq_add_of_sub_eq hc.symm]; push_cast; field_simp; ring
lemma HasLevel₃.good {N : ℕ} {Φ : K → ℂ} (h : Lev N Φ) : Good Φ := by
  refine ⟨⟨N, h.1, h.2.1⟩, ?_⟩
  have := finite_integersModSquare₂ (K := K) h.1
  have N1 : (N : K) ≠ 0 := by exact_mod_cast h.1.ne'
  obtain ⟨M, hM⟩ := (finite_range fun j : IntegersModSquare₂ K N => ‖Φ (((Quotient.out j : 𝓞 K) : K) / N)‖).bddAbove
  refine ⟨max M 0, fun x => ?_⟩
  by_cases hx : Φ x = 0
  · simp [hx]
  obtain ⟨a, ha⟩ := h.2.1 x hx
  obtain ⟨c, hc⟩ := red h.1 a
  have := hM ⟨Ideal.Quotient.mk _ a, rfl⟩
  simp only [hc, h.2.2, ha, mul_div_cancel_left₀ _ N1] at this
  exact le_max_of_le_left this
lemma traceChar_eq_one_iff_mem_dualLattice_div {N : ℕ} (N0 : 0 < N) (y : K) : (∀ a : 𝓞 K, eT (N * a * y) = 1) ↔ y ∈ range fun k => dl k / (N : K) := by
  have N1 : (N : K) ≠ 0 := by exact_mod_cast N0.ne'
  simp only [mul_comm (N : K), mul_assoc, ← mem_range_dualLatticeElement_iff]
  exact ⟨fun ⟨k, h⟩ => ⟨k, by simp only [h]; field_simp⟩, fun ⟨k, h⟩ => ⟨k, by rw [← h]; field_simp⟩⟩
lemma HasLevel₃.good_fourierTransform {N : ℕ} {Φ : K → ℂ} (h : Lev N Φ) : Good (FT N Φ) := by
  have := finite_integersModSquare₂ (K := K) h.1
  have := Fintype.ofFinite (IntegersModSquare₂ K N)
  have N1 : (N : K) ≠ 0 := by exact_mod_cast h.1.ne'
  obtain ⟨D, D0, hD⟩ := exists_denominator_dualLatticeElement (K := K)
  refine ⟨⟨D * N, mul_pos D0 h.1, fun y hy => ?_⟩, ‖(((√|(discr K : ℝ)| * (N : ℝ) ^ Module.finrank ℚ K)⁻¹ : ℝ) : ℂ)‖ *
    ∑ j : IntegersModSquare₂ K N, ‖Φ (((Quotient.out j : 𝓞 K) : K) / N)‖, fun y => ?_⟩
  · obtain ⟨k, rfl⟩ := (traceChar_eq_one_iff_mem_dualLattice_div h.1 y).1 (by by_contra h'; exact hy (if_neg h'))
    obtain ⟨a, ha⟩ := hD k; exact ⟨a, by rw [ha]; push_cast; field_simp⟩
  · unfold FT; split_ifs
    · rw [norm_mul, finsum_eq_sum_of_fintype]; gcongr
      exact (norm_sum_le _ _).trans_eq (by simp only [norm_mul, Circle.norm_coe, mul_one])
    · rw [norm_zero]; positivity
lemma sgn_sq (p : Finset (RealInfinitePlace₂ K)) {e : K} (he : e ≠ 0) : sgn p e * sgn p e = 1 := by
  rw [sgn, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun w _ => ?_
  rcases lt_or_gt_of_ne ((map_ne_zero (embedding_of_isReal w.2)).2 he) with h | h <;> simp [h]
lemma finiteFourierTransform_unit_mul {N : ℕ} {Φ : K → ℂ} (h : Lev N Φ) (p) (ε : (𝓞 K)ˣ) (hε : ∀ x, Φ (ε * x) * sgn p (ε : K) = Φ x) (y : K) :
    FT N Φ (ε * y) * sgn p (ε : K) = FT N Φ y := by
  have := finite_integersModSquare₂ (K := K) h.1
  have := Fintype.ofFinite (IntegersModSquare₂ K N)
  have s := sgn_sq p (Units.coe_ne_zero ε)
  have c : (∀ a : 𝓞 K, eT (N * a * (ε * y)) = 1) ↔ ∀ a : 𝓞 K, eT (N * a * y) = 1 := by
    refine ⟨fun H a => ?_, fun H a => ?_⟩
    · have := H (a * (ε⁻¹ : (𝓞 K)ˣ))
      have e : (((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * ε = 1 := by
        rw [RingOfIntegers.coe_eq_algebraMap, ← map_mul]; simp
      rw [← this]; congr 1; push_cast
      linear_combination -(N * a * y) * e
    · rw [← H (a * ε)]; congr 1; push_cast; ring
  unfold FT
  rw [c]
  split_ifs with H
  · rw [mul_assoc]; congr 1
    simp only [finsum_eq_sum_of_fintype]
    rw [← Equiv.sum_comp (Units.map (Ideal.Quotient.mk (Ideal.span {(N : 𝓞 K) ^ 2})).toMonoidHom ε).mulLeft
      fun j : IntegersModSquare₂ K N => Φ (((Quotient.out j : 𝓞 K) : K) / N) * (eT (((Quotient.out j : 𝓞 K) : K) / N * y) : ℂ),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨c, hc⟩ := red h.1 ((ε : 𝓞 K) * Quotient.out j)
    rw [map_mul, Ideal.Quotient.mk_out] at hc
    erw [hc]
    rw [h.2.2, add_mul, AddChar.map_add_eq_mul, H, mul_one, ← hε]
    have e1 : (((ε : 𝓞 K) * Quotient.out j : 𝓞 K) : K) / N = ε * (((Quotient.out j : 𝓞 K) : K) / N) := by
      push_cast; ring
    rw [e1, show ((Quotient.out j : 𝓞 K) : K) / N * (ε * y) = ε * (((Quotient.out j : 𝓞 K) : K) / N) * y by ring]
    rw [mul_right_comm, mul_assoc (Φ _), s, mul_one]
  · simp
def th (p : Finset (RealInfinitePlace₂ K)) (Φ : K → ℂ) (u : InfinitePlace K → ℝ) : ℂ := ∑' x : K, Φ x * GG p u (mixedEmbedding K x)
theorem theta_functional_equation {N : ℕ} {Φ : K → ℂ} (h : Lev N Φ) (p u) :
    th p Φ u = I ^ p.card * Real.exp (-nu u) * th p (FT N Φ) (-u) := by
  have := finite_integersModSquare₂ (K := K) h.1
  have := Fintype.ofFinite (IntegersModSquare₂ K N)
  have N1 : (N : K) ≠ 0 := by exact_mod_cast h.1.ne'
  let r : IntegersModSquare₂ K N → K := fun j => ((Quotient.out j : 𝓞 K) : K) / N
  let ψ : IntegersModSquare₂ K N × 𝓞 K → K := fun z => r z.1 + N * z.2
  have inj : Function.Injective ψ := by
    rintro ⟨j, a⟩ ⟨j', a'⟩ e
    have e' : Quotient.out j + (N : 𝓞 K) ^ 2 * a = Quotient.out j' + (N : 𝓞 K) ^ 2 * a' := RingOfIntegers.ext (by
      simp only [ψ, r] at e; push_cast; field_simp at e; exact e)
    have z : Ideal.Quotient.mk (Ideal.span {(N : 𝓞 K) ^ 2}) ((N : 𝓞 K) ^ 2) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    have := congrArg (Ideal.Quotient.mk (Ideal.span {(N : 𝓞 K) ^ 2})) e'
    simp only [map_add, map_mul, z, Ideal.Quotient.mk_out, zero_mul, add_zero] at this
    subst this
    exact Prod.ext rfl (RingOfIntegers.ext (mul_left_cancel₀ N1 (add_left_cancel e)))
  have inj2 : Function.Injective fun k => dl k / (N : K) := fun k l e => dualLatticeElement_injective ((div_left_inj' N1).1 e)
  rw [th, th, ← inj.tsum_eq, ← inj2.tsum_eq, Summable.tsum_prod (by exact ((HasLevel₃.good h).summable_mul_mixedGaussian p u).comp_injective inj), tsum_fintype]
  · simp only [ψ, h.2.2, tsum_mul_left, (coset p u h.1 _).2]
    have this (k) : FT N Φ (dl k / N) * GG p (-u) (mixedEmbedding K (dl k / N)) =
        ((√|(discr K : ℝ)| * (N : ℝ) ^ Module.finrank ℚ K)⁻¹ : ℝ) * ∑ j, Φ (r j) *
          ((eT (r j * (dl k / N)) : ℂ) * GG p (-u) (mixedEmbedding K (dl k / N))) := by
      rw [FT, if_pos ((traceChar_eq_one_iff_mem_dualLattice_div h.1 _).2 ⟨k, rfl⟩), finsum_eq_sum_of_fintype, mul_assoc, Finset.sum_mul]
      simp only [mul_assoc, r]
    simp only [this]
    rw [tsum_mul_left, Summable.tsum_finsetSum fun j _ => (coset p u h.1 _).1.mul_left _]
    simp only [tsum_mul_left, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · intro y hy
    exact (traceChar_eq_one_iff_mem_dualLattice_div h.1 y).1 (by by_contra h'; exact hy (by simp only [FT, if_neg h', zero_mul]))
  · intro x hx
    obtain ⟨a, ha⟩ := h.2.1 x (left_ne_zero_of_mul hx)
    obtain ⟨c, hc⟩ := red h.1 a
    exact ⟨(Ideal.Quotient.mk _ a, -c), by simp only [ψ, r, hc, ha]; push_cast; field_simp; ring⟩
end ClassFieldsTheory.Th
end
end
section
open MeasureTheory Set Complex NumberField NumberField.InfinitePlace NumberField.mixedEmbedding WeilDeligneTheory.F
open scoped Real Classical
noncomputable section
namespace ClassFieldsTheory.Th
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
variable {K : Type} [Field K] [NumberField K]
open NumberField.Units NumberField.Units.dirichletUnitTheorem
def NormLogSpaceSplitting₂ : (InfinitePlace K → ℝ) →ₗ[ℝ] ℝ × logSpace K where
  toFun u := (nu u, fun w => mult w.1 * (u w - nu u / Module.finrank ℚ K))
  map_add' u v := by ext <;> simp [nu_eq, mul_add, Finset.sum_add_distrib]; ring
  map_smul' c u := by ext <;> simp [nu_eq, mul_left_comm _ c, ← Finset.mul_sum]; ring
lemma normLogSpaceSplitting_injective₂ : Function.Injective (NormLogSpaceSplitting₂ (K := K)) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
  have h0 : nu u = 0 := congrArg Prod.fst hu
  have h1 (w) (hw : w ≠ w₀) : u w = 0 := by
    have : (mult w : ℝ) * (u w - nu u / Module.finrank ℚ K) = 0 := congrFun (congrArg Prod.snd hu) ⟨w, hw⟩
    simpa [h0, mult_ne_zero] using this
  rw [nu_eq, Finset.sum_eq_single w₀ (fun w _ hw => by simp [h1 w hw]) (by simp)] at h0
  ext w; by_cases hw : w = w₀
  · simpa [hw, mult_ne_zero] using h0
  · exact h1 w hw
def AA (K : Type) [Field K] [NumberField K] : (ℝ × logSpace K) ≃L[ℝ] (InfinitePlace K → ℝ) :=
  (LinearMap.linearEquivOfInjective NormLogSpaceSplitting₂ normLogSpaceSplitting_injective₂ (by
    have := Fintype.card_pos (α := InfinitePlace K)
    simp; omega)).symm.toContinuousLinearEquiv
lemma normLogSpaceSplitting_apply_inverse₂ (z) : NormLogSpaceSplitting₂ (AA K z) = z := (AA K).symm_apply_apply z
lemma logNorm_splittingInverse₂ (z) : nu (AA K z) = z.1 := congrArg Prod.fst (normLogSpaceSplitting_apply_inverse₂ z)
def lam (e : K) : logSpace K := fun w => mult w.1 * Real.log (w.1 e)
lemma splittingInverse_unit (ε : (𝓞 K)ˣ) : AA K (0, lam (ε : K)) = lg (ε : K) := by
  have : nu (lg (ε : K)) = 0 := by rw [nu_eq]; exact sum_mult_mul_log ε
  apply normLogSpaceSplitting_injective₂; rw [normLogSpaceSplitting_apply_inverse₂]; ext <;> simp [NormLogSpaceSplitting₂, this, lam, lg]
lemma splittingInverse_const (τ : ℝ) : AA K (τ, 0) = fun _ => τ / Module.finrank ℚ K := by
  have n : (Module.finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have : nu (fun _ : InfinitePlace K => τ / Module.finrank ℚ K) = τ := by
    rw [nu_eq, ← Finset.sum_mul, ← Nat.cast_sum, sum_mult_eq]; field_simp
  apply normLogSpaceSplitting_injective₂; rw [normLogSpaceSplitting_apply_inverse₂]; ext <;> simp [NormLogSpaceSplitting₂, this]
lemma exp_splittingInverse_lower_bound (R : ℝ) : ∃ C : ℝ, ∀ τ (h : logSpace K), ‖h‖ ≤ R → ∀ w,
    Real.exp (τ / Module.finrank ℚ K - C) ≤ Real.exp (AA K (τ, h) w) := by
  refine ⟨‖(AA K).toContinuousLinearMap‖ * R, fun τ h hh w => Real.exp_le_exp.2 ?_⟩
  have : AA K (τ, h) = AA K (τ, 0) + AA K (0, h) := by rw [← map_add]; simp
  have h1 := (AA K).toContinuousLinearMap.le_of_opNorm_le_of_le le_rfl (show ‖((0 : ℝ), h)‖ ≤ R by
    rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]; exact hh)
  have h2 := neg_le_of_abs_le ((norm_le_pi_norm (AA K (0, h)) w).trans h1)
  rw [this, splittingInverse_const, Pi.add_apply]; linarith
lemma integral_comp_splittingInverse : ∃ J : ℝ, 0 < J ∧ ∀ F : (InfinitePlace K → ℝ) → ℂ, ∫ z, F (AA K z) = J * ∫ u, F u := by
  have : (volume : Measure (ℝ × logSpace K)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  refine ⟨(volume.map (AA K)).addHaarScalarFactor volume, by
    exact_mod_cast Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _, fun F => ?_⟩
  have := (AA K).toHomeomorph.measurableEmbedding.integral_map (μ := volume) F
  have e := Measure.isAddLeftInvariant_eq_smul (volume.map (AA K)) volume
  generalize (volume.map (AA K)).addHaarScalarFactor volume = c at e
  erw [← this, e, integral_smul_nnreal_measure]; rfl
lemma lam_mul {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : lam (a * b) = lam a + lam b := by
  ext w; simp [lam, Real.log_mul (pos_iff.2 ha).ne' (pos_iff.2 hb).ne', mul_add]
lemma lam_inv (a : K) : lam a⁻¹ = -lam a := by ext w; simp [lam]
def UnitLatticeFundamentalDomain (K : Type) [Field K] [NumberField K] : Set (logSpace K) :=
  ZSpan.fundamentalDomain ((basisUnitLattice K).ofZLatticeBasis ℝ _)
def ind (h : logSpace K) : ℝ := (UnitLatticeFundamentalDomain K).indicator 1 h
def wK (K : Type) [Field K] [NumberField K] : ℝ := ∑' ε : (𝓞 K)ˣ, (torsion K : Set (𝓞 K)ˣ).indicator 1 ε
lemma summable_torsion_indicator : Summable fun ε : (𝓞 K)ˣ => (torsion K : Set (𝓞 K)ˣ).indicator (1 : (𝓞 K)ˣ → ℝ) ε :=
  summable_of_hasFiniteSupport ((show (torsion K : Set (𝓞 K)ˣ).Finite from (inferInstance : Finite (torsion K))).subset support_indicator_subset)
lemma torsionCount_pos : 0 < wK K := summable_torsion_indicator.tsum_pos (fun _ => indicator_nonneg (fun _ _ => zero_le_one) _) 1 (by simp)
lemma hasSum_indicator_sub_unitLog (h : logSpace K) : HasSum (fun ε : (𝓞 K)ˣ => ind (h - lam (ε : K))) (wK K) := by
  set B := (basisUnitLattice K).ofZLatticeBasis ℝ _
  have sp : Submodule.span ℤ (range B) = unitLattice K := Module.Basis.ofZLatticeBasis_span ..
  obtain ⟨⟨l, hl⟩, h1, h2⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain B h
  obtain ⟨ε, -, hε⟩ := sp ▸ neg_mem hl
  have hε : lam ((ε.toMul : (𝓞 K)ˣ) : K) = -l := hε
  rw [← (Equiv.mulLeft ε.toMul).hasSum_iff]
  refine (summable_torsion_indicator (K := K)).hasSum.congr_fun fun η => ?_
  have m : -lam (η : K) + l ∈ Submodule.span ℤ (range B) :=
    add_mem (neg_mem (sp ▸ ⟨Additive.ofMul η, trivial, rfl⟩)) hl
  have : h - lam ((ε.toMul * η : (𝓞 K)ˣ) : K) ∈ UnitLatticeFundamentalDomain K ↔ η ∈ torsion K := by
    rw [coe_mul, lam_mul (coe_ne_zero _) (coe_ne_zero _), hε, ← logEmbedding_eq_zero_iff]
    change _ ↔ lam (η : K) = 0
    refine ⟨fun H => ?_, fun H => ?_⟩
    · have := congrArg Subtype.val (h2 ⟨_, m⟩ (by
        change -lam (η : K) + l + h ∈ UnitLatticeFundamentalDomain K; rwa [show -lam (η : K) + l + h = h - (-l + lam (η : K)) by abel]))
      simpa using this
    · rw [H]; rw [show h - (-l + 0) = l + h by abel]; exact h1
  simp only [Function.comp, Equiv.coe_mulLeft, ind, indicator, this, SetLike.mem_coe, Pi.one_apply]
lemma hasSum_units_indicator (h : logSpace K) : HasSum (fun e : IntegerUnitsSubgroup K => ind (h - lam ((e : Kˣ) : K))) (wK K) := by
  exact (MonoidHom.ofInjective (f := Units.map (algebraMap (𝓞 K) K).toMonoidHom)
    (Units.map_injective RingOfIntegers.coe_injective)).toEquiv.hasSum_iff.1 (hasSum_indicator_sub_unitLog h)
def qe {G : Type} [Group G] (s : Subgroup G) : (G ⧸ s) × s ≃ G := Equiv.ofBijective (fun z => z.1.out * z.2) ⟨by
  rintro ⟨q, a⟩ ⟨q', a'⟩ e
  have := congrArg (QuotientGroup.mk (s := s)) e
  simp only [QuotientGroup.mk_mul_of_mem _ (Subtype.prop _), QuotientGroup.out_eq'] at this
  subst this; exact Prod.ext rfl (Subtype.ext (mul_left_cancel e)), fun g =>
  ⟨(g, ⟨(g : G ⧸ s).out⁻¹ * g, QuotientGroup.eq.1 (QuotientGroup.out_eq' _)⟩), by simp⟩⟩
def Wt (V : Subgroup Kˣ) (β : logSpace K → ℝ) : Prop := Measurable β ∧ (∃ M, ∀ h, |β h| ≤ M) ∧
  (∃ R, ∀ h, β h ≠ 0 → ‖h‖ ≤ R) ∧ ∀ h, HasSum (fun e : V => β (h - lam ((e : Kˣ) : K))) (wK K)
lemma Wt.neg {V : Subgroup Kˣ} {β} (H : Wt V β) : Wt V fun h => β (-h) := by
  obtain ⟨h1, ⟨M, h2⟩, ⟨R, h3⟩, h4⟩ := H
  refine ⟨h1.comp measurable_neg, ⟨M, fun _ => h2 _⟩, ⟨R, fun h hh => norm_neg h ▸ h3 _ hh⟩, fun h => ?_⟩
  rw [← (Equiv.inv V).hasSum_iff]
  refine (h4 (-h)).congr_fun fun e => ?_
  simp [lam_inv]; congr 1; abel
lemma Wt.int {V : Subgroup Kˣ} {β} (H : Wt V β) : Integrable β := by
  obtain ⟨h1, ⟨M, h2⟩, ⟨R, h3⟩, -⟩ := H
  refine (integrableOn_iff_integrable_of_support_subset (s := Metric.closedBall 0 R) fun h hh => by
    simpa using h3 h hh).1 (Measure.integrableOn_of_bounded (M := M) (isCompact_closedBall _ _).measure_lt_top.ne
      h1.aestronglyMeasurable (.of_forall h2))
lemma vol_pos : volume.real (UnitLatticeFundamentalDomain K) ≠ 0 := (measureReal_ne_zero_iff
  (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne).2 (ZSpan.measure_fundamentalDomain_ne_zero _)
theorem exists_Wt {V : Subgroup Kˣ} (hV : V ≤ IntegerUnitsSubgroup K) (h0 : V.relIndex (IntegerUnitsSubgroup K) ≠ 0) :
    ∃ β, Wt V β ∧ ∫ h, β h = V.relIndex (IntegerUnitsSubgroup K) * volume.real (UnitLatticeFundamentalDomain K) := by
  have := Subgroup.fintypeOfIndexNeZero h0
  let l : IntegerUnitsSubgroup K ⧸ V.subgroupOf (IntegerUnitsSubgroup K) → logSpace K := fun q => lam (((q.out : IntegerUnitsSubgroup K) : Kˣ) : K)
  have mF : MeasurableSet (UnitLatticeFundamentalDomain K) := ZSpan.fundamentalDomain_measurableSet _
  have mi : Measurable (ind (K := K)) := measurable_one.indicator mF
  obtain ⟨R, hR⟩ := (show Bornology.IsBounded (UnitLatticeFundamentalDomain K) from ZSpan.fundamentalDomain_isBounded _).exists_norm_le
  obtain ⟨R', hR'⟩ := (finite_range l).isBounded.exists_norm_le
  refine ⟨fun h => ∑ q, ind (h - l q), ⟨by fun_prop, ⟨∑ q, 1, fun h => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun q _ => ?_)⟩, ⟨R + R', fun h hh => ?_⟩, fun h => ?_⟩, ?_⟩
  · unfold ind; by_cases H : h - l q ∈ UnitLatticeFundamentalDomain K <;> simp [H]
  · obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hh
    have := norm_add_le (h - l q) (l q)
    rw [sub_add_cancel] at this
    linarith [hR _ (mem_of_indicator_ne_zero hq), hR' _ ⟨q, rfl⟩]
  · have := ((Equiv.prodComm _ _).trans (qe (V.subgroupOf (IntegerUnitsSubgroup K)))).hasSum_iff.2 (hasSum_units_indicator h)
    rw [← (Subgroup.subgroupOfEquivOfLe hV).toEquiv.hasSum_iff]
    refine this.prod_fiberwise fun e => (hasSum_fintype _).congr_fun fun q => ?_
    change ind (h - lam ((_ * _ : Kˣ) : K)) = _
    rw [Units.val_mul, lam_mul (Units.ne_zero _) (Units.ne_zero _), add_comm, ← sub_sub]; rfl
  · rw [integral_finsetSum _ fun q _ => Integrable.comp_sub_right (f := ind) ((integrable_indicator_iff mF).2
      (integrableOn_const (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne)) _]
    simp only [integral_sub_right_eq_self, ind]
    rw [integral_indicator_one mF]; simp [Subgroup.relIndex, Subgroup.index]
end ClassFieldsTheory.Th
end
end
section
open MeasureTheory Set Complex NumberField NumberField.InfinitePlace NumberField.mixedEmbedding WeilDeligneTheory.F
open scoped Real Classical
noncomputable section
namespace ClassFieldsTheory.Th
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
variable {K : Type} [Field K] [NumberField K]
open NumberField.Units NumberField.Units.dirichletUnitTheorem Filter Asymptotics
variable {Φ : K → ℂ} {V : Subgroup Kˣ} {β : logSpace K → ℝ}
def thetaWithoutConstantTerm (p : Finset (RealInfinitePlace₂ K)) (Φ : K → ℂ) (u : InfinitePlace K → ℝ) : ℂ := th p Φ u - Φ 0 * if p = ∅ then 1 else 0
lemma hasSum_thetaNonzero₂ (h : Good Φ) (p u) : HasSum (fun x : Kˣ => Φ x * GG p u (mixedEmbedding K x)) (thetaWithoutConstantTerm p Φ u) := by
  have := hasSum_ite_sub_hasSum (h.summable_mul_mixedGaussian p u).hasSum 0
  rw [map_zero, G_zero, ← Units.val_injective.hasSum_iff (fun x hx => if_pos (by
    by_contra h; exact hx ⟨Units.mk0 x h, rfl⟩))] at this
  exact this.congr_fun fun x => (if_neg x.ne_zero).symm
lemma continuous_thetaNonzero₂ (h : Good Φ) (p) : Continuous (thetaWithoutConstantTerm p Φ) := by
  refine Continuous.sub (continuous_iff_continuousAt.2 fun u => ?_) continuous_const
  refine (continuousOn_tsum (s := Metric.ball 0 (‖u‖ + 1)) (fun x => (continuous_const.mul
    ((G_cont p).comp₂ continuous_id continuous_const)).continuousOn) (h.summable_norm_mul_exp_neg_sq (Real.exp_pos (-(‖u‖ + 1))))
    fun x v hv => ?_).continuousAt (Metric.isOpen_ball.mem_nhds (by simp))
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact G_le p (Real.exp_pos _).le (fun w => (Real.exp_le_exp.2 (neg_le_neg (mem_ball_zero_iff.1 hv).le)).trans
    (exp_norm v w)) _
lemma term_le (h : Good Φ) (H : Wt V β) (p) {σ : ℝ} (hσ : 1 < σ) : ∃ ρ : Kˣ → ℝ, Summable ρ ∧ (∀ x, 0 ≤ ρ x) ∧
    ∀ (x : Kˣ) z, ‖β z.2 * (Φ x * GG p (AA K z) (mixedEmbedding K x))‖ ≤ ρ x * (Real.exp (-σ * z.1) * |β z.2|) := by
  have n : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  obtain ⟨ρ, h1, h2, h3⟩ := h.rho (b := Module.finrank ℚ K * σ) (by nlinarith)
  obtain ⟨R, hR⟩ := H.2.2.1
  obtain ⟨C, hC⟩ := exp_splittingInverse_lower_bound (K := K) R
  refine ⟨fun x => ρ x * Real.exp (Module.finrank ℚ K * σ * C), (h1.comp_injective Units.val_injective).mul_right _,
    fun x => mul_nonneg (h2 _) (Real.exp_pos _).le, fun x z => ?_⟩
  by_cases b0 : β z.2 = 0
  · simp [b0]
  have := h3 x x.ne_zero _ (Real.exp_pos (z.1 / Module.finrank ℚ K - C))
  rw [← Real.exp_mul, show (z.1 / Module.finrank ℚ K - C) * -(Module.finrank ℚ K * σ) =
    Module.finrank ℚ K * σ * C + -σ * z.1 by field_simp; ring, Real.exp_add] at this
  rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, mul_comm, ← mul_assoc, mul_assoc (ρ x)]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ this) (abs_nonneg _)
  gcongr; exact G_le p (Real.exp_pos _).le (hC _ _ (hR _ b0)) _
lemma norm_weight_mul_thetaNonzero_le (h : Good Φ) (H : Wt V β) (p) {σ : ℝ} (hσ : 1 < σ) : ∃ C, 0 ≤ C ∧
    ∀ z, ‖β z.2 * thetaWithoutConstantTerm p Φ (AA K z)‖ ≤ C * (Real.exp (-σ * z.1) * |β z.2|) := by
  obtain ⟨ρ, h1, h2, h3⟩ := term_le h H p hσ
  exact ⟨∑' x, ρ x, tsum_nonneg h2, fun z => ((hasSum_thetaNonzero₂ h p _).mul_left _).norm_le_of_bounded
    (h1.hasSum.mul_right _) fun x => h3 x z⟩
def ThetaWeightedIntegral (p : Finset (RealInfinitePlace₂ K)) (Φ : K → ℂ) (β : logSpace K → ℝ) (τ : ℝ) : ℂ := ∫ h, β h * thetaWithoutConstantTerm p Φ (AA K (τ, h))
lemma meas_aux (h : Good Φ) (H : Wt V β) (p) (τ : ℝ) :
    AEStronglyMeasurable (fun h => β h * thetaWithoutConstantTerm p Φ (AA K (τ, h))) volume :=
  ((measurable_ofReal.comp H.1).mul ((continuous_thetaNonzero₂ h p).comp (by fun_prop)).measurable).aestronglyMeasurable
lemma integrable_weight_mul_thetaNonzero₂ (h : Good Φ) (H : Wt V β) (p) (τ : ℝ) : Integrable fun h => β h * thetaWithoutConstantTerm p Φ (AA K (τ, h)) := by
  obtain ⟨C, -, hC⟩ := norm_weight_mul_thetaNonzero_le h H p one_lt_two
  exact ((H.int.abs.const_mul (Real.exp (-2 * τ))).const_mul C).mono' (meas_aux h H p τ) (.of_forall fun h => hC (τ, h))
lemma continuous_thetaWeightedIntegral (h : Good Φ) (H : Wt V β) (p) : Continuous (ThetaWeightedIntegral p Φ β) := by
  obtain ⟨C, C0, hC⟩ := norm_weight_mul_thetaNonzero_le h H p one_lt_two
  refine continuous_iff_continuousAt.2 fun τ => continuousAt_of_dominated (.of_forall (meas_aux h H p)) ?_
    ((H.int.abs.const_mul (Real.exp (-2 * (τ - 1)))).const_mul C) (.of_forall fun a =>
      (continuous_const.mul ((continuous_thetaNonzero₂ h p).comp (by fun_prop))).continuousAt)
  filter_upwards [Ioi_mem_nhds (sub_one_lt τ)] with t ht
  refine .of_forall fun a => (hC (t, a)).trans ?_
  have : τ - 1 < t := ht
  gcongr C * (Real.exp ?_ * _); linarith
lemma thetaWeightedIntegral_isBigO_rpow (h : Good Φ) (H : Wt V β) (p) (r : ℝ) : (fun x => ThetaWeightedIntegral p Φ β (Real.log x)) =O[atTop] (· ^ r) := by
  obtain ⟨C, C0, hC⟩ := norm_weight_mul_thetaNonzero_le h H p (lt_max_of_lt_left one_lt_two : 1 < max 2 (-r))
  refine .of_bound (C * ∫ h, |β h|) ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  refine (norm_integral_le_of_norm_le ((H.int.abs.const_mul (Real.exp (-max 2 (-r) * Real.log x))).const_mul C)
    (.of_forall fun h => hC (Real.log x, h))).trans ?_
  rw [integral_const_mul, integral_const_mul, mul_comm (Real.exp _), ← mul_assoc, Real.norm_of_nonneg (by positivity),
    Real.rpow_def_of_pos (by linarith), mul_comm _ r]
  have : 0 ≤ ∫ h, |β h| := integral_nonneg fun _ => abs_nonneg _
  have := Real.log_nonneg hx
  gcongr; linarith [le_max_right 2 (-r)]
lemma int_abs {δ : ℝ} (hδ : 0 < δ) : Integrable fun τ : ℝ => Real.exp (-δ * |τ|) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ((integrableOn_exp_mul_Iic hδ 0).congr_fun (fun x hx => ?_) measurableSet_Iic)
    ((exp_neg_integrableOn_Ioi 0 hδ).congr_fun (fun x hx => ?_) measurableSet_Ioi)
  · simp [abs_of_nonpos (mem_Iic.1 hx)]
  · simp [abs_of_pos (mem_Ioi.1 hx)]
set_option maxHeartbeats 800000 in
theorem unfold (h : Good Φ) (H : Wt V β) (p) (hV : V ≤ IntegerUnitsSubgroup K) (hi : ∀ e ∈ V, ∀ x, Φ (e * x) * sgn p (e : K) = Φ x)
    {J : ℝ} (hJ : ∀ F : (InfinitePlace K → ℝ) → ℂ, ∫ z, F (AA K z) = J * ∫ u, F u) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun q => wK K * J * c0 K * Gam p s * SignedDirichletSeriesTerm V p Φ s q) (∫ τ : ℝ, cexp (s * τ) * ThetaWeightedIntegral p Φ β τ) := by
  have : Countable Kˣ := Units.val_injective.countable
  have : (volume : Measure (ℝ × logSpace K)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  set δ := (s.re - 1) / 2 with hδ
  have δ0 : 0 < δ := by linarith
  obtain ⟨ρ1, a1, b1, c1⟩ := term_le h H p (σ := s.re - δ) (by linarith)
  obtain ⟨ρ2, a2, b2, c2⟩ := term_le h H p (σ := s.re + δ) (by linarith)
  let B : ℝ × logSpace K → ℝ := fun z => Real.exp (-δ * |z.1|) * |β z.2|
  have Bi : Integrable B := (int_abs δ0).mul_prod H.int.abs
  let T : Kˣ → ℝ × logSpace K → ℂ := fun x z => cexp (s * z.1) * (β z.2 * (Φ x * GG p (AA K z) (mixedEmbedding K x)))
  have Tb (x z) : ‖T x z‖ ≤ (ρ1 x + ρ2 x) * B z := by
    have := b1 x; have := b2 x
    simp only [T, B]; rw [norm_mul, norm_exp, re_mul_ofReal]
    rcases le_total 0 z.1 with hz | hz
    · refine (mul_le_mul_of_nonneg_left (c2 x z) (Real.exp_pos _).le).trans ?_
      rw [mul_left_comm, ← mul_assoc (Real.exp _), ← Real.exp_add, abs_of_nonneg hz,
        show s.re * z.1 + -(s.re + δ) * z.1 = -δ * z.1 by ring]
      gcongr; linarith
    · refine (mul_le_mul_of_nonneg_left (c1 x z) (Real.exp_pos _).le).trans ?_
      rw [mul_left_comm, ← mul_assoc (Real.exp _), ← Real.exp_add, abs_of_nonpos hz,
        show s.re * z.1 + -(s.re - δ) * z.1 = -δ * -z.1 by ring]
      gcongr; linarith
  have mb : Measurable fun z : ℝ × logSpace K => (β z.2 : ℂ) := measurable_ofReal.comp (H.1.comp measurable_snd)
  have me : Measurable fun z : ℝ × logSpace K => cexp (s * z.1) := by fun_prop
  have Tm (x) : AEStronglyMeasurable (T x) volume := (me.mul (mb.mul (continuous_const.mul
    ((G_cont p).comp₂ (AA K).continuous continuous_const)).measurable)).aestronglyMeasurable
  have Ti (x) : Integrable (T x) := (Bi.const_mul _).mono' (Tm x) (.of_forall (Tb x))
  have Ts (z : ℝ × logSpace K) : HasSum (fun x => T x z) (cexp (s * z.1) * (β z.2 * thetaWithoutConstantTerm p Φ (AA K z))) :=
    ((hasSum_thetaNonzero₂ h p _).mul_left _).mul_left _
  have a := a1.add a2
  have S := hasSum_integral_of_dominated_convergence (fun x z => (ρ1 x + ρ2 x) * B z) Tm (fun x => .of_forall (Tb x))
    (.of_forall fun z => a.mul_right _) (by simp only [tsum_mul_right]; exact Bi.const_mul _) (.of_forall Ts)
  have Si : Integrable fun z : ℝ × logSpace K => cexp (s * z.1) * (β z.2 * thetaWithoutConstantTerm p Φ (AA K z)) :=
    (Bi.const_mul _).mono' (me.mul (mb.mul ((continuous_thetaNonzero₂ h p).comp (AA K).continuous).measurable)).aestronglyMeasurable
      (.of_forall fun z => (Ts z).norm_le_of_bounded (a.hasSum.mul_right _) fun x => Tb x z)
  rw [Measure.volume_eq_prod, integral_prod _ Si, ← Measure.volume_eq_prod] at S
  simp only [integral_const_mul] at S
  refine ((qe V).hasSum_iff.2 S).prod_fiberwise fun q => ?_
  let φ : ℝ × logSpace K → ℂ := fun z => Φ (q.out : Kˣ) * (GG p (AA K z) (mixedEmbedding K (q.out : Kˣ)) * cexp (s * nu (AA K z)))
  let U : V → ℝ × logSpace K → ℂ := fun e z => β (z.2 - lam ((e : Kˣ) : K)) * φ z
  have TU (e : V) (z) : U e z = T (qe V (q, e)) (z - (0, lam ((e : Kˣ) : K))) := by
    obtain ⟨e, he⟩ := e
    have := hi e he (q.out : Kˣ)
    obtain ⟨ε, rfl⟩ := hV he
    have e1 : AA K (0, lam ((Units.map (algebraMap (𝓞 K) K).toMonoidHom ε : Kˣ) : K)) = lg _ := splittingInverse_unit ε
    change _ = T (q.out * _) _
    simp only [T, U, φ, Units.val_mul, mul_comm (q.out : Kˣ).1, map_mul, G_unit p _ (Units.ne_zero _), map_sub, e1,
      logNorm_splittingInverse₂, Prod.fst_sub, Prod.snd_sub, sub_zero]
    erw [sub_add_cancel]
    rw [← this]; ring
  have Ui (e) : Integrable (U e) := by rw [funext (TU e)]; exact (Ti _).comp_sub_right _
  have := hasSum_integral_of_summable_integral_norm Ui (by
    have e (x c) : ∫ z, ‖T x (z - c)‖ = ∫ z, ‖T x z‖ := integral_sub_right_eq_self (fun z => ‖T x z‖) c
    simp only [TU, e]
    refine .of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun e => ?_)
      ((a.comp_injective ((qe V).injective.comp (Prod.mk_right_injective q))).mul_right (∫ z, B z))
    rw [← integral_const_mul]
    exact integral_mono (Ti _).norm (Bi.const_mul _) (Tb _))
  have e2 (z) : ∑' e, U e z = wK K * φ z := ((hasSum_ofReal.2 (H.2.2.2 z.2)).mul_right (φ z)).tsum_eq
  simp only [e2] at this
  simp only [TU, integral_sub_right_eq_self, φ, integral_const_mul] at this
  rw [hJ fun u => GG p u (mixedEmbedding K (q.out : Kˣ)) * cexp (s * nu u), G_gam p (Units.ne_zero _) (by linarith)] at this
  convert this using 1
  · rfl
  · rw [SignedDirichletSeriesTerm]; ring
end ClassFieldsTheory.Th
end
end
section
open MeasureTheory Set Complex NumberField NumberField.InfinitePlace NumberField.mixedEmbedding WeilDeligneTheory.F
open scoped Real Classical
noncomputable section
namespace ClassFieldsTheory.Th
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
variable {K : Type} [Field K] [NumberField K]
open NumberField.Units NumberField.Units.dirichletUnitTheorem Filter Asymptotics
variable {Φ : K → ℂ} {V : Subgroup Kˣ} {β : logSpace K → ℝ}
def F0 (p : Finset (RealInfinitePlace₂ K)) (Φ : K → ℂ) (β : logSpace K → ℝ) : ℂ := (∫ h, β h : ℝ) * (Φ 0 * if p = ∅ then 1 else 0)
def FF (p : Finset (RealInfinitePlace₂ K)) (Φ : K → ℂ) (β : logSpace K → ℝ) (r : ℝ) : ℂ := ThetaWeightedIntegral p Φ β (Real.log r) + F0 p Φ β
lemma thetaIntegralWithConstantTerm_eq_integral (h : Good Φ) (H : Wt V β) (p r) : FF p Φ β r = ∫ h, β h * th p Φ (AA K (Real.log r, h)) := by
  rw [FF, F0, ThetaWeightedIntegral, ← integral_complex_ofReal, ← integral_mul_const, ← integral_add (integrable_weight_mul_thetaNonzero₂ h H p _) (by exact H.int.ofReal.mul_const _)]
  congr 1; ext a; simp only [thetaWithoutConstantTerm]; change _ + (β a : ℂ) * _ = _; ring
lemma locallyIntegrableOn_thetaIntegralWithConstantTerm (h : Good Φ) (H : Wt V β) (p) : LocallyIntegrableOn (FF p Φ β) (Ioi 0) :=
  ContinuousOn.locallyIntegrableOn (((continuous_thetaWeightedIntegral h H p).comp_continuousOn
    (Real.continuousOn_log.mono fun _ hx => ne_of_gt hx)).add continuousOn_const) measurableSet_Ioi
def pair {N : ℕ} (h : Lev N Φ) (H : Wt V β) (p : Finset (RealInfinitePlace₂ K)) : WeakFEPair ℂ where
  f := FF p Φ β
  g := FF p (FT N Φ) fun h => β (-h)
  k := 1
  ε := I ^ p.card
  f₀ := F0 p Φ β
  g₀ := F0 p (FT N Φ) fun h => β (-h)
  hf_int := locallyIntegrableOn_thetaIntegralWithConstantTerm (HasLevel₃.good h) H p
  hg_int := locallyIntegrableOn_thetaIntegralWithConstantTerm (HasLevel₃.good_fourierTransform h) H.neg p
  hk := one_pos
  hε := pow_ne_zero _ I_ne_zero
  h_feq x hx := by
    rw [thetaIntegralWithConstantTerm_eq_integral (HasLevel₃.good h) H, thetaIntegralWithConstantTerm_eq_integral (HasLevel₃.good_fourierTransform h) H.neg, smul_eq_mul, ← integral_const_mul, ← integral_neg_eq_self]
    congr 1; ext a
    rw [theta_functional_equation h, logNorm_splittingInverse₂, ← map_neg, one_div, Real.log_inv, Prod.neg_mk, neg_neg, neg_neg, Real.exp_log hx, Real.rpow_one]
    ring
  hf_top r := by simpa [FF] using thetaWeightedIntegral_isBigO_rpow (HasLevel₃.good h) H p r
  hg_top r := by simpa [FF] using thetaWeightedIntegral_isBigO_rpow (HasLevel₃.good_fourierTransform h) H.neg p r
def ent (P : WeakFEPair ℂ) (s : ℂ) : ℂ := s * (1 - s) * P.Λ₀ s - (1 - s) * P.f₀ - s * P.ε * P.g₀
lemma ent_diff (P : WeakFEPair ℂ) : Differentiable ℂ (ent P) := by
  have := P.differentiable_Λ₀
  unfold ent; fun_prop
lemma ent_eq (P : WeakFEPair ℂ) (hk : P.k = 1) {G : ℝ → ℂ} (hG : ∀ r, P.f r - P.f₀ = G (Real.log r)) {s : ℂ}
    (hs : 1 < s.re) : ent P s = s * (1 - s) * ∫ τ : ℝ, cexp (s * τ) * G τ := by
  have s0 : s ≠ 0 := by rintro rfl; simp at hs; linarith
  have s1 : 1 - s ≠ 0 := by rw [sub_ne_zero]; rintro rfl; simp at hs
  have : P.Λ s = ∫ τ : ℝ, cexp (s * τ) * G τ := by
    rw [← (P.hasMellin (by rwa [hk])).2, mellin, int_exp]
    congr 1; ext τ
    rw [hG, Real.log_exp, smul_eq_mul, ← mul_assoc, cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos τ).ne'),
      ← ofReal_log (Real.exp_pos τ).le, Real.log_exp, ofReal_exp, ← Complex.exp_add]
    congr 2; ring
  rw [← this, ent, P.Λ₀_eq, hk]; simp only [smul_eq_mul, ofReal_one]; field_simp; ring
lemma entireCompletion_functional_equation (P : WeakFEPair ℂ) (hk : P.k = 1) (s : ℂ) : ent P s = P.ε * ent P.symm (1 - s) := by
  have := P.functional_equation₀ (1 - s)
  rw [hk, ofReal_one, sub_sub_cancel, smul_eq_mul] at this
  have e := P.hε
  rw [ent, ent, this]; simp only [WeakFEPair.symm]; field_simp; ring
lemma Gam_ne (p : Finset (RealInfinitePlace₂ K)) {s : ℂ} (hs : 0 < s.re) : Gam p s ≠ 0 := by
  refine mul_ne_zero (pow_ne_zero _ ?_) (Finset.prod_ne_zero_iff.2 fun w _ => Gammaℝ_ne_zero_of_re_pos ?_)
  · rw [← Gammaℝ_mul_Gammaℝ_add_one]
    exact mul_ne_zero (Gammaℝ_ne_zero_of_re_pos hs) (Gammaℝ_ne_zero_of_re_pos (by simp; linarith))
  · split_ifs <;> simp <;> linarith
end ClassFieldsTheory.Th
namespace ClassFieldsTheory
open Th in
theorem theta : T.Theta := by
  intro K _ _
  obtain ⟨J, J0, hJ⟩ := integral_comp_splittingInverse (K := K)
  set κ : ℂ := wK K * J * c0 K with hκ
  have κ0 : κ ≠ 0 := mul_ne_zero (mul_ne_zero (by exact_mod_cast torsionCount_pos.ne') (by exact_mod_cast J0.ne')) c0_ne
  refine ⟨-(volume.real (UnitLatticeFundamentalDomain K) : ℝ) / κ, div_ne_zero (neg_ne_zero.2 (by exact_mod_cast vol_pos)) κ0,
    fun N Φ p V h hV h0 hi => ?_⟩
  obtain ⟨β, H, hβ⟩ := exists_Wt hV h0
  have hi' : ∀ e ∈ V, ∀ x, FT N Φ (e * x) * sgn p (e : K) = FT N Φ x := fun e he => by
    have := hi e he
    obtain ⟨ε, rfl⟩ := hV he
    exact finiteFourierTransform_unit_mul h p ε this
  have key {Ψ : K → ℂ} {γ} (g : Good Ψ) (Hγ : Wt V γ) (i : ∀ e ∈ V, ∀ x, Ψ (e * x) * sgn p (e : K) = Ψ x) {s : ℂ} (hs : 1 < s.re) :
      Summable (SignedDirichletSeriesTerm V p Ψ s) ∧ s * (1 - s) * (∫ τ : ℝ, cexp (s * τ) * ThetaWeightedIntegral p Ψ γ τ) / κ =
        s * (1 - s) * Gam p s * ∑' q, SignedDirichletSeriesTerm V p Ψ s q := by
    have := unfold g Hγ p hV i hJ hs
    refine ⟨(summable_mul_left_iff (mul_ne_zero κ0 (Gam_ne p (by linarith)))).1 this.summable, ?_⟩
    rw [← this.tsum_eq, tsum_mul_left, ← hκ]; field_simp
  refine ⟨fun s => ent (pair h H p) s / κ, fun s => ent (pair h H p).symm s / κ, (ent_diff _).div_const _,
    (ent_diff _).div_const _, fun s hs => ?_, fun s => ?_, ?_⟩
  · obtain ⟨a, b⟩ := key (HasLevel₃.good h) H hi hs
    obtain ⟨c, d⟩ := key (HasLevel₃.good_fourierTransform h) H.neg hi' hs
    refine ⟨a, c, ?_, ?_⟩
    · rw [← b, ← ent_eq (pair h H p) rfl (fun r => add_sub_cancel_right _ _) hs]
    · rw [← d, ← ent_eq (pair h H p).symm rfl (fun r => add_sub_cancel_right _ _) hs]
  · simp only [entireCompletion_functional_equation (pair h H p) rfl s, mul_div_assoc]; rfl
  · simp only [ent, pair, F0, integral_neg_eq_self, hβ]
    split_ifs with hp
    · simp [hp]; ring
    · simp
end ClassFieldsTheory
end
end
