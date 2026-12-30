import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.IwahoriSubgroup.Normaliser
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.IwahoriSubgroup.EisensteinCosets
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergParameters.Lemmas

open NumberField Filter RamanujanSelberg MeasureTheory Topology
open scoped Classical ENNReal NNReal

noncomputable section
namespace GeneralLinearForms.TwistedTrace
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.JacquetLanglandsSteinberg GeneralLinearForms.Main.Top
open GeneralLinearForms.NoTransfers (nrm)
open GeneralLinearForms.ConverseTheoremPreliminaries (mu0)

theorem nrm_central {G' : Type} [Group G'] {τ : G' →* G'} {z : G'} (hz : ∀ g, Commute z g) (hτ : τ z = z) (y : G') :
    ∀ r, nrm τ (y * z) r = nrm τ y r * z ^ r
  | 0 => by simp [nrm]
  | r + 1 => by simp only [nrm, nrm_central hz hτ y r, map_mul, map_pow, hτ, pow_succ', mul_assoc, (hz _).left_comm]

theorem TestFunctionsMatchAt.shift {G G' M N : Type} [Group G] [Group G'] [Zero M] [SMul ℝ≥0 M] [Zero N] [SMul ℝ≥0 N] {e : G →* G'} {τ : G' →* G'} {r : ℕ} {Q C a}
    {f : G → M} {f' : G' → M} {γ z : G} {z' : G'} (h : TestFunctionsMatchAt e τ r Q C a f f' (γ * z)) (hz : ∀ g, Commute z g) (hz' : ∀ g, Commute z' g) (hτ : τ z' = z')
    (he : e z = z' ^ r) (hQ : ∀ p, Q p → Q (p * z'⁻¹)) (L : M → N) (L0 : L 0 = 0) (L1 : ∀ (c : ℝ≥0) x, L (c • x) = c • L x) :
    TestFunctionsMatchAt e τ r Q C a (fun y => L (f (y * z))) (fun y => L (f' (y * z'))) γ := by
  have e1 : ∀ x, x⁻¹ * γ * x * z = x⁻¹ * (γ * z) * x := fun x => by simp only [mul_assoc, (hz x).eq]
  have e2 : ∀ u p v, u * (p * z'⁻¹) * v * z' = u * p * v := fun u p v => by rw [mul_assoc, ← (hz' v).eq]; simp [mul_assoc]
  rcases h with ⟨h1, h2⟩ | ⟨p, hp, h1, h2, h3, h4⟩
  · refine .inl ⟨fun x => by simp only [e1, h1, L0], fun y hy => (congrArg L (h2 _ ?_)).trans L0⟩
    obtain ⟨c, hc⟩ := isConj_iff.1 hy
    refine isConj_iff.2 ⟨c, ?_⟩
    rw [nrm_central hz' hτ, ← hc, map_mul, he, mul_assoc _ c⁻¹, ← ((hz' c⁻¹).pow_left r).eq]
    simp only [mul_assoc]
  · rw [map_mul, he] at h1 h2
    refine .inr ⟨p * z'⁻¹, hQ p hp, .mul_left ?_ (hz' _).inv_left, ?_, fun x c hc => by simp only [e1, e2, h3 x c hc, L1],
      fun g hg => h4 g fun h => hg (by simp only [e2, h, L0])⟩
    · simpa using h1.mul_right ((hz' p).pow_left r).inv_left.symm
    · rw [nrm_central (fun g => (hz' g).inv_left) (by rw [map_inv, hτ]), h2]; simp

theorem integral_of_parts {A A' : Type} [MeasurableSpace A] [MeasurableSpace A'] {μ : Measure A} {μ' : Measure A'} {f : A → ℂ} {f' : A' → ℂ} {c : ℝ≥0}
    (hf : Integrable f μ) (mf : Measurable f') (h : ∀ L : ℂ → ℝ≥0∞, Measurable L → L 0 = 0 → (∀ (a : ℝ≥0) x, L (a • x) = a • L x) →
      ∫⁻ x, L (f' x) ∂μ' = c * ∫⁻ x, L (f x) ∂μ) : Integrable f' μ' ∧ ∫ x, f' x ∂μ' = c * ∫ x, f x ∂μ := by
  have i : Integrable f' μ' := ⟨mf.aestronglyMeasurable, (h _ measurable_enorm (by simp) fun a x => by
    simp [NNReal.smul_def, ENNReal.smul_def, enorm]).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.2)⟩
  have p := fun l : ℂ →L[ℝ] ℝ => h (fun x => .ofReal (l x)) (by fun_prop) (by simp) fun a x => by
    rw [NNReal.smul_def, l.map_smul, smul_eq_mul, ENNReal.ofReal_mul a.coe_nonneg, ENNReal.ofReal_coe_nnreal]; rfl
  have q : ∀ l : ℂ →L[ℝ] ℝ, l (∫ x, f' x ∂μ') = c * l (∫ x, f x ∂μ) := fun l => by
    have := p (-l)
    simp only [neg_apply] at this
    rw [← l.integral_comp_comm i, ← l.integral_comp_comm hf, integral_eq_lintegral_pos_part_sub_lintegral_neg_part (l.integrable_comp i),
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part (l.integrable_comp hf), p l, this]
    simp [mul_sub]
  exact ⟨i, Complex.ext (by simpa using q Complex.reCLM) (by simpa using q Complex.imCLM)⟩

section
variable {A Γ : Type} [MeasurableSpace A] [MeasurableSpace Γ] [Countable Γ] [MeasurableSingletonClass Γ] (μ : Measure A) [IsFiniteMeasure μ]

theorem tri_int {f : A × Γ × ℝ → ℂ} (hf : Integrable f (μ.prod (Measure.count.prod volume))) :
    ∫ x, ∑' γ, ∫ t, f (x, γ, t) ∂volume ∂μ = ∫ z, f z ∂μ.prod (Measure.count.prod volume) := by
  rw [integral_prod _ hf]
  refine integral_congr_ae (hf.prod_right_ae.mono fun x hx => ?_)
  dsimp only
  rw [integral_prod _ hx, integral_countable hx.integral_prod_left]
  simp

theorem tri_lint {f : A × Γ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂μ.prod (Measure.count.prod volume) = ∫⁻ x, ∑' γ, ∫⁻ t, f (x, γ, t) ∂volume ∂μ ∧
    ∫⁻ z, f z ∂μ.prod (Measure.count.prod volume) = ∫⁻ t, ∫⁻ x, ∑' γ, f (x, γ, t) ∂μ := by
  rw [lintegral_prod _ hf.aemeasurable]
  refine ⟨lintegral_congr fun x => ?_, ?_⟩
  · rw [lintegral_prod _ (Measurable.aemeasurable (by fun_prop)), lintegral_count]
  · refine (lintegral_congr fun x => ?_).trans (lintegral_lintegral_swap (Measurable.aemeasurable (.tsum fun γ => by fun_prop)))
    rw [lintegral_prod_symm _ (Measurable.aemeasurable (by fun_prop))]
    simp only [lintegral_count]
end

variable {k : Type} [Field k] [NumberField k] {K : Type} [Field K] [NumberField K] [Algebra k K] [AdeleTopologyProperties k] [AdeleTopologyProperties K] (X : CyclicTwistData k K)

theorem s_trace : St_geo X → St_finite k → St_trace X := by
  intro geo fin m hm C a hC
  obtain ⟨c, c0, hc⟩ := geo m hm C a hC
  refine ⟨c, by simpa using c0, fun F F' cF sF cF' ell mt => ?_⟩
  have N := s_nu k (iwahori_eisenstein_cosets k) m hm ∅
  have N' := s_nu K (iwahori_eisenstein_cosets K) m hm ∅
  obtain ⟨cl, al, rl⟩ := (reduction_theory_aux_two k m).lnd
  obtain ⟨lz, -, cz, mz⟩ := N.zz
  obtain ⟨-, az', cz', mz'⟩ := N'.zz
  have := N.locallyCompactBorelGroups.1
  have := N'.locallyCompactBorelGroups.1
  have fk := (slice_measure_integration k m hm).1
  have fK := (slice_measure_integration K m hm).1
  generalize mu0 k m = μ, mu0 K m = μ' at hc fk fK ⊢
  have cnt : ∀ (k : Type) [Field k] [NumberField k], Countable (GL (Fin m) k) := fun k _ _ =>
    have : Countable k := (Module.finBasis ℚ k).equivFun.injective.countable
    have : Countable (Matrix (Fin m) (Fin m) k) := inferInstanceAs (Countable (Fin m → Fin m → k))
    Units.val_injective.countable
  have := cnt k
  have := cnt K
  let _ : MeasurableSpace (GL (Fin m) k) := ⊤
  let _ : MeasurableSpace (GL (Fin m) K) := ⊤
  have mr : Measurable (rat : GL (Fin m) k → G k m) := measurable_from_top
  have mr' : Measurable (rat : GL (Fin m) K → G K m) := measurable_from_top
  have ms : Measurable (mp X.s : G K m → G K m) := Continuous.measurable (Continuous.units_map _ (continuous_id.matrix_map X.cs.1))
  have mF := cF.measurable
  have mF' := cF'.measurable
  have mzz := cz.measurable
  have mzz' := cz'.measurable
  have ez : ∀ t, mp X.ι (realScalarOfLogDet k m t) = realScalarOfLogDet K m (Module.finrank k K * t) := fun t => by
    rw [realScalarOfLogDet, realScalarOfLogDet, map_scalarMatrix, mul_div_assoc, ← X.scal]; rfl
  have pz : ∀ t (r : ℕ), realScalarOfLogDet K m (r * t) = realScalarOfLogDet K m t ^ r := fun t r => by
    induction r with
    | zero => simpa using az' 0 0
    | succ r ih => rw [Nat.cast_succ, add_mul, az', ih, one_mul, pow_succ]
  have sz : ∀ t, mp X.s (realScalarOfLogDet K m t) = realScalarOfLogDet K m t := fun t => by
    have : (Module.finrank k K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
    rw [← mul_div_cancel₀ t this, ← ez]
    ext i j
    exact (X.fix.1 _).2 ⟨_, rfl⟩
  have m1 : Measurable fun z : G k m × GL (Fin m) k × ℝ => F (z.1⁻¹ * rat z.2.1 * z.1 * realScalarOfLogDet k m z.2.2) := by fun_prop
  have m2 : Measurable fun z : G K m × GL (Fin m) K × ℝ => F' (z.1⁻¹ * rat z.2.1 * mp X.s z.1 * realScalarOfLogDet K m z.2.2) := by fun_prop
  have i1 : Integrable (fun z : G k m × GL (Fin m) k × ℝ => F (z.1⁻¹ * rat z.2.1 * z.1 * realScalarOfLogDet k m z.2.2)) (μ.prod (Measure.count.prod volume)) := by
    obtain ⟨B, hB⟩ := fin m hm _ sF
    obtain ⟨y, hy⟩ := cF.norm.exists_forall_ge_of_hasCompactSupport sF.norm
    have cT := sF.isCompact.image cl
    refine ⟨m1.aestronglyMeasurable, ((tri_lint _ m1.enorm).1.trans_le (lintegral_mono (g := fun _ => B * (‖F y‖ₑ * volume (lnd '' tsupport F))) fun x => ?_)).trans_lt ?_⟩
    · refine le_trans ?_ (mul_le_mul_left (ENat.toENNReal_le.2 (hB x)) _)
      rw [← ENNReal.tsum_set_const, tsum_subtype _ fun _ => _]
      refine ENNReal.tsum_le_tsum fun γ => ?_
      by_cases h : ∀ t, F (x⁻¹ * rat γ * x * realScalarOfLogDet k m t) = 0
      · simp [h]
      obtain ⟨t, ht⟩ := not_forall.1 h
      rw [Set.indicator_of_mem (by exact ⟨(Matrix.charpoly_monic _).irreducible_of_irreducible_map _ _ ((ell t).1 γ x ht), t, subset_tsupport _ ht⟩),
        ← lintegral_indicator_const cT.measurableSet]
      refine lintegral_mono fun s => ?_
      by_cases h : F (x⁻¹ * rat γ * x * realScalarOfLogDet k m s) = 0
      · simp [h]
      have e : lnd x⁻¹ + lnd x = 0 := by rw [← al, inv_mul_cancel, ← map_one rat, rl]
      rw [Set.indicator_of_mem (by exact ⟨_, subset_tsupport _ h, by rw [al, al, al, rl, lz]; linarith⟩)]
      exact ENNReal.coe_le_coe.2 (hy _)
    · rw [lintegral_const]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top enorm_lt_top cT.measure_lt_top)) (measure_lt_top _ _)
  obtain ⟨i2, e⟩ := integral_of_parts (μ' := μ'.prod (Measure.count.prod volume)) (c := c) i1 m2 fun L mL L0 L1 => by
    refine (tri_lint _ (mL.comp m2)).2.trans (.trans ?_ (congrArg _ (tri_lint _ (mL.comp m1)).2.symm))
    rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_congr fun t => hc (fun y => L (F (y * realScalarOfLogDet k m t))) (fun y => L (F' (y * realScalarOfLogDet K m t))) (by fun_prop) (by fun_prop)
      ⟨fun γ x h => (ell t).1 γ x fun n => h ((congrArg L n).trans L0), fun γ x h => (ell t).2 γ x fun n => h ((congrArg L n).trans L0)⟩ fun γ hγ => ?_
    exact (mt γ t hγ).shift (z' := realScalarOfLogDet K m t) (mz _) (mz' _) (sz t) ((ez t).trans (pz t _)) (fun p hp => by simp only [map_mul, map_inv, sz, hp]) L L0 L1
  exact (tri_int _ i2).trans (e.trans (congrArg _ (tri_int _ i1).symm))

end GeneralLinearForms.TwistedTrace
