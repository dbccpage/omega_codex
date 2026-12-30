import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.StandardModuleCoefficients
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.KSections
import Gln.Functoriality.Statements.Statements.LanglandsQuotients.RealQuotients
section
open Matrix MeasureTheory
open scoped ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.PolynomialDensityCompact
open SymplecticTransfer (rt)
open LocalHarmonicAnalysis.Lr AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr.P
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def SmoothRightKFinite (q : G 𝕜 n → ℂ) : Prop :=
  SmoothG q ∧ IsRightTranslationFinite (UnitaryMaximalCompact 𝕜 (Fin n)) q ∧ SmoothG (star q) ∧ IsRightTranslationFinite (UnitaryMaximalCompact 𝕜 (Fin n)) (star q)
theorem SmoothRightKFinite.mul {q q' : G 𝕜 n → ℂ} (h : SmoothRightKFinite q) (h' : SmoothRightKFinite q') : SmoothRightKFinite (q * q') :=
  ⟨smoothG_mul h.1 h'.1, LocalHarmonicAnalysis.Lr.G.finiteUnder_mul_of_finiteUnder h.2.1 h'.2.1, by
    rw [star_mul']; exact smoothG_mul h.2.2.1 h'.2.2.1, by
    rw [star_mul']; exact LocalHarmonicAnalysis.Lr.G.finiteUnder_mul_of_finiteUnder h.2.2.2 h'.2.2.2⟩
theorem SmoothRightKFinite.star {q : G 𝕜 n → ℂ} (h : SmoothRightKFinite q) : SmoothRightKFinite (star q) :=
  ⟨h.2.2.1, h.2.2.2, by rw [star_star]; exact h.1, by rw [star_star]; exact h.2.1⟩
theorem SmoothRightKFinite.one : SmoothRightKFinite (fun _ : G 𝕜 n => (1 : ℂ)) := by
  have e : (Star.star fun _ : G 𝕜 n => (1 : ℂ)) = fun _ => 1 := funext fun _ => by simp
  have f : IsRightTranslationFinite (UnitaryMaximalCompact 𝕜 (Fin n)) (fun _ : G 𝕜 n => (1 : ℂ)) :=
    BadulescuRenardClassification.finiteUnder_of_rightTranslate_mem (Submodule.span ℂ {fun _ => 1}) fun k hk => Submodule.subset_span rfl
  exact ⟨smoothG_const 1, f, by rw [e]; exact smoothG_const 1, by rw [e]; exact f⟩
def rr (a b : Fin n) (g : G 𝕜 n) : ℂ := ((RCLike.re (g.val a b) : ℝ) : ℂ)
def ii (a b : Fin n) (g : G 𝕜 n) : ℂ := ((RCLike.im (g.val a b) : ℝ) : ℂ)
theorem reEntry_mul (a b) (x y : G 𝕜 n) : rr a b (x * y) = ∑ c, rr a c x * rr c b y - ∑ c, ii a c x * ii c b y := by
  simp only [rr, ii, Units.val_mul, Matrix.mul_apply, map_sum, RCLike.mul_re, Complex.ofReal_sum, Complex.ofReal_sub,
    Complex.ofReal_mul, Finset.sum_sub_distrib]
theorem ii_mul_eq_sum_add_sum (a b) (x y : G 𝕜 n) : ii a b (x * y) = ∑ c, rr a c x * ii c b y + ∑ c, ii a c x * rr c b y := by
  simp only [rr, ii, Units.val_mul, Matrix.mul_apply, map_sum, RCLike.mul_im, Complex.ofReal_sum, Complex.ofReal_add,
    Complex.ofReal_mul, Finset.sum_add_distrib]
theorem smooth_reEntry (a b : Fin n) : SmoothG (rr a b : G 𝕜 n → ℂ) :=
  ⟨fun x => ((RCLike.re (x a b) : ℝ) : ℂ), ContDiff.contDiffOn (by
    have : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : Fin n → Fin n → 𝕜 => RCLike.reCLM (x a b) :=
      RCLike.reCLM.contDiff.comp (contDiff_apply_apply ℝ 𝕜 a b)
    exact Complex.ofRealCLM.contDiff.comp this), fun _ => rfl⟩
theorem smoothG_ii (a b : Fin n) : SmoothG (ii a b : G 𝕜 n → ℂ) :=
  ⟨fun x => ((RCLike.im (x a b) : ℝ) : ℂ), ContDiff.contDiffOn (by
    have : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : Fin n → Fin n → 𝕜 => RCLike.imCLM (x a b) :=
      RCLike.imCLM.contDiff.comp (contDiff_apply_apply ℝ 𝕜 a b)
    exact Complex.ofRealCLM.contDiff.comp this), fun _ => rfl⟩
theorem star_reEntry (a b : Fin n) : star (rr a b : G 𝕜 n → ℂ) = rr a b := funext fun g => by simp [rr]
theorem star_imEntry (a b : Fin n) : star (ii a b : G 𝕜 n → ℂ) = ii a b := funext fun g => by simp [ii]
def RowEntrySpan (a : Fin n) : Submodule ℂ (G 𝕜 n → ℂ) :=
  Submodule.span ℂ (Set.range (fun c => rr a c) ∪ Set.range fun c => ii a c)
instance (a : Fin n) : FiniteDimensional ℂ (RowEntrySpan (𝕜 := 𝕜) a) :=
  FiniteDimensional.span_of_finite ℂ ((Set.finite_range _).union (Set.finite_range _))
theorem rr_mem_Wr (a c : Fin n) : rr a c ∈ RowEntrySpan (𝕜 := 𝕜) a := Submodule.subset_span (Or.inl ⟨c, rfl⟩)
theorem ii_mem_Wr (a c : Fin n) : ii a c ∈ RowEntrySpan (𝕜 := 𝕜) a := Submodule.subset_span (Or.inr ⟨c, rfl⟩)
theorem finite_translates_reEntry (a b : Fin n) : IsRightTranslationFinite (UnitaryMaximalCompact 𝕜 (Fin n)) (rr a b : G 𝕜 n → ℂ) := BadulescuRenardClassification.finiteUnder_of_rightTranslate_mem (RowEntrySpan a) fun k hk => by
  have : rt k (rr a b : G 𝕜 n → ℂ) = ∑ c, rr c b k • rr a c - ∑ c, ii c b k • ii a c := funext fun g => by
    simp only [rt, reEntry_mul, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [this]
  exact sub_mem (sum_mem fun c _ => Submodule.smul_mem _ _ (rr_mem_Wr a c)) (sum_mem fun c _ => Submodule.smul_mem _ _ (ii_mem_Wr a c))
theorem finU_ii (a b : Fin n) : IsRightTranslationFinite (UnitaryMaximalCompact 𝕜 (Fin n)) (ii a b : G 𝕜 n → ℂ) := BadulescuRenardClassification.finiteUnder_of_rightTranslate_mem (RowEntrySpan a) fun k hk => by
  have : rt k (ii a b : G 𝕜 n → ℂ) = ∑ c, ii c b k • rr a c + ∑ c, rr c b k • ii a c := funext fun g => by
    simp only [rt, ii_mul_eq_sum_add_sum, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [this]
  exact add_mem (sum_mem fun c _ => Submodule.smul_mem _ _ (rr_mem_Wr a c)) (sum_mem fun c _ => Submodule.smul_mem _ _ (ii_mem_Wr a c))
theorem rf_rr_entry (a b : Fin n) : SmoothRightKFinite (rr a b : G 𝕜 n → ℂ) :=
  ⟨smooth_reEntry a b, finite_translates_reEntry a b, by rw [star_reEntry]; exact smooth_reEntry a b, by rw [star_reEntry]; exact finite_translates_reEntry a b⟩
theorem rf_ii_entry (a b : Fin n) : SmoothRightKFinite (ii a b : G 𝕜 n → ℂ) :=
  ⟨smoothG_ii a b, finU_ii a b, by rw [star_imEntry]; exact smoothG_ii a b, by rw [star_imEntry]; exact finU_ii a b⟩
end InducedModule.PolynomialDensityCompact
end
end
section
open Matrix MeasureTheory
open scoped ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.PolynomialDensityCompact
open SymplecticTransfer (rt)
open LocalHarmonicAnalysis.Lr AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr.P
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
variable {Y : Type} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y] [CompactSpace Y] [T2Space Y]
def SeparatesVariables (j : Y →* G 𝕜 n) (c : G 𝕜 n → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (p : ι → Y → ℂ) (q : ι → G 𝕜 n → ℂ), (∀ i, Continuous (p i)) ∧ (∀ i, SmoothRightKFinite (q i)) ∧
    ∀ y k, c ((j y)⁻¹ * k) = ∑ i, p i y * q i k
variable {j : Y →* G 𝕜 n}
theorem SeparatesVariables.add {c c'} (h : SeparatesVariables j c) (h' : SeparatesVariables j c') : SeparatesVariables j (c + c') := by
  obtain ⟨ι, _, p, q, a, b, e⟩ := h
  obtain ⟨ι', _, p', q', a', b', e'⟩ := h'
  exact ⟨ι ⊕ ι', inferInstance, Sum.elim p p', Sum.elim q q', by rintro (i | i) <;> simp [a, a'],
    by rintro (i | i) <;> simp [b, b'], fun y k => by simp [Fintype.sum_sum_type, e, e']⟩
theorem SeparatesVariables.mul {c c'} (h : SeparatesVariables j c) (h' : SeparatesVariables j c') : SeparatesVariables j (c * c') := by
  obtain ⟨ι, _, p, q, a, b, e⟩ := h
  obtain ⟨ι', _, p', q', a', b', e'⟩ := h'
  refine ⟨ι × ι', inferInstance, fun i => p i.1 * p' i.2, fun i => q i.1 * q' i.2, fun i => (a _).mul (a' _),
    fun i => (b _).mul (b' _), fun y k => ?_⟩
  simp only [Pi.mul_apply, e, e', Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem SeparatesVariables.cj {c} (h : SeparatesVariables j c) : SeparatesVariables j (star c) := by
  obtain ⟨ι, _, p, q, a, b, e⟩ := h
  refine ⟨ι, inferInstance, fun i y => conj (p i y), fun i => star (q i), fun i => Complex.continuous_conj.comp (a i),
    fun i => (b i).star, fun y k => ?_⟩
  simp only [Pi.star_apply, e]
  simp
theorem SeparatesVariables.const (z : ℂ) : SeparatesVariables j fun _ => z :=
  ⟨Unit, inferInstance, fun _ _ => z, fun _ _ => 1, fun _ => continuous_const, fun _ => SmoothRightKFinite.one, fun y k => by simp⟩
variable (jc : Continuous j)
include jc
theorem ce (a c : Fin n) : Continuous fun y => ((j y)⁻¹).val a c :=
  Continuous.matrix_elem (Units.continuous_val.comp jc.inv) a c
theorem separatesVariables_reEntry (a b : Fin n) : SeparatesVariables j (rr a b) := by
  refine ⟨Fin n ⊕ Fin n, inferInstance, Sum.elim (fun c y => rr a c (j y)⁻¹) (fun c y => - ii a c (j y)⁻¹),
    Sum.elim (fun c => rr c b) (fun c => ii c b), ?_, ?_, fun y k => ?_⟩
  · rintro (c | c)
    · exact Complex.continuous_ofReal.comp (RCLike.continuous_re.comp (ce jc a c))
    · exact (Complex.continuous_ofReal.comp (RCLike.continuous_im.comp (ce jc a c))).neg
  · rintro (c | c)
    · exact rf_rr_entry c b
    · exact rf_ii_entry c b
  · simp only [reEntry_mul, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib]
    ring
theorem separatesVariables_imEntry (a b : Fin n) : SeparatesVariables j (ii a b) := by
  refine ⟨Fin n ⊕ Fin n, inferInstance, Sum.elim (fun c y => rr a c (j y)⁻¹) (fun c y => ii a c (j y)⁻¹),
    Sum.elim (fun c => ii c b) (fun c => rr c b), ?_, ?_, fun y k => ?_⟩
  · rintro (c | c)
    · exact Complex.continuous_ofReal.comp (RCLike.continuous_re.comp (ce jc a c))
    · exact Complex.continuous_ofReal.comp (RCLike.continuous_im.comp (ce jc a c))
  · rintro (c | c)
    · exact rf_ii_entry c b
    · exact rf_rr_entry c b
  · simp only [ii_mul_eq_sum_add_sum, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
omit jc
variable (j) in
def PolynomialRestrictionAlgebra : StarSubalgebra ℂ C(Y, ℂ) where
  carrier := {h | ∃ c, SeparatesVariables j c ∧ ∀ y, h y = c (j y)⁻¹}
  mul_mem' := by
    rintro _ _ ⟨c, a, e⟩ ⟨c', a', e'⟩
    exact ⟨c * c', a.mul a', fun y => by simp [e, e']⟩
  add_mem' := by
    rintro _ _ ⟨c, a, e⟩ ⟨c', a', e'⟩
    exact ⟨c + c', a.add a', fun y => by simp [e, e']⟩
  algebraMap_mem' z := ⟨fun _ => z, SeparatesVariables.const z, fun y => rfl⟩
  star_mem' := by
    rintro _ ⟨c, a, e⟩
    exact ⟨star c, a.cj, fun y => by simp [e]⟩
theorem mem_algebra_iff_exists_separatesVariables {f : C(Y, ℂ)} : f ∈ PolynomialRestrictionAlgebra j ↔ ∃ c, SeparatesVariables j c ∧ ∀ y, f y = c (j y)⁻¹ := Iff.rfl
include jc in
theorem sep (ji : Function.Injective j) : (PolynomialRestrictionAlgebra j).SeparatesPoints := by
  intro y y' ne
  have h1 : (j y)⁻¹ ≠ (j y')⁻¹ := fun e => ne (ji (inv_injective e))
  obtain ⟨a, b, e⟩ : ∃ a b, ((j y)⁻¹).val a b ≠ ((j y')⁻¹).val a b := by
    by_contra h
    exact h1 (Units.ext (Matrix.ext fun a b => not_not.1 fun e => h ⟨a, b, e⟩))
  by_cases r : RCLike.re (((j y)⁻¹).val a b) = RCLike.re (((j y')⁻¹).val a b)
  · refine ⟨_, ⟨⟨fun y => ii a b (j y)⁻¹, Complex.continuous_ofReal.comp (RCLike.continuous_im.comp (ce jc a b))⟩,
      ⟨ii a b, separatesVariables_imEntry jc a b, fun _ => rfl⟩, rfl⟩, ?_⟩
    intro h
    have h' : ii a b (j y)⁻¹ = ii a b (j y')⁻¹ := h
    exact e (RCLike.ext r (Complex.ofReal_injective h'))
  · refine ⟨_, ⟨⟨fun y => rr a b (j y)⁻¹, Complex.continuous_ofReal.comp (RCLike.continuous_re.comp (ce jc a b))⟩,
      ⟨rr a b, separatesVariables_reEntry jc a b, fun _ => rfl⟩, rfl⟩, ?_⟩
    intro h
    have h' : rr a b (j y)⁻¹ = rr a b (j y')⁻¹ := h
    exact r (Complex.ofReal_injective h')
include jc in
theorem dense (ji : Function.Injective j) : (PolynomialRestrictionAlgebra j).topologicalClosure = ⊤ :=
  ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ (sep jc ji)
variable [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
theorem orth (ji : Function.Injective j) (jc : Continuous j) (b : C(Y, ℂ)) (h : ∀ f ∈ PolynomialRestrictionAlgebra j, ∫ y, f y * b y ∂μ = 0) : b = 0 := by
  let I : C(Y, ℂ) →+ ℂ :=
    { toFun := fun f => ∫ y, f y * b y ∂μ
      map_zero' := by simp
      map_add' := fun f f' => by
        simp only [ContinuousMap.add_apply, add_mul]
        exact integral_add (LocalHarmonicAnalysis.Lr.F.integrable_of_continuous_of_finiteMeasure μ (by fun_prop)) (LocalHarmonicAnalysis.Lr.F.integrable_of_continuous_of_finiteMeasure μ (by fun_prop)) }
  have ic : Continuous I := AddMonoidHomClass.continuous_of_bound I ‖b‖ fun f => by
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun y => f y * b y) (C := ‖f‖ * ‖b‖)
      (.of_forall fun y => by
        rw [norm_mul]; exact mul_le_mul (f.norm_coe_le_norm y) (b.norm_coe_le_norm y) (norm_nonneg _) (norm_nonneg _))
    have t : ‖I f‖ ≤ ‖f‖ * ‖b‖ * μ.real Set.univ := this
    simp only [probReal_univ, mul_one] at t
    rw [mul_comm ‖b‖]; exact t
  have cl : ∀ f, I f = 0 := fun f => by
    have m : f ∈ (PolynomialRestrictionAlgebra j).topologicalClosure := by rw [dense jc ji]; trivial
    have : closure (PolynomialRestrictionAlgebra j : Set C(Y, ℂ)) ⊆ {f | I f = 0} :=
      closure_minimal (fun f hf => h f hf) (isClosed_eq ic continuous_const)
    exact this m
  have z := cl (star b)
  have e : (fun y => (star b) y * b y) = fun y => ((‖b y‖ ^ 2 : ℝ) : ℂ) := funext fun y => by
    simp [Complex.conj_mul']
  have z' : ∫ y, ‖b y‖ ^ 2 ∂μ = 0 := by
    have : ∫ y, ((‖b y‖ ^ 2 : ℝ) : ℂ) ∂μ = 0 := by rw [← e]; exact z
    rw [integral_complex_ofReal] at this
    exact_mod_cast this
  have c : Continuous fun y => ‖b y‖ ^ 2 := by fun_prop
  have ae := (integral_eq_zero_iff_of_nonneg (fun y => by positivity) (LocalHarmonicAnalysis.Lr.F.integrable_of_continuous_of_finiteMeasure μ c)).1 z'
  have := (c.ae_eq_iff_eq (μ := μ) continuous_const).1 ae
  ext y
  have t : ‖b y‖ ^ 2 = 0 := congrFun this y
  simpa using t
theorem cov (ji : Function.Injective j) (jc : Continuous j) {X : Type} (U : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ U]
    (a : Y → X → ℂ) (aU : ∀ y, a y ∈ U) (ac : ∀ x, Continuous fun y => a y x) (Sb : Submodule ℂ (X → ℂ))
    (h : ∀ f ∈ PolynomialRestrictionAlgebra j, (fun x => ∫ y, f y * a y x ∂μ) ∈ Sb) : a 1 ∈ Sb := by
  by_contra hn
  have hu : (⟨a 1, aU 1⟩ : U) ∉ Sb.comap U.subtype := hn
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hu inferInstance
  obtain ⟨F, hF⟩ := f.exists_extend
  have eF (w) (hw : w ∈ U) : F w = f ⟨w, hw⟩ := LinearMap.congr_fun hF ⟨w, hw⟩
  obtain ⟨s, h1, h2⟩ := interp U
  have rp (w) (hw : w ∈ U) : F w = ∑ t ∈ s, w t.1 * F t.2 := by
    conv_lhs => rw [h2 w hw]
    simp [map_sum]
  have bc : Continuous fun y => F (a y) := by
    simp only [fun y => rp (a y) (aU y)]
    exact continuous_finsetSum _ fun t _ => (ac t.1).mul continuous_const
  have b0 : (⟨_, bc⟩ : C(Y, ℂ)) = 0 := orth μ ji jc _ fun g hg => by
    obtain ⟨w, v⟩ := LocalHarmonicAnalysis.Lr.P.avg (X' := Unit) μ U (fun y x => g y * a y x) (fun y => U.smul_mem (g y) (aU y))
      fun x => g.continuous.mul (ac x)
    have z : F (fun x => ∫ y, g y * a y x ∂μ) = 0 := by
      rw [eF _ w]
      have : f ⟨_, w⟩ ∈ Submodule.map f (Sb.comap U.subtype) := ⟨_, h g hg, rfl⟩
      rw [f2] at this
      exact this
    rw [rp _ w] at z
    rw [← z]
    change ∫ y, g y * F (a y) ∂μ = _
    simp only [fun y => rp (a y) (aU y), Finset.mul_sum, ← mul_assoc]
    rw [integral_finsetSum _ fun t _ => LocalHarmonicAnalysis.Lr.F.integrable_of_continuous_of_finiteMeasure μ ((g.continuous.mul (ac t.1)).mul continuous_const)]
    simp only [integral_mul_const]
  have : F (a 1) = 0 := congrArg (fun b : C(Y, ℂ) => b 1) b0
  rw [eF _ (aU 1)] at this
  exact f1 this
end InducedModule.PolynomialDensityCompact
end
end
section
open Matrix MeasureTheory
open scoped ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.PolynomialDensityCompact
open SymplecticTransfer (rt)
open LocalHarmonicAnalysis.Lr AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.ShintaniLocalBaseChange LocalHarmonicAnalysis.Lr.B LocalHarmonicAnalysis.Lr.P LocalHarmonicAnalysis.Lr.F
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {β : SymplecticTransfer.Blocks n} {m : Fin β.r → ℕ} (o : ∀ i, Fin (m i) ≃o β.B i)
  {P : ∀ i, Submodule ℂ (G 𝕜 (m i) → ℂ)}
theorem lev_eq {c : LeviProductGL 𝕜 m} {t : G 𝕜 n} (h : InP β o c t) (hk : t ∈ UnitaryMaximalCompact 𝕜 (Fin n)) : lev o c = t := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  by_cases e : β.blk a = β.blk b
  · obtain ⟨i, a, rfl⟩ := ex_o o a
    obtain ⟨i', b, rfl⟩ := ex_o o b
    obtain rfl : i = i' := by rwa [blk_o, blk_o] at e
    rw [lev_same, h.2]
  · rw [lev_ne o c e]
    rcases lt_or_gt_of_ne e with l | l
    · have := (inP_inv h).1 b a l
      rw [K_inv hk, conjTranspose_apply] at this
      exact (star_eq_zero.1 this).symm
    · exact (h.1 a b l).symm
theorem exists_finiteDimensional_translates_le_tensor (hP : ∀ i, IsGK (P i)) : ∀ u ∈ tn P, ∃ U ≤ tn P, FiniteDimensional ℂ U ∧
    ∀ c : LeviProductGL 𝕜 m, (∀ i, c i ∈ UnitaryMaximalCompact 𝕜 (Fin (m i))) → rtL c u ∈ U := by
  classical
  refine tn_induction (fun φ a => ?_) ⟨⊥, bot_le, inferInstance, fun c _ => by simp⟩ ?_ ?_
  · have d : ∀ i, FiniteDimensional ℂ (sK (φ i)) := fun i => (hP i _ (a i)).2.1
    choose s h1 h2 using fun i => interp (sK (φ i))
    refine ⟨Submodule.span ℂ ((fun (r : ∀ i, G 𝕜 (m i) × (G 𝕜 (m i) → ℂ)) (l : LeviProductGL 𝕜 m) => ∏ i, (r i).2 (l i)) ''
      (Fintype.piFinset s : Set _)), Submodule.span_le.2 ?_, FiniteDimensional.span_of_finite ℂ ((Finset.finite_toSet _).image _),
      fun c hc => ?_⟩
    · rintro _ ⟨r, hr, rfl⟩
      exact prod_mem_tn fun i => sK_le_of_rt_mem (hP i _ (a i)).2.2.1 (h1 i _ (Fintype.mem_piFinset.1 hr i))
    · have e : rtL c (fun l : LeviProductGL 𝕜 m => ∏ i, φ i (l i)) = ∑ r ∈ Fintype.piFinset s,
          (∏ i, rt (c i) (φ i) (r i).1) • (fun l : LeviProductGL 𝕜 m => ∏ i, (r i).2 (l i)) := funext fun l => by
        have ex (i) : φ i (l i * c i) = ∑ t ∈ s i, rt (c i) (φ i) t.1 * t.2 (l i) := by
          have := congrFun (h2 i _ (rightTranslate_mem_span_translates (φ i) (hc i))) (l i)
          simpa [Finset.sum_apply, rt] using this
        change ∏ i, φ i (l i * c i) = _
        simp only [ex]
        rw [Finset.prod_univ_sum]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
      rw [e]
      exact sum_mem fun r hr => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, hr, rfl⟩)
  · rintro x y ⟨U, l, d, h⟩ ⟨U', l', d', h'⟩
    exact ⟨U ⊔ U', sup_le l l', inferInstance, fun c hc => by
      rw [map_add]; exact Submodule.add_mem_sup (h c hc) (h' c hc)⟩
  · rintro z x ⟨U, l, d, h⟩
    exact ⟨U, l, d, fun c hc => by rw [map_smul]; exact U.smul_mem z (h c hc)⟩
theorem continuous_translate_of_mem_tensor (hP : ∀ i, IsGK (P i)) : ∀ u ∈ tn P, ∀ x : LeviProductGL 𝕜 m, Continuous fun y : LeviMaximalCompact₂ 𝕜 m => u (x * iL y) := by
  refine tn_induction (fun φ a x => ?_) (fun x => continuous_const) ?_ ?_
  · refine continuous_finsetProd _ fun i _ => ?_
    have c := LocalHarmonicAnalysis.Lr.G.continuous_of_smoothG (hP i _ (a i)).1
    exact c.comp (continuous_const.mul (continuous_subtype_val.comp (continuous_apply i)))
  · intro f f' a b x
    exact (a x).add (b x)
  · intro z f a x
    exact continuous_const.mul (a x)
theorem sm_comp_lP_of_mem_tn (hP : ∀ i, IsGK (P i)) : ∀ u ∈ tn P, LocalHarmonicAnalysis.Lr.B.IsSmoothInEntries₂ fun g => u (lP o g) :=
  tn_induction (fun φ a => LocalHarmonicAnalysis.Lr.B.IsSmoothInEntries₂.prod _ fun i => smooth_comp_of_smooth_entries (hP i _ (a i)).1 (sm_lP_entry i)) (smoothG_const 0)
    (fun _ _ a b => smoothG_add₂ a b) fun c _ a => smoothG_smul c a
theorem j_inj : Function.Injective ((lev o).comp (iL (𝕜 := 𝕜) (m := m))) := fun y y' e => by
  funext i
  refine Subtype.ext (Units.ext (Matrix.ext fun a b => ?_))
  have := congrArg (fun t : G 𝕜 n => t.val (o i a).1 (o i b).1) e
  simpa [lev_same, iL] using this
end InducedModule.PolynomialDensityCompact
end
end
section
open Matrix MeasureTheory
open scoped ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.PolynomialDensityCompact
open SymplecticTransfer (rt)
open LocalHarmonicAnalysis.Lr AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.ShintaniLocalBaseChange LocalHarmonicAnalysis.Lr.B LocalHarmonicAnalysis.Lr.P LocalHarmonicAnalysis.Lr.F
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {β : SymplecticTransfer.Blocks n} {m : Fin β.r → ℕ} (o : ∀ i, Fin (m i) ≃o β.B i)
  {P : ∀ i, Submodule ℂ (G 𝕜 (m i) → ℂ)}
abbrev jj : LeviMaximalCompact₂ 𝕜 m →* G 𝕜 n := (lev o).comp iL
def psi (u : LeviProductGL 𝕜 m → ℂ) (c : G 𝕜 n → ℂ) (k : G 𝕜 n) (x : LeviProductGL 𝕜 m) : ℂ :=
  ∫ y, c ((jj o y)⁻¹ * k) * u (x * iL y) ∂pm 𝕜 m
def KernelInducedSection (u : LeviProductGL 𝕜 m → ℂ) (c : G 𝕜 n → ℂ) (g : G 𝕜 n) : ℂ := dl β (lP o g) * psi o u c (iwasawaCompactPart g) (lP o g)
theorem psi_eqv (u : LeviProductGL 𝕜 m → ℂ) (c : G 𝕜 n → ℂ) (z : LeviMaximalCompact₂ 𝕜 m) (k : G 𝕜 n) (x : LeviProductGL 𝕜 m) :
    psi o u c (jj o z * k) x = psi o u c k (x * iL z) := by
  unfold psi
  rw [← integral_mul_left_eq_self _ z]
  congr 1; funext y
  simp [mul_assoc]
theorem key (u : LeviProductGL 𝕜 m → ℂ) (c : G 𝕜 n → ℂ) {l p k} (q : InP β o l p) (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) :
    KernelInducedSection o u c (p * k) = dl β l * psi o u c k l := by
  unfold KernelInducedSection
  have e := eq_bP_mul_kP (p * k)
  have q' := inP_lP_bP (o := o) (p * k)
  have hk' := kP_mem_KK (p * k)
  generalize lP o (p * k) = l', bP (p * k) = p', iwasawaCompactPart (p * k) = k' at *
  have e2 : k' = p'⁻¹ * p * k := by rw [mul_assoc, e]; simp
  have cc := (inP_inv q').mul q
  have tK : p'⁻¹ * p ∈ UnitaryMaximalCompact 𝕜 (Fin n) := by rw [eq_mul_inv_of_mul_eq e2.symm]; exact mul_mem hk' (inv_mem hk)
  have cK := mem_KU_of_inP cc tK
  have d1 : dl β (l'⁻¹ * l) = 1 := Finset.prod_eq_one fun i _ => detNormPow_eq_one_of_mem_maximalCompact _ (cK i)
  let z : LeviMaximalCompact₂ 𝕜 m := fun i => ⟨_, cK i⟩
  have iz : iL z = l'⁻¹ * l := rfl
  have jz : jj o z = p'⁻¹ * p := lev_eq o cc tK
  rw [e2, ← jz, psi_eqv, iz, mul_inv_cancel_left, ← mul_one (dl β l'), ← d1, ← leviModulus_mul, mul_inv_cancel_left]
theorem restrict_translate_kernelInducedSection (u : LeviProductGL 𝕜 m → ℂ) (c : G 𝕜 n → ℂ) {k} (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) : E o (rtL k (KernelInducedSection o u c)) = psi o u c k := funext fun l =>
  (congrArg _ (key o u c (lev_P o l) hk)).trans (inv_mul_cancel_left₀ (leviModulus_ne_zero l) _)
theorem NI_Fc_holds (u : LeviProductGL 𝕜 m → ℂ) (c : G 𝕜 n → ℂ) : IsUnipotentRadicalInvariant₂ o (KernelInducedSection o u c) := fun l p q g => by
  obtain ⟨b, k, hk, hb, rfl⟩ := iwasawa_decomposition₂ g
  obtain ⟨l', pl, -⟩ := ex_P o hb
  rw [← mul_assoc, ← mul_assoc, key o u c (q.mul pl) hk, key o u c ((lev_P o l).mul pl) hk]
variable {u : LeviProductGL 𝕜 m → ℂ} {c : G 𝕜 n → ℂ}
theorem psi_exp (hP : ∀ i, IsGK (P i)) (hu : u ∈ tn P) {ι : Type} [Fintype ι] {p : ι → LeviMaximalCompact₂ 𝕜 m → ℂ} {q : ι → G 𝕜 n → ℂ}
    (pc : ∀ i, Continuous (p i)) (e : ∀ y k, c ((jj o y)⁻¹ * k) = ∑ i, p i y * q i k) (k) :
    psi o u c k = ∑ i, q i k • fun x => ∫ y, p i y * u (x * iL y) ∂pm 𝕜 m := funext fun x => by
  simp only [psi, e, Finset.sum_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [integral_finsetSum _ fun i _ => by
    have := continuous_translate_of_mem_tensor hP u hu x
    exact integrable_of_continuous_of_finiteMeasure _ (((pc i).mul continuous_const).mul this)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  congr 1; funext y; ring
end InducedModule.PolynomialDensityCompact
end
end
section
open Matrix MeasureTheory
open scoped ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.PolynomialDensityCompact
open SymplecticTransfer (rt)
open LocalHarmonicAnalysis.Lr AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.ShintaniLocalBaseChange LocalHarmonicAnalysis.Lr.B LocalHarmonicAnalysis.Lr.P LocalHarmonicAnalysis.Lr.F
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {β : SymplecticTransfer.Blocks n} {m : Fin β.r → ℕ} (o : ∀ i, Fin (m i) ≃o β.B i)
  {P : ∀ i, Submodule ℂ (G 𝕜 (m i) → ℂ)} {u : LeviProductGL 𝕜 m → ℂ} {c : G 𝕜 n → ℂ}
theorem Fc_mem_Id_tn (hP : ∀ i, IsGK (P i)) (hu : u ∈ tn P) (hc : SeparatesVariables (jj o) c) : KernelInducedSection o u c ∈ InducedFromLeviSubmodule o (tn P) := by
  obtain ⟨U, lU, dU, hU⟩ := exists_finiteDimensional_translates_le_tensor hP u hu
  obtain ⟨ι, _, p, q, pc, qr, e⟩ := hc
  have ex := psi_exp o hP hu pc e
  generalize hw : (fun i x => ∫ y, p i y * u (x * iL y) ∂pm 𝕜 m) = w at ex
  have ex' (k) : psi o u c k = ∑ i, q i k • w i := by rw [ex k, ← hw]
  have wm (i) : w i ∈ U := by
    rw [← hw]
    exact (LocalHarmonicAnalysis.Lr.P.avg (X' := Unit) (pm 𝕜 m) U (fun y x => p i y * u (x * iL y))
      (fun y => U.smul_mem (p i y) (hU (iL y) fun i => (y i).2)) fun x => (pc i).mul (continuous_translate_of_mem_tensor hP u hu x)).1
  have ev (k g) : dl β (lP o g) * psi o u c k (lP o g) = ∑ i, dl β (lP o g) * q i k * w i (lP o g) := by
    rw [ex' k]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have dsm : LocalHarmonicAnalysis.Lr.B.IsSmoothInEntries₂ fun g : G 𝕜 n => dl β (lP o g) := LocalHarmonicAnalysis.Lr.B.IsSmoothInEntries₂.prod _ fun i => smooth_comp_of_smooth_entries (smoothG_nuCpow _) (sm_lP_entry i)
  refine ⟨?_, ?_, NI_Fc_holds o u c, fun k hk => ?_⟩
  · have : KernelInducedSection o u c = fun g => ∑ i, dl β (lP o g) * q i (iwasawaCompactPart g) * w i (lP o g) := funext fun g => ev _ g
    rw [this]
    exact smS _ fun i _ => (dsm.mul (smooth_comp_of_smooth_entries (qr i).1 sm_kP_entry)).mul (sm_comp_lP_of_mem_tn o hP _ (lU (wm i)))
  · let L (i : ι) : (G 𝕜 n → ℂ) →ₗ[ℂ] (G 𝕜 n → ℂ) :=
      LinearMap.mulLeft ℂ (fun g => dl β (lP o g) * w i (lP o g)) ∘ₗ LinearMap.funLeft ℂ ℂ iwasawaCompactPart
    have d : ∀ i, FiniteDimensional ℂ (sK (q i)) := fun i => (qr i).2.1
    refine BadulescuRenardClassification.finiteUnder_of_rightTranslate_mem (⨆ i, (sK (q i)).map (L i)) fun k hk => ?_
    have : rt k (KernelInducedSection o u c) = ∑ i, L i (rt k (q i)) := funext fun g => by
      have e1 : g * k = bP g * (iwasawaCompactPart g * k) := by rw [← mul_assoc, ← eq_bP_mul_kP]
      have e2 := key o u c (inP_lP_bP (o := o) g) (mul_mem (kP_mem_KK g) hk)
      rw [rt, e1, e2, ev, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      change _ = dl β (lP o g) * w i (lP o g) * q i (iwasawaCompactPart g * k)
      ring
    rw [this]
    exact sum_mem fun i _ => Submodule.mem_iSup_of_mem i ⟨_, rightTranslate_mem_span_translates (q i) hk, rfl⟩
  · rw [restrict_translate_kernelInducedSection o u c hk, ex' k]
    exact lU (sum_mem fun i _ => U.smul_mem _ (wm i))
theorem continuous_jj₂ : Continuous (jj (𝕜 := 𝕜) o) := (lev_c o).comp continuous_iL₂
theorem E_one : E o (KernelInducedSection o u c) = psi o u c 1 := by
  have := restrict_translate_kernelInducedSection o u c (one_mem (UnitaryMaximalCompact 𝕜 (Fin n)))
  rwa [show ∀ f : G 𝕜 n → ℂ, rtL 1 f = f from fun f => funext fun g => congrArg f (mul_one g)] at this
theorem psi_one (f : LeviMaximalCompact₂ 𝕜 m → ℂ) (ef : ∀ y, f y = c (jj o y)⁻¹) :
    psi o u c 1 = fun x => ∫ y, f y * rtL (iL y) u x ∂pm 𝕜 m := funext fun x => by
  simp only [psi, mul_one, ef]
  rfl
theorem mem_of_mem_polynomialRestrictions (hP : ∀ i, IsGK (P i)) (hu : u ∈ tn P) (f : C(LeviMaximalCompact₂ 𝕜 m, ℂ)) (hf : f ∈ PolynomialRestrictionAlgebra (jj (𝕜 := 𝕜) o)) :
    (fun x => ∫ y, f y * rtL (iL y) u x ∂pm 𝕜 m) ∈ (InducedFromLeviSubmodule o (tn P)).map (E o) := by
  obtain ⟨c, hc, ef⟩ := mem_algebra_iff_exists_separatesVariables.1 hf
  exact Submodule.mem_map.2 ⟨KernelInducedSection o u c, Fc_mem_Id_tn o hP hu hc, (E_one o).trans (psi_one o f ef)⟩
theorem onto (hP : ∀ i, IsGK (P i)) (hu : u ∈ tn P) : ∃ F ∈ InducedFromLeviSubmodule o (tn P), E o F = u := by
  obtain ⟨U, lU, dU, hU⟩ := exists_finiteDimensional_translates_le_tensor hP u hu
  have h1 : ∀ y : LeviMaximalCompact₂ 𝕜 m, rtL (iL y) u ∈ U := fun y => hU (iL y) fun i => (y i).2
  have h2 : ∀ x, Continuous fun y : LeviMaximalCompact₂ 𝕜 m => rtL (iL y) u x := fun x => continuous_translate_of_mem_tensor hP u hu x
  have := cov (Y := LeviMaximalCompact₂ 𝕜 m) (j := jj o) (pm 𝕜 m) (j_inj o) (continuous_jj₂ o) U (fun y => rtL (iL y) u) h1 h2
    ((InducedFromLeviSubmodule o (tn P)).map (E o)) (mem_of_mem_polynomialRestrictions o hP hu)
  obtain ⟨F, hF, e⟩ := this
  refine ⟨F, hF, e.trans (funext fun x => ?_)⟩
  change u (x * iL 1) = u x
  rw [map_one, mul_one]
end InducedModule.PolynomialDensityCompact
namespace InducedModule
open LocalHarmonicAnalysis.Lr.P (InducedFromLeviSubmodule tn E)
theorem evOn : EvOn := fun 𝕜 _ n β m o P hP u hu => PolynomialDensityCompact.onto o hP hu
end InducedModule
end
end
