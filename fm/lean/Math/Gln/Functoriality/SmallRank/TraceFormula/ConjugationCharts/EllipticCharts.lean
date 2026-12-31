import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.QuotientIntegrals
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SmoothRepresentations
import Gln.Functoriality.SmallRank.TraceFormula.ConjugationCharts.NormedAlgebra
import Gln.Functoriality.SmallRank.TraceFormula.ConjugationCharts.DeterminantCharacteristicPolynomial
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
section
open scoped Topology ENNReal NNReal
open MeasureTheory Filter Set
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.ConjugationCharts
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] (μ : Measure G) [IsTwoSidedHaarMeasure μ]
def Sat (U : Set G) : Set G := {g | ∃ x, x⁻¹ * g * x ∈ U}
theorem Sat.op {U : Set G} (h : IsOpen U) : IsOpen (Sat U) := by
  rw [Sat, ofPred_exists]; exact isOpen_iUnion fun x => h.preimage (by fun_prop)
theorem van (qm : QuotientIntegralExistence) (T : Subgroup G) (hT : IsClosed (T : Set G)) (hc : ∀ a ∈ T, ∀ b ∈ T, a * b = b * a)
    {V Ω U : Set G} (hV : IsCompact V) (hΩ : IsOpen Ω) (eΩ : ∀ x, x ∈ Ω ↔ ∃ t ∈ T, ∃ v ∈ V, x = t * v) (h1 : 1 ∈ V)
    (τ : G → T) (hτ : ContinuousOn τ Ω) (eτ : ∀ t : T, ∀ v ∈ V, τ (t * v) = t) (hU : IsOpen U)
    (ψ : G → G) (hψ : ContinuousOn ψ U) (Y : Set G) (hY : Y ⊆ T)
    (e1 : ∀ g ∈ U, ψ g ∈ V ∧ ψ g * g * (ψ g)⁻¹ ∈ Y) (e2 : ∀ y ∈ Y, ∀ x, x⁻¹ * y * x ∈ U → x * (ψ (x⁻¹ * y * x))⁻¹ ∈ T)
    (e3 : ∀ y ∈ Y, ∀ v ∈ V, v⁻¹ * y * v ∈ U) {C : Set G} (hC : MeasurableSet C) (cC : ∀ x g, x⁻¹ * g * x ∈ C ↔ g ∈ C)
    {f : G → ℂ} (hm : Measurable f) (hf : Integrable f μ)
    (h0 : ∀ y ∈ Y, y ∈ C → ∀ ν : Measure T, ν.IsHaarMeasure → TwistedOrbitalIntegral₂ T.subtype ν μ id y f = 0) :
    ∫ g in Sat U ∩ C, f g ∂μ = 0 := by
  classical
  have := LG.sub T hT
  have mΩ := hΩ.measurableSet
  have aτ : AEMeasurable τ (μ.restrict Ω) := hτ.aemeasurable mΩ
  let κ : Measure T := (μ.restrict Ω).map τ
  have hκ (s) (hs : MeasurableSet s) : κ s = μ (τ ⁻¹' s ∩ Ω) := by
    rw [Measure.map_apply_of_aemeasurable aτ hs, Measure.restrict_apply' mΩ]
  have iΩ (t : T) (x) : t.1 * x ∈ Ω ↔ x ∈ Ω := by
    have (t : T) (x) (h : x ∈ Ω) : t.1 * x ∈ Ω := by
      obtain ⟨s, hs, v, hv, rfl⟩ := (eΩ _).1 h
      exact (eΩ _).2 ⟨_, T.mul_mem t.2 hs, v, hv, (mul_assoc _ _ _).symm⟩
    exact ⟨fun h => by simpa using this t⁻¹ _ h, this t x⟩
  have iτ (t : T) (x) (h : x ∈ Ω) : τ (t.1 * x) = t * τ x := by
    obtain ⟨s, hs, v, hv, rfl⟩ := (eΩ _).1 h
    rw [← mul_assoc, eτ ⟨s, hs⟩ v hv]; exact eτ (t * ⟨s, hs⟩) v hv
  have : κ.IsMulLeftInvariant := ⟨fun t => Measure.ext fun s hs => by
    rw [Measure.map_apply (by fun_prop) hs, hκ _ hs, hκ _ (measurable_const_mul t hs), ← measure_preimage_mul μ t.1 (τ ⁻¹' s ∩ Ω)]
    congr 1; ext x
    simp only [mem_inter_iff, mem_preimage, iΩ]
    exact and_congr_left fun h => by rw [iτ t x h]⟩
  have o1 : (1 : G) ∈ Ω := (eΩ _).2 ⟨1, T.one_mem, 1, h1, by simp⟩
  obtain ⟨Q, hQ, hQ1⟩ := exists_compact_mem_nhds (1 : T)
  have hk : κ.IsHaarMeasure := by
    refine Measure.isHaarMeasure_of_isCompact_nonempty_interior κ Q hQ ⟨1, mem_interior_iff_mem_nhds.2 hQ1⟩ ?_ ?_ <;>
      rw [hκ _ hQ.measurableSet]
    · refine (Measure.measure_pos_of_mem_nhds μ (x := 1) (inter_mem ?_ (hΩ.mem_nhds o1))).ne'
      have := hτ.continuousAt (hΩ.mem_nhds o1)
      apply this; rw [show τ 1 = 1 by simpa using eτ 1 1 h1]; exact hQ1
    · refine ((measure_mono ?_).trans_lt ((hQ.image continuous_subtype_val).mul hV).measure_lt_top).ne
      rintro x ⟨hx, h⟩
      obtain ⟨s, hs, v, hv, rfl⟩ := (eΩ _).1 h
      exact mul_mem_mul ⟨⟨s, hs⟩, eτ ⟨s, hs⟩ v hv ▸ hx, rfl⟩ hv
  have := IsTwoSidedHaarMeasure.of_comm' κ fun a b => Subtype.ext (hc _ a.2 _ b.2)
  obtain ⟨⟨a₀, ha₀⟩, hq, -⟩ := qm T G κ μ T.subtype hT.isClosedEmbedding_subtypeVal
  let a : G → ℝ≥0 := fun x => (a₀ x).toNNReal
  have ma : Measurable a := ha₀.1.ennreal_toNNReal
  have ha : IsBruhatFunction T.subtype κ fun x => a x := ⟨ma.coe_nnreal_ennreal, fun x => by
    rw [← ha₀.2 x]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_lt_top (f := fun t : T => a₀ (T.subtype t * x)) (ha₀.1.comp (by
      exact (measurable_subtype_coe.mul_const x))) (by rw [ha₀.2]; simp)] with t ht using ENNReal.coe_toNNReal ht.ne⟩
  let ψ' := U.piecewise ψ 1
  have mψ : Measurable ψ' := hψ.measurable_piecewise continuousOn_const hU.measurableSet
  have mUC := hU.measurableSet.inter hC
  have key := swap μ hm hf (fun g x => if g ∈ U ∩ C then a (ψ' g * x) else 0)
    (Measurable.ite (measurable_fst mUC) (ma.comp ((mψ.comp measurable_fst).mul measurable_snd)) measurable_const) 1 (Sat U ∩ C)
    ((Sat.op hU).measurableSet.inter hC) fun g => by
      by_cases hg : g ∈ Sat U ∩ C
      · rw [indicator_of_mem hg]
        obtain ⟨⟨z₀, hz⟩, hgC⟩ := hg
        obtain ⟨y, hy, z, rfl⟩ : ∃ y ∈ Y, ∃ z, g = z⁻¹ * y * z :=
          ⟨_, (e1 _ hz).2, ψ (z₀⁻¹ * g * z₀) * z₀⁻¹, by group⟩
        rw [← lintegral_mul_right_eq_self _ z, ← lintegral_inv_eq_self]
        have h2 := ha.2 z
        rw [← lintegral_inv_eq_self, lintegral_map' _ aτ, ← lintegral_indicator mΩ] at h2
        · refine (lintegral_congr fun u => ?_).trans h2
          rw [show u⁻¹ * z * (z⁻¹ * y * z) * (u⁻¹ * z)⁻¹ = u⁻¹ * y * u by group]
          by_cases hu : u ∈ Ω
          · have hU' : u⁻¹ * y * u ∈ U := by
              obtain ⟨s, hs, v, hv, rfl⟩ := (eΩ _).1 hu
              convert e3 y hy v hv using 1
              rw [mul_inv_rev, ← mul_assoc, mul_assoc _ y, ← hc s hs y (hY hy)]; group
            have := eτ ⟨_, e2 y hy u hU'⟩ _ (e1 _ hU').1
            simp only [inv_mul_cancel_right] at this
            rw [indicator_of_mem hu, if_pos ⟨hU', (cC _ _).2 ((cC _ _).1 hgC)⟩, this]
            simp only [ψ', piecewise_eq_of_mem _ _ _ hU']
            simp [mul_assoc]
          · rw [indicator_of_notMem hu, if_neg]; · rfl
            exact fun h => hu ((eΩ _).2 ⟨_, e2 y hy u h.1, _, (e1 _ h.1).1, by simp⟩)
        · exact (ha.1.comp (measurable_subtype_coe.comp measurable_inv |>.mul_const z)).aemeasurable
      · rw [indicator_of_notMem hg]
        refine (lintegral_congr fun x => ?_).trans lintegral_zero
        rw [if_neg]; · rfl
        exact fun h => hg ⟨⟨x⁻¹, by simpa using h.1⟩, (cC x⁻¹ g).1 (by simpa using h.2)⟩
  rw [NNReal.coe_one, Complex.ofReal_one, one_mul] at key
  rw [key]
  refine (integral_congr_ae (.of_forall fun g => ?_)).trans (integral_zero _ _)
  by_cases hg : g ∈ U ∩ C
  swap; · simp only [if_neg hg]; simp
  have hy := (e1 g hg.1).2
  have h3 := h0 _ hy ((cC (ψ g) _).1 (by simpa [mul_assoc] using hg.2)) κ hk
  rw [TwistedOrbitalIntegral₂, ((hq _ ha).2 _ (by fun_prop) fun t x => ?_).2, integral_withDensity_eq_integral_smul ma,
    ← integral_mul_left_eq_self _ (ψ g)] at h3
  · simp only [if_pos hg, ψ', piecewise_eq_of_mem _ _ _ hg.1]
    refine (integral_congr_ae (.of_forall fun x => ?_)).trans h3
    simp [NNReal.smul_def, mul_assoc]
  · congr 1
    simp only [id, Subgroup.subtype_apply]
    rw [mul_inv_rev, ← mul_assoc, mul_assoc _ _ t.1, ← hc t t.2 _ (hY hy)]; group
def Chart (W S : Set G) (r : ℝ≥0∞) (V : Set G) : Prop := ∃ U, IsCompact U ∧ IsOpen U ∧ U ⊆ V ∧ U.Nonempty ∧ S = Sat U ∧
  ∀ g ∈ S, μ (W ∩ {x | x⁻¹ * g * x ∈ U}) = r * μ U
theorem Chart.int {z : G} {W S V : Set G} {r : ℝ≥0} (hW : IsMeasurableZpowersDomain z W) (h : Chart μ W S r V)
    {f : G → ℂ} (hm : Measurable f) (hf : Integrable f μ) (c : ℂ)
    (hc : ∀ g ∈ V ∩ S, ∫ x in W, f (x⁻¹ * g * x) ∂μ = c) : r * ∫ g in S, f g ∂μ = c := by
  classical
  obtain ⟨U, h1, h2, h3, h4, rfl, h5⟩ := h
  have mU := h2.measurableSet
  have key := swap μ hm hf (fun g x => if g ∈ U ∧ x ∈ W then 1 else 0)
    (Measurable.ite ((measurable_fst mU).inter (measurable_snd hW.1)) measurable_const measurable_const)
    (r * (μ U).toNNReal) _ (Sat.op h2).measurableSet fun g => by
      have mg : MeasurableSet (W ∩ {x | x * g * x⁻¹ ∈ U}) :=
        hW.1.inter ((by fun_prop : Measurable fun x : G => x * g * x⁻¹) mU)
      have : ∫⁻ x, ((if x * g * x⁻¹ ∈ U ∧ x ∈ W then 1 else 0 : ℝ≥0) : ℝ≥0∞) ∂μ = μ (W ∩ {x | x * g * x⁻¹ ∈ U}) := by
        rw [← lintegral_indicator_one mg]
        refine lintegral_congr fun x => ?_
        by_cases a : x * g * x⁻¹ ∈ U <;> by_cases b : x ∈ W <;> simp [indicator, a, b]
      rw [this, hW.inv_meas μ mU]
      by_cases hg : g ∈ Sat U
      · rw [indicator_of_mem hg, h5 g hg, ENNReal.coe_mul, ENNReal.coe_toNNReal h1.measure_lt_top.ne]
      · rw [indicator_of_notMem hg, (eq_empty_of_forall_notMem fun x hx => hg ⟨x, hx⟩ : {x | x⁻¹ * g * x ∈ U} = ∅)]; simp
  have e (g : G) : ∫ x, ((if g ∈ U ∧ x ∈ W then 1 else 0 : ℝ≥0) : ℝ) * f (x⁻¹ * g * x) ∂μ = U.indicator (fun _ => c) g := by
    by_cases hg : g ∈ U
    · rw [indicator_of_mem hg, ← hc g ⟨h3 hg, 1, by simpa using hg⟩, ← integral_indicator hW.1]
      congr 1; ext x; by_cases b : x ∈ W <;> simp [b, hg]
    · simp [hg]
  simp only [e] at key
  rw [integral_indicator mU, setIntegral_const] at key
  have p : (μ.real U : ℂ) ≠ 0 := by
    simpa [Measure.real] using (ENNReal.toReal_pos (h2.measure_ne_zero μ h4) h1.measure_lt_top.ne).ne'
  apply mul_left_cancel₀ p
  rw [Complex.real_smul] at key
  rw [← key]; simp [Measure.real, ENNReal.toReal]; ring
theorem Chart.fn {W S V : Set G} {r : ℝ≥0} (hW : MeasurableSet W) (h : Chart μ W S r V) : ∃ f : G → ℂ, IsLocallyConstantCompactSupport₂ f ∧
    tsupport f ⊆ V ∩ S ∧ ∫ x, f x ∂μ = 1 ∧ ∀ g, ∫ x in W, f (x⁻¹ * g * x) ∂μ = S.indicator (fun _ => (r : ℂ)) g := by
  obtain ⟨U, h1, h2, h3, h4, rfl, h5⟩ := h
  have mU := h2.measurableSet
  have p : (μ.real U : ℂ) ≠ 0 := by
    simpa [Measure.real] using (ENNReal.toReal_pos (h2.measure_ne_zero μ h4) h1.measure_lt_top.ne).ne'
  have ts : tsupport (U.indicator fun _ => (μ.real U : ℂ)⁻¹) ⊆ U :=
    closure_minimal support_indicator_subset h1.isClosed
  refine ⟨U.indicator fun _ => (μ.real U : ℂ)⁻¹, ⟨(LocallyConstant.indicator (.const _ _) ⟨h1.isClosed, h2⟩).2,
    h1.of_isClosed_subset (isClosed_tsupport _) ts⟩, fun x hx => ⟨h3 (ts hx), 1, by simpa using ts hx⟩, ?_, fun g => ?_⟩
  · rw [integral_indicator mU, setIntegral_const, Complex.real_smul, mul_inv_cancel₀ p]
  have mg : MeasurableSet {x | x⁻¹ * g * x ∈ U} := (by fun_prop : Measurable fun x : G => x⁻¹ * g * x) mU
  rw [show (fun x => U.indicator (fun _ => (μ.real U : ℂ)⁻¹) (x⁻¹ * g * x)) =
    {x | x⁻¹ * g * x ∈ U}.indicator fun _ => (μ.real U : ℂ)⁻¹ from rfl, setIntegral_indicator mg, setIntegral_const]
  by_cases hg : g ∈ Sat U
  · rw [indicator_of_mem hg, Measure.real, h5 g hg, ENNReal.toReal_mul, Complex.real_smul, Complex.ofReal_mul,
      mul_assoc, ← Measure.real, mul_inv_cancel₀ p]; simp
  · rw [indicator_of_notMem hg, (eq_empty_of_forall_notMem fun x hx => hg ⟨x, hx⟩ : {x | x⁻¹ * g * x ∈ U} = ∅)]; simp
end SimpleTraceFormula.ConjugationCharts
end
end
section
open scoped Topology ENNReal
open Polynomial MeasureTheory Set
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.ConjugationCharts
section alg
variable {F : Type} [Field F] [CharZero F]
theorem natDegree_derivative_of_monic {p : F[X]} (hp : p.Monic) (h : 0 < p.natDegree) : (derivative p).natDegree = p.natDegree - 1 := by
  refine le_antisymm (natDegree_derivative_le p) (le_natDegree_of_ne_zero ?_)
  rw [coeff_derivative, Nat.sub_add_cancel h, hp.coeff_natDegree, one_mul]
  rw [← Nat.cast_succ]; exact Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
theorem sep_res {p : F[X]} (hp : p.Monic) (h : 0 < p.natDegree) :
    p.Separable ↔ resultant p (derivative p) p.natDegree (p.natDegree - 1) ≠ 0 := by
  have e := natDegree_derivative_of_monic hp h
  rw [Polynomial.separable_def, ← e]
  constructor
  · intro hc h0; exact (resultant_eq_zero_iff.1 h0).2 hc
  · intro h0; by_contra hc; exact h0 (resultant_eq_zero_iff.2 ⟨Or.inl hp.ne_zero, hc⟩)
theorem sep_scale {p : F[X]} {a c : F} (ha : a ≠ 0) (hc : c ≠ 0) :
    (C c * p.comp (C a * X)).Separable ↔ p.Separable := by
  let e := algEquivOfCompEqX (C a * X) (C a⁻¹ * X)
    (by rw [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul])
    (by rw [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, inv_mul_cancel₀ ha, C_1, one_mul])
  have ee (f : F[X]) : e f = f.comp (C a * X) := by rw [comp_eq_aeval]; rfl
  rw [Polynomial.separable_def, Polynomial.separable_def, derivative_mul, derivative_C, zero_mul, zero_add,
    derivative_comp, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X, mul_one,
    isCoprime_mul_unit_left_left (isUnit_C.2 (Ne.isUnit hc)), ← mul_assoc,
    isCoprime_mul_unit_left_right ((isUnit_C.2 (Ne.isUnit hc)).mul (isUnit_C.2 (Ne.isUnit ha))), ← ee, ← ee]
  exact ⟨fun h => by simpa using h.map e.symm.toRingHom, fun h => h.map e.toRingHom⟩
theorem charpoly_smul_eq_comp₂ {n : ℕ} (M : Matrix (Fin n) (Fin n) F) {t : F} (ht : t ≠ 0) :
    (t • M).charpoly = C (t ^ n) * M.charpoly.comp (C t⁻¹ * X) := by
  have e : M.charpoly.comp (C t⁻¹ * X) = ((Matrix.charmatrix M).map (compRingHom (C t⁻¹ * X))).det := by
    show (compRingHom (C t⁻¹ * X)) (M.charmatrix.det) = _
    rw [RingHom.map_det]; rfl
  have hd := Matrix.det_smul ((Matrix.charmatrix M).map (compRingHom (C t⁻¹ * X))) (C t)
  rw [Fintype.card_fin] at hd
  have key : (t • M).charmatrix = C t • (Matrix.charmatrix M).map (compRingHom (C t⁻¹ * X)) := by
    refine Matrix.ext fun i j => ?_
    by_cases h : i = j
    · subst h
      rw [Matrix.charmatrix_apply_eq]
      simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.charmatrix_apply_eq, smul_eq_mul, coe_compRingHom,
        sub_comp, X_comp, C_comp]
      rw [mul_sub, ← mul_assoc, ← C_mul, mul_inv_cancel₀ ht, C_1, one_mul, ← C_mul]
    · rw [Matrix.charmatrix_apply_ne _ _ _ h]
      simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.charmatrix_apply_ne _ _ _ h, smul_eq_mul, coe_compRingHom,
        neg_comp, C_comp, C_mul]
      ring
  rw [C_pow, e, ← hd, ← key]; rfl
theorem line_fin {n : ℕ} (hn : 0 < n) (X0 G : Matrix (Fin n) (Fin n) F) (hG : G.charpoly.Separable) :
    {t : F | ¬ (X0 + t • G).charpoly.Separable}.Finite := by
  have hres (M : Matrix (Fin n) (Fin n) F) :
      M.charpoly.Separable ↔ resultant M.charpoly (derivative M.charpoly) n (n - 1) ≠ 0 := by
    rw [sep_res M.charpoly_monic (by rw [Matrix.charpoly_natDegree_eq_dim]; simpa using hn),
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  let N : Matrix (Fin n) (Fin n) F[X] := G.map C + (Polynomial.X : F[X]) • X0.map C
  let D := resultant N.charpoly (derivative N.charpoly) n (n - 1)
  have ev (u : F) : D.eval u = resultant (G + u • X0).charpoly (derivative (G + u • X0).charpoly) n (n - 1) := by
    have : N.map (evalRingHom u) = G + u • X0 := by ext i j; simp [N]; ring
    rw [← this, Matrix.charpoly_map, derivative_map, resultant_map_map]; rfl
  have D0 : D ≠ 0 := fun h => by
    have := ev 0; rw [h, eval_zero, zero_smul, add_zero] at this; exact (hres G).1 hG this.symm
  refine (((finite_setOfPred_isRoot D0).preimage inv_injective.injOn).union (finite_singleton (0 : F))).subset
    fun t ht => ?_
  by_cases h0 : t = 0
  · exact Or.inr h0
  refine Or.inl ?_
  show IsRoot D t⁻¹
  rw [IsRoot, ev]
  by_contra hs
  apply ht
  rw [show X0 + t • G = t • (G + t⁻¹ • X0) by rw [smul_add, smul_smul, mul_inv_cancel₀ h0, one_smul, add_comm],
    charpoly_smul_eq_comp₂ _ h0, sep_scale (inv_ne_zero h0) (pow_ne_zero _ h0), hres]
  exact hs
end alg
section meas
variable {K : Type} [NontriviallyNormedField K] [LocallyCompactSpace K] [SecondCountableTopology K] [MeasurableSpace K]
  [BorelSpace K] {V : Type} [NormedAddCommGroup V] [NormedSpace K V] [SecondCountableTopology V] [MeasurableSpace V]
  [BorelSpace V] [LocallyCompactSpace V]
theorem null_line (m0 : Measure V) [m0.IsAddHaarMeasure] {Z : Set V} (hZ : MeasurableSet Z) (v : V)
    (h : ∀ x, {t : K | x + t • v ∈ Z}.Finite) : m0 Z = 0 := by
  let ν : Measure K := Measure.addHaar
  have m : Measurable (Function.uncurry fun (x : V) (t : K) => Z.indicator (1 : V → ℝ≥0∞) (x + t • v)) :=
    (measurable_one.indicator hZ).comp (Continuous.measurable (by fun_prop))
  have := lintegral_lintegral_swap (μ := m0) (ν := ν) m.aemeasurable
  have a : ∀ x, ∫⁻ t, Z.indicator (1 : V → ℝ≥0∞) (x + t • v) ∂ν = 0 := fun x =>
    (lintegral_indicator_one (h x).measurableSet).trans ((h x).measure_zero _)
  have b : ∀ t : K, ∫⁻ x, Z.indicator (1 : V → ℝ≥0∞) (x + t • v) ∂m0 = m0 Z := fun t => by
    rw [lintegral_add_right_eq_self (μ := m0) (Z.indicator 1), lintegral_indicator_one hZ]
  simp only [a, b, lintegral_zero, lintegral_const] at this
  exact (mul_eq_zero.1 this.symm).resolve_right (isOpen_univ.measure_ne_zero ν univ_nonempty)
end meas
theorem res_cont {K : Type} [NontriviallyNormedField K] [CompleteSpace K] {n : ℕ} :
    Continuous fun y : Matrix (Fin n) (Fin n) K => resultant y.charpoly (derivative y.charpoly) n (n - 1) := by
  unfold resultant
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  refine Fin.addCases (motive := fun j => Continuous fun y : Matrix (Fin n) (Fin n) K =>
    sylvester y.charpoly (derivative y.charpoly) n (n - 1) i j) (fun j₁ => ?_) (fun j₁ => ?_) j
  · simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · simp only [coeff_derivative]; exact (continuous_charpoly_coeff _).mul continuous_const
    · exact continuous_const
  · simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact continuous_charpoly_coeff _
    · exact continuous_const
end SimpleTraceFormula.ConjugationCharts
end
end
section
open scoped Topology
open Filter Set
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.ConjugationCharts
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] {L A : Type} [NormedCommRing L] [NormedAlgebra K L]
  [FiniteDimensional K L] [IsUltrametricDist L] [NormedRing A] [NormedAlgebra K A] [IsUltrametricDist A]
  [FiniteDimensional K A] {j : L →ₐ[K] A} {y : L} {π : A →ₗ[K] L} {C : ℝ}
def ConjugatesOfBall₂ (j : L →ₐ[K] A) (y : L) (s : ℝ) : Set Aˣ := {g | ∃ l, ‖l - y‖ ≤ s ∧ IsConj g.val (j l)}
abbrev UnitsEmbedding (j : L →ₐ[K] A) : Lˣ →* Aˣ := Units.map j.toMonoidHom
theorem umA : IsUltrametricRingNorm (normRingNorm A) := fun x y => IsUltrametricDist.norm_add_le_max x y
theorem umL : IsUltrametricRingNorm (normRingNorm L) := fun x y => IsUltrametricDist.norm_add_le_max x y
theorem dec (h : Alg j y π) (hn : Nrm j π C) {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) (h2 : C * s < 1) (x : Aˣ)
    (hx : x ∈ RingNormUnitBall (normRingNorm A) (C * s)) : ∃ l : Lˣ, ‖l.val - 1‖ ≤ s ∧ (UnitsEmbedding j l)⁻¹ * x ∈ TransversalBall π (C * s) := by
  have := FiniteDimensional.complete K L
  have c0 : 0 ≤ C * s := mul_nonneg hn.1.le h0
  rw [mem_ringNormUnitBall umA c0 h2] at hx
  change ‖x.val - 1‖ ≤ C * s at hx
  have e1 : ‖π x.val - 1‖ ≤ s := by
    have := (le_max_left _ _).trans_eq (hn.2 (x.val - 1)).symm
    rw [map_sub, h.one] at this
    exact le_of_mul_le_mul_left (this.trans hx) hn.1
  set l := Units.oneSub (1 - π x.val) (by rw [norm_sub_rev]; linarith)
  have el : l.val = π x.val := by simp [l]
  have e2 : ‖(l⁻¹).val - 1‖ ≤ s := by
    have := inv_mem umL h1 (a := l.val) (c := (l⁻¹).val) l.mul_inv (by rw [el]; exact e1)
    exact this
  refine ⟨l, el ▸ e1, ?_, ?_⟩
  · have := sub_mem umA h2 (a := j (l⁻¹).val) (b := x.val) (by
      show ‖j (l⁻¹).val - 1‖ ≤ C * s
      rw [← map_one j, ← map_sub, hn.nj h]; exact mul_le_mul_of_nonneg_left e2 hn.1.le) hx
    exact this
  · show π ((UnitsEmbedding j l)⁻¹ * x).val = 1
    rw [Units.val_mul, show ((UnitsEmbedding j l)⁻¹).val = j (l⁻¹).val from rfl, h.lin, ← el, Units.inv_mul]
theorem h1 [ProperSpace K] (h : Alg j y π) (hn : Nrm j π C) (hu : IsUnit (j y)) {s₀ : ℝ} (hs₀ : 0 < s₀)
    (huq : ∀ l l', ‖l - y‖ ≤ s₀ → ‖l' - y‖ ≤ s₀ → IsConj (j l) (j l') → l = l') :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), IsCompact (ChartNeighbourhood h (C * s)) ∧ IsOpen (ChartNeighbourhood h (C * s)) ∧ hu.unit ∈ ChartNeighbourhood h (C * s) ∧
      ConjugatesOfBall₂ j y s = Sat (ChartNeighbourhood h (C * s)) ∧ ∀ l, ‖l - y‖ ≤ s → ∀ g : Aˣ, g.val = j l →
      {x | x⁻¹ * g * x ∈ ChartNeighbourhood h (C * s)} = {x | ∃ l' : Lˣ, (UnitsEmbedding j l')⁻¹ * x ∈ RingNormUnitBall (normRingNorm A) (C * s)} := by
  have := FiniteDimensional.complete K A
  have := FiniteDimensional.proper K A
  let S := h.ChartTangentEquiv.symm.toLinearMap.toContinuousLinearMap
  let Tc := h.ChartTangentEquiv.toLinearMap.toContinuousLinearMap
  have TS (z : A) : Tc (S z) = z := h.ChartTangentEquiv.apply_symm_apply z
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 Units.isOpen _ hu
  have hj : Function.Injective j := fun a b e => by
    have := hn.nj h (a - b); rw [map_sub, e, sub_self, norm_zero] at this
    exact sub_eq_zero.1 (norm_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left hn.1.ne'))
  filter_upwards [chart h hn, eventually_centraliser_eq_range h hn, small (c := ‖Tc‖ * C) hε, small (c := C) one_pos, small (c := 1) hs₀,
    small (c := 1) one_pos, self_mem_nhdsWithin] with s hch hce h1 h2 h3 h4 (hs : 0 < s)
  obtain ⟨⟨ψ, -, hψ⟩, hch2⟩ := hch
  rw [one_mul] at h3 h4
  have c0 : 0 ≤ C * s := mul_nonneg hn.1.le hs.le
  have hU (x : A) (hx : ‖S (x - j y)‖ ≤ C * s) : IsUnit x := by
    refine hb (mem_ball_iff_norm.2 ?_)
    rw [← TS (x - j y)]
    calc ‖Tc (S (x - j y))‖ ≤ ‖Tc‖ * ‖S (x - j y)‖ := Tc.le_opNorm _
      _ ≤ ‖Tc‖ * (C * s) := by gcongr
      _ < ε := by linarith
  have eE : Units.val '' ChartNeighbourhood h (C * s) = {x | ‖S (x - j y)‖ ≤ C * s} := by
    ext x; constructor
    · rintro ⟨g, hg, rfl⟩; exact hg
    · intro hx; exact ⟨(hU x hx).unit, hx, rfl⟩
  have cont : Continuous fun x : A => ‖S (x - j y)‖ := by fun_prop
  refine ⟨Units.isOpenEmbedding_val.isEmbedding.isCompact_iff.2 (eE ▸ ?_), ?_, ?_, ?_, ?_⟩
  · refine Metric.isCompact_of_isClosed_isBounded (isClosed_le cont continuous_const) ((Metric.isBounded_closedBall
      (x := j y) (r := ‖Tc‖ * (C * s))).subset fun x hx => ?_)
    rw [Metric.mem_closedBall, dist_eq_norm, ← TS (x - j y)]
    exact (Tc.le_opNorm _).trans (by gcongr; exact hx)
  · have : ChartNeighbourhood h (C * s) = (fun g : Aˣ => S (g.val - j y)) ⁻¹' Metric.closedBall 0 (C * s) := by
      ext g; simp [ChartNeighbourhood, S]
    rw [this]
    exact (IsUltrametricDist.isOpen_closedBall _ (mul_pos hn.1 hs).ne').preimage (by fun_prop)
  · show ‖_‖ ≤ C * s; simpa using c0
  · ext g; constructor
    · rintro ⟨l, hl, c, hc⟩
      let gl : Aˣ := c * g * c⁻¹
      have e : gl.val = j l := by simp [gl, hc.eq]
      refine ⟨c⁻¹, ?_⟩
      have := hch2 1 ⟨by simpa using c0, by simp [h.one]⟩ gl l hl e
      simpa [gl, mul_assoc] using this
    · rintro ⟨x, hx⟩
      obtain ⟨hv, l, hl, e⟩ := hψ _ hx
      set c := ψ (x⁻¹ * g * x) * x⁻¹
      have e' : (c * g * c⁻¹).val = j l := by simpa [c, mul_assoc] using e
      refine ⟨l, hl, c, ?_⟩
      show c.val * g.val = j l * c.val
      rw [← e']; simp [mul_assoc]
  · intro l hl g hg
    ext x; constructor
    · intro hx
      obtain ⟨hv, l'', hl'', e⟩ := hψ _ hx
      set v := ψ (x⁻¹ * g * x)
      set z := x * v⁻¹
      have ez : (z⁻¹ * g * z).val = j l'' := by simpa [z, mul_assoc] using e
      have q : l'' = l := huq l'' l (hl''.trans h3.le) (hl.trans h3.le) ⟨z, by
        show z.val * j l'' = j l * z.val
        rw [← ez, ← hg]; simp [mul_assoc]⟩
      subst q
      have cz : z⁻¹ * g * z = g := Units.ext (by rw [ez, hg])
      have c1 : j l'' * z.val = z.val * j l'' := by
        rw [← hg, ← Units.val_mul, ← Units.val_mul]; congr 1
        conv_rhs => rw [← cz]
        group
      have c2 : j l'' * (z⁻¹).val = (z⁻¹).val * j l'' := by
        rw [← hg, ← Units.val_mul, ← Units.val_mul]; congr 1
        conv_lhs => rw [← cz]
        group
      have hz1 := hce l'' hl'' _ c1
      have hz2 := hce l'' hl'' _ c2
      let l' : Lˣ := ⟨π z.val, π (z⁻¹).val, hj (by rw [map_mul, hz1, hz2, Units.mul_inv, map_one]),
        hj (by rw [map_mul, hz1, hz2, Units.inv_mul, map_one])⟩
      have el : UnitsEmbedding j l' = z := Units.ext hz1
      refine ⟨l', ?_⟩
      rw [el, mem_ringNormUnitBall umA c0 h2]
      have : z⁻¹ * x = v := by simp [z]
      rw [this]; exact hv.1
    · rintro ⟨l', hl'⟩
      obtain ⟨l₂, -, hv⟩ := dec h hn hs.le h4 h2 _ hl'
      set v := (UnitsEmbedding j l₂)⁻¹ * ((UnitsEmbedding j l')⁻¹ * x)
      set w := UnitsEmbedding j (l' * l₂)
      have ex : x = w * v := by simp [v, w, mul_assoc]
      have cw : w⁻¹ * g * w = g := Units.ext (by
        have : w.val * g.val = g.val * w.val := by
          rw [hg, show w.val = j (l' * l₂).val from rfl, ← map_mul, ← map_mul, mul_comm]
        rw [Units.val_mul, Units.val_mul, mul_assoc, ← this, ← mul_assoc, Units.inv_mul, one_mul])
      have : x⁻¹ * g * x = v⁻¹ * g * v := by
        rw [ex, mul_inv_rev, show v⁻¹ * w⁻¹ * g * (w * v) = v⁻¹ * (w⁻¹ * g * w) * v by group, cw]
      show x⁻¹ * g * x ∈ ChartNeighbourhood h (C * s)
      rw [this]; exact hch2 v hv g l hl hg
end SimpleTraceFormula.ConjugationCharts
end
end
section
open scoped Topology
open Filter Set MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.ConjugationCharts
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] {L A : Type} [NormedCommRing L] [NormedAlgebra K L]
  [FiniteDimensional K L] [IsUltrametricDist L] [NormedRing A] [NormedAlgebra K A] [IsUltrametricDist A]
  [FiniteDimensional K A] {j : L →ₐ[K] A} {y : L} {π : A →ₗ[K] L} {C : ℝ}
  [MeasurableSpace Aˣ] [LG Aˣ]
theorem h3 (qm : QuotientIntegralExistence) [ProperSpace K] (μ : Measure Aˣ) [IsTwoSidedHaarMeasure μ] (h : Alg j y π) (hn : Nrm j π C) (hu : IsUnit (j y))
    {s₀ : ℝ} (hs₀ : 0 < s₀) (huq : ∀ l l', ‖l - y‖ ≤ s₀ → ‖l' - y‖ ≤ s₀ → IsConj (j l) (j l') → l = l') :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ Cs : Set Aˣ, MeasurableSet Cs → (∀ x g, x⁻¹ * g * x ∈ Cs ↔ g ∈ Cs) →
      ∀ f : Aˣ → ℂ, Measurable f → Integrable f μ →
      (∀ l, ‖l - y‖ ≤ s → ∀ g : Aˣ, g.val = j l → g ∈ Cs → ∀ ν : Measure (Subgroup.centralizer {g}),
        ν.IsHaarMeasure → TwistedOrbitalIntegral₂ (Subgroup.centralizer {g}).subtype ν μ id g f = 0) →
      ∫ g in ConjugatesOfBall₂ j y s ∩ Cs, f g ∂μ = 0 := by
  classical
  have := FiniteDimensional.complete K A
  have := FiniteDimensional.proper K A
  have hj : Function.Injective j := fun a b e => by
    have := hn.nj h (a - b); rw [map_sub, e, sub_self, norm_zero] at this
    exact sub_eq_zero.1 (norm_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left hn.1.ne'))
  filter_upwards [h1 h hn hu hs₀ huq, chart h hn, eventually_centraliser_eq_range h hn, small (c := C) one_pos, small (c := 1) hs₀,
    small (c := 1) one_pos, self_mem_nhdsWithin] with s ⟨hK, hO, h1U, hS, hset⟩ ⟨⟨ψ, hψc, hψ⟩, hch2⟩ hce h2 h3 h4
    (hs : 0 < s) Cs hC cC f hm hf h0
  rw [one_mul] at h3 h4
  have hρ : 0 < C * s := mul_pos hn.1 hs
  have hce0 := hce y (by simpa using hs.le)
  set g₀ := hu.unit
  let T := Subgroup.centralizer {g₀}
  have mT (x : Aˣ) : x ∈ T ↔ j y * x.val = x.val * j y := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    constructor
    · intro e; exact (congrArg Units.val e).symm
    · intro e; exact Units.ext e.symm
  have jT (m : Lˣ) : UnitsEmbedding j m ∈ T := (mT _).2 (by
    show j y * j m.val = j m.val * j y; rw [← map_mul, ← map_mul, mul_comm])
  have Tj (x : Aˣ) (hx : x ∈ T) : ∃ m : Lˣ, UnitsEmbedding j m = x := by
    have c1 := hce0 _ ((mT x).1 hx)
    have c2 := hce0 (x⁻¹).val (by
      have := (mT x).1 hx
      calc j y * (x⁻¹).val = (x⁻¹).val * (x.val * j y) * (x⁻¹).val := by simp [mul_assoc]
        _ = _ := by rw [← this]; simp [mul_assoc])
    exact ⟨⟨π x.val, π (x⁻¹).val, hj (by rw [map_mul, c1, c2, Units.mul_inv, map_one]),
      hj (by rw [map_mul, c1, c2, Units.inv_mul, map_one])⟩, Units.ext c1⟩
  have hH (x : Aˣ) : x ∈ RingNormUnitBall (normRingNorm A) (C * s) ↔ ‖x.val - 1‖ ≤ C * s := mem_ringNormUnitBall umA hρ.le h2 x
  have VH (v) (hv : v ∈ TransversalBall π (C * s)) : v ∈ RingNormUnitBall (normRingNorm A) (C * s) := (hH v).2 hv.1
  have oH : IsOpen (RingNormUnitBall (normRingNorm A) (C * s) : Set Aˣ) := by
    have : (RingNormUnitBall (normRingNorm A) (C * s) : Set Aˣ) = Units.val ⁻¹' Metric.closedBall 1 (C * s) := by
      ext x; rw [SetLike.mem_coe, hH]; simp [dist_eq_norm]
    rw [this]; exact (IsUltrametricDist.isOpen_closedBall _ hρ.ne').preimage Units.continuous_val
  let Ω := {x : Aˣ | ∃ l' : Lˣ, (UnitsEmbedding j l')⁻¹ * x ∈ RingNormUnitBall (normRingNorm A) (C * s)}
  have hΩ : IsOpen Ω := by
    have : Ω = ⋃ l' : Lˣ, (fun x => (UnitsEmbedding j l')⁻¹ * x) ⁻¹' (RingNormUnitBall (normRingNorm A) (C * s) : Set Aˣ) := by
      ext; simp [Ω]
    rw [this]; exact isOpen_iUnion fun l' => oH.preimage (by fun_prop)
  have eΩ (x) : x ∈ Ω ↔ ∃ t ∈ T, ∃ v ∈ TransversalBall π (C * s), x = t * v := by
    constructor
    · rintro ⟨l', hl'⟩
      obtain ⟨l₂, -, hv⟩ := dec h hn hs.le h4 h2 _ hl'
      exact ⟨UnitsEmbedding j (l' * l₂), jT _, _, hv, by simp [mul_assoc]⟩
    · rintro ⟨t, ht, v, hv, rfl⟩
      obtain ⟨m, rfl⟩ := Tj t ht
      exact ⟨m, by simpa using VH v hv⟩
  have u1 (x : A) (hx : ‖x - 1‖ < 1) : IsUnit x := by
    convert (Units.oneSub (1 - x) (by rw [norm_sub_rev]; exact hx)).isUnit using 1; simp
  have cπ : Continuous π := π.continuous_of_finiteDimensional
  have cj : Continuous j := j.toLinearMap.continuous_of_finiteDimensional
  have hV : IsCompact (TransversalBall π (C * s)) := by
    have eV : Units.val '' TransversalBall π (C * s) = {x : A | ‖x - 1‖ ≤ C * s ∧ π x = 1} := by
      ext x; constructor
      · rintro ⟨g, hg, rfl⟩; exact hg
      · intro hx; exact ⟨(u1 x (by linarith [hx.1])).unit, hx, rfl⟩
    refine Units.isOpenEmbedding_val.isEmbedding.isCompact_iff.2 (eV ▸ ?_)
    exact (isCompact_closedBall (1 : A) (C * s)).of_isClosed_subset
      (show IsClosed ({x : A | ‖x - 1‖ ≤ C * s} ∩ {x | π x = 1}) from
        (isClosed_le (continuous_id.sub continuous_const).norm continuous_const).inter (isClosed_eq cπ continuous_const))
      fun x hx => by rw [Metric.mem_closedBall, dist_eq_norm]; exact hx.1
  have tv (t : T) (v) (hv : v ∈ TransversalBall π (C * s)) : j (π (t.val * v).val) = t.val.val := by
    have c1 := hce0 _ ((mT _).1 t.2)
    rw [Units.val_mul, ← c1, h.lin, hv.2, mul_one]
  let τ : Aˣ → T := fun x => if hx : IsUnit (j (π x.val)) then ⟨hx.unit, (mT _).2 (by
    rw [IsUnit.unit_spec, ← map_mul, ← map_mul, mul_comm])⟩ else 1
  have eτ (t : T) (v) (hv : v ∈ TransversalBall π (C * s)) : τ (t.val * v) = t := by
    have hx : IsUnit (j (π (t.val * v).val)) := by rw [tv t v hv]; exact t.val.isUnit
    simp only [τ, dif_pos hx]
    exact Subtype.ext (Units.ext (by rw [IsUnit.unit_spec, tv t v hv]))
  have hτ : ContinuousOn τ Ω := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff, Units.isOpenEmbedding_val.isInducing.continuousOn_iff]
    refine (((cj.comp cπ).comp Units.continuous_val).continuousOn).congr fun x hx => ?_
    obtain ⟨t, ht, v, hv, rfl⟩ := (eΩ x).1 hx
    have := eτ ⟨t, ht⟩ v hv
    simp only [Function.comp_apply]
    rw [this, tv ⟨t, ht⟩ v hv]
  let Y := {g : Aˣ | ∃ l, ‖l - y‖ ≤ s ∧ g.val = j l}
  have hY : Y ⊆ T := fun g ⟨l, _, e⟩ => (mT g).2 (by rw [e, ← map_mul, ← map_mul, mul_comm])
  have cz (g : Aˣ) (l) (hl : ‖l - y‖ ≤ s) (e : g.val = j l) : Subgroup.centralizer {g} = T := by
    ext a
    rw [Subgroup.mem_centralizer_singleton_iff, mT]
    constructor
    · intro ha
      have c1 := hce l hl a.val (by rw [← e]; exact (congrArg Units.val ha).symm)
      rw [← c1, ← map_mul, ← map_mul, mul_comm]
    · intro ha
      have c1 := hce0 a.val ha
      refine Units.ext ?_
      rw [Units.val_mul, Units.val_mul, e, ← c1, ← map_mul, ← map_mul, mul_comm]
  have hT : IsClosed (T : Set Aˣ) := by
    have : (T : Set Aˣ) = {x : Aˣ | j y * x.val = x.val * j y} := by ext x; exact mT x
    rw [this]; exact isClosed_eq (by fun_prop) (by fun_prop)
  have hcT (a) (ha : a ∈ T) (b) (hb : b ∈ T) : a * b = b * a := by
    obtain ⟨m, rfl⟩ := Tj a ha; obtain ⟨m', rfl⟩ := Tj b hb
    rw [← map_mul, ← map_mul, mul_comm]
  have e2 (g) (hg : g ∈ Y) (x) (hx : x⁻¹ * g * x ∈ ChartNeighbourhood h (C * s)) : x * (ψ (x⁻¹ * g * x))⁻¹ ∈ T := by
    obtain ⟨l, hl, hgl⟩ := hg
    obtain ⟨hv, l'', hl'', e⟩ := hψ _ hx
    set v := ψ (x⁻¹ * g * x)
    set z := x * v⁻¹
    have ez : (z⁻¹ * g * z).val = j l'' := by simpa [z, mul_assoc] using e
    have q : l'' = l := huq l'' l (hl''.trans h3.le) (hl.trans h3.le) ⟨z, by
      show z.val * j l'' = j l * z.val
      rw [← ez, ← hgl]; simp [mul_assoc]⟩
    subst q
    have cz' : z⁻¹ * g * z = g := Units.ext (by rw [ez, hgl])
    rw [← cz g l'' hl'' hgl, Subgroup.mem_centralizer_singleton_iff]
    conv_lhs => rw [← cz']
    group
  have := van (μ := μ) qm T hT hcT hV hΩ eΩ ⟨by simpa using hρ.le, by simp [h.one]⟩ τ hτ eτ hO ψ hψc Y hY
    (fun g hg => ⟨(hψ g hg).1, (hψ g hg).2⟩) e2 (fun g ⟨l, hl, e⟩ v hv => hch2 v hv g l hl e) hC cC hm hf
    (fun g ⟨l, hl, e⟩ hgC => by
      have key : ∀ T' : Subgroup Aˣ, Subgroup.centralizer {g} = T' → ∀ ν : Measure T', ν.IsHaarMeasure →
          TwistedOrbitalIntegral₂ T'.subtype ν μ id g f = 0 := by
        intro T' e'; subst e'; exact h0 l hl g e hgC
      exact key T (cz g l hl e))
  rw [hS]; exact this
end SimpleTraceFormula.ConjugationCharts
end
end
section
open scoped Topology ENNReal
open Filter Set MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.ConjugationCharts
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [ProperSpace K] [IsUltrametricDist K]
  {L A : Type} [NormedCommRing L] [NormedAlgebra K L]
  [FiniteDimensional K L] [IsUltrametricDist L] [NormedRing A] [NormedAlgebra K A] [IsUltrametricDist A]
  [FiniteDimensional K A] {j : L →ₐ[K] A} {y : L} {π : A →ₗ[K] L} {C : ℝ}
def normRingNormCosetCount (j : L →ₐ[K] A) (W : Set Aˣ) (s : ℝ) : ℝ≥0∞ := ∑' _ : {q : Lˣ ⧸ RingNormUnitBall (normRingNorm L) s // UnitsEmbedding j q.out ∈ W}, 1
variable [MeasurableSpace A] [BorelSpace A] [MeasurableSpace Aˣ] [LG Aˣ]
theorem n1 : ∃ ε > 0, ∀ x : A, ‖x - 1‖ ≤ ε → ‖Algebra.norm K x‖ = 1 := by
  obtain ⟨ε, hε, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((cN (K := K) (A := A)).continuousAt (x := 1)
    |>.preimage_mem_nhds (Metric.ball_mem_nhds (Algebra.norm K (1 : A)) one_pos))
  refine ⟨ε, hε, fun x hx => ?_⟩
  have h1 := hb (show x ∈ Metric.closedBall 1 ε by rwa [Metric.mem_closedBall, dist_eq_norm])
  simp only [mem_preimage, Metric.mem_ball, map_one, dist_eq_norm] at h1
  rw [← sub_add_cancel (Algebra.norm K x) 1, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm] <;> simp <;> linarith
theorem h2 (μ : Measure Aˣ) [IsTwoSidedHaarMeasure μ] (m0 : Measure A) [m0.IsAddHaarMeasure]
    (hc : ∀ T : A ≃ₗ[K] A, m0.map T = ENNReal.ofReal ‖LinearMap.det (T : A →ₗ[K] A)‖⁻¹ • m0)
    (h : Alg j y π) (hn : Nrm j π C) (hu : IsUnit (j y)) {s₀ : ℝ} (hs₀ : 0 < s₀)
    (huq : ∀ l l', ‖l - y‖ ≤ s₀ → ‖l' - y‖ ≤ s₀ → IsConj (j l) (j l') → l = l') {z : Aˣ} {W : Set Aˣ} (hW : IsMeasurableZpowersDomain z W)
    (hWH : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ x, ∀ g ∈ RingNormUnitBall (normRingNorm A) (C * s), x * g ∈ W ↔ x ∈ W)
    (V : Set Aˣ) (hV : V ∈ 𝓝 hu.unit) : ∀ᶠ s in 𝓝[>] (0 : ℝ), Chart μ W (ConjugatesOfBall₂ j y s)
      (normRingNormCosetCount j W s * ENNReal.ofReal (‖Algebra.norm K (j y)‖ * ‖LinearMap.det (TT j y π)‖⁻¹)) V := by
  classical
  have := FiniteDimensional.complete K A
  have := FiniteDimensional.complete K L
  have := FiniteDimensional.proper K A
  haveI := unitsMeasure_isHaarMeasure (K := K) m0 hc
  have hμ : μ = Measure.haarScalarFactor μ (mu0 K m0) • mu0 K m0 := Measure.isMulLeftInvariant_eq_smul μ _
  set c := Measure.haarScalarFactor μ (mu0 K m0)
  let S := h.ChartTangentEquiv.symm.toLinearMap.toContinuousLinearMap
  let Tc := h.ChartTangentEquiv.toLinearMap.toContinuousLinearMap
  have TS (w : A) : Tc (S w) = w := h.ChartTangentEquiv.apply_symm_apply w
  obtain ⟨ε, hε, hN⟩ := n1 (K := K) (A := A)
  obtain ⟨t, ht, htV⟩ : ∃ t ∈ 𝓝 (j y), Units.val ⁻¹' t ⊆ V := by
    rw [Units.isOpenEmbedding_val.isInducing.nhds_eq_comap] at hV; exact hV
  obtain ⟨δ, hδ, hδt⟩ := Metric.mem_nhds_iff.1 ht
  set a := (hu.unit⁻¹ : Aˣ).val
  have ha : a * j y = 1 := by simp [a]
  filter_upwards [h1 h hn hu hs₀ huq, hWH, small (c := ‖Tc‖ * C) hδ, small (c := ‖a‖ * (‖Tc‖ * C)) hε,
    small (c := C) hε, small (c := C) one_pos, small (c := 1) one_pos, self_mem_nhdsWithin,
    small (c := ‖a‖ * (‖Tc‖ * C)) one_pos]
    with s ⟨hK, hO, h1U, hS, hset⟩ hWs hs1 hs2 hs3 hs4 hs5 (hs : 0 < s) hs6
  rw [one_mul] at hs5
  have hρ : 0 < C * s := mul_pos hn.1 hs
  have bnd (x : A) (hx : ‖S (x - j y)‖ ≤ C * s) : ‖x - j y‖ ≤ ‖Tc‖ * (C * s) := by
    rw [← TS (x - j y)]; exact (Tc.le_opNorm _).trans (by gcongr)
  refine ⟨ChartNeighbourhood h (C * s), hK, hO, fun g hg => htV (hδt (mem_ball_iff_norm.2 ((bnd _ hg).trans_lt
    (by rw [← mul_assoc]; exact hs1)))), ⟨_, h1U⟩, hS, fun g hg => ?_⟩
  obtain ⟨l, hl, c', hc'⟩ := hg
  have egl : (c' * g * c'⁻¹).val = j l := by
    rw [Units.val_mul, Units.val_mul, hc'.eq, mul_assoc, Units.mul_inv, mul_one]
  have hH (x : Aˣ) : x ∈ RingNormUnitBall (normRingNorm A) (C * s) ↔ ‖x.val - 1‖ ≤ C * s := mem_ringNormUnitBall umA hρ.le hs4 x
  have oH : IsOpen (RingNormUnitBall (normRingNorm A) (C * s) : Set Aˣ) := by
    have : (RingNormUnitBall (normRingNorm A) (C * s) : Set Aˣ) = Units.val ⁻¹' Metric.closedBall 1 (C * s) := by
      ext x; rw [SetLike.mem_coe, hH]; simp [dist_eq_norm]
    rw [this]; exact (IsUltrametricDist.isOpen_closedBall _ hρ.ne').preimage Units.continuous_val
  have hJ (m : Lˣ) : UnitsEmbedding j m ∈ RingNormUnitBall (normRingNorm A) (C * s) ↔ m ∈ RingNormUnitBall (normRingNorm L) s := by
    rw [hH, mem_ringNormUnitBall umL hs.le hs5]
    show ‖j m.val - 1‖ ≤ C * s ↔ ‖m.val - 1‖ ≤ s
    rw [← map_one j, ← map_sub, hn.nj h]; exact mul_le_mul_iff_of_pos_left hn.1
  rw [← hW.conj μ hO.measurableSet g c', hset l hl _ egl,
    cnt μ (UnitsEmbedding j) (RingNormUnitBall (normRingNorm L) s) (RingNormUnitBall (normRingNorm A) (C * s)) oH hJ W hWs]
  rw [show normRingNormCosetCount j W s = ∑' _ : {q : Lˣ ⧸ RingNormUnitBall (normRingNorm L) s // UnitsEmbedding j q.out ∈ W}, (1 : ℝ≥0∞) from rfl, mul_assoc]
  congr 1
  have ax (x : A) (hx : ‖S (x - j y)‖ ≤ C * s) : ‖a * x - 1‖ ≤ ‖a‖ * (‖Tc‖ * (C * s)) := by
    rw [show a * x - 1 = a * (x - j y) by rw [mul_sub, ha]]
    exact (norm_mul_le _ _).trans (by gcongr; exact bnd x hx)
  have u1 (x : A) (hx : ‖x - 1‖ < 1) : IsUnit x := by
    convert (Units.oneSub (1 - x) (by rw [norm_sub_rev]; exact hx)).isUnit using 1; simp
  have eH : Units.val '' (RingNormUnitBall (normRingNorm A) (C * s) : Set Aˣ) = Metric.closedBall 1 (C * s) := by
    ext x; constructor
    · rintro ⟨g, hg, rfl⟩; rw [Metric.mem_closedBall, dist_eq_norm]; exact (hH g).1 hg
    · intro hx; rw [Metric.mem_closedBall, dist_eq_norm] at hx
      exact ⟨(u1 x (by linarith)).unit, (hH _).2 hx, rfl⟩
  have eU : Units.val '' ChartNeighbourhood h (C * s) = {x | ‖S (x - j y)‖ ≤ C * s} := by
    ext x; constructor
    · rintro ⟨g, hg, rfl⟩; exact hg
    · intro hx
      have : IsUnit x := by
        have e : x = j y * (a * x) := by rw [← mul_assoc, show j y * a = 1 by simp [a], one_mul]
        rw [e]; exact hu.mul (u1 _ ((ax x hx).trans_lt (by rw [show ‖a‖ * (‖Tc‖ * (C * s)) = ‖a‖ * (‖Tc‖ * C) * s by ring]; exact hs6)))
      exact ⟨this.unit, hx, rfl⟩
  have nU (x) (hx : x ∈ {x | ‖S (x - j y)‖ ≤ C * s}) : ‖Algebra.norm K x‖ = ‖Algebra.norm K (j y)‖ := by
    have e : x = j y * (a * x) := by rw [← mul_assoc, show j y * a = 1 by simp [a], one_mul]
    rw [e, map_mul, norm_mul, hN _ ((ax x hx).trans (by rw [show ‖a‖ * (‖Tc‖ * (C * s)) = ‖a‖ * (‖Tc‖ * C) * s by ring]; exact hs2.le)), mul_one]
  have mE : MeasurableSet {x : A | ‖S (x - j y)‖ ≤ C * s} :=
    measurableSet_le (by fun_prop) measurable_const
  have m1 : m0 {x : A | ‖S (x - j y)‖ ≤ C * s} =
      ENNReal.ofReal ‖LinearMap.det (TT j y π)‖ * m0 (Metric.closedBall 0 (C * s)) := by
    have e1 : {x : A | ‖S (x - j y)‖ ≤ C * s} = (· + -j y) ⁻¹' ((h.ChartTangentEquiv.symm : A → A) ⁻¹' Metric.closedBall 0 (C * s)) := by
      ext x; simp [S, sub_eq_add_neg]
    rw [e1, measure_preimage_add_right, ← Measure.map_apply (show Measurable (h.ChartTangentEquiv.symm : A → A) from
      h.ChartTangentEquiv.symm.toLinearMap.continuous_of_finiteDimensional.measurable)
      Metric.isClosed_closedBall.measurableSet, hc h.ChartTangentEquiv.symm, Measure.smul_apply, smul_eq_mul, LinearEquiv.det_coe_symm,
      norm_inv, inv_inv]; rfl
  have m2 : m0 (Metric.closedBall 1 (C * s)) = m0 (Metric.closedBall 0 (C * s)) := by
    rw [show Metric.closedBall (1 : A) (C * s) = (· + -1) ⁻¹' Metric.closedBall 0 (C * s) by
      ext x; simp [dist_eq_norm, sub_eq_add_neg], measure_preimage_add_right]
  have d0 : 0 < ‖LinearMap.det (TT j y π)‖ := norm_pos_iff.2 (LinearEquiv.isUnit_det' h.ChartTangentEquiv).ne_zero
  have N0 : 0 < ‖Algebra.norm K (j y)‖ := norm_pos_iff.2 (hu.map _).ne_zero
  rw [hμ, Measure.smul_apply, Measure.smul_apply, unitsMeasure_apply, unitsMeasure_apply, eH, eU,
    lN_eq_of_norm_const m0 Metric.isClosed_closedBall.measurableSet (q := 1) fun x hx => hN x (by
      rw [Metric.mem_closedBall, dist_eq_norm] at hx; linarith), lN_eq_of_norm_const m0 mE nU, m1, m2, inv_one,
    ENNReal.ofReal_one, one_mul, ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul]
  have key : ENNReal.ofReal (‖Algebra.norm K (j y)‖ * ‖LinearMap.det (TT j y π)‖⁻¹) *
      (ENNReal.ofReal ‖Algebra.norm K (j y)‖⁻¹ * ENNReal.ofReal ‖LinearMap.det (TT j y π)‖) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    rw [show ‖Algebra.norm K (j y)‖ * ‖LinearMap.det (TT j y π)‖⁻¹ *
      (‖Algebra.norm K (j y)‖⁻¹ * ‖LinearMap.det (TT j y π)‖) = 1 by field_simp, ENNReal.ofReal_one]
  calc _ = (ENNReal.ofReal (‖Algebra.norm K (j y)‖ * ‖LinearMap.det (TT j y π)‖⁻¹) *
      (ENNReal.ofReal ‖Algebra.norm K (j y)‖⁻¹ * ENNReal.ofReal ‖LinearMap.det (TT j y π)‖)) *
      ((c : ℝ≥0∞) * m0 (Metric.closedBall 0 (C * s))) := by rw [key, one_mul]
    _ = _ := by ring
end SimpleTraceFormula.ConjugationCharts
end
end
section
open scoped Topology ENNReal
open Filter Set MeasureTheory Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.ConjugationCharts
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [ProperSpace K] [IsUltrametricDist K] [CharZero K]
  {L A : Type} [NormedCommRing L] [NormedAlgebra K L]
  [FiniteDimensional K L] [IsUltrametricDist L] [NormedRing A] [NormedAlgebra K A] [IsUltrametricDist A]
  [FiniteDimensional K A] {j : L →ₐ[K] A} {y : L} {π : A →ₗ[K] L} {C : ℝ}
  [MeasurableSpace A] [BorelSpace A] [MeasurableSpace Aˣ] [LG Aˣ]
theorem conj_poly {a b : A} (hab : IsConj a b) (p : K[X]) (h : aeval a p = 0) : aeval b p = 0 := by
  obtain ⟨c, hc⟩ := hab
  have e : b = (c⁻¹)⁻¹.val * a * (c⁻¹).val := by
    rw [inv_inv, hc.eq, mul_assoc, Units.mul_inv, mul_one]
  rw [e, ← conj_aeval, h]; simp
theorem sideN (qm : QuotientIntegralExistence) (μ : Measure Aˣ) [IsTwoSidedHaarMeasure μ] (m0 : Measure A) [m0.IsAddHaarMeasure]
    (hc : ∀ T : A ≃ₗ[K] A, m0.map T = ENNReal.ofReal ‖LinearMap.det (T : A →ₗ[K] A)‖⁻¹ • m0)
    (h : Alg j y π) (hr : ∀ x l, π (x * j l) = π x * l) (hn : Nrm j π C) (hu : IsUnit (j y))
    (hχ : (Algebra.lmul K L y).charpoly.Separable) {z : Aˣ} {W : Set Aˣ} (hW : IsMeasurableZpowersDomain z W) (P : ℝ → Prop)
    (hWP : ∀ x, x ∈ W ↔ P ‖Algebra.norm K x.val‖) :
    ∃ s₀ > 0, (∀ l l', ‖l - y‖ ≤ s₀ → ‖l' - y‖ ≤ s₀ → IsConj (j l) (j l') → l = l') ∧
      ∀ l₁, ‖l₁ - y‖ < s₀ → ∃ hu₁ : IsUnit (j l₁), Alg j l₁ π ∧
      (∀ V ∈ 𝓝 hu₁.unit, ∀ᶠ s in 𝓝[>] (0 : ℝ), Chart μ W (ConjugatesOfBall₂ j l₁ s)
        (normRingNormCosetCount j W s * ENNReal.ofReal (‖Algebra.norm K (j l₁)‖ * ‖LinearMap.det (TT j l₁ π)‖⁻¹)) V) ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ Cs : Set Aˣ, MeasurableSet Cs → (∀ x g, x⁻¹ * g * x ∈ Cs ↔ g ∈ Cs) →
        ∀ f : Aˣ → ℂ, Measurable f → Integrable f μ →
        (∀ l, ‖l - l₁‖ ≤ s → ∀ g : Aˣ, g.val = j l → g ∈ Cs → ∀ ν : Measure (Subgroup.centralizer {g}),
          ν.IsHaarMeasure → TwistedOrbitalIntegral₂ (Subgroup.centralizer {g}).subtype ν μ id g f = 0) →
        ∫ g in ConjugatesOfBall₂ j l₁ s ∩ Cs, f g ∂μ = 0 := by
  have := FiniteDimensional.complete K A
  have hj : Function.Injective j := fun a b e => by
    have := hn.nj h (a - b); rw [map_sub, e, sub_self, norm_zero] at this
    exact sub_eq_zero.1 (norm_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left hn.1.ne'))
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 Units.isOpen _ hu
  obtain ⟨s₀, ⟨⟨hcs, hus⟩, hes⟩, hs₀⟩ := (((eventually_centraliser_eq_range h hn).and (uniq hχ)).and (small (c := C) hε)).and
    self_mem_nhdsWithin |>.exists
  have hs₀' : (0 : ℝ) < s₀ := hs₀
  have huq (l l') (hl : ‖l - y‖ ≤ s₀) (hl' : ‖l' - y‖ ≤ s₀) (hc : IsConj (j l) (j l')) : l = l' :=
    hus l l' hl hl' fun p hp => hj (by
      rw [map_zero, ← aeval_algHom_apply]
      exact conj_poly hc p (by rw [aeval_algHom_apply, hp, map_zero]))
  obtain ⟨ε', hε', hN⟩ := n1 (K := K) (A := A)
  have hWH : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ x, ∀ g ∈ RingNormUnitBall (normRingNorm A) (C * s), x * g ∈ W ↔ x ∈ W := by
    filter_upwards [small (c := C) hε', small (c := C) one_pos, self_mem_nhdsWithin] with s h1 h2 (hs : 0 < s) x g hg
    rw [mem_ringNormUnitBall umA (mul_pos hn.1 hs).le h2] at hg
    rw [hWP, hWP, Units.val_mul, map_mul, norm_mul, hN _ (hg.trans h1.le), mul_one]
  refine ⟨s₀, hs₀', huq, fun l₁ hl₁ => ?_⟩
  have hu₁ : IsUnit (j l₁) := hb (by
    rw [mem_ball_iff_norm, ← map_sub, hn.nj h]
    calc C * ‖l₁ - y‖ < C * s₀ := mul_lt_mul_of_pos_left hl₁ hn.1
      _ < ε := hes)
  have h₁ : Alg j l₁ π := h.shift hr l₁ (hcs l₁ hl₁.le)
  set s₁ := s₀ - ‖l₁ - y‖
  have hs₁ : 0 < s₁ := by simp only [s₁]; linarith
  have tri (l) (hl : ‖l - l₁‖ ≤ s₁) : ‖l - y‖ ≤ s₀ := by
    calc ‖l - y‖ = ‖(l - l₁) + (l₁ - y)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖l - l₁‖ + ‖l₁ - y‖ := norm_add_le _ _
      _ ≤ s₀ := by simp only [s₁] at hl; linarith
  have huq₁ (l l') (hl : ‖l - l₁‖ ≤ s₁) (hl' : ‖l' - l₁‖ ≤ s₁) (hc : IsConj (j l) (j l')) : l = l' :=
    huq l l' (tri l hl) (tri l' hl') hc
  exact ⟨hu₁, h₁, fun V hV => h2 μ m0 hc h₁ hn hu₁ hs₁ huq₁ hW hWH V hV, h3 qm μ h₁ hn hu₁ hs₁ huq₁⟩
end SimpleTraceFormula.ConjugationCharts
end
end
section
open scoped Topology ENNReal
open Filter Set MeasureTheory Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.ConjugationCharts
theorem mod_top {K A : Type} [NontriviallyNormedField K] [CompleteSpace K] [NormedRing A] [NormedAlgebra K A]
    [FiniteDimensional K A] : moduleTopology K A = (inferInstance : TopologicalSpace A) := by
  have h2 := isModuleTopologyOfFiniteDimensional (𝕜 := K) (E := A)
  exact (eq_moduleTopology K A).symm
theorem norm_elim {m N : ℕ} {K : Type} [NormedField K] (a : Fin m → K) (b : Fin N → K) :
    ‖(Sum.elim a b : Fin m ⊕ Fin N → K)‖ = max ‖a‖ ‖b‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_) (max_le ?_ ?_)
  · cases i with
    | inl i => exact (norm_le_pi_norm a i).trans (le_max_left _ _)
    | inr i => exact (norm_le_pi_norm b i).trans (le_max_right _ _)
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
      simpa using norm_le_pi_norm (Sum.elim a b : Fin m ⊕ Fin N → K) (Sum.inl i)
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
      simpa using norm_le_pi_norm (Sum.elim a b : Fin m ⊕ Fin N → K) (Sum.inr i)
variable {A : Type} [Ring A] {L : Type} [CommRing L]
def ConjugatesOfBall {K : Type} [CommRing K] [Algebra K L] [Algebra K A] (j : L →ₐ[K] A) (rL : RingNorm L) (l₁ : L) (s : ℝ) :
    Set Aˣ := {g | ∃ l, rL (l - l₁) ≤ s ∧ IsConj g.val (j l)}
def ringNormCosetCount {K : Type} [CommRing K] [Algebra K L] [Algebra K A] (j : L →ₐ[K] A) (rL : RingNorm L) (W : Set Aˣ) (s : ℝ) :
    ℝ≥0∞ := ∑' _ : {Q : Lˣ ⧸ RingNormUnitBall rL s // Units.map j.toMonoidHom Q.out ∈ W}, 1
end SimpleTraceFormula.ConjugationCharts
namespace SimpleTraceFormula.ConjugationCharts
def AddHaarDetScaling (K : Type) [NontriviallyNormedField K] : Prop := ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace K V]
  [FiniteDimensional K V] [MeasurableSpace V] [BorelSpace V] (m0 : Measure V) [m0.IsAddHaarMeasure] (T : V ≃ₗ[K] V),
  m0.map T = ENNReal.ofReal ‖LinearMap.det (T : V →ₗ[K] V)‖⁻¹ • m0
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [ProperSpace K] [IsUltrametricDist K] [CharZero K]
  [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
theorem side (qm : QuotientIntegralExistence) (cov : AddHaarDetScaling K) {A : Type} [Ring A] [Algebra K A] [FiniteDimensional K A] [τ : TopologicalSpace A]
    [IsModuleTopology K A] [MeasurableSpace Aˣ] [LG Aˣ] (μ : Measure Aˣ) [IsTwoSidedHaarMeasure μ] {L : Type} [CommRing L] [Algebra K L]
    [FiniteDimensional K L] (rL : RingNorm L) (hUM : IsUltrametricRingNorm rL) {CL : ℝ} (hCL : 0 < CL) {m : ℕ} (fL : L →ₗ[K] (Fin m → K))
    (hrL : ∀ l, rL l = CL * ‖fL l‖) (j : L →ₐ[K] A) (y : L) (π : A →ₗ[K] L) (h : Alg j y π)
    (hr : ∀ x l, π (x * j l) = π x * l) (hu : IsUnit (j y)) (hχ : (Algebra.lmul K L y).charpoly.Separable)
    {z : Aˣ} {W : Set Aˣ} (hW : IsMeasurableZpowersDomain z W) (P : ℝ → Prop) (hWP : ∀ x, x ∈ W ↔ P ‖Algebra.norm K x.val‖) :
    ∃ s₀ > 0, (∀ l l', rL (l - y) ≤ s₀ → rL (l' - y) ≤ s₀ → IsConj (j l) (j l') → l = l') ∧
      ∀ l₁, rL (l₁ - y) < s₀ → ∃ hu₁ : IsUnit (j l₁), Alg j l₁ π ∧
      (∀ V ∈ 𝓝 hu₁.unit, ∀ᶠ s in 𝓝[>] (0 : ℝ), Chart μ W (ConjugatesOfBall j rL l₁ s)
        (ringNormCosetCount j rL W s * ENNReal.ofReal (‖Algebra.norm K (j l₁)‖ * ‖LinearMap.det (TT j l₁ π)‖⁻¹)) V) ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ Cs : Set Aˣ, MeasurableSet Cs → (∀ x g, x⁻¹ * g * x ∈ Cs ↔ g ∈ Cs) →
        ∀ f : Aˣ → ℂ, Measurable f → Integrable f μ →
        (∀ l, rL (l - l₁) ≤ s → ∀ g : Aˣ, g.val = j l → g ∈ Cs → ∀ ν : Measure (Subgroup.centralizer {g}),
          ν.IsHaarMeasure → TwistedOrbitalIntegral₂ (Subgroup.centralizer {g}).subtype ν μ id g f = 0) →
        ∫ g in ConjugatesOfBall j rL l₁ s ∩ Cs, f g ∂μ = 0 := by
  classical
  have hfL : Function.Injective fL := fun a b e => by
    have : rL (a - b) = 0 := by rw [hrL, map_sub, e, sub_self, norm_zero, mul_zero]
    exact sub_eq_zero.1 (RingNorm.eq_zero_of_map_eq_zero' rL _ this)
  have e1 : τ = moduleTopology K A := eq_moduleTopology K A
  let e := (Module.finBasis K A).equivFun
  let fA : A →ₗ[K] (Fin m ⊕ Fin (Module.finrank K A) → K) :=
    { toFun := fun x => Sum.elim (fL (π x)) (e (x - j (π x)))
      map_add' := fun x y => by ext i; cases i <;> simp [add_sub_add_comm]
      map_smul' := fun c x => by ext i; cases i <;> simp [smul_sub, mul_sub] }
  have efA (x : A) : fA x = Sum.elim (fL (π x)) (e (x - j (π x))) := rfl
  have hfA : Function.Injective fA := (injective_iff_map_eq_zero _).2 fun x hx => by
    have h1 : fL (π x) = 0 := funext fun i => congrFun hx (Sum.inl i)
    have h2 : e (x - j (π x)) = 0 := funext fun i => congrFun hx (Sum.inr i)
    rw [← map_zero fL] at h1
    rw [hfL h1, map_zero, sub_zero] at h2
    exact e.map_eq_zero_iff.1 h2
  obtain ⟨rA, CA, hCA, hUA, hrA⟩ := ex_rn fA hfA
  letI nL : NormedCommRing L := { rL.toNormedRing with mul_comm := mul_comm }
  have sL (c : K) (l : L) : rL (c • l) ≤ ‖c‖ * rL l := by
    rw [hrL, hrL, map_smul, norm_smul]; exact le_of_eq (by ring)
  letI : NormedAlgebra K L := { (inferInstance : Algebra K L) with norm_smul_le := sL }
  letI : IsUltrametricDist L := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm hUM
  letI nA : NormedRing A := rA.toNormedRing
  have sA (c : K) (x : A) : rA (c • x) ≤ ‖c‖ * rA x := by
    rw [hrA, hrA, map_smul, norm_smul]; exact le_of_eq (by ring)
  letI : NormedAlgebra K A := { (inferInstance : Algebra K A) with norm_smul_le := sA }
  letI : IsUltrametricDist A := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm hUA
  have e2 : moduleTopology K A = _ := mod_top (K := K) (A := A)
  have hτ := e1.trans e2
  subst hτ
  letI : MeasurableSpace A := borel A
  haveI : BorelSpace A := ⟨rfl⟩
  have hn : Nrm j π (CA / CL) := ⟨div_pos hCA hCL, fun x => by
    show rA x = max (CA / CL * rL (π x)) (rA (x - j (π x)))
    have p0 : π (x - j (π x)) = 0 := by rw [map_sub, h.pj, sub_self]
    rw [hrA, hrA, hrL, efA, efA, norm_elim, norm_elim, p0, map_zero, map_zero, sub_zero, norm_zero,
      max_eq_right (norm_nonneg _), ← mul_assoc, div_mul_cancel₀ _ hCL.ne', mul_max_of_nonneg _ _ hCA.le]⟩
  haveI := FiniteDimensional.proper K A
  obtain ⟨s₀, hs₀, huq, hall⟩ := sideN qm μ Measure.addHaar (cov A _) h hr hn hu hχ hW P hWP
  refine ⟨s₀, hs₀, huq, fun l₁ hl₁ => ?_⟩
  obtain ⟨hu₁, h₁, hch, hv⟩ := hall l₁ hl₁
  have eHL : normRingNorm L = rL := RingNorm.ext fun _ => rfl
  refine ⟨hu₁, h₁, fun V hV => (hch V hV).mono fun s hs => ?_, hv⟩
  have : normRingNormCosetCount j W s = ringNormCosetCount j rL W s := by simp only [normRingNormCosetCount, ringNormCosetCount, eHL]; rfl
  rw [← this]; exact hs
theorem measure_preimage_eq_zero_of_finite_lines (cov : AddHaarDetScaling K) {A : Type} [Ring A] [Algebra K A] [FiniteDimensional K A] [τ : TopologicalSpace A]
    [IsModuleTopology K A] [MeasurableSpace Aˣ] [LG Aˣ] (μ : Measure Aˣ) [IsTwoSidedHaarMeasure μ] (E : Set A)
    (hE : MeasurableSet[borel A] E) (v : A) (hv : ∀ x, {t : K | x + t • v ∈ E}.Finite) :
    μ (Units.val ⁻¹' E) = 0 := by
  classical
  have e1 : τ = moduleTopology K A := eq_moduleTopology K A
  let e := (Module.finBasis K A).equivFun
  obtain ⟨rA, CA, hCA, hUA, hrA⟩ := ex_rn (K := K) e.toLinearMap e.injective
  letI nA : NormedRing A := rA.toNormedRing
  have sA (c : K) (x : A) : rA (c • x) ≤ ‖c‖ * rA x := by
    rw [hrA, hrA, map_smul, norm_smul]; exact le_of_eq (by ring)
  letI : NormedAlgebra K A := { (inferInstance : Algebra K A) with norm_smul_le := sA }
  letI : IsUltrametricDist A := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm hUA
  have e2 : moduleTopology K A = _ := mod_top (K := K) (A := A)
  have hτ := e1.trans e2
  subst hτ
  letI : MeasurableSpace A := borel A
  haveI : BorelSpace A := ⟨rfl⟩
  haveI := FiniteDimensional.proper K A
  let m0 : Measure A := Measure.addHaar
  have h0 : m0 E = 0 := null_line m0 hE v hv
  haveI := unitsMeasure_isHaarMeasure (K := K) m0 (cov A m0)
  rw [Measure.isMulLeftInvariant_eq_smul μ (mu0 K m0), Measure.smul_apply, unitsMeasure_apply,
    lN_eq_zero_of_null m0 (measure_mono_null (image_preimage_subset _ _) h0)]
  simp
end SimpleTraceFormula.ConjugationCharts
end
end
section
open scoped Topology ENNReal
open MeasureTheory Filter Polynomial
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
def LocalAddHaarDetScaling : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : Pl F), ConjugationCharts.AddHaarDetScaling (Fv F v)
def SeparableUnitElliptic : Prop := DivisionAlgebraUnitsProperties → ForAllLocalDivisionAlgebras fun F _ _ v n D _ _ _ _ _ => ∀ (u : Dˣ) (q : (Fv F v)[X]),
  DefiniteUnitaryGroup.IsPrd n (Fv F v) u.val q → q.Separable → IsEllipticRegularDivision v n u
def OrbitalIntegralLocallyConstant : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] (μ : Measure G) [IsTwoSidedHaarMeasure μ]
  (z : G) (W : Set G), ConjugationCharts.IsMeasurableZpowersDomain z W → ∀ f : G → ℂ, IsLocallyConstantCompactSupport₂ f →
  (IsCompact W → ∀ g₁, ∀ᶠ g in 𝓝 g₁, ∫ x in W, f (x⁻¹ * g * x) ∂μ = ∫ x in W, f (x⁻¹ * g₁ * x) ∂μ) ∧
  ∀ c g, ∫ x in W, f (x⁻¹ * (c * g * c⁻¹) * x) ∂μ = ∫ x in W, f (x⁻¹ * g * x) ∂μ
end SimpleTraceFormula
end
end
section
open scoped Topology ENNReal
open Matrix Polynomial
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
namespace MonicCharpolyExistence
theorem ex_charpoly {K : Type} [Field K] {n : ℕ} {q : K[X]} (hq : q.Monic) (hd : q.natDegree = n) :
    ∃ M : Matrix (Fin n) (Fin n) K, M.charpoly = q := by
  have hq0 := hq.ne_zero
  let pb := AdjoinRoot.powerBasis hq0
  have hdim : pb.dim = n := by rw [AdjoinRoot.powerBasis_dim, hd]
  refine ⟨reindex (finCongr hdim) (finCongr hdim) (Algebra.leftMulMatrix pb.basis pb.gen), ?_⟩
  rw [charpoly_reindex, charpoly_leftMulMatrix, AdjoinRoot.minpoly_powerBasis_gen, hq.leadingCoeff]
  simp
end MonicCharpolyExistence
theorem separableUnitElliptic_holds : SeparableUnitElliptic := by
  intro hD F _ _ v n D _ _ _ _ _ h0 hdiv descentField1 hrk u q hq hs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hM, -⟩ := hD F v n D h0 hdiv descentField1 hrk
  have hdeg : q.natDegree = n := by
    have h1 := congrArg natDegree hq.2
    rw [natDegree_pow, LinearMap.charpoly_natDegree, hrk, pow_two] at h1
    exact Nat.eq_of_mul_eq_mul_left h0 h1
  obtain ⟨M, hMq⟩ := MonicCharpolyExistence.ex_charpoly hq.1 hdeg
  have hdet : IsUnit (LinearMap.det (LinearMap.mulLeft (Fv F v) u.val)) := by
    refine IsUnit.of_mul_eq_one (LinearMap.det (LinearMap.mulLeft (Fv F v) (u⁻¹).val)) ?_
    rw [← LinearMap.det_comp, ← LinearMap.mulLeft_mul, u.mul_inv, LinearMap.mulLeft_one, LinearMap.det_id]
  have h00 : q.coeff 0 ≠ 0 := by
    intro h
    rw [LinearMap.det_eq_sign_charpoly_coeff, ← hq.2, coeff_zero_eq_eval_zero, eval_pow,
      ← coeff_zero_eq_eval_zero, h, zero_pow h0.ne', mul_zero] at hdet
    exact not_isUnit_zero hdet
  have hMd : M.det ≠ 0 := by
    rw [det_eq_sign_charpoly_coeff, hMq]
    exact mul_ne_zero (by simp) h00
  let g : AutomorphicComparison.GLv (Fin n) v := GeneralLinearGroup.mkOfDetNeZero M hMd
  have hg : g.val.charpoly = q := hMq
  exact ((hM g u).1 ⟨by rw [hg]; exact hs, by rw [hg]; exact hq⟩).1
end SimpleTraceFormula
end
end
section
open scoped Topology ENNReal
open MeasureTheory Filter Set
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
theorem orbitalIntegralLocallyConstant_holds : OrbitalIntegralLocallyConstant := by
  intro G _ _ _ _ μ _ z W hW f hf
  have hfc : Continuous f := hf.1.continuous
  refine ⟨fun hK g₁ => ?_, fun c g => ?_⟩
  · have hlc : ∀ y : G, ∀ᶠ p : G × G in 𝓝 (g₁, y), f (p.2⁻¹ * p.1 * p.2) = f (p.2⁻¹ * g₁ * p.2) := by
      intro y
      have c1 : IsLocallyConstant fun p : G × G => f (p.2⁻¹ * p.1 * p.2) :=
        hf.1.comp_continuous (by fun_prop)
      have c2 : IsLocallyConstant fun p : G × G => f (p.2⁻¹ * g₁ * p.2) :=
        hf.1.comp_continuous (by fun_prop)
      filter_upwards [(c1.eventually_eq (g₁, y)), (c2.eventually_eq (g₁, y))] with p h1 h2
      rw [h1, h2]
    have := hK.eventually_forall_of_forall_eventually (x₀ := g₁)
      (P := fun g x => f (x⁻¹ * g * x) = f (x⁻¹ * g₁ * x)) fun y _ => hlc y
    filter_upwards [this] with g hg
    exact setIntegral_congr_fun hW.1 hg
  · have : Countable (Subgroup.zpowers z) := (countable_range _).to_subtype
    let φ : G → ℂ := fun x => f (x⁻¹ * g * x)
    have hφ : ∀ (k : Subgroup.zpowers z) (x : G), φ (k • x) = φ x := by
      rintro ⟨_, k, rfl⟩ x
      show f ((z ^ k * x)⁻¹ * g * (z ^ k * x)) = f (x⁻¹ * g * x)
      rw [← mul_assoc, mul_inv_rev, mul_assoc x⁻¹, mul_assoc x⁻¹, mul_assoc _ g, ← hW.comm k g, inv_mul_cancel_left]
    have e1 : ∫ x in W, f (x⁻¹ * (c * g * c⁻¹) * x) ∂μ = ∫ x in (c * ·) ⁻¹' W, φ x ∂μ := by
      have mp : MeasurePreserving (c * ·) μ μ := measurePreserving_mul_left μ c
      rw [← mp.setIntegral_preimage_emb (MeasurableEquiv.mulLeft c).measurableEmbedding]
      refine setIntegral_congr_fun (measurable_const_mul c hW.1) fun x _ => ?_
      simp [φ, mul_assoc]
    rw [e1]
    exact ((hW.pre c).fd μ).setIntegral_eq (hW.fd μ) hφ
end SimpleTraceFormula
end
end
section
open scoped Topology ENNReal
open MeasureTheory Filter Set Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
theorem localAddHaarDetScaling_holds : LocalAddHaarDetScaling := by
  intro F _ _ v V _ _ _ _ _ m0 _ T
  let b := Module.finBasis (Fv F v) V
  let m := Module.finrank (Fv F v) V
  let e : V ≃L[Fv F v] (Fin m → Fv F v) := b.equivFun.toContinuousLinearEquiv
  let E : V ≃ᵐ (Fin m → Fv F v) := e.toHomeomorph.toMeasurableEquiv
  have hE : ∀ x, E x = e x := fun _ => rfl
  have hEs : ∀ x, E.symm x = e.symm x := fun _ => rfl
  have : (m0.map E).IsAddHaarMeasure := e.isAddHaarMeasure_map m0
  let T' : (Fin m → Fv F v) ≃ₗ[Fv F v] (Fin m → Fv F v) := (e.toLinearEquiv.symm.trans T).trans e.toLinearEquiv
  let Tl : (Fin m → Fv F v) →ₗ[Fv F v] (Fin m → Fv F v) := T'
  have hdT : LinearMap.det Tl = LinearMap.det (T : V →ₗ[Fv F v] V) :=
    LinearMap.det_conj (T : V →ₗ[Fv F v] V) e.toLinearEquiv
  have hu : IsUnit (LinearMap.toMatrix' Tl).transpose.det := by
    rw [det_transpose, LinearMap.det_toMatrix']
    exact LinearEquiv.isUnit_det' T'
  let a : GL (Fin m) (Fv F v) := GeneralLinearGroup.mk'' _ ((isUnit_iff_ne_zero.1 hu).isUnit)
  have ha : a.val = (LinearMap.toMatrix' Tl).transpose := rfl
  have hda : a.val.det = LinearMap.det (T : V →ₗ[Fv F v] V) := by
    rw [ha, det_transpose, LinearMap.det_toMatrix', hdT]
  have hc : Continuous fun x : Fin m → Fv F v => x ᵥ* a.val := continuous_id.matrix_vecMul continuous_const
  have h := SymplecticTransfer.vec_map_vecMul (m0.map E) a
  have hT : (T : V → V) = E.symm ∘ (fun x => x ᵥ* a.val) ∘ E := by
    funext x
    simp only [Function.comp, ha, vecMul_transpose, LinearMap.toMatrix'_mulVec, hE, hEs]
    show T x = e.symm (e (T (e.symm (e x))))
    simp
  calc m0.map T = ((m0.map E).map fun x => x ᵥ* a.val).map E.symm := by
        rw [Measure.map_map E.symm.measurable hc.measurable, Measure.map_map (E.symm.measurable.comp hc.measurable) E.measurable,
          hT]
        rfl
    _ = _ := by
        rw [h, Measure.map_smul, hda, E.map_symm_map]
        all_goals exact (by first | assumption | fun_prop | measurability | exact Measurable.aemeasurable (by first | assumption | fun_prop | measurability | solve_by_elim) | exact Continuous.aestronglyMeasurable (by first | assumption | fun_prop) | (apply MeasureTheory.MemLp.aestronglyMeasurable; assumption) | (apply MeasureTheory.Integrable.aestronglyMeasurable; assumption) | apply MeasureTheory.Lp.aestronglyMeasurable | solve_by_elim)
end SimpleTraceFormula
end
end
section
open scoped Topology ENNReal TensorProduct
open MeasureTheory Filter Polynomial Set
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.ConjugationCharts
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
instance isModuleTopology_local_matrix : IsModuleTopology (Fv F v) (Matrix (Fin n) (Fin n) (Fv F v)) := inferInstanceAs (IsModuleTopology (Fv F v) (Fin n → Fin n → (Fv F v)))
theorem mem_uniformizerFundamentalDomain_iff {A : Type} [Ring A] [Algebra (Fv F v) A] (x : Aˣ) :
    x ∈ UniformizerFundamentalDomain v A ↔ (SymplecticTransfer.qv v ^ Module.finrank (Fv F v) A)⁻¹ < ‖Algebra.norm (Fv F v) x.val‖ ∧ ‖Algebra.norm (Fv F v) x.val‖ ≤ 1 := Iff.rfl
theorem reducedCharpoly_matrix (g : GLv (Fin n) v) : DefiniteUnitaryGroup.IsPrd n (Fv F v) g.val g.val.charpoly := ⟨Matrix.charpoly_monic _, (DefiniteUnitaryGroup.charpoly_mulLeft_matrix _).symm⟩
variable {D : Type} [Ring D] [Algebra (Fv F v) D] [FiniteDimensional (Fv F v) D] [TopologicalSpace D]
  [IsModuleTopology (Fv F v) D]
  [MeasurableSpace (GLv (Fin n) v)] [LG (GLv (Fin n) v)] [MeasurableSpace Dˣ] [LG Dˣ]
theorem pair (qm : QuotientIntegralExistence) (cov : AddHaarDetScaling (Fv F v)) (hn : 0 < n) (μ : Measure (GLv (Fin n) v)) [IsTwoSidedHaarMeasure μ] (μ' : Measure Dˣ) [IsTwoSidedHaarMeasure μ']
    (hfin : Module.finrank (Fv F v) D = n ^ 2) (ψD : (AlgebraicClosure (Fv F v)) ⊗[(Fv F v)] D ≃ₐ[(AlgebraicClosure (Fv F v))] Matrix (Fin n) (Fin n) (AlgebraicClosure (Fv F v)))
    {zG : GLv (Fin n) v} (hWG : IsMeasurableZpowersDomain zG (GLUniformizerDomain v n)) {zD : Dˣ} (hWD : IsMeasurableZpowersDomain zD (UniformizerFundamentalDomain v D))
    (g : GLv (Fin n) v) (g' : Dˣ) (hm : DefiniteUnitaryGroup.Match g g') :
    ∃ (L : Type) (_ : CommRing L) (_ : Algebra (Fv F v) L) (rL : RingNorm L) (jG : L →ₐ[(Fv F v)] Matrix (Fin n) (Fin n) (Fv F v))
      (jD : L →ₐ[(Fv F v)] D) (y : L) (s₀ : ℝ), 0 < s₀ ∧ jG y = g.val ∧ jD y = g'.val ∧ IsUltrametricRingNorm rL ∧
      (∀ l, minpoly (Fv F v) (jG l) = minpoly (Fv F v) l) ∧ (∀ l, minpoly (Fv F v) (jD l) = minpoly (Fv F v) l) ∧
      (∀ l l', rL (l - y) ≤ s₀ → rL (l' - y) ≤ s₀ → IsConj (jG l) (jG l') → l = l') ∧
      ∀ l₁, rL (l₁ - y) < s₀ → ∃ (hG : IsUnit (jG l₁)) (hD : IsUnit (jD l₁)) (r : ℝ≥0∞),
        (∀ V ∈ 𝓝 hG.unit, ∀ᶠ s in 𝓝[>] (0 : ℝ), Chart μ (GLUniformizerDomain v n) (ConjugatesOfBall jG rL l₁ s) (ringNormCosetCount jG rL (GLUniformizerDomain v n) s * r) V) ∧
        (∀ V ∈ 𝓝 hD.unit, ∀ᶠ s in 𝓝[>] (0 : ℝ), Chart μ' (UniformizerFundamentalDomain v D) (ConjugatesOfBall jD rL l₁ s) (ringNormCosetCount jD rL (UniformizerFundamentalDomain v D) s * r) V) ∧
        ∀ s, ringNormCosetCount jG rL (GLUniformizerDomain v n) s = ringNormCosetCount jD rL (UniformizerFundamentalDomain v D) s := by
  classical
  set q := g.val.charpoly
  have hqm : q.Monic := Matrix.charpoly_monic _
  have hqd : q.natDegree = n := by simp [q]
  have hq : q.Separable := hm.1
  obtain ⟨ψG⟩ : Nonempty ((AlgebraicClosure (Fv F v)) ⊗[(Fv F v)] Matrix (Fin n) (Fin n) (Fv F v) ≃ₐ[(AlgebraicClosure (Fv F v))] Matrix (Fin n) (Fin n) (AlgebraicClosure (Fv F v))) := split_mat
  have hpG : DefiniteUnitaryGroup.IsPrd n (Fv F v) g.val q := reducedCharpoly_matrix g
  have hpD : DefiniteUnitaryGroup.IsPrd n (Fv F v) g'.val q := hm.2
  have h0G := aeval_eq_zero_of_reducedCharpoly hn ψG hpG
  have h0D := aeval_eq_zero_of_reducedCharpoly hn ψD hpD
  have mG := minpoly_eq hn ψG hpG hq hqd
  have mD := minpoly_eq hn ψD hpD hq hqd
  let pb := AdjoinRoot.powerBasis' hqm
  haveI : Module.Finite (Fv F v) (AdjoinRoot q) := pb.finite
  set jG := adjoinRootLiftAeval q g.val h0G
  set jD := adjoinRootLiftAeval q g'.val h0D
  have ijG := lift_inj mG h0G
  have ijD := lift_inj mD h0D
  have hy (l : AdjoinRoot q) : ∃ P : (Fv F v)[X], l = aeval (AdjoinRoot.root q) P := by
    obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective l; exact ⟨P, (AdjoinRoot.aeval_eq P).symm⟩
  have hL : Module.finrank (Fv F v) (AdjoinRoot q) = n := by rw [pb.finrank, AdjoinRoot.powerBasis'_dim, hqd]
  have hAG : Module.finrank (Fv F v) (Matrix (Fin n) (Fin n) (Fv F v)) = n ^ 2 := by rw [Module.finrank_matrix]; simp [sq]
  have ejG : jG (AdjoinRoot.root q) = g.val := jL_adjoinRoot_root h0G
  have ejD : jD (AdjoinRoot.root q) = g'.val := jL_adjoinRoot_root h0D
  have hpG' : DefiniteUnitaryGroup.IsPrd n (Fv F v) (jG (AdjoinRoot.root q)) q := by rw [ejG]; exact hpG
  have hpD' : DefiniteUnitaryGroup.IsPrd n (Fv F v) (jD (AdjoinRoot.root q)) q := by rw [ejD]; exact hpD
  obtain ⟨πG, hAlgG, hrG⟩ := alg_data hn ψG jG ijG _ hy hL hAG hpG' hq
  obtain ⟨πD, hAlgD, hrD⟩ := alg_data hn ψD jD ijD _ hy hL hfin hpD' hq
  have hχ : (Algebra.lmul (Fv F v) (AdjoinRoot q) (AdjoinRoot.root q)).charpoly.Separable := by rw [chi_root hqm]; exact hq
  obtain ⟨rL, CL, hCL, hUM, hrL⟩ := ex_rn pb.basis.equivFun.toLinearMap pb.basis.equivFun.injective
  let P : ℝ → Prop := fun r => (SymplecticTransfer.qv v ^ (n ^ 2))⁻¹ < r ∧ r ≤ 1
  have hPG (x : GLv (Fin n) v) : x ∈ GLUniformizerDomain v n ↔ P ‖Algebra.norm (Fv F v) x.val‖ := by
    show x ∈ UniformizerFundamentalDomain v _ ↔ _; rw [mem_uniformizerFundamentalDomain_iff, hAG]
  have hPD (x : Dˣ) : x ∈ UniformizerFundamentalDomain v D ↔ P ‖Algebra.norm (Fv F v) x.val‖ := by rw [mem_uniformizerFundamentalDomain_iff, hfin]
  have uG : IsUnit (jG (AdjoinRoot.root q)) := by rw [ejG]; exact g.isUnit
  have uD : IsUnit (jD (AdjoinRoot.root q)) := by rw [ejD]; exact g'.isUnit
  obtain ⟨sG, hsG, uqG, allG⟩ := side qm cov μ rL hUM hCL _ hrL jG (AdjoinRoot.root q) πG hAlgG hrG uG hχ hWG P hPG
  obtain ⟨sD, hsD, -, allD⟩ := side qm cov μ' rL hUM hCL _ hrL jD (AdjoinRoot.root q) πD hAlgD hrD uD hχ hWD P hPD
  have nEq (l) : Algebra.norm (Fv F v) (jG l) = Algebra.norm (Fv F v) (jD l) := by
    obtain ⟨Pl, rfl⟩ := hy l
    apply (algebraMap (Fv F v) (AlgebraicClosure (Fv F v))).injective
    rw [← aeval_algHom_apply jG, ← aeval_algHom_apply jD, norm_gen hn ψG hpG' hq, norm_gen hn ψD hpD' hq]
  refine ⟨AdjoinRoot q, inferInstance, inferInstance, rL, jG, jD, AdjoinRoot.root q, min sG sD, lt_min hsG hsD, ejG, ejD,
    hUM, fun l => minpoly.algHom_eq jG ijG l, fun l => minpoly.algHom_eq jD ijD l,
    fun l l' a b => uqG l l' (a.trans (min_le_left _ _)) (b.trans (min_le_left _ _)), fun l₁ hl₁ => ?_⟩
  obtain ⟨hG, AG, cG, -⟩ := allG l₁ (hl₁.trans_le (min_le_left _ _))
  obtain ⟨hD, AD, cD, -⟩ := allD l₁ (hl₁.trans_le (min_le_right _ _))
  have rEq : ENNReal.ofReal (‖Algebra.norm (Fv F v) (jG l₁)‖ * ‖LinearMap.det (TT jG l₁ πG)‖⁻¹) =
      ENNReal.ofReal (‖Algebra.norm (Fv F v) (jD l₁)‖ * ‖LinearMap.det (TT jD l₁ πD)‖⁻¹) := by
    obtain ⟨Pl, rfl⟩ := hy l₁
    have dG := det_aeval_eq_det_companion_pow hn ψG hpG' hq Pl AG
    have dD := det_aeval_eq_det_companion_pow hn ψD hpD' hq Pl AD
    obtain ⟨P', hP'⟩ := dG.1
    rw [nEq, (algebraMap (Fv F v) (AlgebraicClosure (Fv F v))).injective ((dG.2.1 P' hP').trans (dD.2.1 P' hP').symm)]
  have adicCompletionEquivOfEq (s : ℝ) : ringNormCosetCount jG rL (GLUniformizerDomain v n) s = ringNormCosetCount jD rL (UniformizerFundamentalDomain v D) s :=
    (Equiv.subtypeEquivRight fun Q => by
      rw [hPG, hPD]; show P ‖Algebra.norm (Fv F v) (jG Q.out.val)‖ ↔ P ‖Algebra.norm (Fv F v) (jD Q.out.val)‖
      rw [nEq]).tsum_eq (fun _ => (1 : ℝ≥0∞))
  exact ⟨hG, hD, _, cG, by rw [rEq]; exact cD, adicCompletionEquivOfEq⟩
end SimpleTraceFormula.ConjugationCharts
end
end
section
open scoped Topology ENNReal TensorProduct
open MeasureTheory Filter Polynomial Set
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.ConjugationCharts
theorem conj_poly' {K A : Type} [Field K] [Ring A] [Algebra K A] {a b : A} (hab : IsConj a b) (p : K[X])
    (h : aeval a p = 0) : aeval b p = 0 := by
  obtain ⟨c, hc⟩ := hab
  have e : b = (c⁻¹)⁻¹.val * a * (c⁻¹).val := by
    rw [inv_inv, hc.eq, mul_assoc, Units.mul_inv, mul_one]
  rw [e, ← conj_aeval, h]; simp
theorem minpoly_conj {K A : Type} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A] {a b : A}
    (hab : IsConj a b) : minpoly K a = minpoly K b := by
  have ha : IsIntegral K a := Algebra.IsIntegral.isIntegral a
  exact (minpoly.unique K b (minpoly.monic ha) (conj_poly' hab _ (minpoly.aeval K a)) fun q hq h0 =>
    minpoly.min K a hq (conj_poly' hab.symm _ h0))
theorem ell_minpoly {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} (hn : 0 < n) {g : GLv (Fin n) v} (h : Ell g) :
    minpoly (Fv F v) g.val = g.val.charpoly := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hi : IsIntegral (Fv F v) g.val := Algebra.IsIntegral.isIntegral _
  obtain ⟨c, hc⟩ := Matrix.minpoly_dvd_charpoly g.val
  rcases h.isUnit_or_isUnit hc with hu | hu
  · exact absurd hu (minpoly.not_isUnit _ _)
  · exact eq_of_monic_of_associated (minpoly.monic hi) (Matrix.charpoly_monic _) ⟨hu.unit, hc.symm⟩
theorem isConj_val {M : Type} [Monoid M] {a b : Mˣ} (h : IsConj a b) : IsConj a.val b.val := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  refine ⟨c, ?_⟩
  show c.val * a.val = b.val * c.val
  rw [← hc]; simp [mul_assoc]
theorem isConj_unit {M : Type} [Monoid M] {a : Mˣ} {b : M} (h : IsConj a.val b) : ∃ u : Mˣ, u.val = b ∧ IsConj a u := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c * a * c⁻¹, ?_, isConj_iff.2 ⟨c, rfl⟩⟩
  rw [Units.val_mul, Units.val_mul, hc.eq, mul_assoc, Units.mul_inv, mul_one]
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {D : Type} [Ring D] [Algebra (Fv F v) D]
  [Module.Free (Fv F v) D] [Module.Finite (Fv F v) D]
theorem mem_chart_iff_of_match (hn : 0 < n)
    (matchIff : ∀ (g : GLv (Fin n) v) (g' : Dˣ), DefiniteUnitaryGroup.Match g g' ↔ IsEllipticRegularDivision v n g' ∧ g.val.charpoly = minpoly (Fv F v) g'.val)
    (matchConj : ∀ (g : GLv (Fin n) v) (g' g'' : Dˣ), DefiniteUnitaryGroup.Match g g' → DefiniteUnitaryGroup.Match g g'' → IsConj g' g'')
    (isConj_of_charpoly_eq : ∀ g g' : GLv (Fin n) v, g.val.charpoly.Separable → g'.val.charpoly = g.val.charpoly → IsConj g g')
    {L : Type} [CommRing L] [Algebra (Fv F v) L] (rL : RingNorm L) (jG : L →ₐ[Fv F v] Matrix (Fin n) (Fin n) (Fv F v))
    (jD : L →ₐ[Fv F v] D) (mpG : ∀ l, minpoly (Fv F v) (jG l) = minpoly (Fv F v) l)
    (mpD : ∀ l, minpoly (Fv F v) (jD l) = minpoly (Fv F v) l) {l₁ : L} {s : ℝ}
    (hGu : ∀ l, rL (l - l₁) ≤ s → ∃ u : GLv (Fin n) v, u.val = jG l ∧ Ell u)
    (hDu : ∀ l, rL (l - l₁) ≤ s → IsUnit (jD l)) (g : GLv (Fin n) v) (g' : Dˣ) (hm : DefiniteUnitaryGroup.Match g g') :
    g ∈ ConjugatesOfBall jG rL l₁ s ↔ g' ∈ ConjugatesOfBall jD rL l₁ s := by
  have cpc (a b : GLv (Fin n) v) (h : IsConj a b) : b.val.charpoly = a.val.charpoly := by
    obtain ⟨c, hc⟩ := isConj_iff.1 h
    rw [← hc, show c * a * c⁻¹ = c⁻¹⁻¹ * a * c⁻¹ by rw [inv_inv], SupercuspidalOrbitalVanishing.charpoly_conj_localGL]
  constructor
  · rintro ⟨l, hl, hc⟩
    obtain ⟨u, hu, he⟩ := hGu l hl
    obtain ⟨u₂, hu₂, hc₂⟩ := isConj_unit hc
    rw [show u₂ = u from Units.ext (hu₂.trans hu.symm)] at hc₂
    have e1 : minpoly (Fv F v) (jD l) = g.val.charpoly := by
      rw [mpD, ← mpG, ← hu, ell_minpoly hn he, cpc g u hc₂]
    set u' := (hDu l hl).unit
    have hEll : IsEllipticRegularDivision v n u' := by
      show (minpoly (Fv F v) u'.val).natDegree = n
      rw [IsUnit.unit_spec, e1, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hM : DefiniteUnitaryGroup.Match g u' := (matchIff g u').2 ⟨hEll, by rw [IsUnit.unit_spec, e1]⟩
    exact ⟨l, hl, by simpa [u'] using isConj_val (matchConj g g' u' hm hM)⟩
  · rintro ⟨l, hl, hc⟩
    obtain ⟨u, hu, he⟩ := hGu l hl
    have e1 : u.val.charpoly = g.val.charpoly := by
      rw [((matchIff g g').1 hm).2, minpoly_conj hc, mpD, ← mpG, ← hu, ell_minpoly hn he]
    exact ⟨l, hl, by simpa [hu] using isConj_val (isConj_of_charpoly_eq g u hm.1 e1)⟩
end SimpleTraceFormula.ConjugationCharts
end
end
section
open scoped Topology ENNReal TensorProduct
open MeasureTheory Filter Polynomial Set
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.ConjugationCharts
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {D : Type} [Ring D] [Algebra (Fv F v) D]
  [FiniteDimensional (Fv F v) D] [TopologicalSpace D] [IsModuleTopology (Fv F v) D]
structure DivisionAlgebraChartHypotheses (v : Pl F) (n : ℕ) (D : Type) [Ring D] [Algebra (Fv F v) D] [FiniteDimensional (Fv F v) D]
    [TopologicalSpace D] [MeasurableSpace (GLv (Fin n) v)] [LG (GLv (Fin n) v)] [MeasurableSpace Dˣ] [LG Dˣ] : Prop where
  hn : 0 < n
  fin : Module.finrank (Fv F v) D = n ^ 2
  psi : Nonempty (AlgebraicClosure (Fv F v) ⊗[Fv F v] D ≃ₐ[AlgebraicClosure (Fv F v)] Matrix (Fin n) (Fin n) (AlgebraicClosure (Fv F v)))
  wG : ∃ z, IsMeasurableZpowersDomain z (GLUniformizerDomain v n)
  wD : ∃ z, IsMeasurableZpowersDomain z (UniformizerFundamentalDomain v D)
  cD : IsCompact (UniformizerFundamentalDomain v D)
  wDo : IsOpen (UniformizerFundamentalDomain v D)
  oneD : (1 : Dˣ) ∈ UniformizerFundamentalDomain v D
  ellO : IsOpen {g : GLv (Fin n) v | Ell g}
  isOpen_elliptic : IsOpen {g : Dˣ | IsEllipticRegularDivision v n g}
  ellSep : ∀ g : GLv (Fin n) v, Ell g → g.val.charpoly.Separable
  matchIff : ∀ (g : GLv (Fin n) v) (g' : Dˣ), DefiniteUnitaryGroup.Match (E := F) (w := v) g g' ↔ IsEllipticRegularDivision v n g' ∧ g.val.charpoly = minpoly (Fv F v) g'.val
  matchConj : ∀ (g : GLv (Fin n) v) (g' g'' : Dˣ), DefiniteUnitaryGroup.Match (E := F) (w := v) g g' → DefiniteUnitaryGroup.Match (E := F) (w := v) g g'' → IsConj g' g''
  isConj_of_charpoly_eq : ∀ g g' : GLv (Fin n) v, g.val.charpoly.Separable → g'.val.charpoly = g.val.charpoly → IsConj g g'
  matchEll : ∀ (g : GLv (Fin n) v) (g' : Dˣ), DefiniteUnitaryGroup.Match (E := F) (w := v) g g' → Ell g
  ellEx : ∀ g' : Dˣ, IsEllipticRegularDivision v n g' → ∃ g : GLv (Fin n) v, DefiniteUnitaryGroup.Match (E := F) (w := v) g g'
theorem ell_conj {g g' : GLv (Fin n) v} (h : IsConj g g') : Ell g ↔ Ell g' := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  show Irreducible _ ↔ Irreducible _
  rw [← hc, show c * g * c⁻¹ = c⁻¹⁻¹ * g * c⁻¹ by rw [inv_inv], SupercuspidalOrbitalVanishing.charpoly_conj_localGL]
theorem elliptic_iff_of_isConj {g g' : Dˣ} (h : IsConj g g') : IsEllipticRegularDivision v n g ↔ IsEllipticRegularDivision v n g' := by
  show (minpoly _ _).natDegree = n ↔ (minpoly _ _).natDegree = n
  rw [minpoly_conj (isConj_val h)]
theorem chart_fin {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] {μ : Measure G} [IsTwoSidedHaarMeasure μ]
    {W S V : Set G} {r : ℝ≥0∞} (h : Chart μ W S r V) (hW : μ W < ⊤) : r ≠ ⊤ := by
  obtain ⟨U, h1, h2, -, h4, rfl, h5⟩ := h
  obtain ⟨x, hx⟩ := h4
  have := h5 x ⟨1, by simpa using hx⟩
  intro hr
  rw [hr, ENNReal.top_mul (h2.measure_ne_zero μ ⟨x, hx⟩)] at this
  exact (measure_mono (inter_subset_left)).trans_lt hW |>.ne this
theorem chart_nn {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] {μ : Measure G} [IsTwoSidedHaarMeasure μ]
    {W S V : Set G} {r : ℝ≥0∞} (h : Chart μ W S r V) (hr : r ≠ ⊤) : Chart μ W S (r.toNNReal : ℝ≥0∞) V := by
  rwa [ENNReal.coe_toNNReal hr]
variable [MeasurableSpace (GLv (Fin n) v)] [LG (GLv (Fin n) v)] [MeasurableSpace Dˣ] [LG Dˣ]
theorem chart_ell {L : Type} [CommRing L] [Algebra (Fv F v) L] {rL : RingNorm L}
    {jG : L →ₐ[Fv F v] Matrix (Fin n) (Fin n) (Fv F v)} {l₁ : L} {s : ℝ} {W V : Set (GLv (Fin n) v)} {r : ℝ≥0∞}
    {μ : Measure (GLv (Fin n) v)} [IsTwoSidedHaarMeasure μ] (h : Chart μ W (ConjugatesOfBall jG rL l₁ s) r V) (hV : V ⊆ {x | Ell x}) :
    ∀ g ∈ ConjugatesOfBall jG rL l₁ s, Ell g := by
  obtain ⟨U, -, -, hU, -, hS, -⟩ := h
  intro g hg
  rw [hS] at hg
  obtain ⟨x, hx⟩ := hg
  exact (ell_conj (isConj_iff.2 ⟨x⁻¹, by group⟩)).2 (hV (hU hx))
theorem c1 (qm : QuotientIntegralExistence) (cov : AddHaarDetScaling (Fv F v)) (fx : DivisionAlgebraChartHypotheses v n D) (μ : Measure (GLv (Fin n) v)) [IsTwoSidedHaarMeasure μ] (μ' : Measure Dˣ)
    [IsTwoSidedHaarMeasure μ'] (g : GLv (Fin n) v) (g' : Dˣ) (hm : DefiniteUnitaryGroup.Match (E := F) (w := v) g g') (V : Set (GLv (Fin n) v))
    (hV : V ∈ 𝓝 g) (V' : Set Dˣ) (hV' : V' ∈ 𝓝 g') : ∃ (f : GLv (Fin n) v → ℂ) (f' : Dˣ → ℂ), IsLocallyConstantCompactSupport₂ f ∧ IsLocallyConstantCompactSupport₂ f' ∧
    (∀ x ∈ tsupport f, x ∈ V ∧ Ell x) ∧ (∀ x ∈ tsupport f', x ∈ V' ∧ IsEllipticRegularDivision v n x) ∧ AreMatchingFunctions μ μ' f f' ∧
    ∫ x, f x ∂μ = 1 ∧ ∫ x, f' x ∂μ' = 1 := by
  classical
  obtain ⟨ψD⟩ := fx.psi; obtain ⟨zG, hWG⟩ := fx.wG; obtain ⟨zD, hWD⟩ := fx.wD
  obtain ⟨L, _, _, rL, jG, jD, y, s₀, hs₀, ejG, ejD, hUM, mpG, mpD, -, hall⟩ :=
    pair qm cov fx.hn μ μ' fx.fin ψD hWG hWD g g' hm
  obtain ⟨hG, hD, r, cG, cD, adicCompletionEquivOfEq⟩ := hall y (by rw [sub_self, map_zero]; exact hs₀)
  have eG : hG.unit = g := Units.ext (by rw [IsUnit.unit_spec, ejG])
  have eD : hD.unit = g' := Units.ext (by rw [IsUnit.unit_spec, ejD])
  have hgE : Ell g := fx.matchEll g g' hm
  have hgD : IsEllipticRegularDivision v n g' := ((fx.matchIff g g').1 hm).1
  have VE : V ∩ {x | Ell x} ∈ 𝓝 hG.unit := by rw [eG]; exact inter_mem hV (fx.ellO.mem_nhds hgE)
  have VE' : V' ∩ {x | IsEllipticRegularDivision v n x} ∈ 𝓝 hD.unit := by rw [eD]; exact inter_mem hV' (fx.isOpen_elliptic.mem_nhds hgD)
  obtain ⟨s, ⟨hsG, hsD⟩, hss⟩ := ((cG _ VE).and (cD _ VE')).and (small (c := 1) hs₀) |>.exists
  rw [one_mul] at hss
  have rD := chart_fin hsD fx.cD.measure_lt_top
  rw [← adicCompletionEquivOfEq s] at hsD rD
  obtain ⟨f, hf1, hf2, hf3, hf4⟩ := (chart_nn hsG rD).fn μ hWG.1
  obtain ⟨f', hf1', hf2', hf3', hf4'⟩ := (chart_nn hsD rD).fn μ' hWD.1
  have ellS := chart_ell hsG (inter_subset_right)
  have hGu (l) (hl : rL (l - y) ≤ s) : ∃ u : GLv (Fin n) v, u.val = jG l ∧ Ell u := by
    obtain ⟨hu, -⟩ := hall l (hl.trans_lt hss)
    exact ⟨hu.unit, hu.unit_spec, ellS _ ⟨l, hl, by rw [hu.unit_spec]⟩⟩
  have hDu (l) (hl : rL (l - y) ≤ s) : IsUnit (jD l) := (hall l (hl.trans_lt hss)).2.1
  have SM := mem_chart_iff_of_match fx.hn fx.matchIff fx.matchConj fx.isConj_of_charpoly_eq rL jG jD mpG mpD hGu hDu
  refine ⟨f, f', hf1, hf1', fun x hx => ⟨(hf2 hx).1.1, (hf2 hx).1.2⟩, fun x hx => ⟨(hf2' hx).1.1, (hf2' hx).1.2⟩,
    ⟨fun g₂ _ hne ν _ => ?_, fun g₁ g₁' hm₁ => ?_⟩, hf3, hf3'⟩
  · refine (integral_congr_ae (.of_forall fun x => ?_)).trans (integral_zero _ _)
    refine image_eq_zero_of_notMem_tsupport fun hx => hne ?_
    exact (ell_conj (isConj_iff.2 ⟨x, by simp [mul_assoc]⟩)).1 (hf2 hx).1.2
  · show ∫ x in UniformizerFundamentalDomain v _, f (x⁻¹ * g₁ * x) ∂μ = ∫ x in UniformizerFundamentalDomain v D, f' (x⁻¹ * g₁' * x) ∂μ'
    rw [hf4, hf4']
    by_cases h1 : g₁ ∈ ConjugatesOfBall jG rL y s
    · rw [indicator_of_mem h1, indicator_of_mem ((SM g₁ g₁' hm₁).1 h1)]
    · rw [indicator_of_notMem h1, indicator_of_notMem (fun h => h1 ((SM g₁ g₁' hm₁).2 h))]
end SimpleTraceFormula.ConjugationCharts
end
end
section
open scoped Topology ENNReal TensorProduct
open MeasureTheory Filter Polynomial Set
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.ConjugationCharts
variable {K A L : Type} [Field K] [Ring A] [Algebra K A] [CommRing L] [Algebra K L]
theorem sr_conj (j : L →ₐ[K] A) (rL : RingNorm L) (l₁ : L) (s : ℝ) (x g : Aˣ) :
    x⁻¹ * g * x ∈ ConjugatesOfBall j rL l₁ s ↔ g ∈ ConjugatesOfBall j rL l₁ s := by
  have h : IsConj (x⁻¹ * g * x).val g.val := isConj_val (isConj_iff.2 ⟨x, by group⟩)
  constructor
  · rintro ⟨l, hl, hc⟩; exact ⟨l, hl, h.symm.trans hc⟩
  · rintro ⟨l, hl, hc⟩; exact ⟨l, hl, h.trans hc⟩
theorem sr_mono {j : L →ₐ[K] A} {rL : RingNorm L} (hr : IsUltrametricRingNorm rL) {a b : L} {s t : ℝ} (hab : rL (b - a) ≤ s)
    (hts : t ≤ s) : ConjugatesOfBall j rL b t ⊆ ConjugatesOfBall j rL a s := fun g ⟨l, hl, hc⟩ => ⟨l, by
  have e : l - a = (l - b) + (b - a) := by abel
  rw [e]; exact (hr _ _).trans (max_le (hl.trans hts) hab), hc⟩
theorem sr_inter {j : L →ₐ[K] A} {rL : RingNorm L} (hr : IsUltrametricRingNorm rL) {y : L} {s₀ : ℝ}
    (huq : ∀ l l', rL (l - y) ≤ s₀ → rL (l' - y) ≤ s₀ → IsConj (j l) (j l') → l = l') {a b : L} {s t : ℝ}
    (ha : rL (a - y) ≤ s₀) (hb : rL (b - y) ≤ s₀) (hs : s ≤ s₀) (ht : t ≤ s₀) :
    ConjugatesOfBall j rL a s ∩ ConjugatesOfBall j rL b t = ∅ ∨ ConjugatesOfBall j rL a s ∩ ConjugatesOfBall j rL b t = ConjugatesOfBall j rL b t ∨
      ConjugatesOfBall j rL a s ∩ ConjugatesOfBall j rL b t = ConjugatesOfBall j rL a s := by
  have inb (l c : L) (u : ℝ) (hc : rL (c - y) ≤ s₀) (hu : u ≤ s₀) (hl : rL (l - c) ≤ u) : rL (l - y) ≤ s₀ := by
    have e : l - y = (l - c) + (c - y) := by abel
    rw [e]; exact (hr _ _).trans (max_le (hl.trans hu) hc)
  by_cases h : ConjugatesOfBall j rL a s ∩ ConjugatesOfBall j rL b t = ∅
  · exact Or.inl h
  obtain ⟨g, ⟨l, hl, hc⟩, ⟨l', hl', hc'⟩⟩ := nonempty_iff_ne_empty.2 h
  have q : l = l' := huq l l' (inb l a s ha hs hl) (inb l' b t hb ht hl') (hc.symm.trans hc')
  subst q
  rcases le_total t s with hts | hst
  · refine Or.inr (Or.inl (inter_eq_right.2 (sr_mono hr ?_ hts)))
    have e : b - a = (b - l) + (l - a) := by abel
    rw [e]; refine (hr _ _).trans (max_le ?_ hl)
    rw [← map_neg_eq_map, neg_sub]; exact hl'.trans hts
  · refine Or.inr (Or.inr (inter_eq_left.2 (sr_mono hr ?_ hst)))
    have e : a - b = (a - l) + (l - b) := by abel
    rw [e]; refine (hr _ _).trans (max_le ?_ hl')
    rw [← map_neg_eq_map, neg_sub]; exact hl.trans hst
theorem chart_sub {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] {μ : Measure G} [IsTwoSidedHaarMeasure μ]
    {W S V : Set G} {r : ℝ≥0∞} (h : Chart μ W S r V) {C : Set G} (hVC : V ⊆ C) (iC : ∀ x g, x⁻¹ * g * x ∈ C ↔ g ∈ C) :
    S ⊆ C ∧ IsOpen S := by
  obtain ⟨U, -, hU, hUV, -, rfl, -⟩ := h
  exact ⟨fun g ⟨x, hx⟩ => (iC x g).1 (hVC (hUV hx)), Sat.op hU⟩
theorem chart_pos {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] {μ : Measure G} [IsTwoSidedHaarMeasure μ]
    {W S V : Set G} {r : ℝ≥0∞} (h : Chart μ W S r V) (hW : IsOpen W) (h1 : (1 : G) ∈ W) : r ≠ 0 := by
  obtain ⟨U, -, hU, -, ⟨x, hx⟩, rfl, h5⟩ := h
  have := h5 x ⟨1, by simpa using hx⟩
  intro hr
  rw [hr, zero_mul] at this
  refine ((hW.inter (hU.preimage (by fun_prop : Continuous fun y : G => y⁻¹ * x * y))).measure_ne_zero μ ⟨1, h1, ?_⟩) this
  simpa using hx
end SimpleTraceFormula.ConjugationCharts
end
end
section
open scoped Topology ENNReal TensorProduct
open MeasureTheory Filter Polynomial Set
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.ConjugationCharts
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {D : Type} [Ring D] [Algebra (Fv F v) D]
  [FiniteDimensional (Fv F v) D] [TopologicalSpace D] [IsModuleTopology (Fv F v) D]
  [MeasurableSpace (GLv (Fin n) v)] [LG (GLv (Fin n) v)] [MeasurableSpace Dˣ] [LG Dˣ]
def CorrespondUnderMatching (C : Set (GLv (Fin n) v)) (C' : Set Dˣ) : Prop := ∀ g g', DefiniteUnitaryGroup.Match (E := F) (w := v) g g' → (g ∈ C ↔ g' ∈ C')
theorem match_u (fx : DivisionAlgebraChartHypotheses v n D) {L : Type} [CommRing L] [Algebra (Fv F v) L]
    {jG : L →ₐ[Fv F v] Matrix (Fin n) (Fin n) (Fv F v)} {jD : L →ₐ[Fv F v] D}
    (mpG : ∀ l, minpoly (Fv F v) (jG l) = minpoly (Fv F v) l) (mpD : ∀ l, minpoly (Fv F v) (jD l) = minpoly (Fv F v) l)
    {l : L} (u : GLv (Fin n) v) (hu : u.val = jG l) (he : Ell u) (u' : Dˣ) (hu' : u'.val = jD l) :
    DefiniteUnitaryGroup.Match (E := F) (w := v) u u' := by
  have e1 : minpoly (Fv F v) u'.val = u.val.charpoly := by rw [hu', mpD, ← mpG, ← hu, ell_minpoly fx.hn he]
  refine (fx.matchIff u u').2 ⟨?_, e1.symm⟩
  show (minpoly _ _).natDegree = n
  rw [e1, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
theorem loc (qm : QuotientIntegralExistence) (cov : AddHaarDetScaling (Fv F v)) (hOZ : OrbitalIntegralLocallyConstant) (fx : DivisionAlgebraChartHypotheses v n D) (μ : Measure (GLv (Fin n) v)) [IsTwoSidedHaarMeasure μ]
    (μ' : Measure Dˣ) [IsTwoSidedHaarMeasure μ'] (f : GLv (Fin n) v → ℂ) (f' : Dˣ → ℂ) (hfL : IsLocallyConstantCompactSupport₂ f) (hfL' : IsLocallyConstantCompactSupport₂ f')
    (hfm : Measurable f) (hfi : Integrable f μ) (hfm' : Measurable f') (hfi' : Integrable f' μ')
    (hMt : ∀ g g', DefiniteUnitaryGroup.Match (E := F) (w := v) g g' →
      ∫ x in GLUniformizerDomain v n, f (x⁻¹ * g * x) ∂μ = ∫ x in UniformizerFundamentalDomain v D, f' (x⁻¹ * g' * x) ∂μ')
    (g₀ : GLv (Fin n) v) (g₀' : Dˣ) (hm : DefiniteUnitaryGroup.Match (E := F) (w := v) g₀ g₀') :
    ∃ (B : Set (GLv (Fin n) v)) (B' : Set Dˣ), g₀ ∈ B ∧ IsOpen B ∧ IsOpen B' ∧
      (∀ x g, x⁻¹ * g * x ∈ B ↔ g ∈ B) ∧ (∀ x g, x⁻¹ * g * x ∈ B' ↔ g ∈ B') ∧ B ⊆ {g | Ell g} ∧
      B' ⊆ {g | IsEllipticRegularDivision v n g} ∧ CorrespondUnderMatching B B' ∧
      ∀ C C', IsOpen C → IsOpen C' → (∀ x g, x⁻¹ * g * x ∈ C ↔ g ∈ C) → (∀ x g, x⁻¹ * g * x ∈ C' ↔ g ∈ C') →
        CorrespondUnderMatching C C' → ∫ x in B ∩ C, f x ∂μ = ∫ x in B' ∩ C', f' x ∂μ' := by
  classical
  obtain ⟨ψD⟩ := fx.psi; obtain ⟨zG, hWG⟩ := fx.wG; obtain ⟨zD, hWD⟩ := fx.wD
  obtain ⟨L, _, _, rL, jG, jD, y, s₀, hs₀, ejG, ejD, hUM, mpG, mpD, uqG, hall⟩ :=
    pair qm cov fx.hn μ μ' fx.fin ψD hWG hWD g₀ g₀' hm
  obtain ⟨hG, hD, r, cG, cD, -⟩ := hall y (by rw [sub_self, map_zero]; exact hs₀)
  have eG : hG.unit = g₀ := Units.ext (by rw [IsUnit.unit_spec, ejG])
  have hgE : Ell g₀ := fx.matchEll g₀ g₀' hm
  obtain ⟨sb, ⟨⟨hbG, hbD⟩, hsb⟩, hsb0⟩ := (((cG _ (by rw [eG]; exact fx.ellO.mem_nhds hgE)).and (cD univ univ_mem)).and
    (small (c := 1) hs₀)).and self_mem_nhdsWithin |>.exists
  rw [one_mul] at hsb
  have hsb0' : (0 : ℝ) < sb := hsb0
  have ellB := chart_ell hbG subset_rfl
  have units (l) (hl : rL (l - y) ≤ sb) : ∃ u : GLv (Fin n) v, ∃ u' : Dˣ, u.val = jG l ∧ u'.val = jD l ∧ Ell u ∧
      DefiniteUnitaryGroup.Match (E := F) (w := v) u u' := by
    obtain ⟨hu, hu', -⟩ := hall l (hl.trans_lt hsb)
    have he : Ell hu.unit := ellB _ ⟨l, hl, by rw [hu.unit_spec]⟩
    exact ⟨hu.unit, hu'.unit, hu.unit_spec, hu'.unit_spec, he, match_u fx mpG mpD _ hu.unit_spec he _ hu'.unit_spec⟩
  have SMp (a : L) (t : ℝ) (ha : rL (a - y) ≤ sb) (ht : t ≤ sb) (g) (g') (hm' : DefiniteUnitaryGroup.Match (E := F) (w := v) g g') :
      g ∈ ConjugatesOfBall jG rL a t ↔ g' ∈ ConjugatesOfBall jD rL a t := by
    have inb (l) (hl : rL (l - a) ≤ t) : rL (l - y) ≤ sb := by
      have e : l - y = (l - a) + (a - y) := by abel
      rw [e]; exact (hUM _ _).trans (max_le (hl.trans ht) ha)
    refine mem_chart_iff_of_match fx.hn fx.matchIff fx.matchConj fx.isConj_of_charpoly_eq rL jG jD mpG mpD (fun l hl => ?_) (fun l hl => ?_) g g' hm'
    · obtain ⟨u, -, hu, -, he, -⟩ := units l (inb l hl); exact ⟨u, hu, he⟩
    · obtain ⟨-, u', -, hu', -, -⟩ := units l (inb l hl); exact hu' ▸ u'.isUnit
  have inB (a : L) (t : ℝ) (ha : rL (a - y) ≤ sb) (ht : t ≤ sb) (l) (hl : rL (l - a) ≤ t) : rL (l - y) ≤ sb := by
    have e : l - y = (l - a) + (a - y) := by abel
    rw [e]; exact (hUM _ _).trans (max_le (hl.trans ht) ha)
  have B'ell : ConjugatesOfBall jD rL y sb ⊆ {g | IsEllipticRegularDivision v n g} := fun g' ⟨l, hl, hc⟩ => by
    obtain ⟨u, u', hu, hu', he, hm'⟩ := units l hl
    obtain ⟨w, hw, hcw⟩ := isConj_unit hc
    rw [show w = u' from Units.ext (hw.trans hu'.symm)] at hcw
    exact (elliptic_iff_of_isConj hcw).2 ((fx.matchIff u u').1 hm').1
  refine ⟨ConjugatesOfBall jG rL y sb, ConjugatesOfBall jD rL y sb, ⟨y, by rw [sub_self, map_zero]; exact hsb0'.le, by rw [ejG]⟩,
    (chart_sub hbG (subset_univ _) (fun _ _ => Iff.rfl)).2, (chart_sub hbD (subset_univ _) (fun _ _ => Iff.rfl)).2,
    sr_conj _ _ _ _, sr_conj _ _ _ _, ellB, B'ell,
    fun g g' hm' => SMp y sb (by rw [sub_self, map_zero]; exact hsb0'.le) le_rfl g g' hm', ?_⟩
  intro C C' oC oC' iC iC' mC
  let I : Set (L × ℝ) := {p | 0 < p.2 ∧ p.2 ≤ sb ∧ rL (p.1 - y) ≤ sb ∧ ConjugatesOfBall jG rL p.1 p.2 ⊆ C ∧
    ConjugatesOfBall jD rL p.1 p.2 ⊆ C' ∧ IsOpen (ConjugatesOfBall jG rL p.1 p.2) ∧ IsOpen (ConjugatesOfBall jD rL p.1 p.2) ∧
    ∫ x in ConjugatesOfBall jG rL p.1 p.2, f x ∂μ = ∫ x in ConjugatesOfBall jD rL p.1 p.2, f' x ∂μ'}
  have cover (g) (hg : g ∈ ConjugatesOfBall jG rL y sb) (hgC : g ∈ C) : ∃ p ∈ I, g ∈ ConjugatesOfBall jG rL p.1 p.2 := by
    obtain ⟨l, hl, hc⟩ := hg
    obtain ⟨u, u', hu, hu', he, hm'⟩ := units l hl
    obtain ⟨hGl, hDl, rl, cGl, cDl, cEql⟩ := hall l (hl.trans_lt hsb)
    have eu : hGl.unit = u := Units.ext (by rw [IsUnit.unit_spec, hu])
    have eu' : hDl.unit = u' := Units.ext (by rw [IsUnit.unit_spec, hu'])
    have huC : u ∈ C := by
      obtain ⟨w, hw, hcw⟩ := isConj_unit hc
      rw [show w = u from Units.ext (hw.trans hu.symm)] at hcw
      obtain ⟨c₁, hc₁⟩ := isConj_iff.1 hcw
      rw [← hc₁, show c₁ * g * c₁⁻¹ = c₁⁻¹⁻¹ * g * c₁⁻¹ by rw [inv_inv], iC]; exact hgC
    have hu'C : u' ∈ C' := (mC u u' hm').1 huC
    set c := ∫ x in UniformizerFundamentalDomain v D, f' (x⁻¹ * u' * x) ∂μ'
    have V'n : C' ∩ {g' | ∫ x in UniformizerFundamentalDomain v D, f' (x⁻¹ * g' * x) ∂μ' = c} ∈ 𝓝 hDl.unit := by
      rw [eu']; exact inter_mem (oC'.mem_nhds hu'C) ((hOZ Dˣ μ' zD (UniformizerFundamentalDomain v D) hWD f' hfL').1 fx.cD u')
    obtain ⟨s, ⟨⟨hsG, hsD⟩, hss⟩, hs0⟩ := (((cGl C (by rw [eu]; exact oC.mem_nhds huC)).and (cDl _ V'n)).and
      (small (c := 1) hsb0')).and self_mem_nhdsWithin |>.exists
    have hs0' : (0 : ℝ) < s := hs0
    rw [one_mul] at hss
    have rfin := chart_fin hsD fx.cD.measure_lt_top
    have rpos := chart_pos hsD fx.wDo fx.oneD
    rw [← cEql s] at hsD rfin rpos
    have iD := (chart_nn hsD rfin).int μ' hWD hfm' hfi' c (fun g' hg' => hg'.1.2)
    have iG := (chart_nn hsG rfin).int μ hWG hfm hfi c (fun g₂ hg₂ => by
      obtain ⟨-, l₂, hl₂, hc₂⟩ := hg₂
      obtain ⟨u₂, u₂', hu₂, hu₂', he₂, hm₂⟩ := units l₂ (inB l s hl hss.le l₂ hl₂)
      obtain ⟨w, hw, hcw⟩ := isConj_unit hc₂
      rw [show w = u₂ from Units.ext (hw.trans hu₂.symm)] at hcw
      obtain ⟨c₁, hc₁⟩ := isConj_iff.1 hcw
      rw [← (hOZ _ μ zG (GLUniformizerDomain v n) hWG f hfL).2 c₁ g₂, hc₁, hMt u₂ u₂' hm₂]
      obtain ⟨U', -, -, hU'V, -, hS', -⟩ := hsD
      have hm₂' : u₂' ∈ ConjugatesOfBall jD rL l s := ⟨l₂, hl₂, by rw [hu₂']⟩
      rw [hS'] at hm₂'
      obtain ⟨x, hx⟩ := hm₂'
      have h2 := (hU'V hx).2
      simp only [mem_ofPred_eq] at h2
      rw [show x⁻¹ * u₂' * x = x⁻¹ * u₂' * x⁻¹⁻¹ by rw [inv_inv], (hOZ _ μ' zD (UniformizerFundamentalDomain v D) hWD f' hfL').2] at h2
      exact h2)
    refine ⟨(l, s), ⟨hs0', hss.le, hl, (chart_sub hsG subset_rfl iC).1,
      (chart_sub hsD inter_subset_left iC').1, (chart_sub hsG subset_rfl iC).2, (chart_sub hsD inter_subset_left iC').2,
      ?_⟩, ⟨l, by rw [sub_self, map_zero]; exact hs0'.le, hc⟩⟩
    have r0 : (((ringNormCosetCount jG rL (GLUniformizerDomain v n) s * rl).toNNReal : NNReal) : ℂ) ≠ 0 := by
      simpa using (ENNReal.toNNReal_pos rpos rfin).ne'
    exact mul_left_cancel₀ r0 (iG.trans iD.symm)
  have subB (p : L × ℝ) (hp : p ∈ I) : ConjugatesOfBall jG rL p.1 p.2 ⊆ ConjugatesOfBall jG rL y sb ∧ ConjugatesOfBall jD rL p.1 p.2 ⊆ ConjugatesOfBall jD rL y sb :=
    ⟨sr_mono hUM hp.2.2.1 hp.2.1, sr_mono hUM hp.2.2.1 hp.2.1⟩
  let P : Set (GLv (Fin n) v) → Set Dˣ → Prop := fun a a' =>
    (a = ∅ ∧ a' = ∅) ∨ ∃ p ∈ I, a = ConjugatesOfBall jG rL p.1 p.2 ∧ a' = ConjugatesOfBall jD rL p.1 p.2
  have hi : ∀ a a' b b', P a a' → P b b' → P (a ∩ b) (a' ∩ b') := by
    rintro a a' b b' (⟨rfl, rfl⟩ | ⟨p, hp, rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨p', hp', rfl, rfl⟩)
    · exact Or.inl ⟨empty_inter _, empty_inter _⟩
    · exact Or.inl ⟨empty_inter _, empty_inter _⟩
    · exact Or.inl ⟨inter_empty _, inter_empty _⟩
    by_cases hx : ∃ x, rL (x - p.1) ≤ p.2 ∧ rL (x - p'.1) ≤ p'.2
    · obtain ⟨x, hx1, hx2⟩ := hx
      rcases le_total p'.2 p.2 with h | h
      · have d : rL (p'.1 - p.1) ≤ p.2 := by
          have e : p'.1 - p.1 = (p'.1 - x) + (x - p.1) := by abel
          rw [e]; refine (hUM _ _).trans (max_le ?_ hx1)
          rw [← map_neg_eq_map, neg_sub]; exact hx2.trans h
        exact Or.inr ⟨p', hp', inter_eq_right.2 (sr_mono hUM d h), inter_eq_right.2 (sr_mono hUM d h)⟩
      · have d : rL (p.1 - p'.1) ≤ p'.2 := by
          have e : p.1 - p'.1 = (p.1 - x) + (x - p'.1) := by abel
          rw [e]; refine (hUM _ _).trans (max_le ?_ hx2)
          rw [← map_neg_eq_map, neg_sub]; exact hx1.trans h
        exact Or.inr ⟨p, hp, inter_eq_left.2 (sr_mono hUM d h), inter_eq_left.2 (sr_mono hUM d h)⟩
    · have eG : ConjugatesOfBall jG rL p.1 p.2 ∩ ConjugatesOfBall jG rL p'.1 p'.2 = ∅ := by
        refine eq_empty_of_forall_notMem fun g ⟨⟨l, hl, hc⟩, ⟨l', hl', hc'⟩⟩ => hx ⟨l, hl, ?_⟩
        have q := uqG l l' ((inB _ _ hp.2.2.1 hp.2.1 l hl).trans hsb.le)
          ((inB _ _ hp'.2.2.1 hp'.2.1 l' hl').trans hsb.le) (hc.symm.trans hc')
        rw [q]; exact hl'
      refine Or.inl ⟨eG, eq_empty_of_forall_notMem fun g' ⟨h1, h2⟩ => ?_⟩
      obtain ⟨g, hmg⟩ := fx.ellEx g' (B'ell ((subB p hp).2 h1))
      have a1 := (SMp p.1 p.2 hp.2.2.1 hp.2.1 g g' hmg).2 h1
      have a2 := (SMp p'.1 p'.2 hp'.2.2.1 hp'.2.1 g g' hmg).2 h2
      exact (eG ▸ (mem_inter a1 a2) : g ∈ (∅ : Set _))
  have hP : ∀ a a', P a a' → MeasurableSet a ∧ MeasurableSet a' ∧ ∫ x in a, f x ∂μ = ∫ x in a', f' x ∂μ' := by
    rintro a a' (⟨rfl, rfl⟩ | ⟨p, hp, rfl, rfl⟩)
    · simp
    · exact ⟨hp.2.2.2.2.2.1.measurableSet, hp.2.2.2.2.2.2.1.measurableSet, hp.2.2.2.2.2.2.2⟩
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable (fun p : I => ConjugatesOfBall jG rL p.1.1 p.1.2) (fun p => p.2.2.2.2.2.2.1)
  have key := un hfi hfi' P hi hP hTc (fun p : I => ConjugatesOfBall jG rL p.1.1 p.1.2) (fun p : I => ConjugatesOfBall jD rL p.1.1 p.1.2)
    (fun p _ => Or.inr ⟨p.1, p.2, rfl, rfl⟩)
  have e1 : ⋃ p ∈ T, ConjugatesOfBall jG rL p.1.1 p.1.2 = ConjugatesOfBall jG rL y sb ∩ C := by
    rw [hTU]; ext g; simp only [mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨p, hg⟩; exact ⟨(subB p.1 p.2).1 hg, p.2.2.2.2.1 hg⟩
    · rintro ⟨hg, hgC⟩; obtain ⟨p, hp, hgp⟩ := cover g hg hgC; exact ⟨⟨p, hp⟩, hgp⟩
  have e2 : ⋃ p ∈ T, ConjugatesOfBall jD rL p.1.1 p.1.2 = ConjugatesOfBall jD rL y sb ∩ C' := by
    ext g'; simp only [mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨p, -, hg⟩; exact ⟨(subB p.1 p.2).2 hg, p.2.2.2.2.2.1 hg⟩
    · rintro ⟨hg, hgC⟩
      obtain ⟨g, hmg⟩ := fx.ellEx g' (B'ell hg)
      have hgB := (SMp y sb (by rw [sub_self, map_zero]; exact hsb0'.le) le_rfl g g' hmg).2 hg
      have : g ∈ ⋃ p ∈ T, ConjugatesOfBall jG rL p.1.1 p.1.2 := by rw [e1]; exact ⟨hgB, (mC g g' hmg).2 hgC⟩
      simp only [mem_iUnion] at this
      obtain ⟨p, hpT, hgp⟩ := this
      exact ⟨p, hpT, (SMp p.1.1 p.1.2 p.2.2.2.1 p.2.2.1 g g' hmg).1 hgp⟩
  rw [e1, e2] at key; exact key
end SimpleTraceFormula.ConjugationCharts
end
end
section
open scoped Topology ENNReal TensorProduct
open MeasureTheory Filter Polynomial Set
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.ConjugationCharts
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {D : Type} [Ring D] [Algebra (Fv F v) D]
  [FiniteDimensional (Fv F v) D] [TopologicalSpace D] [IsModuleTopology (Fv F v) D]
  [MeasurableSpace (GLv (Fin n) v)] [LG (GLv (Fin n) v)] [MeasurableSpace Dˣ] [LG Dˣ]
theorem integrable_of_locallyConstant_compactSupport {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] (μ : Measure G) [IsTwoSidedHaarMeasure μ]
    {f : G → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) : Measurable f ∧ Integrable f μ :=
  ⟨hf.1.continuous.measurable, hf.1.continuous.integrable_of_hasCompactSupport hf.2⟩
theorem ell_all (qm : QuotientIntegralExistence) (cov : AddHaarDetScaling (Fv F v)) (hOZ : OrbitalIntegralLocallyConstant) (fx : DivisionAlgebraChartHypotheses v n D)
    (emb : ∀ g : GLv (Fin n) v, Ell g → ∃ g' : Dˣ, DefiniteUnitaryGroup.Match (E := F) (w := v) g g')
    (μ : Measure (GLv (Fin n) v)) [IsTwoSidedHaarMeasure μ] (μ' : Measure Dˣ) [IsTwoSidedHaarMeasure μ'] (f : GLv (Fin n) v → ℂ) (f' : Dˣ → ℂ)
    (hfL : IsLocallyConstantCompactSupport₂ f) (hfL' : IsLocallyConstantCompactSupport₂ f')
    (hMt : ∀ g g', DefiniteUnitaryGroup.Match (E := F) (w := v) g g' →
      ∫ x in GLUniformizerDomain v n, f (x⁻¹ * g * x) ∂μ = ∫ x in UniformizerFundamentalDomain v D, f' (x⁻¹ * g' * x) ∂μ') :
    ∫ x in {g | Ell g}, f x ∂μ = ∫ x in {g | IsEllipticRegularDivision v n g}, f' x ∂μ' := by
  classical
  obtain ⟨hfm, hfi⟩ := integrable_of_locallyConstant_compactSupport μ hfL
  obtain ⟨hfm', hfi'⟩ := integrable_of_locallyConstant_compactSupport μ' hfL'
  have ex (g : {g : GLv (Fin n) v // Ell g}) := loc qm cov hOZ fx μ μ' f f' hfL hfL' hfm hfi hfm' hfi' hMt g.1
    (emb g.1 g.2).choose (emb g.1 g.2).choose_spec
  choose B B' hgB oB oB' iB iB' eB eB' mB lB using ex
  let Q : Set (GLv (Fin n) v) → Set Dˣ → Prop := fun a a' => IsOpen a ∧ IsOpen a' ∧
    (∀ x g, x⁻¹ * g * x ∈ a ↔ g ∈ a) ∧ (∀ x g, x⁻¹ * g * x ∈ a' ↔ g ∈ a') ∧ CorrespondUnderMatching a a' ∧
    ∀ C C', IsOpen C → IsOpen C' → (∀ x g, x⁻¹ * g * x ∈ C ↔ g ∈ C) → (∀ x g, x⁻¹ * g * x ∈ C' ↔ g ∈ C') →
      CorrespondUnderMatching C C' → ∫ x in a ∩ C, f x ∂μ = ∫ x in a' ∩ C', f' x ∂μ'
  have hi : ∀ a a' b b', Q a a' → Q b b' → Q (a ∩ b) (a' ∩ b') := by
    rintro a a' b b' ⟨oa, oa', ia, ia', ma, la⟩ ⟨ob, ob', ib, ib', mb, lb⟩
    refine ⟨oa.inter ob, oa'.inter ob', fun x g => by simp [ia, ib], fun x g => by simp [ia', ib'],
      fun g g' h => by simp [ma g g' h, mb g g' h], fun C C' oC oC' iC iC' mC => ?_⟩
    rw [inter_assoc, inter_assoc]
    exact la _ _ (ob.inter oC) (ob'.inter oC') (fun x g => by simp [ib, iC]) (fun x g => by simp [ib', iC'])
      (fun g g' h => by simp [mb g g' h, mC g g' h])
  have hP : ∀ a a', Q a a' → MeasurableSet a ∧ MeasurableSet a' ∧ ∫ x in a, f x ∂μ = ∫ x in a', f' x ∂μ' := by
    rintro a a' ⟨oa, oa', -, -, -, la⟩
    refine ⟨oa.measurableSet, oa'.measurableSet, ?_⟩
    simpa using la univ univ isOpen_univ isOpen_univ (by simp) (by simp) (by simp [CorrespondUnderMatching])
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable B oB
  have key := un hfi hfi' Q hi hP hTc B B' fun i _ => ⟨oB i, oB' i, iB i, iB' i, mB i, lB i⟩
  have e1 : ⋃ i ∈ T, B i = {g | Ell g} := by
    rw [hTU]; ext g; simp only [mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ => eB i hi, fun hg => ⟨⟨g, hg⟩, hgB _⟩⟩
  have e2 : ⋃ i ∈ T, B' i = {g | IsEllipticRegularDivision v n g} := by
    ext g'; simp only [mem_iUnion]
    constructor
    · rintro ⟨i, -, hi⟩; exact eB' i hi
    · intro hg'
      obtain ⟨g, hm⟩ := fx.ellEx g' hg'
      have : g ∈ ⋃ i ∈ T, B i := by rw [e1]; exact fx.matchEll g g' hm
      simp only [mem_iUnion] at this
      obtain ⟨i, hiT, hgi⟩ := this
      exact ⟨i, hiT, (mB i g g' hm).1 hgi⟩
  rw [e1, e2] at key; exact key
theorem c2 (qm : QuotientIntegralExistence) (cov : AddHaarDetScaling (Fv F v)) (hOZ : OrbitalIntegralLocallyConstant) (fx : DivisionAlgebraChartHypotheses v n D)
    (emb : ∀ g : GLv (Fin n) v, Ell g → ∃ g' : Dˣ, DefiniteUnitaryGroup.Match (E := F) (w := v) g g')
    (μ : Measure (GLv (Fin n) v)) [IsTwoSidedHaarMeasure μ] (μ' : Measure Dˣ) [IsTwoSidedHaarMeasure μ'] (f : GLv (Fin n) v → ℂ) (f' : Dˣ → ℂ)
    (hfL : IsLocallyConstantCompactSupport₂ f) (hfL' : IsLocallyConstantCompactSupport₂ f')
    (hMt : ∀ g g', DefiniteUnitaryGroup.Match (E := F) (w := v) g g' →
      ∫ x in GLUniformizerDomain v n, f (x⁻¹ * g * x) ∂μ = ∫ x in UniformizerFundamentalDomain v D, f' (x⁻¹ * g' * x) ∂μ')
    (nG : μ {g : GLv (Fin n) v | ¬ g.val.charpoly.Separable} = 0) (nD : μ' {g : Dˣ | ¬ IsEllipticRegularDivision v n g} = 0)
    (rv : ∫ x in {g : GLv (Fin n) v | g.val.charpoly.Separable ∧ ¬ Ell g}, f x ∂μ = 0) :
    ∫ x, f x ∂μ = ∫ x, f' x ∂μ' := by
  obtain ⟨-, hfi⟩ := integrable_of_locallyConstant_compactSupport μ hfL
  obtain ⟨-, hfi'⟩ := integrable_of_locallyConstant_compactSupport μ' hfL'
  have A1 : ∫ x, f x ∂μ = ∫ x in {g | Ell g}, f x ∂μ := by
    rw [← integral_add_compl fx.ellO.measurableSet hfi]
    have : ∫ x in {g : GLv (Fin n) v | Ell g}ᶜ, f x ∂μ =
        ∫ x in {g : GLv (Fin n) v | g.val.charpoly.Separable ∧ ¬ Ell g}, f x ∂μ := by
      apply setIntegral_congr_set
      have hae : ∀ᵐ x ∂μ, (x : GLv (Fin n) v).val.charpoly.Separable := by
        rw [ae_iff]; exact nG
      filter_upwards [hae] with x hx
      exact propext ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩
    rw [this, rv, add_zero]
  have B1 : ∫ x, f' x ∂μ' = ∫ x in {g | IsEllipticRegularDivision v n g}, f' x ∂μ' := by
    rw [← integral_add_compl fx.isOpen_elliptic.measurableSet hfi',
      setIntegral_measure_zero (s := {g : Dˣ | IsEllipticRegularDivision v n g}ᶜ) _ (by rw [compl_setOf]; exact nD), add_zero]
  rw [A1, B1]
  exact ell_all qm cov hOZ fx emb μ μ' f f' hfL hfL' hMt
end SimpleTraceFormula.ConjugationCharts
end
end
section
open scoped Topology ENNReal
open MeasureTheory Filter Polynomial
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
def NonellipticIntegralVanishing : Prop := QuotientIntegralExistence → LocalAddHaarDetScaling → ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) (n : ℕ), 0 < n →
  ∀ [MeasurableSpace (GLv (Fin n) v)] [LG (GLv (Fin n) v)] (μ : Measure (GLv (Fin n) v)) [IsTwoSidedHaarMeasure μ]
  (f : GLv (Fin n) v → ℂ), IsLocallyConstantCompactSupport₂ f → Van μ f → ∫ x in {g : GLv (Fin n) v | g.val.charpoly.Separable ∧ ¬ Ell g}, f x ∂μ = 0
end SimpleTraceFormula
end
end
section
open scoped Topology ENNReal
open MeasureTheory Filter Polynomial
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
def NonregularNull : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) (n : ℕ), 0 < n →
  ∀ [MeasurableSpace (GLv (Fin n) v)] [LG (GLv (Fin n) v)] (μ : Measure (GLv (Fin n) v)) [IsTwoSidedHaarMeasure μ],
  μ {g : GLv (Fin n) v | ¬ g.val.charpoly.Separable} = 0
def NonellipticDivisionNull : Prop := DivisionAlgebraUnitsProperties → ForAllLocalDivisionAlgebras fun F _ _ v n D _ _ _ _ _ => ∀ [MeasurableSpace Dˣ] [LG Dˣ] (μ' : Measure Dˣ) [IsTwoSidedHaarMeasure μ'],
  μ' {g : Dˣ | ¬ IsEllipticRegularDivision v n g} = 0
end SimpleTraceFormula
end
end
section
open scoped Topology ENNReal TensorProduct
open MeasureTheory Filter Polynomial
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
namespace NonregularNullSet
theorem mb {A : Type} [TopologicalSpace A] {E : Set A} (h : IsClosed E) : MeasurableSet[borel A] E := by
  let _ : MeasurableSpace A := borel A
  have : BorelSpace A := ⟨rfl⟩
  exact h.measurableSet
section dep
variable {K D : Type}
theorem closed_dep [NontriviallyNormedField K] [CompleteSpace K] [Ring D] [Algebra K D] [FiniteDimensional K D]
    [TopologicalSpace D] [IsModuleTopology K D] (n : ℕ) :
    IsClosed {x : D | ¬ LinearIndependent K fun i : Fin n => x ^ (i : ℕ)} := by
  have := IsModuleTopology.isTopologicalRing K D
  let e := (Module.finBasis K D).equivFun
  have he : Continuous e := IsModuleTopology.continuous_of_linearMap (R := K) e.toLinearMap
  have hc : Continuous fun x : D => fun i : Fin n => e (x ^ (i : ℕ)) :=
    continuous_pi fun i => he.comp (continuous_pow _)
  have ho := (isOpen_setOfPred_linearIndependent (𝕜 := K) (E := Fin (Module.finrank K D) → K) (ι := Fin n)).preimage hc
  refine ⟨?_⟩
  convert ho using 1
  ext x
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, Set.mem_preimage]
  exact (LinearMap.linearIndependent_iff e.toLinearMap e.ker (v := fun i : Fin n => x ^ (i : ℕ))).symm
theorem dep_iff [Field K] [Ring D] [Algebra K D] [FiniteDimensional K D] [Nontrivial D] {n : ℕ} {x : D} {q : K[X]}
    (hq : q.Monic) (hd : q.natDegree = n) (hx : aeval x q = 0) :
    (LinearIndependent K fun i : Fin n => x ^ (i : ℕ)) ↔ (minpoly K x).natDegree = n := by
  have hi : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hm := minpoly.monic hi
  have hle : (minpoly K x).natDegree ≤ n := by
    rw [← hd]; exact natDegree_le_natDegree (minpoly.min K x hq hx)
  constructor
  · intro hli
    by_contra hne
    have hlt : (minpoly K x).natDegree < n := lt_of_le_of_ne hle hne
    have h0 := aeval_eq_sum_range' hlt x
    rw [minpoly.aeval, ← Fin.sum_univ_eq_sum_range (fun i => (minpoly K x).coeff i • x ^ i) n] at h0
    have := Fintype.linearIndependent_iff.1 hli (fun i => (minpoly K x).coeff i) h0.symm ⟨_, hlt⟩
    rw [hm.coeff_natDegree] at this
    exact one_ne_zero this
  · intro h
    have := linearIndependent_pow (K := K) x
    rw [h] at this
    exact this
end dep
end NonregularNullSet
theorem nonregularNull_holds : NonregularNull := by
  intro F _ _ v n hn _ _ μ _
  classical
  have : IsModuleTopology (Fv F v) (Matrix (Fin n) (Fin n) (Fv F v)) :=
    inferInstanceAs (IsModuleTopology (Fv F v) (Fin n → Fin n → Fv F v))
  obtain ⟨G, hG⟩ := MonicCharpolyExistence.ex_charpoly (K := Fv F v) (monic_X_pow_sub_C (1 : Fv F v) hn.ne')
    (natDegree_X_pow_sub_C (n := n) (r := (1 : Fv F v)))
  have hGs : G.charpoly.Separable := by
    rw [hG]; exact separable_X_pow_sub_C (1 : Fv F v) (by exact_mod_cast hn.ne') one_ne_zero
  have hres (M : Matrix (Fin n) (Fin n) (Fv F v)) :
      M.charpoly.Separable ↔ resultant M.charpoly (derivative M.charpoly) n (n - 1) ≠ 0 := by
    rw [ConjugationCharts.sep_res M.charpoly_monic (by rw [Matrix.charpoly_natDegree_eq_dim]; simpa using hn),
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  let E : Set (Matrix (Fin n) (Fin n) (Fv F v)) :=
    {x | resultant x.charpoly (derivative x.charpoly) n (n - 1) = 0}
  have hEc : IsClosed E := isClosed_eq ConjugationCharts.res_cont continuous_const
  have key := ConjugationCharts.measure_preimage_eq_zero_of_finite_lines (K := Fv F v) (localAddHaarDetScaling_holds F v) μ E (NonregularNullSet.mb hEc) G fun x =>
    (ConjugationCharts.line_fin hn x G hGs).subset fun t ht h => (hres _).1 h ht
  refine measure_mono_null (fun g hg => ?_) key
  by_contra hc
  exact hg ((hres _).2 hc)
theorem nonellipticDivisionNull_holds : NonellipticDivisionNull := by
  intro hD F _ _ v n D _ _ _ _ _ h0 hdiv descentField1 hrk _ _ μ' _
  classical
  obtain ⟨-, -, -, -, -, -, -, -, hprd, -, -, hdense, -⟩ := hD F v n D h0 hdiv descentField1 hrk
  have : Nontrivial D := Module.nontrivial_of_finrank_pos (R := Fv F v) (by rw [hrk]; positivity)
  let DR : DivisionRing D := DivisionRing.ofIsUnitOrEqZero fun a =>
    (em (a = 0)).elim Or.inr fun h => Or.inl (hdiv a h)
  obtain ⟨ψ⟩ := DefiniteUnitaryGroup.nonempty_baseChange_algEquiv_matrix (E := Fv F v) (B := D) hrk (AlgebraicClosure (Fv F v))
  have hdeg : ∀ {x : D} {q}, DefiniteUnitaryGroup.IsPrd n (Fv F v) x q → q.natDegree = n := fun {x q} hq => by
    have h1 := congrArg natDegree hq.2
    rw [natDegree_pow, LinearMap.charpoly_natDegree, hrk, pow_two] at h1
    exact Nat.eq_of_mul_eq_mul_left h0 h1
  obtain ⟨w, hw⟩ := hdense.nonempty
  obtain ⟨q₀, hq₀⟩ := hprd w.val
  have hq₀m : minpoly (Fv F v) w.val = q₀ := by
    have hi : IsIntegral (Fv F v) w.val := Algebra.IsIntegral.isIntegral _
    exact eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) hq₀.1
      (minpoly.dvd _ _ (ConjugationCharts.aeval_eq_zero_of_reducedCharpoly h0 ψ hq₀)) (by rw [hdeg hq₀]; exact hw.ge) |>.symm
  have hGs : (ψ ((1 : AlgebraicClosure (Fv F v)) ⊗ₜ w.val)).charpoly.Separable := by
    rw [ConjugationCharts.charpoly_psi_one_tmul h0 ψ hq₀, ← hq₀m]
    exact (minpoly.irreducible (Algebra.IsIntegral.isIntegral _)).separable.map
  have hfin := fun x : D => ConjugationCharts.line_fin h0 (ψ ((1 : AlgebraicClosure (Fv F v)) ⊗ₜ x)) _ hGs
  let E : Set D := {x | ¬ LinearIndependent (Fv F v) fun i : Fin n => x ^ (i : ℕ)}
  have hE : ∀ {x : D} {q}, DefiniteUnitaryGroup.IsPrd n (Fv F v) x q → (x ∈ E ↔ (minpoly (Fv F v) x).natDegree ≠ n) := fun {x q} hq =>
    not_congr (NonregularNullSet.dep_iff hq.1 (hdeg hq) (ConjugationCharts.aeval_eq_zero_of_reducedCharpoly h0 ψ hq))
  have key := ConjugationCharts.measure_preimage_eq_zero_of_finite_lines (K := Fv F v) (localAddHaarDetScaling_holds F v) μ' E (NonregularNullSet.mb (NonregularNullSet.closed_dep n)) w.val fun x => by
    refine ((hfin x).preimage (algebraMap (Fv F v) (AlgebraicClosure (Fv F v))).injective.injOn).subset fun t ht hs => ?_
    obtain ⟨q, hq⟩ := hprd (x + t • w.val)
    have e0 : (1 : AlgebraicClosure (Fv F v)) ⊗ₜ[Fv F v] (x + t • w.val) = (1 : AlgebraicClosure (Fv F v)) ⊗ₜ x +
        algebraMap (Fv F v) (AlgebraicClosure (Fv F v)) t • (1 : AlgebraicClosure (Fv F v)) ⊗ₜ[Fv F v] w.val := by
      rw [TensorProduct.tmul_add, TensorProduct.smul_tmul', smul_eq_mul, mul_one, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul]
    have e : ψ ((1 : AlgebraicClosure (Fv F v)) ⊗ₜ x) + algebraMap _ (AlgebraicClosure (Fv F v)) t •
        ψ ((1 : AlgebraicClosure (Fv F v)) ⊗ₜ w.val) = ψ ((1 : AlgebraicClosure (Fv F v)) ⊗ₜ (x + t • w.val)) := by
      rw [e0, map_add, map_smul]
    have hs' : (ψ ((1 : AlgebraicClosure (Fv F v)) ⊗ₜ (x + t • w.val))).charpoly.Separable := by
      rw [← e]; exact hs
    rw [ConjugationCharts.charpoly_psi_one_tmul h0 ψ hq] at hs'
    have hqs : q.Separable := (separable_map _).1 hs'
    exact (hE hq).1 ht (by rw [ConjugationCharts.minpoly_eq h0 ψ hq hqs (hdeg hq), hdeg hq])
  refine measure_mono_null (fun g hg => ?_) key
  obtain ⟨q, hq⟩ := hprd g.val
  exact (hE hq).2 hg
end SimpleTraceFormula
end
end
