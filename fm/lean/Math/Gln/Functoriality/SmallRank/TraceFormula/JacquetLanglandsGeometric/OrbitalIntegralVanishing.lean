import Gln.Functoriality.SmallRank.TraceFormula.GeometricComparison.RegularElements
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.AdelicGeneralLinearGroup
import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglandsGeometric.Statement
section
open scoped Topology ENNReal
open MeasureTheory Filter
open SimpleTraceFormula (ElementCentralizer IsTwistedConjProperMod qm Inv QuotientIntegralTransport QuotientIntegralExistence IsTwoSidedHaarMeasure LG CptMod)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.OrbitalIntegralVanishing
open Subgroup (mem_centralizer_singleton_iff)
section tor
variable {G A B : Type} [Group G] [Group A] [Group B] [TopologicalSpace G] [TopologicalSpace A] [TopologicalSpace B]
  [IsTopologicalGroup G] [IsTopologicalGroup A] [IsTopologicalGroup B] (e : G ≃ₜ* A × B) (g : G)
def sT : ElementCentralizer g ≃ₜ* ElementCentralizer (e g).1 × ElementCentralizer (e g).2 where
  toFun t := by
    have h : e t * e g = e g * e t := by rw [← map_mul, ← map_mul, mem_centralizer_singleton_iff.1 t.2]
    exact (⟨(e t).1, mem_centralizer_singleton_iff.2 (congrArg (·.1) h)⟩,
      ⟨(e t).2, mem_centralizer_singleton_iff.2 (congrArg (·.2) h)⟩)
  invFun t := ⟨e.symm (t.1.1, t.2.1), mem_centralizer_singleton_iff.2 (e.injective (by
    rw [map_mul, map_mul, e.apply_symm_apply]
    exact Prod.ext (mem_centralizer_singleton_iff.1 t.1.2) (mem_centralizer_singleton_iff.1 t.2.2)))⟩
  left_inv t := Subtype.ext (by simp)
  right_inv t := by simp
  map_mul' s t := by ext <;> simp
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_ <;> refine Continuous.subtype_mk ?_ _ <;> fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk (e.symm.continuous.comp ?_) _; fun_prop
theorem sT_fst (t : ElementCentralizer g) : ((sT e g t).1 : A) = (e t).1 := rfl
theorem sT_snd (t : ElementCentralizer g) : ((sT e g t).2 : B) = (e t).2 := rfl
theorem sT_symm (p : ElementCentralizer (e g).1 × ElementCentralizer (e g).2) : e ((sT e g).symm p).1 = (p.1.1, p.2.1) := by
  have h := (sT e g).apply_symm_apply p
  exact Prod.ext (by rw [← sT_fst, h]) (by rw [← sT_snd, h])
theorem prp_Cz_fst (h : IsTwistedConjProperMod (ElementCentralizer g).subtype id g) : IsTwistedConjProperMod (ElementCentralizer (e g).1).subtype id (e g).1 := by
  intro Q hQ
  obtain ⟨Q₀, hQ₀, hx⟩ := h _ ((hQ.prod (isCompact_singleton (x := (e g).2))).image
    (show Continuous fun p : A × B => e.symm p from e.symm.continuous))
  refine ⟨(fun y => (e y).1) '' Q₀, hQ₀.image (by fun_prop), fun x hx' => ?_⟩
  obtain ⟨t, q, hq, r⟩ := hx (e.symm (x, 1)) ⟨(x⁻¹ * (e g).1 * x, (e g).2), ⟨hx', rfl⟩, e.injective (by
    simp only [map_mul, map_inv, id, e.apply_symm_apply]
    exact Prod.ext (by simp) (by simp))⟩
  refine ⟨(sT e g t).1, (e q).1, ⟨q, hq, rfl⟩, ?_⟩
  have := congrArg (fun z => (e z).1) r
  simpa [map_mul, sT_fst] using this
theorem prp_Cz_snd (h : IsTwistedConjProperMod (ElementCentralizer g).subtype id g) : IsTwistedConjProperMod (ElementCentralizer (e g).2).subtype id (e g).2 := by
  intro Q hQ
  obtain ⟨Q₀, hQ₀, hx⟩ := h _ (((isCompact_singleton (x := (e g).1)).prod hQ).image
    (show Continuous fun p : A × B => e.symm p from e.symm.continuous))
  refine ⟨(fun y => (e y).2) '' Q₀, hQ₀.image (by fun_prop), fun x hx' => ?_⟩
  obtain ⟨t, q, hq, r⟩ := hx (e.symm (1, x)) ⟨((e g).1, x⁻¹ * (e g).2 * x), ⟨rfl, hx'⟩, e.injective (by
    simp only [map_mul, map_inv, id, e.apply_symm_apply]
    exact Prod.ext (by simp) (by simp))⟩
  refine ⟨(sT e g t).2, (e q).2, ⟨q, hq, rfl⟩, ?_⟩
  have := congrArg (fun z => (e z).2) r
  simpa [map_mul, sT_snd] using this
theorem comm_fst (h : ∀ a ∈ ElementCentralizer g, ∀ b ∈ ElementCentralizer g, a * b = b * a) (x y : ElementCentralizer (e g).1) : x * y = y * x := by
  have := congrArg e (h _ ((sT e g).symm (x, 1)).2 _ ((sT e g).symm (y, 1)).2)
  simp only [map_mul, sT_symm] at this
  exact Subtype.ext (congrArg Prod.fst this)
theorem comm_snd (h : ∀ a ∈ ElementCentralizer g, ∀ b ∈ ElementCentralizer g, a * b = b * a) (x y : ElementCentralizer (e g).2) : x * y = y * x := by
  have := congrArg e (h _ ((sT e g).symm (1, x)).2 _ ((sT e g).symm (1, y)).2)
  simp only [map_mul, sT_symm] at this
  exact Subtype.ext (congrArg Prod.snd this)
end tor
theorem isClosed_centralizer_of_continuousMul {G : Type} [Group G] [TopologicalSpace G] [T2Space G] [ContinuousMul G] (g : G) :
    IsClosed ((ElementCentralizer g : Subgroup G) : Set G) := by
  have : ((ElementCentralizer g : Subgroup G) : Set G) = {x | x * g = g * x} := by
    ext x
    simp [mem_centralizer_singleton_iff]
  rw [this]
  exact isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
section meas
variable {H A B : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H]
  [Group A] [TopologicalSpace A] [MeasurableSpace A] [LG A]
  [Group B] [TopologicalSpace B] [MeasurableSpace B] [LG B]
theorem right_snd (e : H ≃ₜ* A × B) (μ : Measure H) [IsTwoSidedHaarMeasure μ] (μ₁ : Measure A) [μ₁.IsHaarMeasure] (μ₂ : Measure B)
    [μ₂.IsHaarMeasure] : μ₂.IsMulRightInvariant := by
  have := SimpleTraceFormula.JacquetLanglandsGeometricSide.isTwoSidedHaarMeasure_map e μ
  have hc := Measure.isMulLeftInvariant_eq_smul (μ₁.prod μ₂) (μ.map e)
  have hr : (μ₁.prod μ₂).IsMulRightInvariant := by rw [hc]; infer_instance
  refine ⟨fun g => Measure.ext fun S hS => ?_⟩
  obtain ⟨C, hC, hC1⟩ := exists_compact_mem_nhds (1 : A)
  have h0 : μ₁ C ≠ 0 := (Measure.measure_pos_of_mem_nhds μ₁ hC1).ne'
  have h1 : μ₁ C ≠ ⊤ := hC.measure_lt_top.ne
  have hm : Measurable fun x : B => x * g := measurable_mul_const g
  have e1 := congrArg (fun m : Measure (A × B) => m (C ×ˢ S)) (map_mul_right_eq_self (μ₁.prod μ₂) ((1 : A), g))
  have hpre : (fun x : A × B => x * ((1 : A), g)) ⁻¹' (C ×ˢ S) = C ×ˢ ((fun x : B => x * g) ⁻¹' S) := by
    ext x
    simp
  rw [Measure.map_apply (measurable_mul_const _) (hC.measurableSet.prod hS), hpre, Measure.prod_prod,
    Measure.prod_prod] at e1
  rw [Measure.map_apply hm hS]
  exact (ENNReal.mul_right_inj h0 h1).1 e1
theorem int_W {T : Type} [Group T] [TopologicalSpace T] [MeasurableSpace T] [LG T] (hQM : QuotientIntegralExistence) (ν : Measure T) [IsTwoSidedHaarMeasure ν]
    (μ : Measure H) [IsTwoSidedHaarMeasure μ] (i : T →* H) (hi : Topology.IsClosedEmbedding i) (δ : H) (R V : H → ℂ) (hR : Continuous R)
    (hs : HasCompactSupport R) (hV : Continuous V) (vV : Inv i V) (h : ∀ t, (i t)⁻¹ * δ * i t = δ)
    (hp : IsTwistedConjProperMod i id δ) : Integrable (fun x => R (x⁻¹ * δ * x) * V x) (qm i ν μ) := by
  set P : H → ℂ := fun x => R (x⁻¹ * δ * x) * V x with hP
  have cP : Continuous P := (hR.comp (by fun_prop)).mul hV
  have vP : Inv i P := fun t x => by
    have := SimpleTraceFormula.GeometricComparison.inv_tw i (MonoidHom.id H) δ R h t x
    simp only [MonoidHom.id_apply] at this
    simp only [hP, this, vV t x]
  obtain ⟨Q, hQ, hx⟩ := hp _ hs
  have sup : ∀ x, P x ≠ 0 → ∃ t, ∃ q ∈ Q, x = i t * q := fun x h0 => hx x (subset_tsupport R
    (left_ne_zero_of_mul h0))
  obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn (f := P) cP.continuousOn
  refine (hQM T H ν μ i hi).2.2.1 P cP.measurable vP ⟨max C 0, fun x => ?_⟩ ⟨Q, hQ, fun x h0 => sup x h0⟩
  by_cases h0 : P x = 0
  · simp [h0]
  · obtain ⟨t, q, hq, rfl⟩ := sup x h0
    rw [vP t q]
    exact (hC q hq).trans (le_max_left _ _)
theorem split_zero (hQT : QuotientIntegralTransport) (e : H ≃ₜ* A × B) (δ : H) [LG (ElementCentralizer δ)] [LG (ElementCentralizer (e δ).1)] [LG (ElementCentralizer (e δ).2)]
    (μ : Measure H) [IsTwoSidedHaarMeasure μ] (ν : Measure (ElementCentralizer δ)) [IsTwoSidedHaarMeasure ν] (μ₁ : Measure A) [IsTwoSidedHaarMeasure μ₁] (μ₂ : Measure B) [IsTwoSidedHaarMeasure μ₂]
    (ν₁ : Measure (ElementCentralizer (e δ).1)) [IsTwoSidedHaarMeasure ν₁] (ν₂ : Measure (ElementCentralizer (e δ).2)) [IsTwoSidedHaarMeasure ν₂]
    (h₀ : Topology.IsClosedEmbedding (ElementCentralizer δ).subtype) (h₁ : Topology.IsClosedEmbedding (ElementCentralizer (e δ).1).subtype)
    (h₂ : Topology.IsClosedEmbedding (ElementCentralizer (e δ).2).subtype) (F₁ : A → ℂ) (F₂ : B → ℂ) (m₁ : Measurable F₁)
    (m₂ : Measurable F₂) (v₁ : Inv (ElementCentralizer (e δ).1).subtype F₁) (v₂ : Inv (ElementCentralizer (e δ).2).subtype F₂)
    (i₁ : Integrable F₁ (qm (ElementCentralizer (e δ).1).subtype ν₁ μ₁)) (i₂ : Integrable F₂ (qm (ElementCentralizer (e δ).2).subtype ν₂ μ₂))
    (z : ∫ x, F₁ x ∂qm (ElementCentralizer (e δ).1).subtype ν₁ μ₁ = 0) :
    ∫ x, F₁ (e x).1 * F₂ (e x).2 ∂qm (ElementCentralizer δ).subtype ν μ = 0 := by
  let i' := (ElementCentralizer (e δ).1).subtype.prodMap (ElementCentralizer (e δ).2).subtype
  have hi' : Topology.IsClosedEmbedding i' := h₁.prodMap h₂
  let s := sT e δ
  have := SimpleTraceFormula.JacquetLanglandsGeometricSide.isTwoSidedHaarMeasure_map s ν
  have := SimpleTraceFormula.JacquetLanglandsGeometricSide.isTwoSidedHaarMeasure_map e μ
  have hc := Measure.isMulLeftInvariant_eq_smul (ν.map s) (ν₁.prod ν₂)
  have hc' := Measure.isMulLeftInvariant_eq_smul (μ.map e) (μ₁.prod μ₂)
  have c0 := (Measure.haarScalarFactor_pos_of_isHaarMeasure (ν.map s) (ν₁.prod ν₂)).ne'
  have c0' := (Measure.haarScalarFactor_pos_of_isHaarMeasure (μ.map e) (μ₁.prod μ₂)).ne'
  let Φ : A × B → ℂ := fun y => F₁ y.1 * F₂ y.2
  have vΦ : Inv i' Φ := SimpleTraceFormula.GeometricComparison.inv_prod v₁ v₂
  have mΦ : Measurable Φ := (m₁.comp measurable_fst).mul (m₂.comp measurable_snd)
  have q1 := ((hQT (ElementCentralizer δ) H ν μ (ElementCentralizer δ).subtype h₀ (ElementCentralizer (e δ).1 × ElementCentralizer (e δ).2) (A × B) (ν₁.prod ν₂) (μ₁.prod μ₂) i' hi').1
    s.toHomeomorph.toMeasurableEquiv e.toHomeomorph.toMeasurableEquiv _ _ c0 c0' hc hc' (fun t x => by
      change e (t.1 * x) = i' (s t) * e x
      rw [map_mul]
      rfl) Φ mΦ vΦ).2
  have q3 := ((hQT _ A ν₁ μ₁ _ h₁ _ B ν₂ μ₂ _ h₂).2.2 F₁ F₂ m₁ v₁ m₂ v₂ i₁ i₂).2
  have e0 : ∫ x, Φ x ∂qm i' (ν₁.prod ν₂) (μ₁.prod μ₂) = 0 := by
    simp only [Φ]
    rw [q3, z, zero_mul]
  rw [e0, mul_zero] at q1
  have := (mul_eq_zero.1 q1).resolve_left (by exact_mod_cast c0)
  exact this
end meas
end QuaternionJacquetLanglands.OrbitalIntegralVanishing
end
end
section
open scoped ComplexConjugate Classical ENNReal SimpleTraceFormula
open MeasureTheory Filter Matrix Complex NumberField Polynomial Topology
open SimpleTraceFormula (ElementCentralizer IsTwistedConjProperMod qm Inv LG IsTwoSidedHaarMeasure IsLocallyConstantCompactSupport₂)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ jR)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.OrbitalIntegralVanishing
open Subgroup (mem_centralizer_singleton_iff)
section scale
variable {L : Type} [Field L]
lemma charpoly_smul_fin_two (A : Matrix (Fin 2) (Fin 2) L) {c : L} (hc : c ≠ 0) :
    (c • A).charpoly = C (c ^ 2) * A.charpoly.comp (C c⁻¹ * X) := by
  have h : (C c * C c⁻¹ : L[X]) = 1 := by rw [← C_mul, mul_inv_cancel₀ hc, C_1]
  rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two, Matrix.trace_smul, Matrix.det_smul]
  simp only [add_comp, sub_comp, mul_comp, X_pow_comp, C_comp, X_comp, smul_eq_mul, Fintype.card_fin, C_mul, C_pow]
  linear_combination (-(X ^ 2 * (1 + C c * C c⁻¹)) + C A.trace * X * C c) * h
lemma sep_scale {A : Matrix (Fin 2) (Fin 2) L} {c : L} (hc : c ≠ 0) (h : A.charpoly.Separable) :
    (c • A).charpoly.Separable := by
  have h1 : (C c * C c⁻¹ : L[X]) = 1 := by rw [← C_mul, mul_inv_cancel₀ hc, C_1]
  obtain ⟨u, v, huv⟩ := Polynomial.separable_def _ |>.1 h
  set q : L[X] := C c⁻¹ * X with hq
  have e := congrArg (fun p : L[X] => p.comp q) huv
  simp only [add_comp, mul_comp, one_comp] at e
  rw [Polynomial.separable_def, charpoly_smul_fin_two A hc, derivative_C_mul, derivative_comp]
  have dq : derivative q = C c⁻¹ := by simp [hq]
  rw [dq]
  refine ⟨C c⁻¹ ^ 2 * u.comp q, C c⁻¹ * v.comp q, ?_⟩
  rw [C_pow]
  calc _ = (C c * C c⁻¹) ^ 2 * (u.comp q * A.charpoly.comp q + v.comp q * (derivative A.charpoly).comp q) := by ring
    _ = 1 := by rw [h1, e]; simp
lemma red_scale {A : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ} (hc : c ≠ 0) (h : ¬ Irreducible A.charpoly) :
    ¬ Irreducible (c • A).charpoly := by
  have dA : ∀ B : Matrix (Fin 2) (Fin 2) ℝ, B.charpoly.natDegree = 2 := fun B => by
    simpa using Matrix.charpoly_natDegree_eq_dim B
  have hr : A.charpoly.roots ≠ 0 := fun h0 => h
    (((Matrix.charpoly_monic A).irreducible_iff_roots_eq_zero_of_degree_le_three (by have := dA A; omega)
      (by have := dA A; omega)).2 h0)
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hr
  have hroot : A.charpoly.IsRoot a := (Polynomial.mem_roots'.1 ha).2
  intro hi
  have h0 := ((Matrix.charpoly_monic (c • A)).irreducible_iff_roots_eq_zero_of_degree_le_three
    (by have := dA (c • A); omega) (by have := dA (c • A); omega)).1 hi
  have h2 : (c • A).charpoly.IsRoot (c * a) := by
    rw [Polynomial.IsRoot.def, charpoly_smul_fin_two A hc, eval_mul, eval_comp]
    simp only [eval_mul, eval_C, eval_X]
    rw [inv_mul_cancel_left₀ hc, hroot.eq_zero, mul_zero]
  have := (Polynomial.mem_roots (Matrix.charpoly_monic (c • A)).ne_zero).2 h2
  rw [h0] at this
  simp at this
lemma scal_val (g : GL (Fin 2) L) (c : Lˣ) : (g * GeneralLinearGroup.scalar _ c).val = (c : L) • g.val := by
  ext i j
  simp [Matrix.mul_apply, Matrix.diagonal_apply, mul_comm]
end scale
variable {F : Type} [Field F] [NumberField F]
def pW (u : RP F) : AdelicGL2₂ F →* RealGL2 := (Pi.evalMonoidHom _ u).comp ((MonoidHom.fst _ _).comp (MonoidHom.fst _ _))
lemma pW_eq_infinite_component (u : RP F) (x : AdelicGL2₂ F) : pW u x = x.1.1 u := rfl
lemma pW_jR_self (w : RP F) (a : RealGL2) : pW w (jR w a) = a := by
  show (Pi.mulSingle w a : RP F → RealGL2) w = a
  exact Pi.mulSingle_eq_same _ _
def TrivialAtRealPlace (w : RP F) : Subgroup (AdelicGL2₂ F) := (pW w).ker
lemma mem_trivialAtRealPlace_iff {w : RP F} {y : AdelicGL2₂ F} : y ∈ TrivialAtRealPlace w ↔ y.1.1 w = 1 := MonoidHom.mem_ker
lemma jR_component_of_ne {w u : RP F} (h : u ≠ w) (a : RealGL2) : (jR w a).1.1 u = 1 := by
  show (Pi.mulSingle w a : RP F → RealGL2) u = 1
  exact Pi.mulSingle_eq_of_ne h _
lemma realPlaceInclusion_comm_of_trivialAtRealPlace (w : RP F) (a : RealGL2) {y : AdelicGL2₂ F} (hy : y ∈ TrivialAtRealPlace w) : jR w a * y = y * jR w a := by
  have h1 : (jR w a).1.2 = 1 := rfl
  have h2 : (jR w a).2 = 1 := rfl
  refine Prod.ext (Prod.ext (funext fun u => ?_) ?_) ?_
  · show (jR w a).1.1 u * y.1.1 u = y.1.1 u * (jR w a).1.1 u
    by_cases h : u = w
    · subst h
      rw [mem_trivialAtRealPlace_iff.1 hy, one_mul, mul_one]
    · rw [jR_component_of_ne h, one_mul, mul_one]
  · show (jR w a).1.2 * y.1.2 = y.1.2 * (jR w a).1.2
    rw [h1, one_mul, mul_one]
  · show (jR w a).2 * y.2 = y.2 * (jR w a).2
    rw [h2, one_mul, mul_one]
variable [LG (AdelicGL2₂ F)] (w : RP F)
lemma continuous_realPlaceInclusion_adelic : Continuous (jR w : RealGL2 → AdelicGL2₂ F) := by
  have : (jR w : RealGL2 → AdelicGL2₂ F) = (fun a => ((Pi.mulSingle w a, 1), 1) : RealGL2 → AdelicGL2₂ F) := rfl
  rw [this]
  refine Continuous.prodMk (Continuous.prodMk ?_ continuous_const) continuous_const
  exact continuous_mulSingle (A := fun _ : RP F => RealGL2) w
lemma continuous_realPlaceProjection : Continuous (pW w : AdelicGL2₂ F → RealGL2) :=
  (continuous_apply w).comp (continuous_fst.comp continuous_fst)
lemma isClosed_KW : IsClosed ((TrivialAtRealPlace w : Subgroup (AdelicGL2₂ F)) : Set (AdelicGL2₂ F)) := by
  have : ((TrivialAtRealPlace w : Subgroup (AdelicGL2₂ F)) : Set (AdelicGL2₂ F)) = pW w ⁻¹' {1} := by
    ext y
    exact MonoidHom.mem_ker
  rw [this]
  exact isClosed_singleton.preimage (continuous_realPlaceProjection w)
def eW : AdelicGL2₂ F ≃ₜ* RealGL2 × TrivialAtRealPlace w where
  toFun x := (x.1.1 w, ⟨(jR w (x.1.1 w))⁻¹ * x, by
    show pW w _ = 1
    rw [map_mul, map_inv, pW_jR_self, pW_eq_infinite_component, inv_mul_cancel]⟩)
  invFun p := jR w p.1 * p.2.1
  left_inv x := by simp
  right_inv p := by
    have h : (jR w p.1 * p.2.1).1.1 w = p.1 := by
      rw [← pW_eq_infinite_component, map_mul, pW_jR_self, (MonoidHom.mem_ker.1 p.2.2 : pW w p.2.1 = 1), mul_one]
    refine Prod.ext h (Subtype.ext ?_)
    show (jR w ((jR w p.1 * p.2.1).1.1 w))⁻¹ * (jR w p.1 * p.2.1) = p.2.1
    rw [h, inv_mul_cancel_left]
  map_mul' x y := by
    refine Prod.ext rfl (Subtype.ext ?_)
    have hx : (jR w (x.1.1 w))⁻¹ * x ∈ TrivialAtRealPlace w := by
      show pW w _ = 1
      rw [map_mul, map_inv, pW_jR_self, pW_eq_infinite_component, inv_mul_cancel]
    show (jR w (x.1.1 w * y.1.1 w))⁻¹ * (x * y) = (jR w (x.1.1 w))⁻¹ * x * ((jR w (y.1.1 w))⁻¹ * y)
    have c := realPlaceInclusion_comm_of_trivialAtRealPlace w (y.1.1 w)⁻¹ hx
    rw [map_inv] at c
    rw [map_mul]
    calc (jR w (x.1.1 w) * jR w (y.1.1 w))⁻¹ * (x * y)
        = (jR w (y.1.1 w))⁻¹ * ((jR w (x.1.1 w))⁻¹ * x) * y := by group
      _ = (jR w (x.1.1 w))⁻¹ * x * (jR w (y.1.1 w))⁻¹ * y := by rw [c]
      _ = _ := by group
  continuous_toFun := by
    refine Continuous.prodMk (continuous_realPlaceProjection w) (Continuous.subtype_mk ?_ _)
    exact ((continuous_realPlaceInclusion_adelic w).comp (continuous_realPlaceProjection w)).inv.mul continuous_id
  continuous_invFun := ((continuous_realPlaceInclusion_adelic w).comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
lemma eW_fst_eq_component (x : AdelicGL2₂ F) : (eW w x).1 = x.1.1 w := rfl
lemma eW_snd_eq_jR_inv_mul (x : AdelicGL2₂ F) : (eW w x).2.1 = (jR w (x.1.1 w))⁻¹ * x := rfl
lemma eW_snd_component_of_ne {u : RP F} (h : u ≠ w) (x : AdelicGL2₂ F) : (eW w x).2.1.1.1 u = x.1.1 u := by
  rw [eW_snd_eq_jR_inv_mul]
  show ((jR w (x.1.1 w))⁻¹).1.1 u * x.1.1 u = x.1.1 u
  have : ((jR w (x.1.1 w))⁻¹).1.1 u = ((jR w (x.1.1 w)).1.1 u)⁻¹ := rfl
  rw [this, jR_component_of_ne h, inv_one, one_mul]
lemma eW_finite_component (x : AdelicGL2₂ F) : (eW w x).2.1.2 = x.2 := by
  rw [eW_snd_eq_jR_inv_mul]
  show ((jR w (x.1.1 w))⁻¹).2 * x.2 = x.2
  have : ((jR w (x.1.1 w))⁻¹).2 = ((jR w (x.1.1 w)).2)⁻¹ := rfl
  rw [this, show (jR w (x.1.1 w)).2 = 1 from rfl, inv_one, one_mul]
lemma realPlaceDecomposition_of_trivialAtRealPlace (y : TrivialAtRealPlace w) : eW w y.1 = (1, y) := by
  have h : y.1.1.1 w = 1 := mem_trivialAtRealPlace_iff.1 y.2
  refine Prod.ext h (Subtype.ext ?_)
  rw [eW_snd_eq_jR_inv_mul, h, map_one, inv_one, one_mul]
lemma eW_away_part_mul_jR (x : AdelicGL2₂ F) : (eW w x).2.1 * jR w (x.1.1 w) = x := by
  rw [← realPlaceInclusion_comm_of_trivialAtRealPlace w _ (eW w x).2.2, eW_snd_eq_jR_inv_mul, mul_inv_cancel_left]
def FactorsAwayFromPlace (φ : RP F → RealGL2 → ℂ) (f : FiniteAdelicGL2 F → ℂ) (y : TrivialAtRealPlace w) : ℂ := (∏ u ∈ Finset.univ.erase w, φ u (y.1.1.1 u)) * f y.1.2
lemma pureTensor_eq_mul_factorsAwayFromPlace (φ : RP F → RealGL2 → ℂ) (f : FiniteAdelicGL2 F → ℂ) (z : AdelicGL2₂ F) :
    tn φ f z = φ w (eW w z).1 * FactorsAwayFromPlace w φ f (eW w z).2 := by
  simp only [tn, FactorsAwayFromPlace, eW_finite_component, eW_fst_eq_component]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w), mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun u hu => by rw [eW_snd_component_of_ne w (Finset.ne_of_mem_erase hu)]
lemma continuous_factorsAwayFromPlace {φ : RP F → RealGL2 → ℂ} {f : FiniteAdelicGL2 F → ℂ} (hφ : ∀ u, Continuous (φ u)) (hf : Continuous f) :
    Continuous (FactorsAwayFromPlace w φ f) := by
  refine (continuous_finsetProd _ fun u _ => (hφ u).comp ?_).mul (hf.comp ?_)
  · exact (continuous_apply u).comp (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))
  · exact continuous_snd.comp continuous_subtype_val
lemma hasCompactSupport_Rr [IsEmpty (CP F)] {φ : RP F → RealGL2 → ℂ} {f : FiniteAdelicGL2 F → ℂ} (hφ : ∀ u, HasCompactSupport (φ u))
    (hf : HasCompactSupport f) : HasCompactSupport (FactorsAwayFromPlace w φ f) := by
  let Cs : Set (AdelicGL2₂ F) := ((Set.univ.pi fun u => if u = w then {1} else tsupport (φ u)) ×ˢ Set.univ) ×ˢ tsupport f
  have hC : IsCompact Cs := by
    refine ((isCompact_univ_pi fun u => ?_).prod (Set.subsingleton_of_subsingleton.isCompact)).prod hf
    by_cases h : u = w
    · simp [h]
    · simp only [if_neg h]
      exact hφ u
  have t3 : T2Space (TrivialAtRealPlace w) := (LG.sub _ (isClosed_KW w)).toT2Space
  have t4 : R1Space (TrivialAtRealPlace w) := T2Space.r1Space
  refine HasCompactSupport.intro ((isClosed_KW w).isClosedEmbedding_subtypeVal.isCompact_preimage hC) fun y hy => ?_
  by_contra h0
  apply hy
  have h1 := left_ne_zero_of_mul h0
  have h2 := right_ne_zero_of_mul h0
  refine ⟨⟨fun u _ => ?_, trivial⟩, subset_tsupport f h2⟩
  by_cases h : u = w
  · subst h
    simpa using mem_trivialAtRealPlace_iff.1 y.2
  · simp only [if_neg h]
    exact subset_tsupport _ (Finset.prod_ne_zero_iff.1 h1 u (by simp [h]))
end QuaternionJacquetLanglands.OrbitalIntegralVanishing
end
end
section
open scoped ComplexConjugate Classical ENNReal SimpleTraceFormula
open MeasureTheory Filter Matrix Complex NumberField Polynomial Topology
open SimpleTraceFormula (ElementCentralizer IsTwistedConjProperMod qm Inv LG IsTwoSidedHaarMeasure IsLocallyConstantCompactSupport₂ TwistedOrbitalIntegral₂)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ jR)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.OrbitalIntegralVanishing
open Subgroup (mem_centralizer_singleton_iff)
variable {F : Type} [Field F] [NumberField F]
lemma latticeElement_realComponent_eq_smul (γ : GL (Fin 2) F) (k : ℤ) (u : RP F) :
    ∃ c : ℝ, c ≠ 0 ∧ ((el γ k).1.1 u).val = c • γ.val.map (AutomorphicRepresentationsGL.reE u) := by
  let z : ℝˣ := Units.mk0 (Real.exp (Real.log 2)) (Real.exp_ne_zero _)
  have h : (el γ k).1.1 u = GeneralLinearGroup.map (AutomorphicRepresentationsGL.reE u) γ * GeneralLinearGroup.scalar _ (z ^ k) := by
    show pW u (rationalToAdelicGL₄ F _ γ * AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (Real.log 2)) ^ k) = _
    rw [map_mul, map_zpow, map_zpow]
    rfl
  refine ⟨((z ^ k : ℝˣ) : ℝ), Units.ne_zero _, ?_⟩
  rw [h, scal_val]
  rfl
lemma el_finite_component_eq_ratG (γ : GL (Fin 2) F) (k : ℤ) : (el γ k).2 = (rationalToAdelicGL₄ F _ γ).2 := by
  show (MonoidHom.snd _ _) (rationalToAdelicGL₄ F _ γ * AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (Real.log 2)) ^ k) = _
  rw [map_mul, map_zpow]
  have : MonoidHom.snd _ _ (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (Real.log 2)) : AdelicGL2₂ F) = 1 := map_one (GeneralLinearGroup.scalar (Fin 2))
  rw [this, _root_.one_zpow, mul_one]
  rfl
lemma eval0 (γ : GL (Fin 2) F) : γ.val.charpoly.eval 0 ≠ 0 := by
  rw [eval_charpoly, map_zero, zero_sub, det_neg]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) ((isUnit_iff_isUnit_det _).1 γ.isUnit).ne_zero
theorem prp_and_centralizer_comm_finite_component (hAP : SimpleTraceFormula.AdelicToriProperties) {γ : GL (Fin 2) F} (hsep : γ.val.charpoly.Separable) :
    IsTwistedConjProperMod (ElementCentralizer (rationalToAdelicGL₄ F (Fin 2) γ).2).subtype id (rationalToAdelicGL₄ F (Fin 2) γ).2 ∧
    ∀ a ∈ ElementCentralizer (rationalToAdelicGL₄ F (Fin 2) γ).2, ∀ b ∈ ElementCentralizer (rationalToAdelicGL₄ F (Fin 2) γ).2, a * b = b * a := by
  have mem : ∀ g : SimpleTraceFormula.GF F 2, g ∈ SimpleTraceFormula.FiniteAdelicGLAwayFrom₂ 2 (∅ : Finset (Pl F)) := fun g => by simp [SimpleTraceFormula.FiniteAdelicGLAwayFrom₂]
  set G := (rationalToAdelicGL₄ F (Fin 2) γ).2 with hG
  set G2 : SimpleTraceFormula.FiniteAdelicGLAwayFrom₂ 2 (∅ : Finset (Pl F)) := ⟨G, mem _⟩
  have A1 := (hAP F 2 two_pos).1 ∅ γ.val.charpoly G2 hsep (eval0 γ) (fun w _ => by
      rw [show (SimpleTraceFormula.cp w G2.1).val = γ.val.map (algebraMap F (Fv F w)) from rfl, charpoly_map])
  have hcl : IsClosed (SimpleTraceFormula.FiniteAdelicGLAwayFrom₂ 2 (∅ : Finset (Pl F)) : Set (SimpleTraceFormula.GF F 2)) := by
    convert isClosed_univ
    ext g
    simp [mem]
  refine ⟨fun Q hQ => ?_, fun a ha b hb => ?_⟩
  · obtain ⟨Q2, hQ2, e2⟩ := A1.1 _ (hcl.isClosedEmbedding_subtypeVal.isCompact_preimage hQ)
    refine ⟨Subtype.val '' Q2, hQ2.image continuous_subtype_val, fun x hx => ?_⟩
    obtain ⟨t2, q2, hq2, r2⟩ := e2 ⟨x, mem _⟩ hx
    have ht2 := congrArg Subtype.val (mem_centralizer_singleton_iff.1 t2.2)
    exact ⟨⟨t2.1.1, mem_centralizer_singleton_iff.2 ht2⟩, q2.1, ⟨q2, hq2, rfl⟩, congrArg Subtype.val r2⟩
  · have l : ∀ c ∈ ElementCentralizer G, (⟨c, mem c⟩ : SimpleTraceFormula.FiniteAdelicGLAwayFrom₂ 2 (∅ : Finset (Pl F))) ∈ ElementCentralizer G2 := fun c hc =>
      mem_centralizer_singleton_iff.2 (Subtype.ext (mem_centralizer_singleton_iff.1 hc))
    exact congrArg Subtype.val (A1.2.2.1 _ (l a ha) _ (l b hb))
theorem prp_and_centralizer_comm_of_separable [IsEmpty (CP F)] (hAP : SimpleTraceFormula.AdelicToriProperties) {γ : GL (Fin 2) F} (hsep : γ.val.charpoly.Separable) (k : ℤ) :
    IsTwistedConjProperMod (ElementCentralizer (el γ k)).subtype id (el γ k) ∧ ∀ a ∈ ElementCentralizer (el γ k), ∀ b ∈ ElementCentralizer (el γ k), a * b = b * a := by
  have hI := (hAP F 2 two_pos).2.1 (el γ k).1 (fun u => by
    obtain ⟨c, c0, h⟩ := latticeElement_realComponent_eq_smul γ k u
    rw [h]
    exact sep_scale c0 (by rw [charpoly_map]; exact hsep.map)) (fun u => isEmptyElim u)
  have hf := prp_and_centralizer_comm_finite_component hAP hsep
  rw [← el_finite_component_eq_ratG γ k] at hf
  exact ⟨SimpleTraceFormula.ProperConjugation.prp_centralizer_prod hI.1 hf.1, SimpleTraceFormula.ProperConjugation.comm_prod hI.2.1 hf.2⟩
lemma centralizer_fix {G : Type} [Group G] {g : G} (t : ElementCentralizer g) : t.1⁻¹ * g * t.1 = g := by
  rw [mul_assoc, ← mem_centralizer_singleton_iff.1 t.2, inv_mul_cancel_left]
end QuaternionJacquetLanglands.OrbitalIntegralVanishing
namespace QuaternionJacquetLanglands
open OrbitalIntegralVanishing
theorem van (hS : RealGL2BasicProperties) (hH : HyperbolicOrbitalIntegrals) (hT : SimpleTraceFormula.AdelicGroupProperties) (hAP : SimpleTraceFormula.AdelicToriProperties) (hQM : SimpleTraceFormula.QuotientIntegralExistence) (hQT : SimpleTraceFormula.QuotientIntegralTransport) : RealSplitClassVanishing := by
  intro F _ _ _ μ γ k ν w t f W hμ hν hsep hirr ht hf hW hWl hWr
  obtain ⟨lgGR, uhGR, -, hTyp, -⟩ := hS
  have so := hT F 2
  have : LG (AdelicGL2₂ F) := so.lgA
  have : LG RealGL2 := lgGR
  have : IsTwoSidedHaarMeasure μ := so.uhA μ hμ
  have : IsEmpty (CP F) := ⟨fun u => (InfinitePlace.not_isReal_iff_isComplex.2 u.2) (IsTotallyReal.isReal u.1)⟩
  obtain ⟨pδ, cδ⟩ := prp_and_centralizer_comm_of_separable hAP hsep k
  have : LG (ElementCentralizer (el γ k)) := LG.sub _ (isClosed_centralizer_of_continuousMul (el γ k))
  have := hν
  have : IsTwoSidedHaarMeasure ν := IsTwoSidedHaarMeasure.of_comm' ν fun x y => Subtype.ext (cδ _ x.2 _ y.2)
  have : LG (TrivialAtRealPlace w) := LG.sub _ (isClosed_KW w)
  set e := eW w with he
  have : LG (ElementCentralizer (e (el γ k)).1) := LG.sub _ (isClosed_centralizer_of_continuousMul _)
  have : LG (ElementCentralizer (e (el γ k)).2) := LG.sub _ (isClosed_centralizer_of_continuousMul _)
  let μ₁ : Measure RealGL2 := Measure.haar
  let μ₂ : Measure (TrivialAtRealPlace w) := Measure.haar
  let ν₁ : Measure (ElementCentralizer (e (el γ k)).1) := Measure.haar
  let ν₂ : Measure (ElementCentralizer (e (el γ k)).2) := Measure.haar
  have : IsTwoSidedHaarMeasure μ₁ := uhGR μ₁ inferInstance
  have : μ₂.IsMulRightInvariant := right_snd e μ μ₁ μ₂
  have : IsTwoSidedHaarMeasure μ₂ := IsTwoSidedHaarMeasure.of_right μ₂
  have : IsTwoSidedHaarMeasure ν₁ := IsTwoSidedHaarMeasure.of_comm' ν₁ (comm_fst e (el γ k) cδ)
  have : IsTwoSidedHaarMeasure ν₂ := IsTwoSidedHaarMeasure.of_comm' ν₂ (comm_snd e (el γ k) cδ)
  have h₀ : IsClosedEmbedding (ElementCentralizer (el γ k)).subtype := (isClosed_centralizer_of_continuousMul (el γ k)).isClosedEmbedding_subtypeVal
  have h₁ : IsClosedEmbedding (ElementCentralizer (e (el γ k)).1).subtype := (isClosed_centralizer_of_continuousMul _).isClosedEmbedding_subtypeVal
  have h₂ : IsClosedEmbedding (ElementCentralizer (e (el γ k)).2).subtype := (isClosed_centralizer_of_continuousMul _).isClosedEmbedding_subtypeVal
  set φ : RP F → RealGL2 → ℂ := fun u => t u true - t u false with hφ
  have cc : ∀ u, IsContinuousCompactSupport₈ (φ u) := fun u => by
    obtain ⟨G, hG, hfG⟩ := ht u
    have a₁ := (hTyp G hG true).cc
    have a₀ := (hTyp G hG false).cc
    simp only [hφ, hfG]
    exact ⟨a₁.1.sub a₀.1, a₁.2.sub a₀.2⟩
  set R := FactorsAwayFromPlace w φ f with hR
  have cR : Continuous R := continuous_factorsAwayFromPlace w (fun u => (cc u).1) hf.1.continuous
  have sR : HasCompactSupport R := hasCompactSupport_Rr w (fun u => (cc u).2) hf.2
  let V : TrivialAtRealPlace w → ℂ := fun y => (W y.1 : ℂ)
  have cV : Continuous V := continuous_ofReal.comp (hW.comp continuous_subtype_val)
  have vV : Inv (ElementCentralizer (e (el γ k)).2).subtype V := fun s y => by
    have hs : s.1.1 ∈ ElementCentralizer (el γ k) := by
      have := ((sT e (el γ k)).symm (1, s)).2
      have e1 : ((sT e (el γ k)).symm (1, s)).1 = s.1.1 := e.injective (by rw [sT_symm]; exact (realPlaceDecomposition_of_trivialAtRealPlace w s.1).symm)
      rwa [e1] at this
    simp only [V]
    exact congrArg _ (hWl _ hs y.1)
  let F₁ : RealGL2 → ℂ := fun x => φ w (x⁻¹ * (e (el γ k)).1 * x)
  let F₂ : TrivialAtRealPlace w → ℂ := fun y => R (y⁻¹ * (e (el γ k)).2 * y) * V y
  have c₁ : Continuous F₁ := (cc w).1.comp (by fun_prop)
  have c₂ : Continuous F₂ := (cR.comp (by fun_prop)).mul cV
  have v₁ : Inv (ElementCentralizer (e (el γ k)).1).subtype F₁ := SimpleTraceFormula.GeometricComparison.inv_tw _ (MonoidHom.id _) _ _ fun s => centralizer_fix s
  have v₂ : Inv (ElementCentralizer (e (el γ k)).2).subtype F₂ := fun s y => by
    have := SimpleTraceFormula.GeometricComparison.inv_tw (ElementCentralizer (e (el γ k)).2).subtype (MonoidHom.id _) (e (el γ k)).2 R (fun s => centralizer_fix s) s y
    simp only [MonoidHom.id_apply] at this
    simp only [F₂, this, vV s y]
  have i₁ : Integrable F₁ (qm (ElementCentralizer (e (el γ k)).1).subtype ν₁ μ₁) :=
    SimpleTraceFormula.GeometricComparison.int_tw hQM ν₁ μ₁ _ h₁ (MonoidHom.id _) continuous_id (e (el γ k)).1 (φ w) (cc w).1 (cc w).2 (fun s => centralizer_fix s)
      (prp_Cz_fst e (el γ k) pδ)
  have i₂ : Integrable F₂ (qm (ElementCentralizer (e (el γ k)).2).subtype ν₂ μ₂) :=
    int_W hQM ν₂ μ₂ _ h₂ (e (el γ k)).2 R V cR sR cV vV (fun s => centralizer_fix s) (prp_Cz_snd e (el γ k) pδ)
  have sepa_holds : (e (el γ k)).1.val.charpoly.Separable := by
    obtain ⟨c, c0, h⟩ := latticeElement_realComponent_eq_smul γ k w
    show ((el γ k).1.1 w).val.charpoly.Separable
    rw [h]
    exact sep_scale c0 (by rw [charpoly_map]; exact hsep.map)
  have reda : ¬ Irreducible (e (el γ k)).1.val.charpoly := by
    obtain ⟨c, c0, h⟩ := latticeElement_realComponent_eq_smul γ k w
    show ¬ Irreducible ((el γ k).1.1 w).val.charpoly
    rw [h]
    exact red_scale c0 (by rw [charpoly_map]; exact hirr)
  have z : ∫ x, F₁ x ∂qm (ElementCentralizer (e (el γ k)).1).subtype ν₁ μ₁ = 0 := hH μ₁ inferInstance (e (el γ k)).1 ν₁ sepa_holds reda inferInstance (t w) (ht w)
  have key : ∀ x, tn φ f (x⁻¹ * (el γ k) * x) * W x = F₁ (e x).1 * F₂ (e x).2 := fun x => by
    have e1 : e (x⁻¹ * (el γ k) * x) = (e x)⁻¹ * e (el γ k) * e x := by simp only [map_mul, map_inv]
    have e2 : W (e x).2.1 = W x := by
      have := hWr (e x).2.1 (x.1.1 w)
      rw [eW_away_part_mul_jR] at this
      exact this.symm
    rw [pureTensor_eq_mul_factorsAwayFromPlace w, ← he, e1]
    simp only [F₁, F₂, V, e2, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv, hR]
    ring
  rw [integral_congr_ae (Eventually.of_forall key)]
  exact split_zero hQT e (el γ k) μ ν μ₁ μ₂ ν₁ ν₂ h₀ h₁ h₂ F₁ F₂ c₁.measurable c₂.measurable v₁ v₂ i₁ i₂ z
end QuaternionJacquetLanglands
end
end
