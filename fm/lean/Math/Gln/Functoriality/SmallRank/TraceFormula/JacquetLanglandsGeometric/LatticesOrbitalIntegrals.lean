import Gln.Functoriality.SmallRank.TraceFormula.GeometricComparison.RegularElements
import Gln.Functoriality.SmallRank.TraceFormula.EulerPoincarePairs.EllipticOrbitalIntegrals
import Gln.Functoriality.SmallRank.TraceFormula.EulerPoincarePairs.Statement
section
open scoped Topology ENNReal Pointwise
open MeasureTheory Filter
open SimpleTraceFormula (ElementCentralizer IsTwistedConjProperMod qm Inv QuotientIntegralTransport QuotientIntegralExistence IsTwoSidedHaarMeasure LG TwistedOrbitalIntegral₂)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.EllipticClassComparison
open Subgroup (mem_centralizer_singleton_iff)
section lat
variable {T T' : Type} [Group T] [TopologicalSpace T] [MeasurableSpace T] [LG T]
  [Group T'] [TopologicalSpace T'] [MeasurableSpace T'] [LG T']
theorem fd_pre (p : T →* T') (hp : Continuous p) (Γ : Subgroup T) (Γ' : Subgroup T')
    (inj : ∀ g ∈ Γ, p g = 1 → g = 1) (map : ∀ g ∈ Γ, p g ∈ Γ') (sur : ∀ g' ∈ Γ', ∃ g ∈ Γ, p g = g')
    (ν : Measure T) (ν' : Measure T') (C : NNReal) (h : ν.map p = C • ν') {E' : Set T'}
    (hE : IsFundamentalDomain Γ' E' ν') : IsFundamentalDomain Γ (p ⁻¹' E') ν := by
  have q : Measure.QuasiMeasurePreserving p ν ν' := ⟨hp.measurable, by
    rw [h]
    intro s hs
    simp [hs]⟩
  refine ⟨hE.nullMeasurableSet.preimage q, ?_, ?_⟩
  · filter_upwards [q.ae hE.ae_covers] with x hx
    obtain ⟨g', hg⟩ := hx
    obtain ⟨g, hgΓ, e⟩ := sur g'.1 g'.2
    refine ⟨⟨g, hgΓ⟩, ?_⟩
    rw [Set.mem_preimage, Subgroup.smul_def, smul_eq_mul, map_mul, e]
    exact hg
  · intro a b hab
    have hne : (⟨p a.1, map _ a.2⟩ : Γ') ≠ ⟨p b.1, map _ b.2⟩ := fun e => hab (Subtype.ext (by
      have e1 : p a.1 = p b.1 := congrArg Subtype.val e
      have : p (a.1 * b.1⁻¹) = 1 := by rw [map_mul, map_inv, e1, mul_inv_cancel]
      exact mul_inv_eq_one.1 (inj _ (Γ.mul_mem a.2 (Γ.inv_mem b.2)) this)))
    have d := hE.aedisjoint hne
    have key : ∀ c : Γ, c • (p ⁻¹' E') = p ⁻¹' ((⟨p c.1, map _ c.2⟩ : Γ') • E') := fun c => by
      ext x
      rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_preimage, Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem]
      simp [Subgroup.smul_def]
    show ν ((a • (p ⁻¹' E')) ∩ (b • (p ⁻¹' E'))) = 0
    rw [key, key, ← Set.preimage_inter]
    exact q.preimage_null d
theorem vol_eq (p : T →* T') (hp : Continuous p) (Γ : Subgroup T) (Γ' : Subgroup T') [Countable Γ]
    (inj : ∀ g ∈ Γ, p g = 1 → g = 1) (map : ∀ g ∈ Γ, p g ∈ Γ') (sur : ∀ g' ∈ Γ', ∃ g ∈ Γ, p g = g')
    (ν : Measure T) [ν.IsMulLeftInvariant] (ν' : Measure T') (C : NNReal) (h : ν.map p = C • ν') {E : Set T} {E' : Set T'}
    (hF : IsFundamentalDomain Γ E ν) (hE : IsFundamentalDomain Γ' E' ν') : ν.real E = C * ν'.real E' := by
  have f := fd_pre p hp Γ Γ' inj map sur ν ν' C h hE
  have e1 := hF.measure_eq f
  have e2 : ν (p ⁻¹' E') = (C • ν') E' := by
    rw [← h]
    refine (Measure.map_apply₀ hp.aemeasurable ?_).symm
    rw [h]
    exact hE.nullMeasurableSet.mono_ac fun s hs => by simp [hs]
  simp only [Measure.real, e1, e2]
  simp [ENNReal.toReal_mul]
end lat
section sc
variable {T H : Type} [Group T] [TopologicalSpace T] [MeasurableSpace T] [LG T]
  [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H]
theorem integral_quotientMeasure_smul (hQT : QuotientIntegralTransport) (μ : Measure H) [IsTwoSidedHaarMeasure μ] (i : T →* H) (hi : Topology.IsClosedEmbedding i) (ν ν₀ : Measure T) [IsTwoSidedHaarMeasure ν] [IsTwoSidedHaarMeasure ν₀]
    (a : NNReal) (ha : a ≠ 0) (h : ν = a • ν₀) (F : H → ℂ) (hF : Measurable F) (vF : Inv i F) :
    (a : ℂ) * ∫ x, F x ∂qm i ν μ = ∫ x, F x ∂qm i ν₀ μ := by
  have := ((hQT T H ν μ i hi T H ν₀ μ i hi).1 (MeasurableEquiv.refl _) (MeasurableEquiv.refl _) a 1 ha one_ne_zero
    (by simpa [MeasurableEquiv.refl] using h) (by simp [MeasurableEquiv.refl]) (fun t x => rfl) F hF vF).2
  simpa using this
theorem volume_mul_orbitalIntegral_eq (hQT : QuotientIntegralTransport) (μ : Measure H) [IsTwoSidedHaarMeasure μ] (i : T →* H) (hi : Topology.IsClosedEmbedding i) (ν ν₀ : Measure T) [IsTwoSidedHaarMeasure ν] [IsTwoSidedHaarMeasure ν₀]
    (a : NNReal) (ha : a ≠ 0) (h : ν = a • ν₀) (F : H → ℂ) (hF : Measurable F) (vF : Inv i F) (E : Set T) :
    (ν.real E : ℂ) * ∫ x, F x ∂qm i ν μ = ν₀.real E * ∫ x, F x ∂qm i ν₀ μ := by
  rw [← integral_quotientMeasure_smul hQT μ i hi ν ν₀ a ha h F hF vF, h]
  simp only [Measure.real, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal]
  push_cast
  ring
end sc
section cen
variable {Z T T₂ H B : Type} [Group Z] [TopologicalSpace Z] [MeasurableSpace Z] [LG Z]
  [Group T] [TopologicalSpace T] [MeasurableSpace T] [LG T] [Group T₂] [TopologicalSpace T₂] [MeasurableSpace T₂] [LG T₂]
  [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H] [Group B] [TopologicalSpace B] [MeasurableSpace B] [LG B]
theorem integral_one_quotientMeasure_self (hQM : QuotientIntegralExistence) (l : Measure Z) [IsTwoSidedHaarMeasure l] : Integrable (fun _ : Z => (1 : ℂ)) (qm (MonoidHom.id Z) l l) ∧
    ∫ _ : Z, (1 : ℂ) ∂qm (MonoidHom.id Z) l l = 1 := by
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : Z)
  have cl := hK.isClosed.measurableSet
  have h0 : l.real K ≠ 0 := by
    simp only [Measure.real]
    exact (ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds l hK1).ne' hK.measure_lt_top.ne).ne'
  let f : Z → ℂ := K.indicator fun _ => 1
  have mf : Measurable f := measurable_const.indicator cl
  have if' : Integrable f l :=
    (integrable_indicator_iff cl).2 (continuous_const.continuousOn.integrableOn_compact hK)
  have q := (hQM Z Z l l (MonoidHom.id Z) Topology.IsClosedEmbedding.id).2.2.2.2.1 f mf if'
  have cst : ∀ x : Z, ∫ t, f (MonoidHom.id Z t * x) ∂l = ∫ t, f t ∂l := fun x => integral_mul_right_eq_self f x
  simp only [cst] at q
  have hI : ∫ t, f t ∂l ≠ 0 := by
    simp only [f]
    rw [integral_indicator_const _ cl]
    simpa using h0
  set I := ∫ t, f t ∂l
  refine ⟨?_, ?_⟩
  · have := q.1.const_mul I⁻¹
    simpa [inv_mul_cancel₀ hI] using this
  · have h2 := q.2
    rw [integral_const, Complex.real_smul] at h2
    rw [integral_const, Complex.real_smul, mul_right_cancel₀ hI (h2.trans (one_mul I).symm), one_mul]
theorem orbitalIntegral_central_factor (hQT : QuotientIntegralTransport) (hQM : QuotientIntegralExistence) (μ : Measure H) [IsTwoSidedHaarMeasure μ] (l : Measure Z) [IsTwoSidedHaarMeasure l] (μB : Measure B) [IsTwoSidedHaarMeasure μB]
    (ν₂ : Measure T₂) [IsTwoSidedHaarMeasure ν₂] (e : H ≃ₜ* Z × B) (he : μ.map e = l.prod μB) (i : T →* H) (hi : Topology.IsClosedEmbedding i)
    (j : T₂ →* B) (hj : Topology.IsClosedEmbedding j) (s : T ≃ₜ* Z × T₂) (hs : ∀ t, e (i t) = ((s t).1, j (s t).2))
    (Φ : B → ℂ) (hΦ : Measurable Φ) (vΦ : Inv j Φ) (iΦ : Integrable Φ (qm j ν₂ μB)) :
    have := SimpleTraceFormula.JacquetLanglandsGeometricSide.isTwoSidedHaarMeasure_map s.symm (l.prod ν₂)
    ∫ x, Φ (e x).2 ∂qm i ((l.prod ν₂).map s.symm) μ = ∫ x, Φ x ∂qm j ν₂ μB := by
  have := SimpleTraceFormula.JacquetLanglandsGeometricSide.isTwoSidedHaarMeasure_map s.symm (l.prod ν₂)
  have o := integral_one_quotientMeasure_self hQM l
  have q3 := (hQT Z Z l l (MonoidHom.id Z) Topology.IsClosedEmbedding.id T₂ B ν₂ μB j hj).2.2 (fun _ => 1) Φ
    measurable_const (fun _ _ => rfl) hΦ vΦ o.1 iΦ
  let F' : Z × B → ℂ := fun y => 1 * Φ y.2
  have vF : Inv ((MonoidHom.id Z).prodMap j) F' := SimpleTraceFormula.GeometricComparison.inv_prod (FA := fun _ => (1 : ℂ)) (fun _ _ => rfl) vΦ
  have mF : Measurable F' := measurable_const.mul (hΦ.comp measurable_snd)
  have tr := SimpleTraceFormula.GeometricComparison.transport hQT (l.prod ν₂) μ (l.prod μB) i hi ((MonoidHom.id Z).prodMap j)
    (Topology.IsClosedEmbedding.id.prodMap hj) e s he (fun t => by rw [hs]; rfl) F' mF vF
  have := tr.2.trans q3.2
  rw [o.2, one_mul] at this
  simpa [F'] using this
end cen
section cj
variable {B : Type} [Group B] [TopologicalSpace B] [MeasurableSpace B] [LG B]
def cz {g g' : B} (y : B) (hg : g' = y * g * y⁻¹) : ElementCentralizer g ≃ₜ* ElementCentralizer g' where
  toFun t := ⟨y * t.1 * y⁻¹, mem_centralizer_singleton_iff.2 (by
    have := mem_centralizer_singleton_iff.1 t.2
    subst hg
    simp only [mul_assoc, inv_mul_cancel_left]
    rw [← mul_assoc t.1, this, mul_assoc])⟩
  invFun t := ⟨y⁻¹ * t.1 * y, mem_centralizer_singleton_iff.2 (by
    have := mem_centralizer_singleton_iff.1 t.2
    have e : g = y⁻¹ * g' * y := by rw [hg]; group
    rw [e]
    simp only [mul_assoc, mul_inv_cancel_left]
    rw [← mul_assoc t.1, this, mul_assoc])⟩
  left_inv t := Subtype.ext (by simp [mul_assoc])
  right_inv t := Subtype.ext (by simp [mul_assoc])
  map_mul' s t := Subtype.ext (by simp [mul_assoc])
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  continuous_invFun := Continuous.subtype_mk (by fun_prop) _
lemma centralizer_fix {g : B} (t : ElementCentralizer g) : ((ElementCentralizer g).subtype t)⁻¹ * g * (ElementCentralizer g).subtype t = g := by
  have := mem_centralizer_singleton_iff.1 t.2
  simp only [Subgroup.coe_subtype]
  rw [mul_assoc, ← this, inv_mul_cancel_left]
theorem orbitalIntegral_conj (hQT : QuotientIntegralTransport) (μ : Measure B) [IsTwoSidedHaarMeasure μ] {g g' : B} (y : B) (hg : g' = y * g * y⁻¹) [LG (ElementCentralizer g)] [LG (ElementCentralizer g')]
    (ν : Measure (ElementCentralizer g)) [IsTwoSidedHaarMeasure ν] (ν' : Measure (ElementCentralizer g')) [IsTwoSidedHaarMeasure ν'] (hν : ν.map (cz y hg) = ν') (Φ : B → ℂ) (hΦ : Measurable Φ)
    (iΦ : Integrable (fun x => Φ (x⁻¹ * g * x)) (qm (ElementCentralizer g).subtype ν μ)) :
    Integrable (fun x => Φ (x⁻¹ * g' * x)) (qm (ElementCentralizer g').subtype ν' μ) ∧
      TwistedOrbitalIntegral₂ (ElementCentralizer g').subtype ν' μ id g' Φ = TwistedOrbitalIntegral₂ (ElementCentralizer g).subtype ν μ id g Φ := by
  have h₁ : Topology.IsClosedEmbedding (ElementCentralizer g).subtype := (SimpleTraceFormula.JacquetLanglandsGeometricSide.sub_emb g)
  have h₂ : Topology.IsClosedEmbedding (ElementCentralizer g').subtype := (SimpleTraceFormula.JacquetLanglandsGeometricSide.sub_emb g')
  let e : B ≃ᵐ B := (Homeomorph.mulLeft y).toMeasurableEquiv
  have v : Inv (ElementCentralizer g').subtype fun x => Φ (x⁻¹ * g' * x) := SimpleTraceFormula.GeometricComparison.inv_tw _ (MonoidHom.id _) _ Φ fun t => centralizer_fix t
  have q := (hQT _ B ν μ _ h₁ _ B ν' μ _ h₂).1 (cz y hg).toHomeomorph.toMeasurableEquiv e 1 1 one_ne_zero one_ne_zero
    (by rw [one_smul]; exact hν) (by
      simp only [one_smul]
      exact map_mul_left_eq_self μ y) (fun t x => by
      show y * (t.1 * x) = (y * t.1 * y⁻¹) * (y * x)
      group) (fun x => Φ (x⁻¹ * g' * x)) (hΦ.comp (by fun_prop)) v
  have c : ∀ x, Φ ((e x)⁻¹ * g' * e x) = Φ (x⁻¹ * g * x) := fun x => by
    show Φ ((y * x)⁻¹ * g' * (y * x)) = _
    rw [hg]
    congr 1
    group
  refine ⟨q.1.1 (by convert iΦ using 1; funext x; exact c x), ?_⟩
  have q2 := q.2
  simp only [NNReal.coe_one, Complex.ofReal_one, one_mul, c] at q2
  simp only [TwistedOrbitalIntegral₂, id]
  exact q2.symm
end cj
end QuaternionJacquetLanglands.EllipticClassComparison
end
end
section
open scoped Topology ENNReal
open MeasureTheory Filter Matrix
open SimpleTraceFormula (ElementCentralizer LG IsTwoSidedHaarMeasure)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.EllipticClassComparison
open Subgroup (mem_centralizer_singleton_iff)
open EllipticOrbitalIntegrals (IsGm realGL2_mul_apply_zero_zero realGL2_mul_apply_zero_one realGL2_det_eq det_conj ls_inv_mul_mul additiveMap_mul_realGL2 ell_form)
theorem entries_of_mem_centralizer_of_isGm {g t : RealGL2} {A w : ℝ} (hw : w ≠ 0) (hg : IsGm g A w) (ht : t ∈ ElementCentralizer g) :
    t.val 0 0 = t.val 1 1 ∧ t.val 1 0 = -t.val 0 1 := by
  have h := mem_centralizer_singleton_iff.1 ht
  have e0 := congrArg (fun x : RealGL2 => x.val 0 0) h
  have e1 := congrArg (fun x : RealGL2 => x.val 0 1) h
  simp only [realGL2_mul_apply_zero_zero, realGL2_mul_apply_zero_one, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2] at e0 e1
  refine ⟨mul_right_cancel₀ hw (by linarith), mul_right_cancel₀ hw (by linarith)⟩
theorem det_eq_sq_add_sq_of_mem_centralizer {g t : RealGL2} {A w : ℝ} (hw : w ≠ 0) (hg : IsGm g A w) (ht : t ∈ ElementCentralizer g) :
    t.val.det = t.val 0 0 ^ 2 + t.val 0 1 ^ 2 := by
  obtain ⟨a, b⟩ := entries_of_mem_centralizer_of_isGm hw hg ht
  rw [realGL2_det_eq, ← a, b]
  ring
theorem conj_mem {γ g y t : RealGL2} (hγ : γ = y * g * y⁻¹) (ht : t ∈ ElementCentralizer γ) : y⁻¹ * t * y ∈ ElementCentralizer g := by
  have h := mem_centralizer_singleton_iff.1 ht
  refine mem_centralizer_singleton_iff.2 ?_
  have e : g = y⁻¹ * γ * y := by rw [hγ]; group
  rw [e]
  calc y⁻¹ * t * y * (y⁻¹ * γ * y) = y⁻¹ * (t * γ) * y := by group
    _ = y⁻¹ * (γ * t) * y := by rw [h]
    _ = _ := by group
theorem det_pos_of_mem_centralizer_of_irreducible {γ t : RealGL2} (h : Irreducible γ.val.charpoly) (ht : t ∈ ElementCentralizer γ) : 0 < t.val.det := by
  obtain ⟨y, g, A, w, hw, hg, hγ⟩ := ell_form γ h
  have m := conj_mem hγ ht
  have e := det_eq_sq_add_sq_of_mem_centralizer hw hg m
  rw [show (y⁻¹ * t * y) = y⁻¹ * t * (y⁻¹)⁻¹ by group] at e m
  rw [show y⁻¹ * t * (y⁻¹)⁻¹ = (y⁻¹)⁻¹⁻¹ * t * (y⁻¹)⁻¹ by group, det_conj] at e
  rw [e]
  have := EllipticOrbitalIntegrals.det_ne t
  rcases lt_trichotomy (t.val.det) 0 with h0 | h0 | h0
  · rw [e] at h0; nlinarith [sq_nonneg ((y⁻¹ * t * (y⁻¹)⁻¹).val 0 0), sq_nonneg ((y⁻¹ * t * (y⁻¹)⁻¹).val 0 1)]
  · exact absurd h0 this
  · rwa [e] at h0
theorem continuous_ls : Continuous ls :=
  Continuous.log (Continuous.matrix_det Units.continuous_val) fun g => EllipticOrbitalIntegrals.det_ne g
theorem isCompact_centralizer_abs_ls_le {γ : RealGL2} (h : Irreducible γ.val.charpoly) (R : ℝ) : IsCompact {t : RealGL2 | t ∈ ElementCentralizer γ ∧ |ls t| ≤ R} := by
  obtain ⟨y, g, A, w, hw, hg, hγ⟩ := ell_form γ h
  have c₀ := A1.cmp_ent (1 + Real.exp R) (Real.exp_pos (-R))
  have c₁ := c₀.image (show Continuous fun x : RealGL2 => y * x * y⁻¹ by fun_prop)
  refine c₁.of_isClosed_subset ?_ fun t ht => ?_
  · exact (Set.isClosed_centralizer _).inter (isClosed_le (continuous_abs.comp continuous_ls) continuous_const)
  · obtain ⟨h1, h2⟩ := ht
    have h1' : t ∈ ElementCentralizer γ := h1
    have m := conj_mem hγ h1'
    have p := det_pos_of_mem_centralizer_of_irreducible h h1'
    refine ⟨y⁻¹ * t * y, ?_, by group⟩
    have d : (y⁻¹ * t * y).val.det = t.val.det := by
      rw [show y⁻¹ * t * y = y⁻¹ * t * (y⁻¹)⁻¹ by group, show y⁻¹ * t * (y⁻¹)⁻¹ = (y⁻¹)⁻¹⁻¹ * t * (y⁻¹)⁻¹ by group, det_conj]
    have l : Real.exp (ls t) = t.val.det := Real.exp_log p
    have hR := abs_le.1 h2
    have b1 : t.val.det ≤ Real.exp R := by rw [← l]; exact Real.exp_le_exp.2 hR.2
    have b2 : Real.exp (-R) ≤ t.val.det := by rw [← l]; exact Real.exp_le_exp.2 hR.1
    have sq := det_eq_sq_add_sq_of_mem_centralizer hw hg m
    obtain ⟨ea, eb⟩ := entries_of_mem_centralizer_of_isGm hw hg m
    set x := y⁻¹ * t * y
    have q0 : |x.val 0 0| ≤ 1 + Real.exp R := abs_le.2 ⟨by nlinarith [sq_nonneg (x.val 0 1), sq_nonneg (x.val 0 0 + 1)],
      by nlinarith [sq_nonneg (x.val 0 1), sq_nonneg (x.val 0 0 - 1)]⟩
    have q1 : |x.val 0 1| ≤ 1 + Real.exp R := abs_le.2 ⟨by nlinarith [sq_nonneg (x.val 0 0), sq_nonneg (x.val 0 1 + 1)],
      by nlinarith [sq_nonneg (x.val 0 0), sq_nonneg (x.val 0 1 - 1)]⟩
    refine ⟨fun i j => ?_, d ▸ b2⟩
    fin_cases i <;> fin_cases j
    · exact q0
    · exact q1
    · show |x.val 1 0| ≤ _
      rw [eb, abs_neg]; exact q1
    · show |x.val 1 1| ≤ _
      rw [← ea]; exact q0
def sc (r : ℝ) : RealGL2 := GeneralLinearGroup.scalar _ (Units.mk0 (Real.exp (r / 2)) (Real.exp_ne_zero _))
theorem sc_mem (γ : RealGL2) (r : ℝ) : sc r ∈ ElementCentralizer γ := mem_centralizer_singleton_iff.2 (by
  have : ∀ x : RealGL2, sc r * x = x * sc r := fun x => by
    ext i j
    simp [sc, Matrix.mul_apply, Matrix.diagonal_apply, mul_comm]
  exact this γ)
theorem ls_sc_eq_self (r : ℝ) : ls (sc r) = r := by
  have : (sc r).val.det = Real.exp (r / 2) ^ 2 := by simp [sc, Matrix.det_diagonal]
  rw [ls, this, Real.log_pow, Real.log_exp]
  push_cast
  ring
theorem ex_nu {γ : RealGL2} (h : Irreducible γ.val.charpoly) [LG (ElementCentralizer γ)] :
    ∃ (ν : Measure (ElementCentralizer γ)) (c : NNReal), ν.IsHaarMeasure ∧ c ≠ 0 ∧ ν.map (fun t => ls t.1) = c • (volume : Measure ℝ) := by
  let ν : Measure (ElementCentralizer γ) := Measure.haar
  let f : ElementCentralizer γ → ℝ := fun t => ls t.1
  have cf : Continuous f := continuous_ls.comp continuous_subtype_val
  have mf : Measurable f := cf.measurable
  let m : Measure ℝ := ν.map f
  have inv : m.IsAddLeftInvariant := ⟨fun r => by
    have : (fun x => r + x) ∘ f = f ∘ fun x => ⟨sc r, sc_mem γ r⟩ * x := funext fun x => by
      show r + ls x.1 = ls (sc r * x.1)
      rw [additiveMap_mul_realGL2, ls_sc_eq_self]
    show Measure.map _ (Measure.map f ν) = Measure.map f ν
    rw [Measure.map_map (by fun_prop) mf, this, ← Measure.map_map mf (measurable_const_mul _), map_mul_left_eq_self]⟩
  have fin : IsFiniteMeasureOnCompacts m := ⟨fun K hK => by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
    have cp : IsCompact (f ⁻¹' (Metric.closedBall 0 R)) := by
      have := (SimpleTraceFormula.JacquetLanglandsGeometricSide.sub_emb γ).isCompact_preimage (isCompact_centralizer_abs_ls_le h R)
      convert this using 1
      ext t
      simp [f]
    show (ν.map f) K < ⊤
    rw [Measure.map_apply mf hK.measurableSet]
    exact (measure_mono (Set.preimage_mono hR)).trans_lt cp.measure_lt_top⟩
  have e := Measure.isAddLeftInvariant_eq_smul m volume
  refine ⟨ν, Measure.addHaarScalarFactor m volume, inferInstance, fun c0 => ?_, e⟩
  rw [c0, zero_smul] at e
  have u := congrArg (fun q : Measure ℝ => q Set.univ) e
  have : ν Set.univ = 0 := by
    have t : m Set.univ = ν Set.univ := by
      show (ν.map f) Set.univ = _
      rw [Measure.map_apply mf MeasurableSet.univ, Set.preimage_univ]
    rw [← t]
    exact u
  exact (isOpen_univ.measure_pos ν Set.univ_nonempty).ne' this
end QuaternionJacquetLanglands.EllipticClassComparison
end
end
