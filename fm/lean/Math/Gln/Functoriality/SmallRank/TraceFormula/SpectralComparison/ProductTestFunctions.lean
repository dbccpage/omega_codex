import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.TraceFormula.Globalisation.RationalPointsInSupport
import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglands.ApproximateIdentities
import Gln.Functoriality.SmallRank.PadicGroups.Characters.TraceFactorisation
import Gln.Functoriality.SmallRank.TraceFormula.SpectralSeparation.TraceCalculus
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.SiegelSets
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.Basic
import Gln.Functoriality.SmallRank.TraceFormula.SpectralSeparation.IsotypicTrace
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SpectralLemmas
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.SimpleSupercuspidals
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SimpleTraceFormula.Side
open SpectralComparison LocalHarmonicAnalysis SimpleTraceFormulaKernel TensorTestFunction
section abs
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem tr_zero : HasTr (0 : E →L[ℂ] E) 0 :=
  ⟨0, 0, by simp [summable_zero], by simp [summable_zero], fun v => by simp [hasSum_zero],
    by simp [hasSum_zero]⟩
theorem ind_tr (N : TraceCalculus) {ι : Type} [Fintype ι] {G : ι → Type} (LC BI : ∀ i, (G i → ℂ) → Prop)
    (P : (∀ i, G i → ℂ) → E →L[ℂ] E) (tr : ∀ i, (G i → ℂ) → ℂ) (D : Finset ι) (e f₀ : ∀ i, G i → ℂ)
    (he : ∀ i ∈ D, LC i (e i) ∧ BI i (e i))
    (ex : ∀ f, (∀ i, LC i (f i)) → (∀ i ∉ D, f i = f₀ i) → ∃ t, HasTr (P f) t)
    (fc : ∀ i ∈ D, ∀ f, (∀ i, LC i (f i)) → (∀ i ∉ D, f i = f₀ i) →
      ∃ c, ∀ h, LC i h → BI i h → HasTr (P (Function.update f i h)) (c * tr i h))
    (z : ∀ i ∈ D, tr i (e i) = 0 → ∀ h, LC i h → BI i h → tr i h = 0 ∧
      ∀ f, (∀ i, LC i (f i)) → P (Function.update f i h) = 0) :
    ∃ a : ℂ, ∀ f, (∀ i, LC i (f i)) → (∀ i ∉ D, f i = f₀ i) → (∀ i ∈ D, BI i (f i)) →
      HasTr (P f) (a * ∏ i ∈ D, tr i (f i)) := by
  let b : ∀ i, G i → ℂ := fun i => if i ∈ D then e i else f₀ i
  have S : ∀ D' : Finset ι, D' ⊆ D → ∃ a : ℂ, ∀ f, (∀ i, LC i (f i)) → (∀ i ∉ D', f i = b i) →
      (∀ i ∈ D', BI i (f i)) → HasTr (P f) (a * ∏ i ∈ D', tr i (f i)) := by
    intro D'
    induction D' using Finset.induction_on with
    | empty =>
      intro _
      by_cases hb : ∀ i, LC i (b i)
      · obtain ⟨t, ht⟩ := ex b hb fun i hi => by simp [b, hi]
        refine ⟨t, fun f _ h _ => ?_⟩
        have : f = b := funext fun i => h i (by simp)
        simpa [this] using ht
      · exact ⟨0, fun f l h _ => absurd (fun i => h i (by simp) ▸ l i) hb⟩
    | insert i D' hi ih =>
      intro hD
      have iD : i ∈ D := hD (Finset.mem_insert_self _ _)
      obtain ⟨a, ha⟩ := ih fun x hx => hD (Finset.mem_insert_of_mem hx)
      by_cases t0 : tr i (e i) = 0
      · refine ⟨0, fun f l h bi => ?_⟩
        have := z i iD t0 (f i) (l i) (bi i (Finset.mem_insert_self _ _))
        have p := this.2 f l
        rw [Function.update_eq_self] at p
        rw [p, zero_mul]; exact tr_zero
      · refine ⟨a / tr i (e i), fun f l h bi => ?_⟩
        have off : ∀ j ∉ D, f j = f₀ j := fun j hj => by
          rw [h j fun m => hj (hD m)]; simp [b, hj]
        obtain ⟨c, hc⟩ := fc i iD f l off
        have h1 := hc (e i) (he i iD).1 (he i iD).2
        have h2 := hc (f i) (l i) (bi i (Finset.mem_insert_self _ _))
        rw [Function.update_eq_self] at h2
        have h3 := ha (Function.update f i (e i)) (fun j => by
            by_cases q : j = i
            · subst q; simpa using (he j iD).1
            · simpa [Function.update_of_ne q] using l j) (fun j hj => by
            by_cases q : j = i
            · subst q; simp [b, iD]
            · rw [Function.update_of_ne q]; exact h j (by simp [q, hj])) (fun j hj => by
            have q : j ≠ i := fun q => hi (q ▸ hj)
            rw [Function.update_of_ne q]; exact bi j (Finset.mem_insert_of_mem hj))
        have u := (N E).1 _ _ _ h1 h3
        have pr : ∏ j ∈ D', tr j (Function.update f i (e i) j) = ∏ j ∈ D', tr j (f j) :=
          Finset.prod_congr rfl fun j hj => by
            have q : j ≠ i := fun q => hi (q ▸ hj)
            rw [Function.update_of_ne q]
        rw [pr] at u
        rw [Finset.prod_insert hi]
        have : a / tr i (e i) * (tr i (f i) * ∏ j ∈ D', tr j (f j)) = c * tr i (f i) := by
          field_simp
          linear_combination (-tr i (f i)) * u
        rw [this]; exact h2
  obtain ⟨a, ha⟩ := S D subset_rfl
  exact ⟨a, fun f l h bi => ha f l (fun i hi => by rw [h i hi]; simp [b, hi]) bi⟩
end abs
section op
variable {H G : Type} [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  {m : Measure G} [IsTwoSidedHaarMeasure m]
theorem comm_op (π : UnitaryContinuousRep G) (B : π.E →L[ℂ] π.E) (hB : ∀ g, Commute B (π.L g)) {h : G → ℂ} (ih : Integrable h m) :
    Commute B (Op π m h) := by
  ext v
  show B (Op π m h v) = Op π m h (B v)
  rw [Op_eq _ ih, Op_eq _ ih, ← B.integral_comp_comm (π.op_int ih v)]
  refine integral_congr_ae (.of_forall fun b => ?_)
  have := congrArg (fun T : π.E →L[ℂ] π.E => T v) (hB b).eq
  show B (h b • π.ρ b v) = h b • π.ρ b (B v)
  rw [map_smul]; exact congrArg (h b • ·) this
theorem int_cc (m : Measure G) [IsTwoSidedHaarMeasure m] {a : G → ℂ} (c : Continuous a) (s : HasCompactSupport a) : Integrable a m :=
  c.integrable_of_hasCompactSupport s
theorem cs_intro {Q : Set G} (q : IsCompact Q) {a : G → ℂ} (h : ∀ x, x ∉ Q → a x = 0) : HasCompactSupport a :=
  HasCompactSupport.intro q h
theorem ex_prod' {H G G' : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H] [Group G]
    [TopologicalSpace G] [MeasurableSpace G] [LG G] [Group G'] [TopologicalSpace G'] [MeasurableSpace G'] [LG G']
    (e : H ≃ₜ* G × G') (μ : Measure H) [IsTwoSidedHaarMeasure μ] (m : Measure G) [IsTwoSidedHaarMeasure m] (m' : Measure G') [IsTwoSidedHaarMeasure m'] :
    ∃ c : NNReal, c ≠ 0 ∧ μ.map e = (c • m).prod m' := by
  obtain ⟨c, c0, h⟩ := ex_prod e μ m m'
  exact ⟨c, c0, by rw [h, Measure.prod_smul_right, Measure.prod_smul_left]⟩
end op
end SimpleTraceFormula.Side
end
end
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SimpleTraceFormula.Side
open SpectralComparison LocalHarmonicAnalysis SimpleTraceFormulaKernel TensorTestFunction
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {ι : Type} [Fintype ι] {w : ι → Pl K} {v : Pl K}
def FiniteProductTestFunction (w : ι → Pl K) (f : ∀ i, GLv (Fin n) (w i) → ℂ) (g : GF K n) : ℂ :=
  (∏ i, f i (cp (w i) g)) * if ∀ x ∉ Set.range w, cp x g ∈ SymplecticTransfer.IntegralGLSubgroup x (Fin n) then 1 else 0
theorem adelicTestFunction_apply (A : ArchimedeanGL₄ K n → ℂ) (f : ∀ i, GLv (Fin n) (w i) → ℂ) (y : GA K (Fin n)) : ProductTestFunction₃ w A f y = A y.1 * FiniteProductTestFunction w f y.2 := rfl
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem lcc_Ff (sf : Soft K n) (hw : Function.Injective w) {f : ∀ i, GLv (Fin n) (w i) → ℂ} (hf : ∀ i, IsLocallyConstantCompactSupport₂ (f i)) :
    IsLocallyConstantCompactSupport₂ (FiniteProductTestFunction w f) := by
  have := sf.lgF
  have := sf.lgS
  constructor
  · obtain ⟨e, he⟩ := sf.spl (Finset.univ.image w)
    have i1 : (fun g : GF K n => if ∀ x ∉ Set.range w, cp x g ∈ SymplecticTransfer.IntegralGLSubgroup x (Fin n) then (1 : ℂ) else 0) =
        fun g => one (Finset.univ.image w) (e g).1 := funext fun g => by
      have : (∀ x ∉ Set.range w, cp x g ∈ SymplecticTransfer.IntegralGLSubgroup x (Fin n)) ↔ ∀ x, cp x (e g).1.1 ∈ SymplecticTransfer.IntegralGLSubgroup x (Fin n) := by
        constructor
        · intro h x
          by_cases q : x ∈ Finset.univ.image w
          · rw [Glob.component_awayFrom_eq_one _ q]; exact one_mem _
          · rw [(he g).2 x q]; exact h x fun ⟨i, hi⟩ => q (hi ▸ Finset.mem_image_of_mem w (Finset.mem_univ i))
        · intro h x hx
          have q : x ∉ Finset.univ.image w := fun m => hx (by simpa using m)
          rw [← (he g).2 x q]; exact h x
      show (if _ then _ else _) = if _ then _ else _
      exact if_congr this rfl rfl
    have l2 : IsLocallyConstant fun g : GF K n => one (Finset.univ.image w) (e g).1 :=
      (sf.one_locConstCompact _).1.comp_continuous e.continuous.fst
    have l1 : ∀ s : Finset ι, IsLocallyConstant fun g : GF K n => ∏ i ∈ s, f i (cp (w i) g) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.prod_empty]; exact IsLocallyConstant.const 1
      | insert a s ha ih =>
        simp only [Finset.prod_insert ha]
        exact ((hf a).1.comp_continuous (sf.continuousLocalComponent _)).mul ih
    have : FiniteProductTestFunction w f = fun g => (∏ i, f i (cp (w i) g)) * one (Finset.univ.image w) (e g).1 := funext fun g => by
      rw [FiniteProductTestFunction, congrFun i1 g]
    rw [this]; exact (l1 _).mul l2
  · have ex : ∀ v : Pl K, ∃ Q : Set (GLv (Fin n) v), IsCompact Q ∧ (v ∉ Set.range w → Q ⊆ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) ∧
        ∀ g, FiniteProductTestFunction w f g ≠ 0 → cp v g ∈ Q := fun v => by
      by_cases hv : v ∈ Set.range w
      · obtain ⟨i, rfl⟩ := hv
        refine ⟨tsupport (f i), (hf i).2, fun h => absurd ⟨i, rfl⟩ h, fun g hg => subset_tsupport _ ?_⟩
        have := left_ne_zero_of_mul hg
        exact Finset.prod_ne_zero_iff.1 this i (Finset.mem_univ _)
      · refine ⟨_, SymplecticTransfer.integralGLSubgroup_compact, fun _ => subset_rfl, fun g hg => ?_⟩
        have := right_ne_zero_of_mul hg
        by_contra q
        exact this (if_neg fun h => q (h v hv))
    choose Q q1 q2 q3 using ex
    exact HasCompactSupport.intro (sf.cptS (Finset.univ.image w) Q q1 fun v hv => q2 v fun ⟨i, hi⟩ =>
      hv (hi ▸ Finset.mem_image_of_mem w (Finset.mem_univ i))) fun g hg => not_not.1 fun h => hg (fun v => q3 v g h)
theorem continuous_and_hasCompactSupport_Tf (sf : Soft K n) (hw : Function.Injective w) {A : ArchimedeanGL₄ K n → ℂ} (cc : Continuous A ∧ HasCompactSupport A)
    {f : ∀ i, GLv (Fin n) (w i) → ℂ} (hf : ∀ i, IsLocallyConstantCompactSupport₂ (f i)) :
    Continuous (ProductTestFunction₃ w A f) ∧ HasCompactSupport (ProductTestFunction₃ w A f) :=
  JacquetLanglandsIdentity.continuous_and_hasCompactSupport_fst_mul_snd (G₀ := ArchimedeanGL₄ K n) (G := GF K n) cc (lcc_Ff sf hw hf)
theorem j2_eq {E : GA K (Fin n) ≃ₜ* (ArchimedeanGL₄ K n × FiniteAdelicGLAwayFrom₂ n {v}) × GLv (Fin n) v}
    (e4 : ∀ p b, E.symm (p, b) = ((p.1, p.2.1) : GA K (Fin n)) * finitePlaceEmbeddingGL v b) : j2 E = finitePlaceEmbeddingGL v := MonoidHom.ext fun b => by
  show E.symm (1, b) = _
  rw [e4]; exact one_mul _
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem key (sf : Soft K n) {c : ℝ} (s : L2Setting K n c) (hw : Function.Injective w) {A : ArchimedeanGL₄ K n → ℂ}
    (cc : Continuous A ∧ HasCompactSupport A) (i : ι) (f : ∀ i, GLv (Fin n) (w i) → ℂ) (hf : ∀ j, IsLocallyConstantCompactSupport₂ (f j)) :
    ∃ Ψ : s.π.E →L[ℂ] s.π.E, (∀ h, IsLocallyConstantCompactSupport₂ h → s.R (ProductTestFunction₃ w A (Function.update f i h)) = Ψ * s.Ov (w i) h) ∧
      ∀ h, IsLocallyConstantCompactSupport₂ h → Commute Ψ (s.Ov (w i) h) := by
  obtain ⟨E, e2, e1, e3, e4⟩ := Glob.ex_E sf (w i)
  have := sf.lgS {w i}
  have := sf.uhS {w i} Measure.haar inferInstance
  obtain ⟨r, r0, hm⟩ := ex_prod' E s.μ ((mI K n).prod (Measure.haar : Measure (FiniteAdelicGLAwayFrom₂ n {w i}))) (mv n (w i))
  have : NeZero r := ⟨r0⟩
  let Φ : ArchimedeanGL₄ K n × FiniteAdelicGLAwayFrom₂ n {w i} → ℂ := fun p => A p.1 * ((∏ j ∈ Finset.univ.erase i, f j (cp (w j) p.2.1)) *
    if ∀ x ∉ Set.range w, cp x p.2.1 ∈ SymplecticTransfer.IntegralGLSubgroup x (Fin n) then 1 else 0)
  have T : ∀ h, tp E Φ h = ProductTestFunction₃ w A (Function.update f i h) := fun h => funext fun y => by
    have P : ∀ j ∈ Finset.univ.erase i, f j (cp (w j) (E y).1.2.1) = Function.update f i h j (cp (w j) y.2) := by
      intro j hj
      have q := Finset.ne_of_mem_erase hj
      rw [Function.update_of_ne q, e3 y _ (hw.ne q)]
    have I : (∀ x ∉ Set.range w, cp x (E y).1.2.1 ∈ SymplecticTransfer.IntegralGLSubgroup x (Fin n)) ↔
        ∀ x ∉ Set.range w, cp x y.2 ∈ SymplecticTransfer.IntegralGLSubgroup x (Fin n) :=
      forall₂_congr fun x hx => by rw [e3 y x fun q => hx ⟨i, q.symm⟩]
    show A (E y).1.1 * ((∏ j ∈ Finset.univ.erase i, f j (cp (w j) (E y).1.2.1)) *
      (if ∀ x ∉ Set.range w, cp x (E y).1.2.1 ∈ SymplecticTransfer.IntegralGLSubgroup x (Fin n) then 1 else 0)) * h (E y).2 = A y.1 * ((∏ j, Function.update f i h j (cp (w j) y.2)) *
      (if ∀ x ∉ Set.range w, cp x y.2 ∈ SymplecticTransfer.IntegralGLSubgroup x (Fin n) then 1 else 0))
    rw [e1, e2, Finset.prod_congr rfl P, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      Function.update_self, if_congr I rfl rfl]
    ring
  have iΦ : Integrable Φ (r • (mI K n).prod (Measure.haar : Measure (FiniteAdelicGLAwayFrom₂ n {w i}))) := by
    have d := SmoothConvolutionOperator.doubleCoset_locConstCompact (K := SymplecticTransfer.IntegralGLSubgroup (w i) (Fin n)) SymplecticTransfer.integralGLSubgroup_open SymplecticTransfer.integralGLSubgroup_compact
    have d1 : doubleCosetIndicator₄ (SymplecticTransfer.IntegralGLSubgroup (w i) (Fin n)) 1 1 = 1 := if_pos ⟨1, one_mem _, 1, one_mem _, by simp⟩
    have L : ∀ j, IsLocallyConstantCompactSupport₂ (Function.update f i (doubleCosetIndicator₄ (SymplecticTransfer.IntegralGLSubgroup (w i) (Fin n)) 1) j) := fun j => by
      by_cases q : j = i
      · subst q; simpa using d
      · simpa [Function.update_of_ne q] using hf j
    obtain ⟨ct, st⟩ := continuous_and_hasCompactSupport_Tf sf hw cc L
    have q : ∀ p, Φ p = ProductTestFunction₃ w A (Function.update f i (doubleCosetIndicator₄ (SymplecticTransfer.IntegralGLSubgroup (w i) (Fin n)) 1)) (E.symm (p, 1)) := fun p => by
      rw [← T]; simp [tp, d1]
    have cΦ : Continuous Φ := by
      rw [show Φ = fun p => _ from funext q]
      exact ct.comp (E.symm.continuous.comp (continuous_id.prodMk continuous_const))
    refine int_cc _ cΦ (cs_intro
      (st.image (continuous_fst.comp E.continuous)) fun p hp => not_not.1 fun nz => hp ?_)
    exact ⟨E.symm (p, 1), subset_tsupport _ (show _ ≠ 0 from q p ▸ nz), congrArg Prod.fst (E.apply_symm_apply (p, 1))⟩
  have hj : ∀ (j j' : GLv (Fin n) (w i) →* GA K (Fin n)) (c c') (h : GLv (Fin n) (w i) → ℂ), j = j' →
      Op (s.π.comp j c) (mv n (w i)) h = Op (s.π.comp j' c') (mv n (w i)) h := by
    rintro j _ c c' h rfl; rfl
  refine ⟨Op (s.π.comp (j1 E) (j1_cont E)) (r • (mI K n).prod (Measure.haar : Measure (FiniteAdelicGLAwayFrom₂ n {w i}))) Φ, fun h lh => ?_, fun h lh => ?_⟩
  · rw [← T, show s.R (tp E Φ h) = _ from integratedOperator_tensorTestFunction E hm s.π iΦ (SmoothConvolutionOperator.IsLocallyConstantCompactSupport.int lh)]
    exact congrArg _ (hj _ _ _ _ _ (j2_eq e4))
  · have := (comm_op (s.π.comp (j1 E) (j1_cont E)) _ (JacquetLanglandsIdentity.comm12 E s.π (SmoothConvolutionOperator.IsLocallyConstantCompactSupport.int (μ := mv n (w i)) lh)) iΦ).symm
    rwa [hj _ _ _ (LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding (w i)) _ (j2_eq e4)] at this
theorem exists_trace_eq_mul_localTrace (sf : Soft K n) (hn : 0 < n) {c : ℝ} (hc : 0 < c) (s : L2Setting K n c) (τ : Cusp K (Fin n)) (hτ : Triv c τ)
    (v : Pl K) : (∀ h, IsLocallyConstantCompactSupport₂ h → (opR (mv n v) (τ.loc v) h = 0 ↔ ∀ x ∈ s.Z τ, s.Ov v h x = 0)) ∧
    ∀ U : Subgroup (GLv (Fin n) v), IsCompactOpenSubgroup₄ U → ∀ (B : s.π.E →L[ℂ] s.π.E) b, HasTr B b → (∀ x, B x ∈ s.Z τ) →
      (∀ h, IsLocallyConstantCompactSupport₂ h → BiInv U h → Commute B (s.Ov v h)) →
      ∃ c' : ℂ, ∀ h, IsLocallyConstantCompactSupport₂ h → BiInv U h → HasTr (B * s.Ov v h) (c' * trR (mv n v) (τ.loc v) h) := by
  obtain ⟨E, e2, e1, e3, e4⟩ := Glob.ex_E sf v
  have := sf.lgS {v}
  have G2 : Gen2 (j1 E) (finitePlaceEmbeddingGL v) := j2_eq e4 ▸ generates_factorInclusions E
  obtain ⟨-, -, b3, -, -, -, b7, -⟩ := cuspidalSpectrumComparison_of_adelicGroupProperties soft (smoothedCuspFormsBounded_of_adelicGroupProperties soft) K n c s.μ s.D s.hD hn hc
  have hZ : s.π.IrrSub (s.Z τ) := (b3 _).2 ⟨τ, hτ, rfl⟩
  obtain ⟨l, φ, φ0, φm, φi⟩ := b7 τ hτ v
  obtain ⟨-, f2, f3⟩ := fac traceCalculus_holds _ _ _ (mv n v) (j1 E) (finitePlaceEmbeddingGL v) G2 lGrp_GLv s.π (s.Z τ) hZ (τ.loc v) φ l.1 (adm_gl l.1) φ0 φm φi
  exact ⟨f2, fun U hU B b hB hm hc => f3 U hU.1 hU.2 B b hB hm hc⟩
end SimpleTraceFormula.Side
end
end
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SimpleTraceFormula.Side
open SpectralComparison LocalHarmonicAnalysis SimpleTraceFormulaKernel TensorTestFunction
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {ι : Type} [Fintype ι] {w : ι → Pl K} {c : ℝ}
  {A : ArchimedeanGL₄ K n → ℂ}
theorem p_mem (s : L2Setting K n c) (τ : Cusp K (Fin n)) (y) : s.p τ y ∈ s.Z τ := by
  have : CompleteSpace (s.Z τ) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  exact (s.Z τ).starProjection_apply_mem y
theorem doubleCosetFun_one_eq_ite {G : Type} [Group G] (U : Subgroup G) (x : G) : doubleCosetIndicator₄ U 1 x = if x ∈ U then 1 else 0 := by
  refine if_congr ⟨?_, fun h => ⟨x, h, 1, one_mem _, by simp⟩⟩ rfl rfl
  rintro ⟨a, ha, b, hb, rfl⟩
  simpa using mul_mem ha hb
theorem loc_good (hn : 0 < n) (hc : 0 < c) (s : L2Setting K n c) (τ : Cusp K (Fin n)) (hτ : Triv c τ) (v : Pl K) :
    (τ.loc v).Good := by
  obtain ⟨-, -, -, -, -, -, b7, -⟩ := cuspidalSpectrumComparison_of_adelicGroupProperties soft (smoothedCuspFormsBounded_of_adelicGroupProperties soft) K n c s.μ s.D s.hD hn hc
  exact (b7 τ hτ v).1.1
section
variable (sf : Soft K n) (hn : 0 < n) (hc : 0 < c) (s : L2Setting K n c) (hw : Function.Injective w)
  (cc : Continuous A ∧ HasCompactSupport A) (τ : Cusp K (Fin n)) (hτ : Triv c τ)
include sf hn hc hw cc hτ
theorem testFunction_apply_eq_zero_of_local_eq_zero {f : ∀ i, GLv (Fin n) (w i) → ℂ} (hf : ∀ i, IsLocallyConstantCompactSupport₂ (f i)) (i : ι)
    (h0 : opR (mv n _) (τ.loc (w i)) (f i) = 0) {y} (hy : y ∈ s.Z τ) : s.R (ProductTestFunction₃ w A f) y = 0 := by
  obtain ⟨Ψ, h1, -⟩ := key sf s hw cc i f hf
  have := h1 (f i) (hf i)
  rw [Function.update_eq_self] at this
  rw [this]
  show Ψ (s.Ov (w i) (f i) y) = 0
  rw [((exists_trace_eq_mul_localTrace sf hn hc s τ hτ (w i)).1 _ (hf i)).1 h0 y hy, map_zero]
theorem testFunction_apply_eq_zero_of_not_spherical {f : ∀ i, GLv (Fin n) (w i) → ℂ} (hf : ∀ i, IsLocallyConstantCompactSupport₂ (f i)) {x} (hx : x ∉ Set.range w)
    (h0 : ¬ (τ.loc x).Sph) {y} (hy : y ∈ s.Z τ) : s.R (ProductTestFunction₃ w A f) y = 0 := by
  let w' : Option ι → Pl K := fun o => o.elim x w
  have hw' : Function.Injective w' := by
    rintro (_ | a) (_ | b) h
    · rfl
    · exact absurd ⟨b, h.symm⟩ hx
    · exact absurd ⟨a, h⟩ hx
    · exact congrArg some (hw h)
  let f' : ∀ o, GLv (Fin n) (w' o) → ℂ := fun o => match o with
    | none => doubleCosetIndicator₄ (SymplecticTransfer.IntegralGLSubgroup x (Fin n)) 1
    | some i => f i
  have hd := SmoothConvolutionOperator.doubleCoset_locConstCompact (K := SymplecticTransfer.IntegralGLSubgroup x (Fin n)) SymplecticTransfer.integralGLSubgroup_open SymplecticTransfer.integralGLSubgroup_compact
  have hf' : ∀ o, IsLocallyConstantCompactSupport₂ (f' o) := by
    rintro (_ | i)
    · exact hd
    · exact hf i
  have e : ProductTestFunction₃ w' A f' = ProductTestFunction₃ w A f := funext fun g => by
    show A g.1 * _ = A g.1 * _
    congr 1
    simp only [Fintype.prod_option]
    show doubleCosetIndicator₄ (SymplecticTransfer.IntegralGLSubgroup x (Fin n)) 1 (cp x g.2) * (∏ i, f i (cp (w i) g.2)) * _ = _
    rw [doubleCosetFun_one_eq_ite]
    by_cases m : cp x g.2 ∈ SymplecticTransfer.IntegralGLSubgroup x (Fin n)
    · have : (∀ z ∉ Set.range w', cp z g.2 ∈ SymplecticTransfer.IntegralGLSubgroup z (Fin n)) ↔ ∀ z ∉ Set.range w, cp z g.2 ∈ SymplecticTransfer.IntegralGLSubgroup z (Fin n) := by
        refine ⟨fun h z hz => ?_, fun h z hz => h z fun ⟨i, hi⟩ => hz ⟨some i, hi⟩⟩
        by_cases q : z = x
        · subst q; exact m
        · exact h z (by
            rintro ⟨_ | i, hi⟩
            · exact q hi.symm
            · exact hz ⟨i, hi⟩)
      rw [if_pos m, one_mul, if_congr this rfl rfl]
    · have : ¬ ∀ z ∉ Set.range w, cp z g.2 ∈ SymplecticTransfer.IntegralGLSubgroup z (Fin n) := fun h => m (h x hx)
      rw [if_neg m, if_neg this]; simp
  rw [← e]
  have z : opR (mv n x) (τ.loc x) (doubleCosetIndicator₄ (SymplecticTransfer.IntegralGLSubgroup x (Fin n)) 1) = 0 := by
    refine LinearMap.ext fun y => by_contra fun nz => h0 ⟨_, nz, fun k hk => ?_⟩
    exact SmoothConvolutionOperator.op_mem (loc_good hn hc s τ hτ x).1 hd SmoothConvolutionOperator.subgroupIndicator_biInvariant y k hk
  exact testFunction_apply_eq_zero_of_local_eq_zero sf hn hc s hw' cc τ hτ hf' none z hy
theorem testFunction_update_mul_proj_eq_smul {f : ∀ i, GLv (Fin n) (w i) → ℂ} (hf : ∀ i, IsLocallyConstantCompactSupport₂ (f i)) (i : ι) {h h' : GLv (Fin n) (w i) → ℂ} {a : ℂ}
    (lh : IsLocallyConstantCompactSupport₂ h) (lh' : IsLocallyConstantCompactSupport₂ h') (e : opR (mv n _) (τ.loc (w i)) h = a • opR (mv n _) (τ.loc (w i)) h') :
    s.R (ProductTestFunction₃ w A (Function.update f i h)) * s.p τ = a • (s.R (ProductTestFunction₃ w A (Function.update f i h')) * s.p τ) := by
  obtain ⟨Ψ, h1, -⟩ := key sf s hw cc i f hf
  have hs := (loc_good hn hc s τ hτ (w i)).1
  have z : opR (mv n (w i)) (τ.loc (w i)) ((-a) • h' + h) = 0 := by
    rw [SmoothConvolutionOperator.op_lin hs lh' lh, e]; simp
  have l : IsLocallyConstantCompactSupport₂ ((-a) • h' + h) := SmoothConvolutionOperator.IsLocallyConstantCompactSupport.lin lh' lh _
  have k := ((exists_trace_eq_mul_localTrace sf hn hc s τ hτ (w i)).1 _ l).1 z
  rw [h1 h lh, h1 h' lh']
  ext y
  have k1 := k _ (p_mem s τ y)
  have : s.Ov (w i) ((-a) • h' + h) = (-a) • s.Ov (w i) h' + s.Ov (w i) h :=
    Op_lin _ (SmoothConvolutionOperator.IsLocallyConstantCompactSupport.int lh') (SmoothConvolutionOperator.IsLocallyConstantCompactSupport.int lh) _
  rw [this] at k1
  have k2 : s.Ov (w i) h (s.p τ y) = a • s.Ov (w i) h' (s.p τ y) := by
    have : (-a) • s.Ov (w i) h' (s.p τ y) + s.Ov (w i) h (s.p τ y) = 0 := k1
    rw [neg_smul] at this
    exact (neg_add_eq_zero.1 this).symm
  show Ψ (s.Ov (w i) h (s.p τ y)) = a • Ψ (s.Ov (w i) h' (s.p τ y))
  rw [k2, map_smul]
theorem prop {f f' : ∀ i, GLv (Fin n) (w i) → ℂ} {a : ι → ℂ} (H : ∀ i, IsLocallyConstantCompactSupport₂ (f i) ∧ IsLocallyConstantCompactSupport₂ (f' i) ∧
    opR (mv n _) (τ.loc (w i)) (f i) = a i • opR (mv n _) (τ.loc (w i)) (f' i)) :
    s.R (ProductTestFunction₃ w A f) * s.p τ = (∏ i, a i) • (s.R (ProductTestFunction₃ w A f') * s.p τ) := by
  let g : Finset ι → ∀ i, GLv (Fin n) (w i) → ℂ := fun T i => if i ∈ T then f' i else f i
  have lg : ∀ T i, IsLocallyConstantCompactSupport₂ (g T i) := fun T i => by
    by_cases q : i ∈ T
    · simpa [g, q] using (H i).2.1
    · simpa [g, q] using (H i).1
  have S : ∀ T : Finset ι, s.R (ProductTestFunction₃ w A f) * s.p τ = (∏ i ∈ T, a i) • (s.R (ProductTestFunction₃ w A (g T)) * s.p τ) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have : g ∅ = f := funext fun i => by simp [g]
      simp [this]
    | insert i T hi ih =>
      have u1 : Function.update (g T) i (f i) = g T := funext fun j => by
        by_cases q : j = i
        · subst q; simp [g, hi]
        · simp [Function.update_of_ne q]
      have u2 : Function.update (g T) i (f' i) = g (insert i T) := funext fun j => by
        by_cases q : j = i
        · subst q; simp [g]
        · simp [g, q]
      have := testFunction_update_mul_proj_eq_smul sf hn hc s hw cc τ hτ (lg T) i (H i).1 (H i).2.1 (H i).2.2
      rw [u1, u2] at this
      rw [ih, this, Finset.prod_insert hi, smul_smul, mul_comm]
  have : g Finset.univ = f' := funext fun i => by simp [g]
  rw [S Finset.univ, this]
end
end SimpleTraceFormula.Side
end
end
section
open scoped Topology ENNReal ComplexConjugate InnerProductSpace
open MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SimpleTraceFormula.SpectralComparison.UpperFieldFiniteness
open LocalHarmonicAnalysis SimpleTraceFormulaKernel TensorTestFunction
section abs
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] {m : Measure G} [IsTwoSidedHaarMeasure m]
structure Chr (f χ : G → ℂ) (U : Subgroup G) : Prop where
  eq : ∀ x, f x = open Classical in if x ∈ U then conj (χ x) else 0
  mul : ∀ a ∈ U, ∀ b ∈ U, χ (a * b) = χ a * χ b
  nrm : ∀ a ∈ U, ‖χ a‖ = 1
variable {f χ : G → ℂ} {U : Subgroup G} (h : Chr f χ U)
include h
theorem Chr.pos (x) (hx : x ∈ U) : f x = conj (χ x) := by rw [h.eq, if_pos hx]
theorem Chr.neg (x) (hx : x ∉ U) : f x = 0 := by rw [h.eq, if_neg hx]
theorem Chr.cc (a) (ha : a ∈ U) : conj (χ a) * χ a = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h.nrm a ha]; simp
theorem Chr.one : χ 1 = 1 := by
  have e := h.mul 1 U.one_mem 1 U.one_mem
  have n : χ 1 ≠ 0 := fun z => by have := h.nrm 1 U.one_mem; simp [z] at this
  rw [mul_one] at e
  exact (mul_left_cancel₀ n (by rw [mul_one]; exact e)).symm
theorem Chr.inv (a) (ha : a ∈ U) : χ a⁻¹ = conj (χ a) := by
  have e := h.mul a ha a⁻¹ (U.inv_mem ha)
  rw [mul_inv_cancel, h.one] at e
  calc χ a⁻¹ = conj (χ a) * χ a * χ a⁻¹ := by rw [h.cc a ha, one_mul]
    _ = conj (χ a) := by rw [mul_assoc, ← e, mul_one]
theorem Chr.adj : adj f = f := funext fun x => by
  by_cases hx : x ∈ U
  · rw [SimpleTraceFormula.adj, h.pos _ (U.inv_mem hx), h.pos _ hx, h.inv x hx]; simp
  · rw [SimpleTraceFormula.adj, h.neg _ (fun e => hx (by simpa using U.inv_mem e)), h.neg _ hx]; simp
theorem Chr.sq (y) : (‖f y‖ ^ 2 : ℝ) = open Classical in if y ∈ U then 1 else 0 := by
  by_cases hy : y ∈ U
  · rw [h.pos _ hy, if_pos hy, Complex.norm_conj, h.nrm y hy]; simp
  · rw [h.neg _ hy, if_neg hy]; simp
theorem Chr.mul_r (y x) : f y * f (y⁻¹ * x) = ((‖f y‖ ^ 2 : ℝ) : ℂ) * f x := by
  by_cases hy : y ∈ U
  · rw [h.sq, if_pos hy]
    by_cases hx : x ∈ U
    · have m := U.mul_mem (U.inv_mem hy) hx
      rw [h.pos _ hy, h.pos _ m, h.pos _ hx, h.mul _ (U.inv_mem hy) _ hx, h.inv _ hy, map_mul, Complex.conj_conj,
        ← mul_assoc, h.cc y hy]
      simp
    · rw [h.neg _ hx, h.neg (y⁻¹ * x) (fun e => hx (by simpa using U.mul_mem hy e))]; simp
  · rw [h.sq, if_neg hy, h.neg _ hy]; simp
def cst (m : Measure G) (f : G → ℂ) : ℝ := ∫ y, ‖f y‖ ^ 2 ∂m
theorem Chr.cv : cv m f f = fun x => (cst m f : ℂ) * f x := funext fun x => by
  simp only [SimpleTraceFormula.cv, h.mul_r]
  rw [integral_mul_const, cst, integral_complex_ofReal]
variable (π : UnitaryContinuousRep G) (i : Integrable f m)
include i
theorem Chr.star_op : star (Op π m f) = Op π m f := by rw [← Op_adj π i, h.adj]
omit h in
theorem op_const_mul_eq_smul (a : ℂ) : Op π m (fun x => a * f x) = a • Op π m f := by
  ext v
  rw [ContinuousLinearMap.smul_apply, Op_eq π (i.const_mul a), Op_eq π i, ← integral_smul]
  exact integral_congr_ae (.of_forall fun g => mul_smul _ _ _)
theorem Chr.op_sq : Op π m f * Op π m f = (cst m f : ℂ) • Op π m f := by
  rw [← integratedOperator_convolution π i i, h.cv, op_const_mul_eq_smul π i]
theorem Chr.val {y : π.E} (hy : ∀ g ∈ U, π.ρ g y = χ g • y) : Op π m f y = (cst m f : ℂ) • y := by
  rw [Op_eq π i, cst, ← integral_complex_ofReal, ← integral_smul_const]
  refine integral_congr_ae (.of_forall fun g => ?_)
  show f g • π.ρ g y = ((‖f g‖ ^ 2 : ℝ) : ℂ) • y
  by_cases hg : g ∈ U
  · rw [hy g hg, smul_smul, h.sq, if_pos hg, h.pos _ hg, h.cc g hg]; simp
  · rw [h.sq, if_neg hg, h.neg _ hg]; simp
omit h i
theorem cst_pos (c : Continuous f) (s : HasCompactSupport f) (h1 : f 1 ≠ 0) : 0 < cst m f := by
  have c2 : Continuous fun y => ‖f y‖ ^ 2 := c.norm.pow 2
  have s2 : HasCompactSupport fun y => ‖f y‖ ^ 2 := HasCompactSupport.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) s (by simp)
  exact c2.integral_pos_of_hasCompactSupport_nonneg_nonzero s2 (fun _ => by positivity) (x := 1) (by simpa using h1)
end abs
section hil
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem pos_tr {T R : E →L[ℂ] E} {x : ℂ} {c : ℝ} (c0 : 0 < c) (hT : star T * T = (c : ℂ) • R) (h : HasTr R x) :
    0 ≤ x.re ∧ x.im = 0 ∧ (x = 0 → T = 0) := by
  have k := (traceCalculus_holds E).2.2.2.2.2.2.1 T ((c : ℂ) * x) (hT ▸ Sep.tr_smul _ h)
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at k
  refine ⟨nonneg_of_mul_nonneg_right k.1 c0, (mul_eq_zero.1 k.2.1).resolve_left c0.ne', fun e => k.2.2 (by simp [e])⟩
theorem ex_D (S : E →L[ℂ] E) (j : ℕ) : ∃ D : E →L[ℂ] E, star D * D = (star S * S) ^ j ∧
    ∀ Y : E →L[ℂ] E, Commute Y S → Commute Y (star S) → Commute Y D := by
  induction j using Nat.twoStepInduction with
  | zero => exact ⟨1, by simp, fun Y _ _ => Commute.one_right _⟩
  | one => exact ⟨S, by simp, fun Y h _ => h⟩
  | more j ih _ =>
    obtain ⟨D, h1, h2⟩ := ih
    refine ⟨D * (star S * S), ?_, fun Y a b => (h2 Y a b).mul_right (b.mul_right a)⟩
    have : star (star S * S) = star S * S := by simp
    rw [star_mul, this, mul_assoc, ← mul_assoc (star D), h1, ← mul_assoc, ← pow_succ', ← pow_succ]
end hil
end SimpleTraceFormula.SpectralComparison.UpperFieldFiniteness
end
end
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SimpleTraceFormula.SpectralComparison.UpperFieldFiniteness
open LocalHarmonicAnalysis SymplecticTransfer SimpleTraceFormulaKernel TensorTestFunction Side
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {c : ℝ}
abbrev eA : GA K (Fin n) ≃ₜ* ArchimedeanGL₄ K n × GF K n := ContinuousMulEquiv.refl _
theorem j1A : j1 (eA (K := K) (n := n)) = archimedeanInclusion := rfl
theorem cpt_op (sf : Soft K n) (smt : SmoothedCuspFormsBounded₂) (hn : 0 < n) (hc : 0 < c) (s : L2Setting K n c) {A : ArchimedeanGL₄ K n → ℂ} (hA : T4 (mI K n) A)
    {F : GF K n → ℂ} (hF : IsLocallyConstantCompactSupport₂ F) : IsCompactOperator (Op s.π s.μ fun g => A g.1 * F g.2) := by
  obtain ⟨m₀, _⟩ : ∃ m₀ : Measure (GF K n), IsTwoSidedHaarMeasure m₀ := ⟨Measure.haar, sf.uhF _ inferInstance⟩
  let e := eA (K := K) (n := n)
  obtain ⟨r, r0, hm⟩ := ex_prod e s.μ (mI K n) m₀
  have : NeZero r := ⟨r0⟩
  obtain ⟨J, o, k, bi⟩ := (operatorDatum _ (r • m₀) sf.tdF).1 F hF
  have u := lcc_eJ (m := r • m₀) o k
  have fin := (sf.fd hn c hc s.μ inferInstance).2 s.D s.hD
  have ad := adm _ _ s.μ s.D (AdelicUnipotentRadicals K n) s.hD fin (sf.disc hn c hc)
  have S : ∀ a b G', SmI a → Continuous b → HasCompactSupport b → IsLocallyConstantCompactSupport₂ G' → (∀ k ∈ J, ∀ x, G' (x * k) = G' x) →
      IsSmoothingFunction (AdelicUnipotentRadicals K n) s.hD (tp e (cv (mI K n) a b) G') := fun a b G' ha cb sb l i => by
    rw [← cv_eJ_eq_self_of_right_invariant (m := r • m₀) o k i, ← cv_tp_tp e hm]
    exact ad.2.2.2.2.1 _ _ (continuous_tensorTestFunction e (sf.smoothInverse _ ha).1 l.1.continuous) (hasCompactSupport_tensorTestFunction e ha.1 l.2)
      (continuous_tensorTestFunction e cb u.1.continuous) (hasCompactSupport_tensorTestFunction e sb u.2) (smt K n c s.μ s.D s.hD hn hc a G' ha l)
  obtain ⟨a₁, b₁, b₂, a₂, h1, h2, d1, s1, d2, s2, rfl⟩ := hA
  have X := S _ _ _ h1 d1 s1 hF fun k hk x => (bi k hk x).2
  have cY := continuous_hasCompactSupport_convolution (mI K n) d2 s2 (sf.smoothInverse _ h2).1 h2.1
  have iY : Integrable (tp e (cv (mI K n) b₂ a₂) (eJ (r • m₀) J)) s.μ :=
    (continuous_tensorTestFunction e cY.1 u.1.continuous).integrable_of_hasCompactSupport (hasCompactSupport_tensorTestFunction e cY.2 u.2)
  have E : (fun g : GA K (Fin n) => cv (mI K n) (cv (mI K n) a₁ b₁) (cv (mI K n) b₂ a₂) g.1 * F g.2) =
      cv s.μ (tp e (cv (mI K n) a₁ b₁) F) (tp e (cv (mI K n) b₂ a₂) (eJ (r • m₀) J)) := by
    rw [cv_tp_tp e hm, cv_eJ_eq_self_of_right_invariant o k fun k hk x => (bi k hk x).2]; rfl
  rw [E, integratedOperator_convolution _ X.1 iY]
  exact (ad.2.2.2.2.2.2 _ X).comp_clm _
theorem fin_gen (sf : Soft K n) (b : CuspidalModelComparison) (hn : 0 < n) (hc : 0 < c) (s : L2Setting K n c) {R : s.π.E →L[ℂ] s.π.E}
    (hR : IsCompactOperator R) {ν : ℂ} (ν0 : ν ≠ 0) {P : Cusp K (Fin n) → Prop}
    (hP : ∀ τ, P τ → Triv c τ ∧ ∃ y ∈ s.Z τ, y ≠ 0 ∧ R y = ν • y) : {τ | P τ}.Finite := by
  have B := b K n c s.μ s.D s.hD hn hc
  have f := (SimpleTraceFormula.exp _ s.π B.2.2.2.2.1 B.2.2.2.2.2.1).1 R ‖ν‖ hR (norm_pos_iff.2 ν0)
  refine Set.Finite.of_finite_image (f := s.Z) (f.subset ?_) fun τ h τ' h' e => B.2.2.2.1 _ _ (hP _ h).1 (hP _ h').1 e
  rintro _ ⟨τ, hτ, rfl⟩
  obtain ⟨t, y, yZ, y0, e⟩ := hP τ hτ
  refine ⟨(B.2.2.1 _).2 ⟨τ, t, rfl⟩, y, yZ, y0, ?_, ?_⟩
  · rw [e]; exact (s.Z τ).smul_mem _ yZ
  · rw [e, norm_smul]
def OpenCompactProductSubgroup {ι : Type} (w : ι → Pl K) (U : ∀ u : Pl K, Subgroup (GLv (Fin n) u)) : Subgroup (GF K n) where
  carrier := {g | (∀ i, cp (w i) g ∈ U (w i)) ∧ ∀ x ∉ Set.range w, cp x g ∈ IntegralGLSubgroup x (Fin n)}
  mul_mem' := fun {a b} ha hb => ⟨fun i => by simpa using (U _).mul_mem (ha.1 i) (hb.1 i),
    fun x hx => by simpa using (IntegralGLSubgroup x _).mul_mem (ha.2 x hx) (hb.2 x hx)⟩
  one_mem' := ⟨fun i => by simpa using (U _).one_mem, fun x hx => by simpa using (IntegralGLSubgroup x _).one_mem⟩
  inv_mem' := fun {a} ha => ⟨fun i => by simpa using (U _).inv_mem (ha.1 i),
    fun x hx => by simpa using (IntegralGLSubgroup x _).inv_mem (ha.2 x hx)⟩
theorem character_finiteProductTestFunction {ι : Type} [Fintype ι] {w : ι → Pl K} {U : ∀ u : Pl K, Subgroup (GLv (Fin n) u)}
    {χ : ∀ u : Pl K, GLv (Fin n) u → ℂ} {f : ∀ i, GLv (Fin n) (w i) → ℂ} (h : ∀ i, Chr (f i) (χ (w i)) (U (w i))) :
    Chr (FiniteProductTestFunction w f) (fun g => ∏ i, χ (w i) (cp (w i) g)) (OpenCompactProductSubgroup w U) where
  eq x := by
    by_cases hx : x ∈ OpenCompactProductSubgroup w U
    · rw [if_pos hx, FiniteProductTestFunction, if_pos hx.2, mul_one, map_prod]
      exact Finset.prod_congr rfl fun i _ => (h i).pos _ (hx.1 i)
    · rw [if_neg hx, FiniteProductTestFunction]
      by_cases h2 : ∀ y ∉ Set.range w, cp y x ∈ IntegralGLSubgroup y (Fin n)
      · have : ¬ ∀ i, cp (w i) x ∈ U (w i) := fun e => hx ⟨e, h2⟩
        push Not at this
        obtain ⟨i, hi⟩ := this
        rw [Finset.prod_eq_zero (Finset.mem_univ i) ((h i).neg _ hi), zero_mul]
      · rw [if_neg h2, mul_zero]
  mul a ha b hb := by
    simp only [map_mul]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (h i).mul _ (ha.1 i) _ (hb.1 i)
  nrm a ha := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun i _ => (h i).nrm _ (ha.1 i)
theorem chr_dcf_one {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] (U : Subgroup G) :
    Chr (doubleCosetIndicator₄ U 1) (fun _ => 1) U where
  eq x := by rw [SmoothConvolutionOperator.doubleCosetFun_one_eq_indicator]; by_cases h : x ∈ U <;> simp [h]
  mul _ _ _ _ := by simp
  nrm _ _ := by simp
theorem cc_qs' (a : ArchimedeanGL₄ K n) (g : GF K n) : Commute ((1, g) : GA K (Fin n)) (archimedeanInclusion a) := Prod.ext (by simp [archimedeanInclusion]) (by simp [archimedeanInclusion])
theorem continuous_archimedeanInclusion₂ : Continuous (archimedeanInclusion (K := K) (n := n)) := continuous_id.prodMk continuous_const
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem fin_lvl (sf : Soft K n) (smt : SmoothedCuspFormsBounded₂) (b : CuspidalModelComparison) (hn : 0 < n) (hc : 0 < c) (s : L2Setting K n c) {A : ArchimedeanGL₄ K n → ℂ}
    (hA : T4 (mI K n) A) {ν : ℂ} (ν0 : ν ≠ 0) (S : Finset (Pl K)) (U : ∀ u : Pl K, Subgroup (GLv (Fin n) u))
    (hU : ∀ u, IsCompactOpenSubgroup₄ (U u)) {P : Cusp K (Fin n) → Prop}
    (hP : ∀ τ, P τ → Triv c τ ∧ ∃ y ∈ s.Z τ, y ≠ 0 ∧ Op (s.π.comp archimedeanInclusion continuous_archimedeanInclusion₂) (mI K n) A y = ν • y ∧
      ∀ g : GF K n, (∀ u ∈ S, cp u g ∈ U u) → (∀ w, w ∉ S → cp w g ∈ IntegralGLSubgroup w (Fin n)) →
        s.π.ρ ((1, g) : GA K (Fin n)) y = y) : {τ | P τ}.Finite := by
  obtain ⟨m₀, _⟩ : ∃ m₀ : Measure (GF K n), IsTwoSidedHaarMeasure m₀ := ⟨Measure.haar, sf.uhF _ inferInstance⟩
  let e := eA (K := K) (n := n)
  obtain ⟨r, r0, hm⟩ := ex_prod e s.μ (mI K n) m₀
  have : NeZero r := ⟨r0⟩
  let w : S → Pl K := Subtype.val
  let f : ∀ i, GLv (Fin n) (w i) → ℂ := fun i => doubleCosetIndicator₄ (U i.1) 1
  have lf : ∀ i, IsLocallyConstantCompactSupport₂ (f i) := fun i => SmoothConvolutionOperator.doubleCoset_locConstCompact (hU _).1 (hU _).2
  have lΦ := lcc_Ff sf Subtype.val_injective lf
  have ch : Chr (FiniteProductTestFunction w f) _ (OpenCompactProductSubgroup w U) := character_finiteProductTestFunction (χ := fun _ _ => 1) fun i => chr_dcf_one _
  have cA := hA.cc sf
  have iA := cA.1.integrable_of_hasCompactSupport (μ := mI K n) cA.2
  have iΦ := lΦ.1.continuous.integrable_of_hasCompactSupport (μ := r • m₀) lΦ.2
  have c0 := cst_pos (m := r • m₀) lΦ.1.continuous lΦ.2 (f := FiniteProductTestFunction w f) (by
    rw [ch.pos 1 (OpenCompactProductSubgroup w U).one_mem]; simp)
  have t := integratedOperator_tensorTestFunction e hm s.π iA iΦ
  refine fin_gen sf b hn hc s (cpt_op sf smt hn hc s hA lΦ) (ν := cst (r • m₀) (FiniteProductTestFunction w f) * ν)
    (mul_ne_zero (by exact_mod_cast c0.ne') ν0) fun τ hτ => ⟨(hP τ hτ).1, ?_⟩
  obtain ⟨y, yZ, y0, e1, e2⟩ := (hP τ hτ).2
  refine ⟨y, yZ, y0, ?_⟩
  have v := ch.val (s.π.comp (j2 e) (j2_cont e)) iΦ (y := y) fun g hg => by
    have := e2 g (fun u hu => hg.1 ⟨u, hu⟩) fun x hx => hg.2 x (by simpa [w] using hx)
    exact this.trans (by simp)
  have := congrArg (fun T : s.π.E →L[ℂ] s.π.E => T y) t
  refine this.trans ?_
  show Op (s.π.comp (j1 e) (j1_cont e)) (mI K n) A (Op (s.π.comp (j2 e) (j2_cont e)) (r • m₀) (FiniteProductTestFunction w f) y) = _
  rw [v, map_smul, show Op (s.π.comp (j1 e) (j1_cont e)) (mI K n) A y = ν • y from e1, smul_smul]
theorem finl' (sf : Soft K n) (smt : SmoothedCuspFormsBounded₂) (b : CuspidalModelComparison) (hn : 0 < n) (hc : 0 < c) (s : L2Setting K n c) (h : ArchimedeanGL₄ K n → ℂ) (lam : ℂ)
    (U : ∀ w : Pl K, Subgroup (GLv (Fin n) w)) (hT : T4 (mI K n) h) (l0 : lam ≠ 0) (hU : ∀ w, IsCompactOpenSubgroup₄ (U w))
    (hK : ∀ᶠ w in cofinite, U w = IntegralGLSubgroup w (Fin n)) :
    {τ : Cusp K (Fin n) | Triv c τ ∧ s.Eig τ archimedeanInclusion (mI K n) h lam ∧ ∀ w, Fixes (τ.loc w) (U w)}.Finite := by
  have cA := hT.cc sf
  have iA := cA.1.integrable_of_hasCompactSupport (μ := mI K n) cA.2
  let S := (Filter.eventually_cofinite.1 hK).toFinset
  have nS : ∀ w, w ∉ S → U w = IntegralGLSubgroup w (Fin n) := fun w hw => by
    simpa [S] using hw
  refine fin_lvl sf smt b hn hc s hT l0 S U hU fun τ ⟨t, ⟨hj, x, xZ, x0, hx⟩, fx⟩ => ⟨t, ?_⟩
  obtain ⟨y, yZ, y0, e1, e2⟩ := core sf b hn hc s (r := Unit) (fun _ => archimedeanInclusion.range) (by rintro _ _ ⟨a, rfl⟩; rfl)
    (fun i j h => (h rfl).elim) (fun _ g => ⟨(1, g.2), (g.1, 1), by
      rintro _ ⟨a, rfl⟩
      exact cc_qs' _ _, ⟨g.1, rfl⟩, Prod.ext (by simp) (by simp)⟩)
    (fun _ => {(Op (s.π.comp archimedeanInclusion continuous_archimedeanInclusion₂) (mI K n) h, lam)}) (fun _ p hp D hD => by
      rw [Set.mem_singleton_iff.1 hp]
      exact comm_op (s.π.comp archimedeanInclusion continuous_archimedeanInclusion₂) D (fun g => hD _ ⟨g, rfl⟩) iA) t (fun _ => ⟨x, xZ, x0, fun p hp => by
      rw [Set.mem_singleton_iff.1 hp]; exact hx⟩) S U (fun _ _ => 1) (fun u _ => by
      obtain ⟨y, y0, hy⟩ := fx u
      exact ⟨y, y0, fun a ha => by simpa using hy a ha⟩) (fun w hw => by
      have := fx w
      rw [nS w hw] at this
      exact this)
  exact ⟨y, yZ, y0, e1 () _ rfl, fun g g1 g2 => by simpa using e2 g g1 g2⟩
end SimpleTraceFormula.SpectralComparison.UpperFieldFiniteness
namespace SimpleTraceFormula.SpectralComparison
theorem auxiliaryStatement_holds : FinitenessAtFixedLevel := fun K _ _ n c s hn hc h lam U hT l0 hU hK =>
  UpperFieldFiniteness.finl' (soft K n) (smoothedCuspFormsBounded_of_adelicGroupProperties soft) (cuspidalSpectrumComparison_of_adelicGroupProperties soft (smoothedCuspFormsBounded_of_adelicGroupProperties soft)) hn hc s h lam U hT l0 hU hK
end SimpleTraceFormula.SpectralComparison
end
end
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical InnerProductSpace
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SimpleTraceFormula.SpectralComparison.UpperFieldFiniteness
open LocalHarmonicAnalysis SymplecticTransfer SimpleTraceFormulaKernel TensorTestFunction Side
section hil
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {S Q p : E →L[ℂ] E} {c : ℝ}
theorem pow_eig {B : E →L[ℂ] E} {y : E} {l : ℂ} (h : B y = l • y) (j : ℕ) : (B ^ j) y = l ^ j • y := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ContinuousLinearMap.mul_apply, h, map_smul, ih, smul_smul, pow_succ, mul_comm]
theorem pos_abs (c0 : 0 < c) (hQ : star Q = Q) (hQ2 : Q * Q = (c : ℂ) • Q) (hp : star p = p) (c1 : Commute Q S)
    (c2 : Commute Q (star S)) (c3 : Commute p S) (c4 : Commute p (star S)) (j : ℕ) {x : ℂ}
    (h : HasTr (p * ((star S * S) ^ j * Q) * p) x) :
    0 ≤ x.re ∧ x.im = 0 ∧ ∀ (y : E) (l : ℂ), y ≠ 0 → l ≠ 0 → p y = y → Q y = (c : ℂ) • y → (star S * S) y = l • y → x ≠ 0 := by
  obtain ⟨D, d1, d2⟩ := ex_D S j
  have cQ : Commute Q ((star S * S) ^ j) := (c2.mul_right c1).pow_right j
  have hT : star (D * Q * p) * (D * Q * p) = (c : ℂ) • (p * ((star S * S) ^ j * Q) * p) := by
    calc star (D * Q * p) * (D * Q * p) = p * (Q * (star D * D) * Q) * p := by
          simp only [star_mul, hp, hQ, mul_assoc]
      _ = p * ((star S * S) ^ j * (Q * Q)) * p := by rw [d1, cQ.eq]; simp only [mul_assoc]
      _ = _ := by rw [hQ2, mul_smul_comm, mul_smul_comm, smul_mul_assoc]
  obtain ⟨a, b, k⟩ := pos_tr c0 hT h
  refine ⟨a, b, fun y l y0 l0 e1 e2 e3 z => ?_⟩
  have T0 := k z
  have e4 : (D * Q * p) y = (c : ℂ) • D y := by
    simp only [ContinuousLinearMap.mul_apply, e1, e2, map_smul]
  rw [T0, ContinuousLinearMap.zero_apply] at e4
  have cne : (c : ℂ) ≠ 0 := by exact_mod_cast c0.ne'
  have e5 : D y = 0 := (smul_eq_zero.1 e4.symm).resolve_left cne
  have e6 : ((star S * S) ^ j) y = 0 := by rw [← d1, ContinuousLinearMap.mul_apply, e5, map_zero]
  rw [pow_eig e3 j] at e6
  exact y0 ((smul_eq_zero.1 e6).resolve_left (pow_ne_zero _ l0))
theorem eig_abs (c0 : 0 < c) (hQ : star Q = Q) (hQ2 : Q * Q = (c : ℂ) • Q) (hp : star p = p) (hp2 : p * p = p)
    (c1 : Commute Q S) (c2 : Commute Q (star S)) (c3 : Commute p S) (c4 : Commute p (star S)) (c5 : Commute p Q)
    (cpt : IsCompactOperator (star S * S * Q)) {x : E} (hx : p x = x) (hQx : Q x = (c : ℂ) • x) (hS : S x ≠ 0) :
    ∃ l : ℂ, l ≠ 0 ∧ ∃ v, v ≠ 0 ∧ p v = v ∧ (star S * S) v = l • v := by
  have cne : (c : ℂ) ≠ 0 := by exact_mod_cast c0.ne'
  set B := star S * S with hB
  have cQB : Commute Q B := c2.mul_right c1
  have cpB : Commute p B := c4.mul_right c3
  have sB : star B = B := by simp [hB]
  let T := B * Q * p
  have cT : IsCompactOperator T := cpt.comp_clm p
  have sT : T.IsSymmetric := by
    have : IsSelfAdjoint T := by
      show star T = T
      simp only [T, star_mul, sB, hp, hQ]
      rw [← mul_assoc, mul_assoc, cQB.eq, (cpB.mul_right c5).eq]
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).1 this
  have T0 : T ≠ 0 := fun z => by
    have e : T x = (c : ℂ) • B x := by
      simp only [T, ContinuousLinearMap.mul_apply, hx, hQx, map_smul]
    rw [z, ContinuousLinearMap.zero_apply] at e
    have e2 : B x = 0 := (smul_eq_zero.1 e.symm).resolve_left cne
    have e3 : ⟪S x, S x⟫_ℂ = 0 := by
      have : ⟪x, (star S) (S x)⟫_ℂ = ⟪S x, S x⟫_ℂ := by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      rw [← this]
      show ⟪x, B x⟫_ℂ = 0
      rw [e2, inner_zero_right]
    exact hS (inner_self_eq_zero.1 e3)
  have : ¬ ∀ μ, Module.End.HasEigenvalue (T : Module.End ℂ E) μ → μ = 0 :=
    fun h => T0 ((ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero cT sT).1 h)
  push Not at this
  obtain ⟨μ, hμ, μ0⟩ := this
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have ev : T v = μ • v := hv.apply_eq_smul
  have v0 : v ≠ 0 := hv.2
  have pv : p v = v := by
    have e : p (T v) = T v := by
      have : p * T = T := by
        simp only [T]
        rw [← mul_assoc, (cpB.mul_right c5).eq, mul_assoc, hp2]
      exact congrArg (fun R : E →L[ℂ] E => R v) this
    rw [ev, map_smul] at e
    exact smul_right_injective _ μ0 e
  have Qv : Q v = (c : ℂ) • v := by
    have e : Q (T v) = (c : ℂ) • T v := by
      have : Q * T = (c : ℂ) • T := by
        simp only [T]
        rw [← mul_assoc, ← mul_assoc, cQB.eq, mul_assoc B, hQ2, mul_smul_comm, smul_mul_assoc]
      exact congrArg (fun R : E →L[ℂ] E => R v) this
    rw [ev, map_smul, smul_comm] at e
    exact smul_right_injective _ μ0 e
  refine ⟨μ / c, div_ne_zero μ0 cne, v, v0, pv, ?_⟩
  have e : T v = (c : ℂ) • B v := by simp only [T, ContinuousLinearMap.mul_apply, pv, Qv, map_smul]
  rw [ev] at e
  rw [div_eq_inv_mul, mul_smul, e, smul_smul, inv_mul_cancel₀ cne, one_smul]
end hil
section cvf
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] {m : Measure G} [IsTwoSidedHaarMeasure m]
theorem integratedOperator_iterConvolution_eq_pow (π : UnitaryContinuousRep G) {h : G → ℂ} (ih : Integrable h m) (k : ℕ) :
    Integrable (cvF m k fun _ => h) m ∧ Op π m (cvF m k fun _ => h) = Op π m h ^ (k + 1) := by
  induction k with
  | zero => exact ⟨ih, by simp [cvF]⟩
  | succ k ih' =>
    have e : cvF m (k + 1) (fun _ => h) = cv m h (cvF m k fun _ => h) := rfl
    rw [e]
    exact ⟨integrable_groupConvolution ih ih'.1, by rw [integratedOperator_convolution π ih ih'.1, ih'.2, pow_succ' _ (k + 1)]⟩
end cvf
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {c : ℝ} (s : L2Setting K n c)
theorem p_id {τ : Cusp K (Fin n)} {y} (h : y ∈ s.Z τ) : s.p τ y = y := by
  haveI : CompleteSpace (s.Z τ) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  exact (Submodule.starProjection_eq_self_iff).2 h
theorem p_mem' (τ : Cusp K (Fin n)) (y) : s.p τ y ∈ s.Z τ := by
  haveI : CompleteSpace (s.Z τ) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  exact (s.Z τ).starProjection_apply_mem y
theorem p_star (τ : Cusp K (Fin n)) : star (s.p τ) = s.p τ := by
  haveI : CompleteSpace (s.Z τ) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  exact (isStarProjection_starProjection (U := s.Z τ)).isSelfAdjoint
theorem p_sq (τ : Cusp K (Fin n)) : s.p τ * s.p τ = s.p τ := by
  refine ContinuousLinearMap.ext fun y => ?_
  exact p_id s (p_mem' s τ y)
theorem p_comm (sf : Soft K n) (b : CuspidalModelComparison) (hn : 0 < n) (hc : 0 < c) {τ : Cusp K (Fin n)} (t : Triv c τ) (g) :
    Commute (s.p τ) (s.π.L g) := by
  haveI : CompleteSpace (s.Z τ) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hZ := ((b K n c s.μ s.D s.hD hn hc).2.2.1 _).2 ⟨τ, t, rfl⟩
  exact comm_proj (hZ.1.2 g) (hZ.1.2 g⁻¹)
end SimpleTraceFormula.SpectralComparison.UpperFieldFiniteness
end
end
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical InnerProductSpace
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SimpleTraceFormula.SpectralComparison.UpperFieldFiniteness
open LocalHarmonicAnalysis SymplecticTransfer SimpleTraceFormulaKernel TensorTestFunction Side
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {c : ℝ}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem ex_eig (sf : Soft K n) (smt : SmoothedCuspFormsBounded₂) (b : CuspidalModelComparison) (hn : 0 < n) (hc : 0 < c) (s : L2Setting K n c) {τ : Cusp K (Fin n)}
    (t : Triv c τ) : ∃ (a : ArchimedeanGL₄ K n → ℂ) (lam : ℂ), SmI a ∧ lam ≠ 0 ∧ ∃ v ∈ s.Z τ, v ≠ 0 ∧
      Op (s.π.comp archimedeanInclusion continuous_archimedeanInclusion₂) (mI K n) (cv (mI K n) (adj (cv (mI K n) a a)) (cv (mI K n) a a)) v = lam • v := by
  obtain ⟨m₀, _⟩ : ∃ m₀ : Measure (GF K n), IsTwoSidedHaarMeasure m₀ := ⟨Measure.haar, sf.uhF _ inferInstance⟩
  let e := eA (K := K) (n := n)
  obtain ⟨r, r0, hm⟩ := ex_prod e s.μ (mI K n) m₀
  have : NeZero r := ⟨r0⟩
  have B := b K n c s.μ s.D s.hD hn hc
  have hZ : s.π.IrrSub (s.Z τ) := (B.2.2.1 _).2 ⟨τ, t, rfl⟩
  obtain ⟨x₀, xZ, x0⟩ := (Submodule.ne_bot_iff _).1 hZ.2.1
  let πF := s.π.comp (j2 e) (j2_cont e)
  let πI := s.π.comp (j1 e) (j1_cont e)
  obtain ⟨U₀, hU₀, ap⟩ := JacquetLanglandsIdentity.appr πF x0 (r • m₀)
  obtain ⟨J, o, k, sJ⟩ := sf.tdF U₀ hU₀
  have lf := SmoothConvolutionOperator.doubleCoset_locConstCompact (K := J) o k
  have ch := chr_dcf_one J
  have iF := lf.1.continuous.integrable_of_hasCompactSupport (μ := r • m₀) lf.2
  have f1 : doubleCosetIndicator₄ J 1 (1 : GF K n) ≠ 0 := by rw [ch.pos 1 J.one_mem]; simp
  have hQ0 : Op πF (r • m₀) (doubleCosetIndicator₄ J 1) x₀ ≠ 0 := ap _ lf.1.continuous lf.2 (fun x => by
      by_cases h : x ∈ J
      · rw [ch.pos x h]; simp
      · rw [ch.neg x h]; simp) f1 (fun x hx => sJ (not_not.1 fun h => hx (ch.neg x h)))
  set Q := Op πF (r • m₀) (doubleCosetIndicator₄ J 1) with hQ
  have c0 := cst_pos (m := r • m₀) lf.1.continuous lf.2 f1
  have sq := ch.op_sq πF iF
  have cpg : ∀ g, Commute (s.p τ) (s.π.L g) := p_comm s sf b hn hc t
  have c5 : Commute (s.p τ) Q := comm_op πF _ (fun g => cpg _) iF
  have px : s.p τ (Q x₀) = Q x₀ := by
    have := congrArg (fun T : s.π.E →L[ℂ] s.π.E => T x₀) c5.eq
    refine this.trans ?_
    show Q (s.p τ x₀) = _
    rw [p_id s xZ]
  have Qx : Q (Q x₀) = (cst (r • m₀) (doubleCosetIndicator₄ J 1) : ℂ) • Q x₀ := congrArg (fun T : s.π.E →L[ℂ] s.π.E => T x₀) sq
  obtain ⟨U₁, hU₁, ap'⟩ := JacquetLanglandsIdentity.appr πI hQ0 (mI K n)
  obtain ⟨W, hW, WU⟩ := exists_nhds_one_split hU₁
  obtain ⟨a, sa, ha, pa, a1⟩ := sf.bump W hW
  have pa : JacquetLanglandsIdentity.Pos a := pa
  have ca := (sf.smoothInverse a sa).1
  obtain ⟨cH, sH⟩ := continuous_hasCompactSupport_convolution (mI K n) ca sa.1 ca sa.1
  have pH := pa.cv (m := mI K n) pa
  have H1 := pa.convolution_one_ne_zero (m := mI K n) pa ca sa.1 ca (by simp [a1]) (by simp [a1])
  have su := JacquetLanglandsIdentity.support_convolution_subset_of_mul_mem (m := mI K n) ha ha WU
  have iH := cH.integrable_of_hasCompactSupport (μ := mI K n) sH
  have hS := ap' _ cH sH pH H1 su
  set S := Op πI (mI K n) (cv (mI K n) a a) with hSdef
  have iA := adj_int iH
  have st : star S = Op πI (mI K n) (adj (cv (mI K n) a a)) := (Op_adj πI iH).symm
  have eB : star S * S = Op πI (mI K n) (cv (mI K n) (adj (cv (mI K n) a a)) (cv (mI K n) a a)) := by
    rw [st, integratedOperator_convolution πI iA iH]
  have hT := T4.ex sf (mI K n) sa
  have cT := hT.cc sf
  have iT := cT.1.integrable_of_hasCompactSupport (μ := mI K n) cT.2
  have cpt : IsCompactOperator (star S * S * Q) := by
    rw [eB]
    have := integratedOperator_tensorTestFunction e hm s.π iT iF
    have k2 := cpt_op sf smt hn hc s hT lf
    exact (congrArg (fun T : s.π.E →L[ℂ] s.π.E => IsCompactOperator T) this).mp k2
  obtain ⟨l, l0, v, v0, pv, ev⟩ := eig_abs c0 (ch.star_op πF iF) sq (p_star s τ) (p_sq s τ)
    (comm_op πI Q (fun g => JacquetLanglandsIdentity.comm12 e s.π iF g) iH) (st ▸ comm_op πI Q (fun g => JacquetLanglandsIdentity.comm12 e s.π iF g) iA)
    (comm_op πI _ (fun g => cpg _) iH) (st ▸ comm_op πI _ (fun g => cpg _) iA) c5 cpt px Qx hS
  refine ⟨a, l, sa, l0, v, pv ▸ p_mem' s τ v, v0, ?_⟩
  rw [eB] at ev
  exact ev
theorem core1 (sf : Soft K n) (b : CuspidalModelComparison) (hn : 0 < n) (hc : 0 < c) (s : L2Setting K n c) {A : ArchimedeanGL₄ K n → ℂ}
    (iA : Integrable A (mI K n)) {lam : ℂ} {τ : Cusp K (Fin n)} (t : Triv c τ)
    (hx : ∃ x ∈ s.Z τ, x ≠ 0 ∧ Op (s.π.comp archimedeanInclusion continuous_archimedeanInclusion₂) (mI K n) A x = lam • x)
    (S : Finset (Pl K)) (U : ∀ u : Pl K, Subgroup (GLv (Fin n) u)) (χ : ∀ u : Pl K, GLv (Fin n) u → ℂ)
    (hy : ∀ u ∈ S, ∃ y : (τ.loc u).Y, y ≠ 0 ∧ ∀ a ∈ U u, (τ.loc u).π a y = χ u a • y)
    (sph : ∀ w, w ∉ S → (τ.loc w).Sph) :
    ∃ y ∈ s.Z τ, y ≠ 0 ∧ Op (s.π.comp archimedeanInclusion continuous_archimedeanInclusion₂) (mI K n) A y = lam • y ∧ ∀ g : GF K n, (∀ u ∈ S, cp u g ∈ U u) →
      (∀ w, w ∉ S → cp w g ∈ IntegralGLSubgroup w (Fin n)) → s.π.ρ ((1, g) : GA K (Fin n)) y = (∏ u ∈ S, χ u (cp u g)) • y := by
  obtain ⟨x, xZ, x0, hx⟩ := hx
  obtain ⟨y, yZ, y0, e1, e2⟩ := core sf b hn hc s (r := Unit) (fun _ => archimedeanInclusion.range) (by rintro _ _ ⟨a, rfl⟩; rfl)
    (fun i j h => (h rfl).elim) (fun _ g => ⟨(1, g.2), (g.1, 1), by
      rintro _ ⟨a, rfl⟩
      exact cc_qs' _ _, ⟨g.1, rfl⟩, Prod.ext (by simp) (by simp)⟩)
    (fun _ => {(Op (s.π.comp archimedeanInclusion continuous_archimedeanInclusion₂) (mI K n) A, lam)}) (fun _ p hp D hD => by
      rw [Set.mem_singleton_iff.1 hp]
      exact comm_op (s.π.comp archimedeanInclusion continuous_archimedeanInclusion₂) D (fun g => hD _ ⟨g, rfl⟩) iA) t (fun _ => ⟨x, xZ, x0, fun p hp => by
      rw [Set.mem_singleton_iff.1 hp]; exact hx⟩) S U χ hy sph
  exact ⟨y, yZ, y0, e1 () _ rfl, e2⟩
theorem chr_ssc_f_zero {v : Pl K} (t : SimpleSupercuspidalType v n) : Chr (t.f 0) t.χ t.J where
  eq x := by simp [SimpleSupercuspidalType.f]
  mul := t.mul
  nrm _ ha := t.ty.chi_norm ha
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem pos' (sf : Soft K n) (smt : SmoothedCuspFormsBounded₂) (b : CuspidalModelComparison) (hn : 0 < n) (hc : 0 < c) (s : L2Setting K n c) (τ : Cusp K (Fin n))
    (t : Triv c τ) : ∃ (h : ArchimedeanGL₄ K n → ℂ) (lam : ℂ),
    T4 (mI K n) h ∧ lam ≠ 0 ∧ s.Eig τ archimedeanInclusion (mI K n) h lam ∧ ∀ (m : ℕ) (T N : Finset (Pl K)) (v : T) (t : SimpleSupercuspidalType v.1 n)
    (U J : ∀ u : Pl K, Subgroup (GLv (Fin n) u)), Disjoint T N → (∀ u, IsCompactOpenSubgroup₄ (U u) ∧ IsCompactOpenSubgroup₄ (J u)) →
    ∀ (τ' : Cusp K (Fin n)) (x : ℂ), Triv c τ' → HasTr (s.p τ' * s.R (ProductTestFunction₃ (wF T N) (cvF (mI K n) m fun _ => h)
      (fF U v t 0 fun u : N => doubleCosetIndicator₄ (J u.1) 1)) * s.p τ') x →
    0 ≤ x.re ∧ x.im = 0 ∧ (τ' = τ → (∃ l, t.In (τ.loc v.1) l) → (∀ u ∈ T, u ≠ v.1 → Fixes (τ.loc u) (U u)) →
      (∀ u ∈ N, Fixes (τ.loc u) (J u)) → (∀ u ∉ T ∪ N, (τ.loc u).Sph) → x ≠ 0) := by
  obtain ⟨a, lam, sa, l0, v₀, vZ, v0, ev⟩ := ex_eig sf smt b hn hc s t
  have hT := T4.ex sf (mI K n) sa
  refine ⟨_, lam, hT, l0, ⟨continuous_archimedeanInclusion₂, v₀, vZ, v0, ev⟩, ?_⟩
  intro m T N v tt U J dj hCO τ' x t' tr
  obtain ⟨m₀, _⟩ : ∃ m₀ : Measure (GF K n), IsTwoSidedHaarMeasure m₀ := ⟨Measure.haar, sf.uhF _ inferInstance⟩
  let e := eA (K := K) (n := n)
  obtain ⟨r, r0, hm⟩ := ex_prod e s.μ (mI K n) m₀
  have : NeZero r := ⟨r0⟩
  let πF := s.π.comp (j2 e) (j2_cont e)
  let πI := s.π.comp (j1 e) (j1_cont e)
  let Uu : ∀ u : Pl K, Subgroup (GLv (Fin n) u) :=
    Function.update (fun u => if u ∈ N then J u else U u) v.1 tt.J
  let χu : ∀ u : Pl K, GLv (Fin n) u → ℂ := Function.update (fun _ _ => 1) v.1 tt.χ
  have nT : ∀ u, u ∈ N → u ∉ T := fun u h h' => Finset.disjoint_left.1 dj h' h
  have Uv : Uu v.1 = tt.J := Function.update_self ..
  have χv : χu v.1 = tt.χ := Function.update_self ..
  have Un : ∀ u, u ≠ v.1 → Uu u = if u ∈ N then J u else U u := fun u h => Function.update_of_ne h ..
  have χn : ∀ u, u ≠ v.1 → χu u = fun _ => 1 := fun u h => Function.update_of_ne h ..
  let f := fF U v tt 0 fun u : N => doubleCosetIndicator₄ (J u.1) 1
  let w := wF T N
  have hw : Function.Injective w := by
    rintro (u | u) (u' | u') h
    · exact congrArg _ (Subtype.ext h)
    · have h : u.1 = u'.1 := h
      exact (nT _ u'.2 (h ▸ u.2)).elim
    · have h : u.1 = u'.1 := h
      exact (nT _ u.2 (h.symm ▸ u'.2)).elim
    · exact congrArg _ (Subtype.ext h)
  have ch : ∀ i, Chr (f i) (χu (w i)) (Uu (w i)) ∧ IsLocallyConstantCompactSupport₂ (f i) := by
    rintro (u | u)
    · show Chr (fT U v tt 0 u) (χu u.1) (Uu u.1) ∧ IsLocallyConstantCompactSupport₂ (fT U v tt 0 u)
      by_cases h : u = v
      · subst h
        rw [Uv, χv, fT, Function.update_self]
        exact ⟨chr_ssc_f_zero tt, tt.ty.locConstCompact_typeFunction_zero⟩
      · have h' : u.1 ≠ v.1 := fun e => h (Subtype.ext e)
        rw [Un _ h', χn _ h', if_neg (fun q => nT _ q u.2), fT, Function.update_of_ne h]
        exact ⟨chr_dcf_one _, SmoothConvolutionOperator.doubleCoset_locConstCompact (hCO _).1.1 (hCO _).1.2⟩
    · show Chr (doubleCosetIndicator₄ (J u.1) 1) (χu u.1) (Uu u.1) ∧ IsLocallyConstantCompactSupport₂ (doubleCosetIndicator₄ (J u.1) 1)
      have h' : u.1 ≠ v.1 := fun e => nT _ u.2 (e ▸ v.2)
      rw [Un _ h', χn _ h', if_pos u.2]
      exact ⟨chr_dcf_one _, SmoothConvolutionOperator.doubleCoset_locConstCompact (hCO _).2.1 (hCO _).2.2⟩
  have lΦ := lcc_Ff sf hw fun i => (ch i).2
  have cΦ := character_finiteProductTestFunction (χ := χu) (U := Uu) fun i => (ch i).1
  have iΦ := lΦ.1.continuous.integrable_of_hasCompactSupport (μ := r • m₀) lΦ.2
  have c0 := cst_pos (m := r • m₀) lΦ.1.continuous lΦ.2 (f := FiniteProductTestFunction w f) (by
    rw [cΦ.pos 1 (OpenCompactProductSubgroup w Uu).one_mem]
    have : (∏ i, χu (w i) (cp (w i) (1 : GF K n))) = 1 := Finset.prod_eq_one fun i _ => by
      rw [map_one]; exact (ch i).1.one
    show conj (∏ i, χu (w i) (cp (w i) (1 : GF K n))) ≠ 0
    rw [this]; simp)
  have sq := cΦ.op_sq πF iΦ
  set Q := Op πF (r • m₀) (FiniteProductTestFunction w f) with hQ
  obtain ⟨cH, sH⟩ := continuous_hasCompactSupport_convolution (mI K n) (sf.smoothInverse a sa).1 sa.1 (sf.smoothInverse a sa).1 sa.1
  have iH := cH.integrable_of_hasCompactSupport (μ := mI K n) sH
  set S := Op πI (mI K n) (cv (mI K n) a a) with hSdef
  have iA' := adj_int iH
  have st : star S = Op πI (mI K n) (adj (cv (mI K n) a a)) := (Op_adj πI iH).symm
  have eB : star S * S = Op πI (mI K n) (cv (mI K n) (adj (cv (mI K n) a a)) (cv (mI K n) a a)) := by
    rw [st, integratedOperator_convolution πI iA' iH]
  have cT := hT.cc sf
  have iT := cT.1.integrable_of_hasCompactSupport (μ := mI K n) cT.2
  obtain ⟨iA, eA'⟩ := integratedOperator_iterConvolution_eq_pow πI iT m
  have cpg : ∀ g, Commute (s.p τ') (s.π.L g) := p_comm s sf b hn hc t'
  have e3 : s.R (ProductTestFunction₃ w (cvF (mI K n) m fun _ => cv (mI K n) (adj (cv (mI K n) a a)) (cv (mI K n) a a)) f) =
      (star S * S) ^ (m + 1) * Q := by
    have := integratedOperator_tensorTestFunction e hm s.π iA iΦ
    rw [eA', ← eB] at this
    exact this
  have tr' := (congrArg (fun R => HasTr (s.p τ' * R * s.p τ') x) e3).mp tr
  obtain ⟨q1, q2, q3⟩ := pos_abs c0 (cΦ.star_op πF iΦ) sq (p_star s τ')
    (comm_op πI Q (fun g => JacquetLanglandsIdentity.comm12 e s.π iΦ g) iH) (st ▸ comm_op πI Q (fun g => JacquetLanglandsIdentity.comm12 e s.π iΦ g) iA')
    (comm_op πI _ (fun g => cpg _) iH) (st ▸ comm_op πI _ (fun g => cpg _) iA') (m + 1) tr'
  refine ⟨q1, q2, fun e1 hl hu hN hs => ?_⟩
  subst e1
  obtain ⟨y, yZ, y0, e1, e2⟩ := core1 sf b hn hc s iT t ⟨v₀, vZ, v0, ev⟩ (T ∪ N) Uu χu (fun u hu' => by
      by_cases h : u = v.1
      · subst h
        obtain ⟨l, y, y0, h1, -⟩ := hl
        rw [Uv, χv]
        exact ⟨y, y0, h1⟩
      · rw [Un _ h, χn _ h]
        by_cases hn' : u ∈ N
        · rw [if_pos hn']
          obtain ⟨y, y0, h1⟩ := hN u hn'
          exact ⟨y, y0, fun a ha => by simpa using h1 a ha⟩
        · rw [if_neg hn']
          obtain ⟨y, y0, h1⟩ := hu u ((Finset.mem_union.1 hu').resolve_right hn') h
          exact ⟨y, y0, fun a ha => by simpa using h1 a ha⟩) hs
  refine q3 y lam y0 l0 (p_id s yZ) (cΦ.val πF iΦ fun g hg => ?_) ?_
  · have := e2 g (fun u hu' => by
        rcases Finset.mem_union.1 hu' with h | h
        · exact hg.1 (.inl ⟨u, h⟩)
        · exact hg.1 (.inr ⟨u, h⟩)) (fun x hx => hg.2 x (by
        rintro ⟨i | i, rfl⟩
        · exact hx (Finset.mem_union_left _ i.2)
        · exact hx (Finset.mem_union_right _ i.2)))
    refine this.trans (congrArg (· • y) ?_)
    rw [Fintype.prod_sum_type, Finset.prod_union dj]
    exact congrArg₂ (· * ·) (Finset.prod_coe_sort T fun u => χu u (cp u g)).symm
      (Finset.prod_coe_sort N fun u => χu u (cp u g)).symm
  · rw [eB]; exact e1
end SimpleTraceFormula.SpectralComparison.UpperFieldFiniteness
namespace SimpleTraceFormula.SpectralComparison
theorem pos : BaseFieldPositivity := fun K _ _ n c s hn hc τ t =>
  UpperFieldFiniteness.pos' (soft K n) (smoothedCuspFormsBounded_of_adelicGroupProperties soft) (cuspidalSpectrumComparison_of_adelicGroupProperties soft (smoothedCuspFormsBounded_of_adelicGroupProperties soft)) hn hc s τ t
end SimpleTraceFormula.SpectralComparison
end
end
