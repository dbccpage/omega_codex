import Gln.Functoriality.SmallRank.HarmonicAnalysis.FiniteOrderFactorisation.TaylorKernels
import Gln.Functoriality.SmallRank.HarmonicAnalysis.FiniteOrderFactorisation.Smoothing
import Gln.Functoriality.SmallRank.HarmonicAnalysis.FiniteOrderFactorisation.SmoothConvolution
import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.ConeCombinatorics
section
open scoped NumberField Topology ENNReal ComplexConjugate ContDiff Matrix.Norms.Operator
open MeasureTheory Filter Matrix
open AutomorphicRepresentationsGL (GA RP CP)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.R.FiniteOrderFactorisation
open SimpleTraceFormula SimpleTraceFormula.Soft SimpleTraceFormula.TensorTestFunction
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
abbrev ArchimedeanMatrixAlgebra₃ (K : Type) [Field K] [NumberField K] (n : ℕ) : Type :=
  (RP K → Matrix (Fin n) (Fin n) ℝ) × (CP K → Matrix (Fin n) (Fin n) ℂ)
def io : ArchimedeanGL₄ K n →* ArchimedeanMatrixAlgebra₃ K n := MonoidHom.prodMap (MonoidHom.pi fun i => (Units.coeHom _).comp (Pi.evalMonoidHom _ i))
  (MonoidHom.pi fun i => (Units.coeHom _).comp (Pi.evalMonoidHom _ i))
theorem isOpenEmbedding_io : Topology.IsOpenEmbedding (io (K := K) (n := n)) :=
  (Topology.IsOpenEmbedding.piMap fun _ => Units.isOpenEmbedding_val).prodMap
    (Topology.IsOpenEmbedding.piMap fun _ => Units.isOpenEmbedding_val)
def realChartLinear : ArchimedeanEntrySpace K n →ₗ[ℝ] ArchimedeanMatrixAlgebra₃ K n := { toFun := fun X => X, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
def realChartInvLinear : ArchimedeanMatrixAlgebra₃ K n →ₗ[ℝ] ArchimedeanEntrySpace K n := { toFun := fun X => X, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
theorem contDiff_realChartLinear : ContDiff ℝ ∞ (realChartLinear (K := K) (n := n)) :=
  ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := ArchimedeanEntrySpace K n) (F := ArchimedeanMatrixAlgebra₃ K n) (LinearMap.toContinuousLinearMap realChartLinear)
theorem contDiff_realChartInvLinear : ContDiff ℝ ∞ (realChartInvLinear (K := K) (n := n)) :=
  ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := ArchimedeanMatrixAlgebra₃ K n) (F := ArchimedeanEntrySpace K n) (LinearMap.toContinuousLinearMap realChartInvLinear)
theorem nontrivial_RI (hn : 0 < n) : Nontrivial (ArchimedeanMatrixAlgebra₃ K n) := by
  have i : Fin n := ⟨0, hn⟩
  obtain ⟨w⟩ : Nonempty (NumberField.InfinitePlace K) := inferInstance
  refine ⟨0, 1, fun h => ?_⟩
  rcases w.isReal_or_isComplex with hw | hw
  · have := congrFun (congrFun (congrFun (congrArg Prod.fst h) ⟨w, hw⟩) i) i
    simp at this
  · have := congrFun (congrFun (congrFun (congrArg Prod.snd h) ⟨w, hw⟩) i) i
    simp at this
variable [LG (ArchimedeanGL₄ K n)] (m : Measure (ArchimedeanGL₄ K n)) [IsTwoSidedHaarMeasure m]
theorem exists_archimedean_convolution_factorisation (hn : 0 < n) {W : Set (ArchimedeanGL₄ K n)} (hW : W ∈ 𝓝 1) (k : ℕ) {A : ArchimedeanGL₄ K n → ℂ} (hA : SmI A) :
    ∃ (Q : Type) (_ : Fintype Q) (B c : Q → ArchimedeanGL₄ K n → ℂ),
      (∀ q, SmI (B q) ∧ IsContDiffTestFunction k (c q) ∧ IsContDiffTestFunction k (adj (c q)) ∧ tsupport (c q) ⊆ W ∧ tsupport (adj (c q)) ⊆ W) ∧
      A = fun x => ∑ q, cv m (B q) (c q) x := by
  obtain ⟨As, Φ, hΦ, e⟩ := hA
  have := nontrivial_RI (K := K) hn
  have e' : A = (Φ ∘ realChartInvLinear) ∘ io := funext e
  obtain ⟨Q, _, B, c, c', h1, h2⟩ := @exists_finite_order_convolution_factorisation (ArchimedeanMatrixAlgebra₃ K n) _ _ _ _ (borel _) (@BorelSpace.mk _ (_) (_) rfl) _ _ _ _ _ _ io isOpenEmbedding_io m _ W hW k
    (Φ ∘ realChartInvLinear) (hΦ.comp contDiff_realChartInvLinear) (by rw [← e']; exact As)
  refine ⟨Q, inferInstance, fun q => B q ∘ io, fun q => c q ∘ io, fun q => ?_, ?_⟩
  · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h1 q
    have aE : adj (c q ∘ io) = (starRingEnd ℂ) ∘ (c' q ∘ io) := funext fun x => by
      show (starRingEnd ℂ) (c q (io x⁻¹)) = (starRingEnd ℂ) (c' q (io x))
      rw [b9]
    refine ⟨⟨b2, B q ∘ realChartLinear, b1.comp contDiff_realChartLinear, fun g => rfl⟩, ⟨b5, c q ∘ realChartLinear, b3.comp (contDiff_infty.1 contDiff_realChartLinear k), fun g => rfl⟩,
      ⟨adj_cs b5, fun X => Complex.conjCLE (c' q (realChartLinear X)), Complex.conjCLE.contDiff.comp (b4.comp (contDiff_infty.1 contDiff_realChartLinear k)), fun g => ?_⟩, b7, ?_⟩
    · rw [aE]; rfl
    · rw [aE]; exact (tsupport_comp_subset (map_zero _) _).trans b8
  · funext x
    rw [e']
    exact h2 x
def Four (k : ℕ) (W : Set (ArchimedeanGL₄ K n)) (A : ArchimedeanGL₄ K n → ℂ) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (a₁ b₁ b₂ a₂ : Q → ArchimedeanGL₄ K n → ℂ),
    (∀ q, IsContDiffTestFunction k (a₁ q) ∧ tsupport (a₁ q) ⊆ W ∧ IsContDiffTestFunction k (adj (a₂ q)) ∧ tsupport (adj (a₂ q)) ⊆ W ∧ SpectralComparison.IsContinuousCompactSupport₉ (b₁ q) ∧ SpectralComparison.IsContinuousCompactSupport₉ (b₂ q) ∧
      SpectralComparison.IsContinuousCompactSupport₉ (a₂ q)) ∧ A = fun x => ∑ q, cv m (cv m (a₁ q) (b₁ q)) (cv m (b₂ q) (a₂ q)) x
variable {m}
theorem four_sum {k : ℕ} {W : Set (ArchimedeanGL₄ K n)} {Q : Type} [Fintype Q] {A : Q → ArchimedeanGL₄ K n → ℂ} (h : ∀ q, Four m k W (A q)) :
    Four m k W fun x => ∑ q, A q x := by
  choose Q2 i2 a₁ b₁ b₂ a₂ h1 h2 using h
  let _ := i2
  refine ⟨Σ q, Q2 q, inferInstance, fun p => a₁ p.1 p.2, fun p => b₁ p.1 p.2, fun p => b₂ p.1 p.2, fun p => a₂ p.1 p.2,
    fun p => h1 p.1 p.2, funext fun x => ?_⟩
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [h2 q]
theorem convolution_sum_left₃ {Q : Type} [Fintype Q] {f : Q → ArchimedeanGL₄ K n → ℂ} {g : ArchimedeanGL₄ K n → ℂ} (hf : ∀ q, SpectralComparison.IsContinuousCompactSupport₉ (f q)) (hg : SpectralComparison.IsContinuousCompactSupport₉ g) :
    cv m (fun y => ∑ q, f q y) g = fun x => ∑ q, cv m (f q) g x := funext fun x => by
  simp only [cv, Finset.sum_mul]
  refine integral_finsetSum _ fun q _ => ?_
  exact ((hf q).1.mul (hg.1.comp (by fun_prop))).integrable_of_hasCompactSupport (hf q).2.mul_right
theorem four_3 (hn : 0 < n) (sf : Soft K n) {k : ℕ} {W : Set (ArchimedeanGL₄ K n)} (hW : W ∈ 𝓝 1) {D c' c : ArchimedeanGL₄ K n → ℂ} (hD : SmI D)
    (h1 : SpectralComparison.IsContinuousCompactSupport₉ c') (h2 : SpectralComparison.IsContinuousCompactSupport₉ c) (h3 : IsContDiffTestFunction k (adj c)) (h4 : tsupport (adj c) ⊆ W) : Four m k W (cv m (cv m D c') c) := by
  obtain ⟨Q, _, P, d, q1, q2⟩ := exists_archimedean_convolution_factorisation m hn hW k (sf.smoothInverse _ hD).2.1
  have Pc : ∀ q, SpectralComparison.IsContinuousCompactSupport₉ (adj (P q)) := fun q => ⟨adj_cont (sf.smoothInverse _ (q1 q).1).1, adj_cs (q1 q).1.1⟩
  have dc : ∀ q, SpectralComparison.IsContinuousCompactSupport₉ (adj (d q)) := fun q => ⟨(q1 q).2.2.1.cont, (q1 q).2.2.1.1⟩
  have dc' : ∀ q, SpectralComparison.IsContinuousCompactSupport₉ (d q) := fun q => ⟨(q1 q).2.1.cont, (q1 q).2.1.1⟩
  have eD : D = fun x => ∑ q, cv m (adj (d q)) (adj (P q)) x := funext fun x => by
    have := congrFun q2 x⁻¹
    have e2 : (starRingEnd ℂ) (D x) = _ := this
    have e3 := congrArg (starRingEnd ℂ) e2
    rw [Complex.conj_conj, map_sum] at e3
    rw [e3]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← adjoint_convolution₂]; rfl
  have cq := fun q => (dc q).cv (m := m) (Pc q)
  refine ⟨Q, inferInstance, fun q => adj (d q), fun q => adj (P q), fun _ => c', fun _ => c,
    fun q => ⟨(q1 q).2.2.1, (q1 q).2.2.2.2, h3, h4, Pc q, h1, h2⟩, ?_⟩
  rw [eD, convolution_sum_left₃ (fun q => (dc q).cv (Pc q)) h1, convolution_sum_left₃ (fun q => (cq q).cv h1) h2]
  funext x
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [SpectralComparison.convolution_assoc_of_compactSupport (cq q) h1 h2]
theorem four_2 (hn : 0 < n) (sf : Soft K n) {k : ℕ} {W : Set (ArchimedeanGL₄ K n)} (hW : W ∈ 𝓝 1) {B c : ArchimedeanGL₄ K n → ℂ} (hB : SmI B)
    (h2 : SpectralComparison.IsContinuousCompactSupport₉ c) (h3 : IsContDiffTestFunction k (adj c)) (h4 : tsupport (adj c) ⊆ W) : Four m k W (cv m B c) := by
  obtain ⟨Q, _, P, d, q1, q2⟩ := exists_archimedean_convolution_factorisation m hn hW k hB
  have cq : ∀ q, SpectralComparison.IsContinuousCompactSupport₉ (cv m (P q) (d q)) := fun q => SpectralComparison.IsContinuousCompactSupport₉.cv ⟨(sf.smoothInverse _ (q1 q).1).1, (q1 q).1.1⟩ ⟨(q1 q).2.1.cont, (q1 q).2.1.1⟩
  rw [q2, convolution_sum_left₃ cq h2]
  exact four_sum fun q => four_3 hn sf hW (q1 q).1 ⟨(q1 q).2.1.cont, (q1 q).2.1.1⟩ h2 h3 h4
theorem four_1 (hn : 0 < n) (sf : Soft K n) {k : ℕ} {W : Set (ArchimedeanGL₄ K n)} (hW : W ∈ 𝓝 1) {A : ArchimedeanGL₄ K n → ℂ} (hA : SmI A) :
    Four m k W A := by
  obtain ⟨Q, _, P, d, q1, q2⟩ := exists_archimedean_convolution_factorisation m hn hW k hA
  rw [q2]
  refine four_sum fun q => four_2 hn sf hW (q1 q).1 ⟨(q1 q).2.1.cont, (q1 q).2.1.1⟩ (q1 q).2.2.1 (q1 q).2.2.2.2
end UnitaryWhittaker.R.FiniteOrderFactorisation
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
namespace UnitaryWhittaker.R.FiniteOrderFactorisation
open SimpleTraceFormula SimpleTraceFormula.TensorTestFunction SimpleTraceFormula.SpectralComparison SimpleTraceFormula.Side LocalHarmonicAnalysis
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [LG (ArchimedeanGL₄ K n)] {A : ArchimedeanGL₄ K n → ℂ}
theorem adm_s (m : Measure (ArchimedeanGL₄ K n)) [IsTwoSidedHaarMeasure m] (ss : AdelicGroupProperties) (hn : 0 < n) {c : ℝ} (hc : 0 < c) [LG (GA K (Fin n))] [Countable (Gam K n c)]
    {μ : Measure (GA K (Fin n))} [IsTwoSidedHaarMeasure μ] {D} (hD : IsFundamentalDomain (Gam K n c) D μ) (hA : SmI A) {F : GF K n → ℂ}
    (hF : IsLocallyConstantCompactSupport₂ F) (cu : CuspFn (AdelicUnipotentRadicals K n) fun g => A g.1 * F g.2) : Adm (AdelicUnipotentRadicals K n) hD fun g => A g.1 * F g.2 := by
  have sf := ss K n
  have := sf.lgF
  obtain ⟨m₀, _⟩ : ∃ m₀ : Measure (GF K n), IsTwoSidedHaarMeasure m₀ := ⟨Measure.haar, sf.uhF _ inferInstance⟩
  let e : GA K (Fin n) ≃ₜ* ArchimedeanGL₄ K n × GF K n := ContinuousMulEquiv.refl _
  obtain ⟨r, r0, hm⟩ := ex_prod e μ m m₀
  have : NeZero r := ⟨r0⟩
  obtain ⟨J, o, Jc, bi⟩ := (operatorDatum _ (r • m₀) sf.tdF).1 F hF
  have u := lcc_eJ (m := r • m₀) o Jc
  have fin := (sf.fd hn c hc μ inferInstance).2 D hD
  have ad := adm _ _ μ D (AdelicUnipotentRadicals K n) hD fin (sf.disc hn c hc)
  have cc : Continuous A ∧ HasCompactSupport A := ⟨(sf.smoothInverse _ hA).1, hA.1⟩
  have c1 := continuous_tensorTestFunction e cc.1 hF.1.continuous
  have c2 := hasCompactSupport_tensorTestFunction e cc.2 hF.2
  obtain ⟨W, hWc, hW⟩ := exists_compact_mem_nhds (1 : ArchimedeanGL₄ K n)
  have hΩ : IsCompact (W ×ˢ (tsupport F ∪ (J : Set (GF K n)))) := hWc.prod (hF.2.isCompact.union Jc)
  obtain ⟨kk, hkk⟩ := smoothing_bounded_of_finite_order ss K n c μ D hD hn hc hΩ
  have S : ∀ (a b : ArchimedeanGL₄ K n → ℂ) (G' : GF K n → ℂ), IsContDiffTestFunction kk a → tsupport a ⊆ W → Continuous b → HasCompactSupport b → IsLocallyConstantCompactSupport₂ G' →
      tsupport G' ⊆ tsupport F ∪ J → (∀ k ∈ J, ∀ x, G' (x * k) = G' x) → IsSmoothingFunction (AdelicUnipotentRadicals K n) hD (tp e (cv m a b) G') :=
    fun a b G' ha ts cb sb l tg i => by
      rw [← cv_eJ_eq_self_of_right_invariant (m := r • m₀) o Jc i, ← cv_tp_tp e hm]
      refine ad.2.2.2.2.1 _ _ (continuous_tensorTestFunction e ha.cont l.1.continuous) (hasCompactSupport_tensorTestFunction e ha.1 l.2)
        (continuous_tensorTestFunction e cb u.1.continuous) (hasCompactSupport_tensorTestFunction e sb u.2) (hkk a G' ha l ?_)
      refine closure_minimal (fun x hx => ?_) hΩ.isClosed
      exact ⟨ts (subset_tsupport _ (left_ne_zero_of_mul hx)), tg (subset_tsupport _ (right_ne_zero_of_mul hx))⟩
  have sJ : tsupport (eJ (r • m₀) J) ⊆ tsupport F ∪ J := by
    refine (closure_minimal (fun x hx => ?_) (J.isClosed_of_isOpen o)).trans Set.subset_union_right
    by_contra h
    exact hx (by simp [eJ, h])
  obtain ⟨Q, _, a₁, b₁, b₂, a₂, h1, h2⟩ := four_1 (m := m) hn sf hW (k := kk) hA
  let E := (Fintype.equivFin Q).symm
  refine ⟨c1, (ad.1 _ c1 c2).1, ⟨Fintype.card Q, fun j => tp e (cv m (a₁ (E j)) (b₁ (E j))) F,
    fun j => tp e (cv m (b₂ (E j)) (a₂ (E j))) (eJ (r • m₀) J), fun j => ⟨?_, ?_⟩, .of_forall fun g => ?_⟩,
    (ad.1 _ c1 c2).2 sf.closed cu⟩
  · obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := h1 (E j)
    exact S _ _ _ q1 q2 q5.1 q5.2 hF Set.subset_union_left fun k hk x => (bi k hk x).2
  · obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := h1 (E j)
    rw [adj_tp, adjoint_convolution₂, adjoint_subgroupIdempotent]
    exact S _ _ _ q3 q4 (adj_cont q6.1) (adj_cs q6.2) u sJ eJ_mul_right_of_mem
  · show A g.1 * F g.2 = ∑ j, cv μ (tp e (cv m (a₁ (E j)) (b₁ (E j))) F) (tp e (cv m (b₂ (E j)) (a₂ (E j))) (eJ (r • m₀) J)) g
    rw [Equiv.sum_comp E (fun q => cv μ (tp e (cv m (a₁ q) (b₁ q)) F) (tp e (cv m (b₂ q) (a₂ q)) (eJ (r • m₀) J)) g), h2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [cv_tp_tp e hm, cv_eJ_eq_self_of_right_invariant o Jc fun k hk x => (bi k hk x).2]; rfl
end UnitaryWhittaker.R.FiniteOrderFactorisation
namespace UnitaryWhittaker.R
open SimpleTraceFormula SimpleTraceFormula.TensorTestFunction SimpleTraceFormula.SpectralComparison SimpleTraceFormula.Side LocalHarmonicAnalysis FiniteOrderFactorisation
theorem adms : SmoothTestFunctionsAdmissible := by
  intro K _ _ n c s hn hc
  have sf := soft K n
  refine ⟨fun A h => smI_of_T4 sf h, fun ι _ w A hw hA f lf ⟨i, ci⟩ => ?_⟩
  have cc : Continuous A ∧ HasCompactSupport A := ⟨(sf.smoothInverse _ hA).1, hA.1⟩
  let ψ : GA K (Fin n) → ℂ := fun g => A g.1 * ((∏ j ∈ Finset.univ.erase i, f j (cp (w j) g.2)) *
    if ∀ x ∉ Set.range w, cp x g.2 ∈ SymplecticTransfer.IntegralGLSubgroup x (Fin n) then 1 else 0)
  have e : ProductTestFunction₃ w A f = fun g => ψ g * f i (cp (w i) g.2) := funext fun g => by
    show A g.1 * ((∏ j, f j (cp (w j) g.2)) * _) = A g.1 * (_ * _) * _
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]; ring
  obtain ⟨c1, c2⟩ := continuous_and_hasCompactSupport_Tf sf hw cc lf
  have cu : CuspFn (AdelicUnipotentRadicals K n) (ProductTestFunction₃ w A f) := by
    rw [e] at c1 c2 ⊢
    refine sf.cuspFn (w i) ψ (f i) (fun g x => ?_) ci c1 c2
    have P : ∀ j ∈ Finset.univ.erase i, f j (cp (w j) (g * finitePlaceEmbeddingGL (w i) x).2) = f j (cp (w j) g.2) := fun j hj => by
      have q := Finset.ne_of_mem_erase hj
      show f j (cp (w j) (g.2 * (finitePlaceEmbeddingGL (w i) x).2)) = _
      rw [map_mul, Glob.cp_jF_of_ne (hw.ne q), mul_one]
    have I : (∀ x' ∉ Set.range w, cp x' (g * finitePlaceEmbeddingGL (w i) x).2 ∈ SymplecticTransfer.IntegralGLSubgroup x' (Fin n)) ↔
        ∀ x' ∉ Set.range w, cp x' g.2 ∈ SymplecticTransfer.IntegralGLSubgroup x' (Fin n) := forall₂_congr fun x' hx' => by
      show cp x' (g.2 * (finitePlaceEmbeddingGL (w i) x).2) ∈ _ ↔ _
      rw [map_mul, Glob.cp_jF_of_ne (fun q => hx' ⟨i, q.symm⟩), mul_one]
    show A (g * finitePlaceEmbeddingGL (w i) x).1 * ((∏ j ∈ Finset.univ.erase i, f j (cp (w j) (g * finitePlaceEmbeddingGL (w i) x).2)) * _) = _
    rw [Finset.prod_congr rfl P, if_congr I rfl rfl, show (g * finitePlaceEmbeddingGL (w i) x).1 = g.1 from mul_one _]
  exact adm_s (mI K n) soft hn hc s.hD hA (lcc_Ff sf hw lf) cu
end UnitaryWhittaker.R
end
end
