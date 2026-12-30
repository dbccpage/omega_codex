import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.ProductTestFunctions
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
theorem alg {R : Type} [Monoid R] (p I Ψ e h : R) (c1 : Commute p h) (c2 : Commute I h) (c3 : Commute Ψ h)
    (eh : e * h = h) (he : h * e = h) :
    Commute (p * (I * (Ψ * e)) * p) h ∧ p * (I * (Ψ * e)) * p * h = p * (I * (Ψ * h)) * p := by
  have a : p * (I * (Ψ * e)) * p * h = p * (I * (Ψ * h)) * p := by
    rw [mul_assoc _ p h, c1.eq, ← mul_assoc]
    simp only [mul_assoc, eh]
  have b : h * (p * (I * (Ψ * e)) * p) = p * (I * (Ψ * h)) * p := by
    rw [← mul_assoc h, ← mul_assoc h, ← c1.eq, mul_assoc p h, ← mul_assoc h I, ← c2.eq, mul_assoc I h,
      ← mul_assoc h Ψ, ← c3.eq, mul_assoc Ψ h, he]
  exact ⟨a.trans b.symm, a⟩
section gen
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] {m : Measure G} [IsTwoSidedHaarMeasure m]
  {J : Subgroup G}
theorem biInvariant_subgroupIdempotent₂ : BiInv J (eJ m J) := fun k hk x =>
  ⟨by by_cases h : x ∈ J <;> simp [eJ, h, J.mul_mem_cancel_left hk], eJ_mul_right_of_mem k hk x⟩
variable (o : IsOpen (J : Set G)) (c : IsCompact (J : Set G))
include o c
theorem subgroupIdempotent_convolution_eq_self {F : G → ℂ} (h : ∀ k ∈ J, ∀ x, F (k * x) = F x) : cv m (eJ m J) F = F := by
  have a : cv m (adj F) (eJ m J) = adj F := cv_eJ_eq_self_of_right_invariant o c fun k hk x => by
    show conj (F (x * k)⁻¹) = conj (F x⁻¹)
    rw [_root_.mul_inv_rev, h _ (inv_mem hk)]
  have b := congrArg adj a
  rw [adjoint_convolution₂, adjoint_subgroupIdempotent] at b
  have d : adj (adj F) = F := funext fun x => by simp [adj]
  rwa [d] at b
theorem integratedOperator_idempotent_mul_eq (π : UnitaryContinuousRep G) {h : G → ℂ} (ih : Integrable h m) (bi : BiInv J h) :
    Op π m (eJ m J) * Op π m h = Op π m h ∧ Op π m h * Op π m (eJ m J) = Op π m h := by
  have ie : Integrable (eJ m J) m := SmoothConvolutionOperator.IsLocallyConstantCompactSupport.int (lcc_eJ o c)
  rw [← integratedOperator_convolution π ie ih, ← integratedOperator_convolution π ih ie, subgroupIdempotent_convolution_eq_self o c fun k hk x => (bi k hk x).1, cv_eJ_eq_self_of_right_invariant o c fun k hk x => (bi k hk x).2]
  exact ⟨rfl, rfl⟩
theorem op_e_zero (lg : HasCompactOpenSubgroupBasis G) {ρ : Rp G} (ha : SymplecticTransfer.Admis ρ.π) (t0 : trR m ρ (eJ m J) = 0) : opR m ρ (eJ m J) = 0 := by
  have l : IsLocallyConstantCompactSupport₂ (eJ m J) := lcc_eJ o c
  have q : (fun g => ∫ y, eJ m J y * eJ m J (y⁻¹ * g) ∂m) = eJ m J := cv_eJ_eq_self_of_right_invariant o c eJ_mul_right_of_mem
  have idem := SmoothConvolutionOperator.convolutionOperator_convolution (μ := m) (ρ := ρ) lg ha.1 l l
  rw [q] at idem
  have fd := SmoothConvolutionOperator.op_fd (μ := m) lg ha l
  have r : (opR m ρ (eJ m J)).restrict (p := LinearMap.range (opR m ρ (eJ m J))) (q := LinearMap.range (opR m ρ (eJ m J)))
      (fun x _ => ⟨x, rfl⟩) =
      LinearMap.id := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    obtain ⟨y, hy⟩ := LinearMap.mem_range.1 x.2
    show opR m ρ (eJ m J) x.1 = x.1
    rw [← hy]
    exact (congrArg (fun T : Module.End ℂ ρ.Y => T y) idem).symm
  rw [trR, finiteRankTrace₃, r, LinearMap.trace_id] at t0
  have t1 : Module.finrank ℂ (LinearMap.range (opR m ρ (eJ m J))) = 0 := by exact_mod_cast t0
  exact LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 t1)
theorem op_h_zero (lg : HasCompactOpenSubgroupBasis G) {ρ : Rp G} (hs : SymplecticTransfer.Smooth ρ.π) (z : opR m ρ (eJ m J) = 0) {h : G → ℂ} (lh : IsLocallyConstantCompactSupport₂ h)
    (bi : BiInv J h) : opR m ρ h = 0 := by
  have q : (fun g => ∫ y, eJ m J y * h (y⁻¹ * g) ∂m) = h := subgroupIdempotent_convolution_eq_self o c fun k hk x => (bi k hk x).1
  have := SmoothConvolutionOperator.convolutionOperator_convolution (μ := m) (ρ := ρ) lg hs (lcc_eJ (m := m) o c) lh
  rwa [q, z, zero_mul] at this
end gen
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {ι : Type} [Fintype ι] {w : ι → Pl K} {c : ℝ}
  {A : ArchimedeanGL₄ K n → ℂ}
theorem p_comm (hn : 0 < n) (hc : 0 < c) (s : L2Setting K n c) (τ : Cusp K (Fin n)) (hτ : Triv c τ) (v : Pl K)
    {h : GLv (Fin n) v → ℂ} (lh : IsLocallyConstantCompactSupport₂ h) : Commute (s.p τ) (s.Ov v h) := by
  obtain ⟨-, -, b3, -⟩ := cuspidalSpectrumComparison_of_adelicGroupProperties soft (smoothedCuspFormsBounded_of_adelicGroupProperties soft) K n c s.μ s.D s.hD hn hc
  have hZ : s.π.IrrSub (s.Z τ) := (b3 _).2 ⟨τ, hτ, rfl⟩
  refine comm_op (s.π.comp (finitePlaceEmbeddingGL v) (LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding v)) _ (fun g => ?_) (SmoothConvolutionOperator.IsLocallyConstantCompactSupport.int lh)
  ext y
  have : CompleteSpace (s.Z τ) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  exact hZ.1.proj _ _
theorem tr4 (sf : Soft K n) (hn : 0 < n) (hc : 0 < c) (s : L2Setting K n c) (hw : Function.Injective w)
    (cc : Continuous A ∧ HasCompactSupport A) (τ : Cusp K (Fin n)) (hτ : Triv c τ) (D : Finset ι)
    (U : ∀ i, Subgroup (GLv (Fin n) (w i))) (I : s.π.E →L[ℂ] s.π.E) (f₀ : ∀ i, GLv (Fin n) (w i) → ℂ)
    (hU : ∀ i ∈ D, IsCompactOpenSubgroup₄ (U i) ∧ ∀ h, IsLocallyConstantCompactSupport₂ h → BiInv (U i) h → Commute I (s.Ov (w i) h))
    (ht : ∀ f, (∀ i, IsLocallyConstantCompactSupport₂ (f i)) → (∀ i ∉ D, f i = f₀ i) → ∃ t, HasTr (I * s.R (ProductTestFunction₃ w A f)) t) :
    ∃ a : ℂ, ∀ f, (∀ i, IsLocallyConstantCompactSupport₂ (f i)) → (∀ i ∉ D, f i = f₀ i) → (∀ i ∈ D, BiInv (U i) (f i)) →
      HasTr (s.p τ * (I * s.R (ProductTestFunction₃ w A f)) * s.p τ) (a * ∏ i ∈ D, trR (mv n _) (τ.loc (w i)) (f i)) := by
  have ex : ∀ f, (∀ i, IsLocallyConstantCompactSupport₂ (f i)) → (∀ i ∉ D, f i = f₀ i) → ∃ t, HasTr (s.p τ * (I * s.R (ProductTestFunction₃ w A f)) * s.p τ) t :=
    fun f l o => by
      obtain ⟨t, ht⟩ := ht f l o
      obtain ⟨c1, a, -⟩ := (traceCalculus_holds _).2.2.1 _ (s.p τ) t ht
      obtain ⟨c2, -, b⟩ := (traceCalculus_holds _).2.2.1 _ (s.p τ) c1 a
      exact ⟨c2, b⟩
  refine ind_tr traceCalculus_holds (G := fun i => GLv (Fin n) (w i)) (fun i => IsLocallyConstantCompactSupport₂) (fun i => BiInv (U i))
    (fun f => s.p τ * (I * s.R (ProductTestFunction₃ w A f)) * s.p τ) (fun i => trR (mv n _) (τ.loc (w i))) D
    (fun i => eJ (mv n _) (U i)) f₀ (fun i hi => ⟨lcc_eJ (hU i hi).1.1 (hU i hi).1.2, biInvariant_subgroupIdempotent₂⟩) ex ?_ ?_
  · intro i hi f lf off
    obtain ⟨⟨o, k⟩, ci⟩ := hU i hi
    obtain ⟨Ψ, h1, h2⟩ := key sf s hw cc i f lf
    have le : IsLocallyConstantCompactSupport₂ (eJ (mv n (w i)) (U i)) := lcc_eJ o k
    have lu : ∀ j, IsLocallyConstantCompactSupport₂ (Function.update f i (eJ (mv n (w i)) (U i)) j) := fun j => by
      by_cases q : j = i
      · subst q; simpa using le
      · simpa [Function.update_of_ne q] using lf j
    obtain ⟨b, hb⟩ := ex _ lu fun j hj => by
      have q : j ≠ i := fun q => hj (q ▸ hi)
      rw [Function.update_of_ne q]; exact off j hj
    rw [h1 _ le] at hb
    have al := fun h (lh : IsLocallyConstantCompactSupport₂ h) (bh : BiInv (U i) h) =>
      alg (s.p τ) I Ψ (s.Ov (w i) (eJ (mv n (w i)) (U i))) (s.Ov (w i) h) (p_comm hn hc s τ hτ _ lh) (ci h lh bh) (h2 h lh)
        (integratedOperator_idempotent_mul_eq o k _ (SmoothConvolutionOperator.IsLocallyConstantCompactSupport.int lh) bh).1 (integratedOperator_idempotent_mul_eq o k _ (SmoothConvolutionOperator.IsLocallyConstantCompactSupport.int lh) bh).2
    obtain ⟨c', hc'⟩ := (exists_trace_eq_mul_localTrace sf hn hc s τ hτ (w i)).2 (U i) ⟨o, k⟩ _ b hb (fun x => by
      have : s.p τ * (I * (Ψ * s.Ov (w i) (eJ (mv n (w i)) (U i)))) * s.p τ = s.p τ * (I * (Ψ * s.Ov (w i) (eJ (mv n (w i)) (U i))) * s.p τ) := mul_assoc _ _ _
      rw [this]; exact p_mem s τ _) fun h lh bh => (al h lh bh).1
    refine ⟨c', fun h lh bh => ?_⟩
    have := hc' h lh bh
    rw [(al h lh bh).2, ← h1 h lh] at this
    exact this
  · intro i hi t0 h lh bh
    obtain ⟨⟨o, k⟩, ci⟩ := hU i hi
    have gd := loc_good hn hc s τ hτ (w i)
    have z := op_e_zero o k lGrp_GLv (SimpleTraceFormula.adm_gl gd) t0
    have z' := op_h_zero o k lGrp_GLv gd.1 z lh bh
    refine ⟨by show trR _ _ _ = 0; rw [trR, z', SmoothConvolutionOperator.finiteRankTrace_zero], fun f lf => ?_⟩
    have lu : ∀ j, IsLocallyConstantCompactSupport₂ (Function.update f i h j) := fun j => by
      by_cases q : j = i
      · subst q; simpa using lh
      · simpa [Function.update_of_ne q] using lf j
    ext y
    have := testFunction_apply_eq_zero_of_local_eq_zero sf hn hc s hw cc τ hτ lu i (by simpa using z') (p_mem s τ y)
    show s.p τ (I (s.R _ (s.p τ y))) = 0
    rw [this, map_zero, map_zero]
theorem admissible_testFunction_of_cuspidal (sf : Soft K n) (hn : 0 < n) (hc : 0 < c) (s : L2Setting K n c) (hw : Function.Injective w)
    (t4 : T4 (mI K n) A) {f : ∀ i, GLv (Fin n) (w i) → ℂ} (lf : ∀ i, IsLocallyConstantCompactSupport₂ (f i)) (i : ι) (ci : CuspLoc (f i)) :
    Adm (AdelicUnipotentRadicals K n) s.hD (ProductTestFunction₃ w A f) := by
  have cc := t4.cc sf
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
  exact TensorTestFunction.adm_gl sf (smoothedCuspFormsBounded_of_adelicGroupProperties soft) hn hc s.hD t4 (lcc_Ff sf hw lf) cu
end SimpleTraceFormula.Side
namespace SimpleTraceFormula.SpectralComparison
open Side
theorem side : ProductOperatorOnCuspForm := by
  intro K _ _ n c s hn hc ι _ w A hw t4
  have sf := soft K n
  have cc := t4.cc sf
  refine ⟨fun f lf ⟨i, ci⟩ => admissible_testFunction_of_cuspidal sf hn hc s hw t4 lf i ci, fun τ hτ => ⟨fun f lf h y hy => ?_,
    fun f f' a H => prop sf hn hc s hw cc τ hτ H, fun D U I f₀ hU ht => tr4 sf hn hc s hw cc τ hτ D U I f₀ hU ht⟩⟩
  rcases h with ⟨i, h⟩ | ⟨x, hx, h⟩
  · exact testFunction_apply_eq_zero_of_local_eq_zero sf hn hc s hw cc τ hτ lf i h hy
  · exact testFunction_apply_eq_zero_of_not_spherical sf hn hc s hw cc τ hτ lf hx h hy
end SimpleTraceFormula.SpectralComparison
