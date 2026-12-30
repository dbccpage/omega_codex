import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.CuspidalMatrixCoefficients
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.PureVectors
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.RootExchange
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace Classical Matrix.Norms.Operator Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWhittakerTheory.Coef
open RankinSelbergTheory SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath AutomorphicRepresentationsGL LocalHarmonicAnalysis.StrongMultiplicityOne₂ EisensteinContinuation.N RankinSelbergTheory.WhittakerModels
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG eR eC)
open AutomorphicRepresentationsGL.Loc (cp Kf cp_jF_snd localComponent_finiteEmbedding_of_ne₂)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {π : Cusp K (Fin n)}
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 4000000 in
theorem exists_hilbert_model_with_L2_pairing (hn : 0 < n) (hu : π.Unitary) (b : Bool) (ν : Measure (RankinSelbergTheory.ArchimedeanGL₃ K n)) [ν.IsHaarMeasure] :
    ∃ (D : Dat π) (h : _) (W : _), Md b ν (tE D h) D.i W ∧ ∃ (M : Measure (G1 K (Fin n))), IsFiniteMeasure M ∧
      ∀ w : D.E.E, ∃ η, Integrable η M ∧ ∀ φ : π.1, ⟪w, D.i φ⟫_ℂ = ∫ y, φ.1 y.1 * η y ∂M := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨s, s0, hs⟩ := hu
  obtain ⟨-, μ, D, hμ, hD, h⟩ := π.2
  obtain ⟨hf, sm⟩ := reductionTheoryStatement_numberField K n μ D hμ hD
  have := WhittakerFunctionals.right_of_lattice μ hD hf
  let r := (res1 (K := K) (ι := Fin n)).submoduleMap π.1
  have rs := (res1 (K := K) (ι := Fin n)).submoduleMap_surjective π.1
  have ri : Function.Injective r := fun a b e => Subtype.ext (funext fun g => by
    rw [hs.eq a.2, hs.eq b.2]; exact congrArg _ (congrFun (congrArg Subtype.val e) (AutomorphicRepresentationsGL.pj g)))
  have k : ∀ φ ∈ π.1, ∀ g x, φ (g * x) = Complex.exp (s * tG g) * (Complex.exp (s * tG x) * φ (AutomorphicRepresentationsGL.pj g * AutomorphicRepresentationsGL.pj x).1) :=
    fun φ hφ g x => by rw [hs.eq hφ, logNormDet_mul, AutomorphicRepresentationsGL.normOneProj_mul]; push_cast; rw [mul_add, Complex.exp_add, mul_assoc]
  have cv : ∀ (X : Type) [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
      (ν : Measure X) [IsFiniteMeasureOnCompacts ν] [SFinite ν] (p : X → G K n), Continuous p → ∀ α : X → ℂ, Cc α →
      ∀ φ : π.1, ∃ ψ : π.1, (ψ.1 = fun g => ∫ x, α x * φ.1 (g * p x) ∂ν) ∧
        jH h.1 (r ψ) = ∫ x, (α x * Complex.exp (s * tG (p x))) • π0 h.1 (pj (p x)) (jH h.1 (r φ)) ∂ν :=
    fun X _ _ _ _ ν _ _ p hp α hα φ => by
    obtain ⟨m, e2⟩ := integral_smul_rep_jH_eq_jH_conv h.1 hD ν (AutomorphicRepresentationsGL.continuous_normOneProj.comp hp) (α := fun x => α x * Complex.exp (s * tG (p x)))
      (hα.1.mul ((cS s s0).cont.comp hp)) hα.2.mul_right (r φ)
    obtain ⟨ψ, e1⟩ := rs ⟨_, m⟩
    refine ⟨ψ, funext fun g => ?_, (congrArg _ e1).trans e2.symm⟩
    rw [hs.eq ψ.2, show ψ.1 (AutomorphicRepresentationsGL.pj g).1 = ∫ x, _ ∂ν from congrFun (congrArg Subtype.val e1) (AutomorphicRepresentationsGL.pj g), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [k _ φ.2 g (p x)]
    show _ * (_ * φ.1 (AutomorphicRepresentationsGL.pj g * AutomorphicRepresentationsGL.pj (p x)).1) = _
    ring
  have fc : IsFiniteMeasureOnCompacts (μ.map (Subtype.val : _ → G K n)) := ⟨fun C hC => by
    rw [me.map_apply]
    exact (AutomorphicRepresentationsGL.isClosed_normOneSubgroup.isClosedEmbedding_subtypeVal.isCompact_preimage hC).measure_lt_top⟩
  have ca := compactApproximateIdentity_ucomp_map_val (hsURep h hD Γ1_fin) μ (compactApproximateIdentity_of_smoother h.1 hD Γ1_fin hf sm)
  let d : Dat π := ⟨s, unitaryPullback (hsURep h hD Γ1_fin) pjH AutomorphicRepresentationsGL.continuous_normOneProj fun g => ⟨g.1, AutomorphicRepresentationsGL.normOneProj_coe g⟩, jH h.1 ∘ₗ r,
    (EisensteinContinuation.N.hilbertEmbedding_injective h.1 hD).comp ri, (congrArg Dense (rs.range_comp (jH h.1))).mpr (denseRange_jH h.1), fun g φ => by
      refine .trans ?_ (congrArg _ (π0_j h.1 hD (AutomorphicRepresentationsGL.pj g) (r φ)).symm)
      rw [← map_smul]
      refine congrArg (jH h.1) (Subtype.ext (funext fun x => ?_))
      have := k _ φ.2 x.1 g
      rw [tG_eq_zero_of_mem_G1, AutomorphicRepresentationsGL.normOneProj_coe] at this
      rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at this
      exact this, ⟨_, fc, ca⟩,
    fun X _ _ _ _ _ ν _ p hp α hα φ => cv X ν p hp α ⟨hα, .of_compactSpace _⟩ φ⟩
  obtain ⟨W, S, hW⟩ := exSt' (additiveCharacter_property b) hD
  have le : π.1.map res1 ≤ C2S (Γ1 K (Fin n)) μ D ∅ := fun φ a => let c := h.1.1 a; ⟨c.1, c.2.1, c.2.2.1, fun _ h => h.elim⟩
  obtain ⟨U, -, t1, t2⟩ := RestrictedProductFlath.exists_inc h.1 hD (cuspidalL2Space_closed_invariant hD) le
  obtain ⟨W, M⟩ : ∃ W, Md b ν (tE d s0) d.i W := by
   refine exists_whittakerModel_of_smoothing b ν d s0 hD U (fun φ => ⟨_, t1 (r φ), rfl⟩) (fun g x => t2 _ x) fc ca (fun a ha x hx => ?_)
    fun a ha φ => cv _ ν (fun x => (x, 1)) (Continuous.prodMk_left 1) a ha φ
   obtain ⟨φ, e⟩ := S.mem ν h.1 ha (v := x) hx
   obtain ⟨φ, rfl⟩ := rs φ
   exact ⟨φ, e⟩
  have fm : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using hf⟩
  refine ⟨d, s0, W, M, μ.restrict D, fm, fun w => ⟨_, ((Lp.memLp w.1).star.integrable one_le_two :),
    fun φ => inner_hilbertEmbedding h.1 (r φ) w⟩⟩
end ArchimedeanWhittakerTheory.Coef
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate InnerProductSpace Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWhittakerTheory.Coef
open SymplecticTransfer LocalHarmonicAnalysis AutomorphicRepresentationsGL RankinSelbergTheory RankinSelbergTheory.WhittakerModels
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
theorem WK_integral_mul_right_convolution {χ : AddChar (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct K) ℂ} (h : LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsNondegenerateAdeleCharacter χ) (ν : Measure (RankinSelbergTheory.ArchimedeanGL₃ K m)) [ν.IsHaarMeasure]
    {p : RankinSelbergTheory.ArchimedeanGL₃ K m → G K m} {η} {φ : G K m → ℂ} (hp : Continuous p) (hη : Continuous η) (hs : HasCompactSupport η)
    (hφ : Continuous φ) (k g) : PartialWhittakerCoefficient χ k (fun g => ∫ x, φ (g * p x) * η x ∂ν) g = ∫ x, PartialWhittakerCoefficient χ k φ (g * p x) * η x ∂ν := by
  have c := RankinSelbergTheory.RootExchange₂.ψ_cont (m := m) h
  have := ConstantTermBlocks.SymplecticTransfer.IsQ.swap (LocalHarmonicAnalysis.StrongMultiplicityOne₂.qV (F := K) (n := m) k) ν (f := fun u x => φ (u.1.1 * (g * p x)) * RankinSelbergTheory.RootExchange₂.ψ χ u.1)
    (by unfold Function.uncurry; fun_prop) hη hs
  refine .trans (integral_congr_ae (.of_forall fun u => ?_)) this
  simp only [← integral_mul_const, mul_assoc, mul_comm (η _)]; rfl
theorem WK_integral_mul_archimedean_convolution {χ : AddChar (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct K) ℂ} (h : LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsNondegenerateAdeleCharacter χ) (ν : Measure (RankinSelbergTheory.ArchimedeanGL₃ K m)) [ν.IsHaarMeasure]
    {η : RankinSelbergTheory.ArchimedeanGL₃ K m → ℂ} (hη : Continuous η) (hs : HasCompactSupport η) {φ : G K m → ℂ} (hφ : Continuous φ) (k g) :
    PartialWhittakerCoefficient χ k (fun g => ∫ x, η x * φ (g * (x, 1)) ∂ν) g = ∫ x, η x * PartialWhittakerCoefficient χ k φ (g * (x, 1)) ∂ν := by
  have := WK_integral_mul_right_convolution h ν (Continuous.prodMk_left (1 : GF K m)) hη hs hφ k g
  simp only [mul_comm (η _)] at this ⊢
  exact this
theorem continuous_smoothing (ν : Measure (RankinSelbergTheory.ArchimedeanGL₃ K m)) [ν.IsHaarMeasure] {a} (ha : (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) m).Test a)
    {f : RankinSelbergTheory.ArchimedeanGL₃ K m → ℂ} (hf : Continuous f) : Continuous (sm ν a f) := by
  have hc := WhittakerModels.tc ha
  have : sm ν a f = fun g => ∫ h in tsupport (fun h => a (rI h)), a (rI h) * f (g * h) ∂ν := funext fun g =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun h hh => by
      rw [image_eq_zero_of_notMem_tsupport hh, zero_mul]).symm
  rw [this]
  exact continuous_parametric_integral_of_continuous (f := fun g h => a (rI h) * f (g * h))
    ((hc.1.comp continuous_snd).mul (hf.comp (continuous_fst.mul continuous_snd))) hc.2
theorem sc_bd {φ : G K m → ℂ} (hφ : IsSmoothBoundedCuspidal φ) : ∃ C, ∀ g, ‖φ g‖ ≤ C := by
  obtain ⟨B, hB⟩ := hφ.bd 0
  refine ⟨B, fun g => ?_⟩
  have := hB 0 le_rfl (g * ((uI (1 : ArchimedeanMatrixAlgebra₂ K m), 1) : G K m)⁻¹)
  rw [norm_iteratedFDeriv_zero] at this
  have e : (((1 : RankinSelbergTheory.ArchimedeanGL₃ K m), (1 : GF K m)) : G K m) = 1 := rfl
  simpa [lc, mul_assoc, e] using this
theorem inner_smoothed_vector (ν : Measure (RankinSelbergTheory.ArchimedeanGL₃ K m)) [ν.IsHaarMeasure] {E1 : URep (RankinSelbergTheory.ArchimedeanGL₃ K m)} {a}
    (ha : (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) m).Test a) (U v : E1.E) (g) :
    ⟪U, E1.ρ g (∫ h, a (rI h) • E1.ρ h v ∂ν)⟫_ℂ = ∫ h, a (rI h) * ⟪U, E1.ρ (g * h) v⟫_ℂ ∂ν := by
  have hc := WhittakerModels.tc ha
  have i1 : Integrable (fun h => a (rI h) • E1.ρ h v) ν := UnitaryContinuousRep.op_int (ur E1) (hc.1.integrable_of_hasCompactSupport hc.2) v
  have i2 : Integrable (fun h => E1.ρ g (a (rI h) • E1.ρ h v)) ν :=
    ((E1.ρ g).toContinuousLinearEquiv.toContinuousLinearMap).integrable_comp i1
  rw [show E1.ρ g (∫ h, a (rI h) • E1.ρ h v ∂ν) = ∫ h, E1.ρ g (a (rI h) • E1.ρ h v) ∂ν from
    ((E1.ρ g).toLinearIsometry.integral_comp_comm _).symm, ← integral_inner i2]
  refine integral_congr_ae (.of_forall fun h => ?_)
  simp only [map_smul, inner_smul_right, ← (ur E1).mul]
end ArchimedeanWhittakerTheory.Coef
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate InnerProductSpace Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWhittakerTheory.Coef
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.GlobalFlathSymplectic AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification EisensteinContinuation.N RankinSelbergTheory RankinSelbergTheory.WhittakerModels
variable {K : Type} [Field K] [NumberField K] {m : ℕ} {π : Cusp K (Fin m)} {ν : Measure (RankinSelbergTheory.ArchimedeanGL₃ K m)} [ν.IsHaarMeasure]
theorem coef_step {E1 : URep (RankinSelbergTheory.ArchimedeanGL₃ K m)} {U v : E1.E} {F₀ : ArchimedeanMaximalCompact K m → ℂ} (cF : Continuous F₀) {f : RankinSelbergTheory.ArchimedeanGL₃ K m → ℂ}
    (hf : Continuous f) {a} (t : (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (AutomorphicRepresentationsGL.RP K) (CP K) m).Test a)
    (H : ∀ g, ⟪U, E1.ρ g v⟫_ℂ = ∫ k, F₀ k * f (kI k * g) ∂μK K m) (g) :
    ⟪U, E1.ρ g (∫ h, a (rI h) • E1.ρ h v ∂ν)⟫_ℂ = ∫ k, F₀ k * sm ν a f (kI k * g) ∂μK K m :=
  (inner_smoothed_vector ν t U v g).trans ((integral_congr_ae (.of_forall fun h => congrArg (a (rI h) * ·) (H (g * h)))).trans
    (integral_coefficient_eq_coefficient_smoothing ν hf cF t g))
theorem kap (D : Dat π) (h : D.s.re = 0) {Mm : Measure (G1 K (Fin m))} [IsFiniteMeasure Mm]
    (hL2 : ∀ w : D.E.E, ∃ η, Integrable η Mm ∧ ∀ φ : π.1, ⟪w, D.i φ⟫_ℂ = ∫ y, φ.1 y.1 * η y ∂Mm)
    {E1 : URep (RankinSelbergTheory.ArchimedeanGL₃ K m)} (Y : E1.E →L[ℂ] D.E.E) (hY : ∀ g v, Y (E1.ρ g v) = (tE D h).ρ (g, 1) (Y v)) {c : ℂ} (c0 : c ≠ 0)
    (hc : ∀ u v, ⟪Y u, Y v⟫_ℂ = c * ⟪u, v⟫_ℂ) {φ : π.1} (sφ : RankinSelbergTheory.IsSmoothBoundedCuspidal φ.1) {X : E1.E} (hX : D.i φ = Y X) {f : RankinSelbergTheory.ArchimedeanGL₃ K m → ℂ}
    (H : ∀ z' : E1.E, z' ≠ 0 → ∃ (U : E1.E) (F₀ : ArchimedeanMaximalCompact K m → ℂ), Continuous F₀ ∧ ⟪U, z'⟫_ℂ ≠ 0 ∧
      ∀ g, ⟪U, E1.ρ g X⟫_ℂ = ∫ k, F₀ k * f (kI k * g) ∂μK K m)
    (κ : RankinSelbergTheory.ArchimedeanGL₃ K m → ℂ) (hk : Integrable κ ν) (h0 : ∃ y : G K m, ∫ x, κ x * φ.1 (y * (x, 1)) ∂ν ≠ 0) :
    ∃ (η : G1 K (Fin m) → ℂ) (F₀ : ArchimedeanMaximalCompact K m → ℂ), Integrable η Mm ∧ Continuous F₀ ∧
      (∀ g, ∫ y, φ.1 (y.1 * (g, 1)) * η y ∂Mm = ∫ k, F₀ k * f (kI k * g) ∂μK K m) ∧
      ∫ y, (∫ x, κ x * φ.1 (y.1 * (x, 1)) ∂ν) * η y ∂Mm ≠ 0 := by
  obtain ⟨y0, hy0⟩ := h0
  obtain ⟨C, hC⟩ := sc_bd sφ
  have hq : Measurable fun x : RankinSelbergTheory.ArchimedeanGL₃ K m => ((x, 1) : G K m) := (Continuous.prodMk_left 1).measurable
  have hφc := π.cont φ.2
  have hz : D.i ⟨_, E5.convolution_right_mem hk hq hφc hC φ.2⟩ = Y (∫ x, κ x • E1.ρ x X ∂ν) :=
    (E5.convolution_i hk hq hφc hC D h hL2 φ.2).trans ((E5.integralOperator_apply _ hk hq _).trans ((integral_congr_ae (.of_forall fun x =>
      (congrArg (fun v => κ x • (tE D h).ρ (x, 1) v) hX).trans ((congrArg (κ x • ·) (hY x X).symm).trans
        (map_smul _ _ _).symm))).trans (Y.integral_comp_comm (UnitaryContinuousRep.op_int (ur E1) hk X))))
  obtain ⟨U, F₀, cF, Uz, hU⟩ := H (∫ x, κ x • E1.ρ x X ∂ν) fun z0 =>
    hy0 (congrFun (congrArg Subtype.val (D.inj (hz.trans ((congrArg Y z0).trans (Y.map_zero.trans D.i.map_zero.symm))))) y0)
  obtain ⟨η, hη, hp⟩ := hL2 (Y U)
  refine ⟨η, fun k => c * F₀ k, hη, continuous_const.mul cF, fun g => ?_, fun z => ?_⟩
  · have e : D.i ⟨rt (g, 1) φ.1, π.rinv _ _ φ.2⟩ = Y (E1.ρ g X) :=
      (D.eqv (g, 1) φ).trans ((congrArg ((tE D h).ρ (g, 1)) hX).trans (hY g X).symm)
    refine (hp ⟨rt (g, 1) φ.1, π.rinv _ _ φ.2⟩).symm.trans ?_
    rw [e, hc, hU, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun k => (mul_assoc _ _ _).symm)
  · have e := (hp ⟨_, E5.convolution_right_mem hk hq hφc hC φ.2⟩).trans z
    rw [hz, hc] at e
    exact Uz ((mul_eq_zero.1 e).resolve_left c0)
end ArchimedeanWhittakerTheory.Coef
end
end
