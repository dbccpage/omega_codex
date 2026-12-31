import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Defs
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Seminorms
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.LFunctions.GodementJacquet.ArchimedeanFunctionalEquation
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.E5
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.GlobalFlathSymplectic AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification EisensteinContinuation.N WhittakerModels
open AutomorphicRepresentationsGL.Loc (arch_core isCompact_adelicMaximalCompact₄)
section op
variable {H X : Type} [Group H] [TopologicalSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  [MeasurableSpace X] {μ : Measure X} {k : X → ℂ} {q : X → H} (σ : URep H) (hk : Integrable k μ) (hq : Measurable q)
include hk hq
theorem op_int (v : σ.E) : Integrable (fun x => k x • σ.ρ (q x) v) μ :=
  (hk.norm.mul_const ‖v‖).mono' (hk.1.smul ((σ.cont v).stronglyMeasurable.comp_measurable hq).aestronglyMeasurable)
    (.of_forall fun x => by simp [norm_smul])
def opK : σ.E →L[ℂ] σ.E := LinearMap.mkContinuous
  { toFun v := ∫ x, k x • σ.ρ (q x) v ∂μ
    map_add' a b := by simp only [map_add, smul_add]; exact integral_add (op_int σ hk hq a) (op_int σ hk hq b)
    map_smul' c a := by simp only [map_smul, smul_comm (k _) c, integral_smul, RingHom.id_apply] } (∫ x, ‖k x‖ ∂μ) fun v => by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp [norm_smul, integral_mul_const]
theorem integralOperator_apply (v) : opK σ hk hq v = ∫ x, k x • σ.ρ (q x) v ∂μ := rfl
theorem inner_integralOperator (u v) : ⟪u, opK σ hk hq v⟫_ℂ = ∫ x, k x * ⟪u, σ.ρ (q x) v⟫_ℂ ∂μ := by
  rw [integralOperator_apply, ← integral_inner (op_int σ hk hq v)]; simp only [inner_smul_right]
end op
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {π : Cusp K (Fin n)}
theorem exists_inner_eq_integral (hu : π.Unitary) : ∃ (D : Dat π) (_ : D.s.re = 0) (m : Measure (G1 K (Fin n))), IsFiniteMeasure m ∧
    ∀ w : D.E.E, ∃ η, Integrable η m ∧ ∀ φ : π.1, ⟪w, D.i φ⟫_ℂ = ∫ y, φ.1 y.1 * η y ∂m := by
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
  have fc : IsFiniteMeasureOnCompacts (μ.map (Subtype.val : _ → G K n)) := ⟨fun C hC => by
    rw [me.map_apply]
    exact (AutomorphicRepresentationsGL.isClosed_normOneSubgroup.isClosedEmbedding_subtypeVal.isCompact_preimage hC).measure_lt_top⟩
  have ca := compactApproximateIdentity_ucomp_map_val (hsURep h hD Γ1_fin) μ (compactApproximateIdentity_of_smoother h.1 hD Γ1_fin hf sm)
  have fm : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using hf⟩
  refine ⟨⟨s, unitaryPullback (hsURep h hD Γ1_fin) pjH AutomorphicRepresentationsGL.continuous_normOneProj fun g => ⟨g.1, AutomorphicRepresentationsGL.normOneProj_coe g⟩, jH h.1 ∘ₗ r,
    (EisensteinContinuation.N.hilbertEmbedding_injective h.1 hD).comp ri, (congrArg Dense (rs.range_comp (jH h.1))).mpr (denseRange_jH h.1), fun g φ => ?_, ⟨_, fc, ca⟩,
    fun X _ _ _ _ _ ν _ p hp α hα φ => ?_⟩, s0, μ.restrict D, fm, fun w => ⟨_, ?_, fun φ => inner_hilbertEmbedding h.1 (r φ) w⟩⟩
  · refine .trans ?_ (congrArg _ (π0_j h.1 hD (AutomorphicRepresentationsGL.pj g) (r φ)).symm)
    rw [← map_smul]
    refine congrArg (jH h.1) (Subtype.ext (funext fun x => ?_))
    have := k _ φ.2 x.1 g
    rw [tG_eq_zero_of_mem_G1, AutomorphicRepresentationsGL.normOneProj_coe] at this
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at this
    exact this
  · obtain ⟨m, e2⟩ := integral_smul_rep_jH_eq_jH_conv h.1 hD ν (AutomorphicRepresentationsGL.continuous_normOneProj.comp hp) (α := fun x => α x * Complex.exp (s * tG (p x)))
      (hα.mul ((cS s s0).cont.comp hp)) (.of_compactSpace _) (r φ)
    obtain ⟨ψ, e1⟩ := rs ⟨_, m⟩
    refine ⟨ψ, funext fun g => ?_, (congrArg _ e1).trans e2.symm⟩
    rw [hs.eq ψ.2, show ψ.1 (AutomorphicRepresentationsGL.pj g).1 = ∫ x, _ ∂ν from congrFun (congrArg Subtype.val e1) (AutomorphicRepresentationsGL.pj g), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [k _ φ.2 g (p x)]
    show _ * (_ * φ.1 (AutomorphicRepresentationsGL.pj g * AutomorphicRepresentationsGL.pj (p x)).1) = _
    ring
  · exact ((Lp.memLp w.1).star.integrable one_le_two :)
instance firstCountableTopology_adelicGL : FirstCountableTopology (G K n) := @TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _ _ AutomorphicRepresentationsGL.secondCountable_adelic_group
section pt
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {k : X → ℂ} {q : X → G K n} (hk : Integrable k μ)
  (hq : Measurable q) {φ : G K n → ℂ} (hφ : Continuous φ) {C : ℝ} (hC : ∀ g, ‖φ g‖ ≤ C)
include hk hq hφ hC
theorem fubini_integral_convolution_swap₂ {Y : Type} [MeasurableSpace Y] (l : Measure Y) [SFinite l] {p : Y → G K n} {η : Y → ℂ} (hp : Measurable p)
    (hη : Integrable η l) : ∫ y, (∫ x, k x * φ (p y * q x) ∂μ) * η y ∂l = ∫ x, k x * ∫ y, φ (p y * q x) * η y ∂l ∂μ := by
  simp only [← integral_mul_const, ← integral_const_mul]
  refine (integral_integral_swap (f := fun y x => k x * φ (p y * q x) * η y) ?_).trans (by simp only [mul_assoc])
  have := (hη.mul_prod hk).mul_bdd (hφ.measurable.comp ((hp.comp measurable_fst).mul (hq.comp measurable_snd))).aestronglyMeasurable
    (.of_forall fun z => hC _)
  exact this.congr (.of_forall fun z => by simp only [Function.uncurry, Function.comp, Pi.mul_apply]; ring)
theorem continuous_convolution_right₂ : Continuous fun g => ∫ x, k x * φ (g * q x) ∂μ :=
  continuous_of_dominated (fun g => hk.1.mul (hφ.measurable.comp (hq.const_mul g)).aestronglyMeasurable)
    (fun g => .of_forall fun x => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
    (hk.norm.mul_const C) (.of_forall fun x => by fun_prop)
theorem norm_convolution_right_le (g) : ‖∫ x, k x * φ (g * q x) ∂μ‖ ≤ (∫ x, ‖k x‖ ∂μ) * C := by
  rw [← integral_mul_const]
  exact norm_integral_le_of_norm_le (hk.norm.mul_const C) (.of_forall fun x => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
theorem convolution_right_mem (h : φ ∈ π.1) : (fun g => ∫ x, k x * φ (g * q x) ∂μ) ∈ π.1 :=
  A1.InWeakClosure.mem (S := range fun x => rt x φ) (fun Y _ l _ p η hp hη e => by
    rw [fubini_integral_convolution_swap₂ hk hq hφ hC l hp hη]
    have z : ∀ x, ∫ y, φ (p y * q x) * η y ∂l = 0 := fun x => e _ ⟨q x, rfl⟩
    simp only [z, mul_zero, integral_zero]) (continuous_convolution_right₂ hk hq hφ hC) (norm_convolution_right_le hk hq hφ hC) π
    (forall_mem_range.2 fun x => π.rinv x _ h)
theorem convolution_i (D : Dat π) (s0 : D.s.re = 0) {m : Measure (G1 K (Fin n))} [IsFiniteMeasure m]
    (hm : ∀ w : D.E.E, ∃ η, Integrable η m ∧ ∀ φ : π.1, ⟪w, D.i φ⟫_ℂ = ∫ y, φ.1 y.1 * η y ∂m) (h : φ ∈ π.1) :
    D.i ⟨_, convolution_right_mem hk hq hφ hC h⟩ = opK (tE D s0) hk hq (D.i ⟨φ, h⟩) := ext_inner_left ℂ fun w => by
  obtain ⟨η, a, b⟩ := hm w
  have : SFinite m := @instSFiniteOfSigmaFinite _ _ m (@IsFiniteMeasure.toSigmaFinite _ _ m ‹_›)
  rw [inner_integralOperator (tE D s0) hk hq w, b]
  show ∫ y, (∫ x, k x * φ (y.1 * q x) ∂μ) * η y ∂m = _
  rw [fubini_integral_convolution_swap₂ hk hq hφ hC m me.measurable a]
  congr 1; ext x; congr 1
  exact (b ⟨_, π.rinv (q x) _ h⟩).symm.trans (congrArg _ (D.eqv _ ⟨φ, h⟩))
end pt
open LocalHarmonicAnalysis.Lr hiding G
variable {𝕜 : Type} [RCLike 𝕜] {j0 : GL (Fin n) 𝕜 →* ArchimedeanGL₃ K n} {p : ArchimedeanGL₃ K n →* GL (Fin n) 𝕜}
theorem arch1' (P : InfinitePlaceEmbedding₂ j0 p) (D : Dat π) (h : D.s.re = 0) {M} (g : IsGK M) (hM : Maps ((MonoidHom.inl _ _).comp j0) M π.1) :
    ∃ (A : URep (GL (Fin n) 𝕜)) (a : A.E), a ≠ 0 ∧ BoundedIntertwiners A (ur (tE D h)) ((MonoidHom.inl _ _).comp j0) ≠ ⊥ ∧
      Maps (MonoidHom.id _) M (LinearMap.range (cf A 1 a)) := by
  obtain ⟨e, he⟩ := P.he
  obtain ⟨A, χ, a, hA, e1, hχ, a0, hs⟩ := UnitaryTraceComparison.Arc.arch' D tp j0 p P.cj P.cp P.pj P.cm P.k1 P.k2 he
  have cj : Continuous ((MonoidHom.inl _ (GF K n)).comp j0) := (Continuous.prodMk_left 1).comp P.cj
  obtain rfl : χ = ((cS D.s h).comp _ cj).c := funext e1
  refine ⟨twU A ((cS D.s h).comp _ cj), a, a0, hom_tw cj (cS D.s h) hA, ?_⟩
  rw [range_cf_twU _ _ hχ.K]
  obtain ⟨φ, h1, h0⟩ := D.ex tp
  refine (arch_core heckeAbs AutomorphicRepresentationsGL.inv π _ cj (StandardMaximalCompactAdelic K n ⊓ (p.comp (MonoidHom.fst (ArchimedeanGL₃ K n) (GF K n))).ker) (isCompact_adelicMaximalCompact₄.isClosed.inter
    (isClosed_singleton.preimage (P.cp.comp continuous_fst))) inf_le_left (fun g k hk => Prod.ext (P.cm g k.1 hk.2) (by simp))
    (fun k hk => ⟨p k.1, P.k2 _ (mem_KA'.1 hk).1, (StandardMaximalCompactAdelic K n).mul_mem hk ((StandardMaximalCompactAdelic K n).inv_mem (mem_KA'.2 ⟨P.k1 _ (P.k2 _ (mem_KA'.1 hk).1),
      one_mem _⟩)), by simp [MonoidHom.mem_ker, P.pj]⟩) ⟨φ.1, h1, fun e => h0 (Subtype.ext e)⟩ (irrGK_range_coefficient A hχ a0) hs g).1 hM
theorem link (P : InfinitePlaceEmbedding₂ j0 p) (hu : π.Unitary) {χ : Fin n → 𝕜 → ℂ} (qc : ∀ i, IsQuasiCharacter₂ (χ i))
    (hP : ∃ M ≤ Submodule.span ℂ (principalSeriesKFinite χ), IsGK M ∧ Maps ((MonoidHom.inl _ _).comp j0) M π.1)
    {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {k k' : X → ℂ} {q q' : X → Lr.G 𝕜 n} (hk : Integrable k μ)
    (hk' : Integrable k' μ) (hq : Measurable q) (hq' : Measurable q')
    (H : ∀ F, Coef χ F → ∫ x, k x * F (q x) ∂μ = ∫ x, k' x * F (q' x) ∂μ) {φ} (hφ : φ ∈ π.1) {C} (hC : ∀ g, ‖φ g‖ ≤ C) (h) :
    ∫ x, k x * φ (h * (j0 (q x), 1)) ∂μ = ∫ x, k' x * φ (h * (j0 (q' x), 1)) ∂μ := by
  obtain ⟨M, le, gk, mp⟩ := hP
  rw [span_principalSeriesKFinite] at le
  obtain ⟨D, s0, m, _, hL2⟩ := exists_inner_eq_integral hu
  obtain ⟨A, a, a0, hA, T, t, t0⟩ := arch1' P D s0 gk mp
  have dn := WhittakerFunctionals.dense_kFinite_vectors A _ (Loc.isCompact_unitaryMaximalCompact (𝕜 := 𝕜) (ι := Fin n))
  have e1 : opK A hk hq = opK A hk' hq' := ContinuousLinearMap.ext fun w => dn.induction (P := fun w => opK A hk hq w = opK A hk' hq' w)
    (fun w hw => dn.eq_of_inner_right (𝕜 := ℂ) fun u hu => by
      obtain ⟨f0, b0, b1⟩ := standardModule_coefficients ext Lr.inv n A a χ M T a0 qc le gk t ⟨u, hu⟩
      obtain ⟨f, c0, c1⟩ := Lr.G.onto gk (irrGK_range_coefficient A ch1 a0) t t0 _ ⟨⟨w, hw⟩, rfl⟩
      have := isProbabilityMeasure_hm (MaximalCompactGL 𝕜 n)
      have c := Lr.G.continuous_of_smoothG (le b0).1
      have c' := Lr.G.continuous_of_smoothG (le c0).1
      simp only [inner_integralOperator, b1 f c0 ⟨w, hw⟩ c1]
      exact H _ ⟨MaximalCompactGL 𝕜 n, _, inferInstance, inferInstance, _, inferInstance, hm _, Subtype.val, fun y g => conj (f0 y) * f g,
        inferInstance, continuous_subtype_val, fun y => y.2, by unfold Function.uncurry; fun_prop,
        fun y b g hb => by simp only [show f (b * g) = cB χ b * f g from (le c0).2.2 b g hb]; ring, fun g => rfl⟩)
    (isClosed_eq (by fun_prop) (by fun_prop)) w
  have cj : Continuous fun g => ((j0 g, 1) : G K n) := (Continuous.prodMk_left 1).comp P.cj
  have m1 := cj.measurable.comp hq
  have m2 := cj.measurable.comp hq'
  obtain ⟨S, hS, S0⟩ := (Submodule.ne_bot_iff _).1 hA
  obtain ⟨b, hb⟩ := DFunLike.ne_iff.1 S0
  have e2 (v) : (opK (tE D s0) hk m1 - opK (tE D s0) hk' m2) v = 0 := by
    refine ext_inner_left ℂ fun w => ?_
    rw [← ContinuousLinearMap.adjoint_inner_left, total (tE D s0) {y | ∃ c b, p c.1 = 1 ∧ y = (tE D s0).ρ c (S b)} ?_
      ⟨1, b, map_one _, ((ur (tE D s0)).one _).symm⟩ hb (y := ContinuousLinearMap.adjoint _ w) ?_, inner_zero_left, inner_zero_right]
    · rintro g _ ⟨c, b, hc, rfl⟩
      refine Submodule.subset_span ⟨g * c * (j0 (p g.1), 1)⁻¹, A.ρ (p g.1) b, by simp [hc, P.pj], ?_⟩
      rw [hS, ← (ur (tE D s0)).mul, ← (ur (tE D s0)).mul]
      congr 2
      simp [Prod.ext_iff]
    · rintro _ ⟨c, b, hc, rfl⟩
      have k0 {k q} (hk : Integrable k μ) (hq : Measurable q) : opK (tE D s0) hk (cj.measurable.comp hq) ((tE D s0).ρ c (S b)) =
          (tE D s0).ρ c (S (opK A hk hq b)) := by
        rw [integralOperator_apply, integralOperator_apply, ← S.integral_comp_comm (op_int A hk hq b)]
        refine .trans (integral_congr_ae (.of_forall fun x => ?_)) (((tE D s0).ρ c).toLinearIsometry.integral_comp_comm _)
        simp only [LinearIsometryEquiv.coe_toLinearIsometry, map_smul, Function.comp]
        rw [hS, ← (ur (tE D s0)).mul, ← (ur (tE D s0)).mul]
        exact congrArg (fun g => k x • (tE D s0).ρ g (S b)) (Prod.ext (P.cm _ _ hc) (by simp))
      rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.sub_apply, k0 hk hq, k0 hk' hq', e1, sub_self, inner_zero_left]
  have := (convolution_i hk m1 (π.cont hφ) hC D s0 hL2 hφ).trans ((sub_eq_zero.1 (e2 _)).trans (convolution_i hk' m2 (π.cont hφ) hC D s0 hL2 hφ).symm)
  exact congrFun (congrArg Subtype.val (D.inj this)) h
end RankinSelbergTheory.E5
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.E5
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification WhittakerModels
open LocalHarmonicAnalysis.Lr.Z (Mt un measurable_un)
open RankinSelbergTheory.E1 (zk hat PolynomialGaussian GodementJacquetEntireKernel)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {π : Cusp K (Fin n)}
theorem placeG {𝕜 : Type} [RCLike 𝕜] {j0 : GL (Fin n) 𝕜 →* ArchimedeanGL₃ K n} {p : ArchimedeanGL₃ K n →* GL (Fin n) 𝕜} (pl : InfinitePlaceEmbedding₂ j0 p)
    (hu : π.Unitary) {χ : Fin n → 𝕜 → ℂ} (qc : ∀ i, LocalHarmonicAnalysis.Lr.IsQuasiCharacter₂ (χ i))
    (hI : ∃ M ≤ Submodule.span ℂ (principalSeriesKFinite χ), IsGK M ∧ Maps ((MonoidHom.inl _ _).comp j0) M π.1)
    {μ : Measure (Mt 𝕜 n)} [SFinite μ] {k : Mt 𝕜 n → ℂ} {q : Mt 𝕜 n → LocalHarmonicAnalysis.Lr.G 𝕜 n} (hk : Integrable k μ) (hq : Measurable q)
    {m : ℕ} {κ : Fin m → Mt 𝕜 n → ℂ} (hκ : ∀ j, Integrable (κ j) μ) (c : Fin m → ℂ)
    (hF : ∀ F, LocalHarmonicAnalysis.Lr.Coef χ F → (∀ j, Integrable (fun x => κ j x * F (un x)) μ) ∧
      ∫ x, k x * F (q x) ∂μ = ∑ j, c j * ∫ x, κ j x * F (un x) ∂μ)
    {φ} (hφ : φ ∈ π.1) {C} (hC : ∀ g, ‖φ g‖ ≤ C) (h) :
    ∫ x, k x * φ (h * (j0 (q x), 1)) ∂μ = ∑ j, c j * ∫ x, κ j x * φ (h * (j0 (un x), 1)) ∂μ := by
  have cj : Continuous fun g => ((j0 g, 1) : G K n) := (Continuous.prodMk_left 1).comp pl.cj
  have i1 (j) : Integrable (fun x => κ j x * φ (h * (j0 (un x), 1))) μ :=
    (hκ j).mul_bdd ((π.cont hφ).measurable.comp ((cj.measurable.comp measurable_un).const_mul h)).aestronglyMeasurable
      (.of_forall fun x => hC _)
  rw [link pl hu qc hI (k' := fun x => ∑ j, c j * κ j x) hk (integrable_finset_sum _ fun j _ => (hκ j).const_mul _) hq measurable_un
    (fun F hF' => by
      rw [(hF F hF').2]
      simp only [Finset.sum_mul, mul_assoc]
      rw [integral_finset_sum _ fun j _ => ((hF F hF').1 j).const_mul _]
      simp only [integral_const_mul]) hφ hC h]
  simp only [Finset.sum_mul, mul_assoc]
  rw [integral_finset_sum _ fun j _ => (i1 j).const_mul _]
  simp only [integral_const_mul]
end RankinSelbergTheory.E5
end
end
