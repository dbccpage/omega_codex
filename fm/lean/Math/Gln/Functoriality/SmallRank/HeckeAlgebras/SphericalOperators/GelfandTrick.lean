import Gln.Functoriality.SmallRank.TraceFormula.GlobalCochains.KernelCommutation
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.NormalHeckeOperators
import Gln.Functoriality.SmallRank.TraceFormula.TwistedAssembly.HeckeKernelStatement
import Gln.Functoriality.SmallRank.RealGroups.GelfandInvariants.ModulusOfContinuity
section
open scoped InnerProductSpace NumberField Matrix Topology Classical
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S.GelfandTrickHeckeSum
open UnitaryBaseChange UnitaryTraceFormula S S.CompactIdempotent
attribute [local instance] complexPlaceLinearOrder
section grp
variable {Γ : Type} [Group Γ] {K : Subgroup Γ}
theorem f_tau (τ : Γ → Γ) (hd : ∀ g, ∃ k ∈ K, ∃ k' ∈ K, τ g = k * g * k') {f : Γ → ℂ}
    (hf : ∀ a ∈ K, ∀ b ∈ K, ∀ g, f (a * g * b) = f g) (g : Γ) : f (τ g) = f g := by
  obtain ⟨k, hk, k', hk', e⟩ := hd g
  rw [e]
  exact hf k hk k' hk' g
theorem gelfand_sum_right_eq_sum_left (τ : Γ → Γ) (hm : ∀ x y, τ (x * y) = τ y * τ x) (hi : ∀ x, τ (τ x) = x)
    (hd : ∀ g, ∃ k ∈ K, ∃ k' ∈ K, τ g = k * g * k') {t : Γ} (ht : (UnitaryTraceComparison.dc K t).Finite) (f : Γ → ℂ)
    (hf : ∀ a ∈ K, ∀ b ∈ K, ∀ g, f (a * g * b) = f g) (x : Γ) :
    ∑ c ∈ ht.toFinset, f (x * c.out) = ∑ c ∈ ht.toFinset, f (τ c.out * x) := by
  have hfix : f ∈ UnitarySimilitudeShimura.subgroupFixedVectors K (HeckeCommutation.rr (MonoidHom.id Γ)) := UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.2 fun k hk => funext fun y => by
    have := hf 1 K.one_mem k hk y
    simpa [HeckeCommutation.rightRegular_apply₂] using this
  have hR := UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.1 (UnitarySimilitudeShimura.Hk.heckeOperator_mem_fixedVectors₃ (HeckeCommutation.isHeckeFunction_indicator ht) hfix)
  have e : ∀ y, UnitarySimilitudeShimura.hk K (HeckeCommutation.rr (MonoidHom.id Γ)) (HeckeCommutation.ind K t) f y = ∑ c ∈ ht.toFinset, f (y * c.out) := fun y => by
    rw [HeckeCommutation.hecke_indicator_apply_eq_sum _ ht, Finset.sum_apply]
    rfl
  have rb : ∀ k ∈ K, ∀ y, (∑ c ∈ ht.toFinset, f (y * k * c.out)) = ∑ c ∈ ht.toFinset, f (y * c.out) := fun k hk y => by
    rw [← e, ← e]
    exact congrFun (hR k hk) y
  have lb : ∀ k ∈ K, ∀ y, (∑ c ∈ ht.toFinset, f (k * y * c.out)) = ∑ c ∈ ht.toFinset, f (y * c.out) := fun k hk y => by
    refine Finset.sum_congr rfl fun c _ => ?_
    have := hf k hk 1 K.one_mem (y * c.out)
    simpa [mul_assoc] using this
  obtain ⟨k, hk, k', hk', ex⟩ := hd x
  have h1 : (∑ c ∈ ht.toFinset, f (x * c.out)) = ∑ c ∈ ht.toFinset, f (τ x * c.out) := by
    rw [ex, rb k' hk', lb k hk]
  rw [h1]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact (congrArg f (by rw [hm, hi])).trans (f_tau τ hd hf _)
theorem sum_tau (τ : Γ → Γ) (hd : ∀ g, ∃ k ∈ K, ∃ k' ∈ K, τ g = k * g * k') {s : Γ} (hs : (UnitaryTraceComparison.dc K s⁻¹).Finite)
    (F : Γ → ℂ) (hF : ∀ a ∈ K, ∀ b ∈ K, ∀ g, F (a * g * b) = F g) :
    ∑ c ∈ hs.toFinset, F (τ c.out)⁻¹ = hs.toFinset.card • F s := by
  refine (Finset.sum_congr rfl fun c hc => ?_).trans (Finset.sum_const _)
  obtain ⟨u, hu, rfl⟩ := hs.mem_toFinset.1 hc
  obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul K (u * s⁻¹)
  obtain ⟨a, ha, b, hb, e2⟩ := hd ((u * s⁻¹ : Γ) : Γ ⧸ K).out
  rw [e2, e]
  have e3 : (a * (u * s⁻¹ * (k : Γ)) * b)⁻¹ = ((k : Γ) * b)⁻¹ * s * (a * u)⁻¹ := by group
  rw [e3]
  exact hF _ (K.inv_mem (K.mul_mem k.2 hb)) _ (K.inv_mem (K.mul_mem ha hu)) s
theorem eq_pair {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {a b : X} (h : ⟪a - b, a⟫_ℂ = ⟪a - b, b⟫_ℂ) : a = b := by
  have : ⟪a - b, a - b⟫_ℂ = 0 := by rw [inner_sub_right, h, sub_self]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 this)
end grp
section top
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] (π : UnitaryContinuousRep G) (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
theorem integratedOperator_sum_mul_left {ι : Type} (s : Finset ι) (b : ι → G) {a : G → ℂ} (ha : Integrable a μ) (v : π.E) :
    SimpleTraceFormula.Op π μ (fun y => ∑ i ∈ s, a (b i * y)) v = ∑ i ∈ s, π.ρ (b i)⁻¹ (SimpleTraceFormula.Op π μ a v) := by
  have hi : ∀ i, Integrable (fun y => a (b i * y)) μ := fun i => ha.comp_mul_left (b i)
  rw [CochainOperators.op_ap π μ (integrable_finsetSum _ fun i _ => hi i)]
  simp_rw [Finset.sum_smul]
  rw [integral_finsetSum _ fun i _ => π.op_int (hi i) v]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [CochainOperators.op_lt π μ ha, inv_inv, CochainOperators.op_ap π μ (hi i)]
end top
end S.GelfandTrickHeckeSum
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S.GelfandTrickHeckeSum
open UnitaryBaseChange UnitaryTraceFormula S S.CompactIdempotent
attribute [local instance] complexPlaceLinearOrder
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n)
  {J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)} {V : Finset (Pl E)}
def BiJ (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)) (φ : SimpleTraceFormula.GF E (n + 1) → ℂ) : Prop :=
  ∀ j : SimpleTraceFormula.GF E (n + 1), (∀ w, SimpleTraceFormula.cp w j ∈ J w) → ∀ x, φ (j * x) = φ x ∧ φ (x * j) = φ x
theorem gl_sum {w : Pl E} (hw : J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) {φ : SimpleTraceFormula.GF E (n + 1) → ℂ} (hφ : BiJ J φ)
    (t : GLv (Fin (n + 1)) w) (x : SimpleTraceFormula.GF E (n + 1)) :
    ∑ c ∈ (HeckeCommutation.finite_doubleCoset_integralGL w t).toFinset, φ (x * UnitaryTraceFormula.inc w c.out) =
      ∑ c ∈ (HeckeCommutation.finite_doubleCoset_integralGL w t).toFinset, φ (UnitaryTraceFormula.inc w (LocalHarmonicAnalysis.GelfandKazhdan.trG c.out) * x) := by
  obtain ⟨g, x', hx, hc⟩ : ∃ (g : GLv (Fin (n + 1)) w) (x' : SimpleTraceFormula.GF E (n + 1)), x = UnitaryTraceFormula.inc w g * x' ∧
      ∀ g', UnitaryTraceFormula.inc w g' * x' = x' * UnitaryTraceFormula.inc w g' := by
    refine ⟨SimpleTraceFormula.cp w x, (UnitaryTraceFormula.inc w (SimpleTraceFormula.cp w x))⁻¹ * x, by rw [mul_inv_cancel_left], fun g' => SimpleTraceFormula.Soft.finiteAdelicGL_ext_component _ _ fun v => ?_⟩
    have e1 : SimpleTraceFormula.cp w ((UnitaryTraceFormula.inc w (SimpleTraceFormula.cp w x))⁻¹ * x) = 1 := by
      rw [map_mul, map_inv, (HeckeCommutation.inc_spec w _).1, inv_mul_cancel]
    by_cases hv : v = w
    · subst hv; simp [(HeckeCommutation.inc_spec v g').1, e1]
    · simp [(HeckeCommutation.inc_spec w g').2 v hv]
  have hf : ∀ a ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1)), ∀ b ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1)), ∀ h,
      (fun h => φ (UnitaryTraceFormula.inc w h * x')) (a * h * b) = (fun h => φ (UnitaryTraceFormula.inc w h * x')) h := fun a ha b hb h => by
    have e : UnitaryTraceFormula.inc w (a * h * b) * x' = UnitaryTraceFormula.inc w a * ((UnitaryTraceFormula.inc w h * x') * UnitaryTraceFormula.inc w b) := by
      rw [inc_mul, inc_mul, mul_assoc (UnitaryTraceFormula.inc w a * UnitaryTraceFormula.inc w h), hc b]
      simp only [mul_assoc]
    show φ (UnitaryTraceFormula.inc w (a * h * b) * x') = _
    rw [e, (hφ _ (HeckeMultiplicativity₂.inc_J (hw.symm ▸ ha)) _).1, (hφ _ (HeckeMultiplicativity₂.inc_J (hw.symm ▸ hb)) _).2]
  have key := gelfand_sum_right_eq_sum_left LocalHarmonicAnalysis.GelfandKazhdan.trG LocalHarmonicAnalysis.GelfandKazhdan.isContinuousAntiInvolution_transpose.mul LocalHarmonicAnalysis.GelfandKazhdan.isContinuousAntiInvolution_transpose.inv LocalHarmonicAnalysis.GelfandKazhdan.transpose_mem_doubleCoset (HeckeCommutation.finite_doubleCoset_integralGL w t)
    (fun h : GLv (Fin (n + 1)) w => φ (UnitaryTraceFormula.inc w h * x')) hf g
  refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) (key.trans (Finset.sum_congr rfl fun c _ => ?_))
  · show φ (x * UnitaryTraceFormula.inc w c.out) = φ (UnitaryTraceFormula.inc w (g * c.out) * x')
    rw [hx, inc_mul, mul_assoc, mul_assoc, hc]
  · show φ (UnitaryTraceFormula.inc w (LocalHarmonicAnalysis.GelfandKazhdan.trG c.out * g) * x') = φ (UnitaryTraceFormula.inc w (LocalHarmonicAnalysis.GelfandKazhdan.trG c.out) * x)
    rw [hx, inc_mul, mul_assoc]
theorem comp_tr (P : MvPolynomial (V × Fin (n + 1)) ℂ) {ι : Type} [Fintype ι] (c : ι → ℂ) (a : ι → SimpleTraceFormula.GF E (n + 1))
    (h : ∀ ψ, hP V P ψ = fun x => ∑ i, c i * ψ (x * a i)) (ψ : SimpleTraceFormula.GF E (n + 1) → ℂ) :
    hP V P ψ ∘ e0 E (n + 1) = fun y => ∑ i, c i * (ψ ∘ e0 E (n + 1)) (y * (e0 E (n + 1)).symm (a i)) := by
  rw [h]
  funext y
  simp only [Function.comp, map_mul, ContinuousMulEquiv.apply_symm_apply]
theorem int_hP (P : MvPolynomial (V × Fin (n + 1)) ℂ) {ψ : SimpleTraceFormula.GF E (n + 1) → ℂ}
    (hi : Integrable (ψ ∘ e0 E (n + 1)) d.μf) : Integrable (hP V P ψ ∘ e0 E (n + 1)) d.μf := by
  have := d.hf
  obtain ⟨ι, f, c, a, h⟩ := hP_tr P
  rw [comp_tr P c a h]
  exact S.CompactIdempotent.tr_int d.μf c _ hi
theorem comp_e0_mul_right_invariant {ψ : SimpleTraceFormula.GF E (n + 1) → ℂ} (h : ψ ∈ RightLevelInvariantFunctions J) (k) (hk : k ∈ K1 J) (y : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))) :
    (ψ ∘ e0 E (n + 1)) (y * k) = (ψ ∘ e0 E (n + 1)) y := by
  simp only [Function.comp, map_mul]
  exact h _ (Subgroup.mem_comap.1 hk) _
section fx
variable {G : Type} [Group G] [TopologicalSpace G] {π : UnitaryContinuousRep G} {K : Subgroup G}
theorem fixedVector_sub {a b : π.E} (ha : S.CompactIdempotent.IsFixedBySubgroup₃ π K a) (hb : S.CompactIdempotent.IsFixedBySubgroup₃ π K b) : S.CompactIdempotent.IsFixedBySubgroup₃ π K (a - b) := fun k hk => by
  rw [map_sub, ha k hk, hb k hk]
theorem fixedVector_add {a b : π.E} (ha : S.CompactIdempotent.IsFixedBySubgroup₃ π K a) (hb : S.CompactIdempotent.IsFixedBySubgroup₃ π K b) : S.CompactIdempotent.IsFixedBySubgroup₃ π K (a + b) := fun k hk => by
  rw [map_add, ha k hk, hb k hk]
theorem fixedVector_smul (c : ℂ) {a : π.E} (ha : S.CompactIdempotent.IsFixedBySubgroup₃ π K a) : S.CompactIdempotent.IsFixedBySubgroup₃ π K (c • a) := fun k hk => by
  rw [map_smul, ha k hk]
end fx
theorem integratedOperator_heckePolynomial (hJ : IsLevel J) (P : MvPolynomial (V × Fin (n + 1)) ℂ) {ψ : SimpleTraceFormula.GF E (n + 1) → ℂ}
    (hψ : ψ ∈ RightLevelInvariantFunctions J) (hi : Integrable (ψ ∘ e0 E (n + 1)) d.μf) (v : (L2A d).E) :
    FiniteConvolutionOperatorL2 d (hP V P ψ ∘ e0 E (n + 1)) v = FiniteConvolutionOperatorL2 d (ψ ∘ e0 E (n + 1)) (FiniteConvolutionOperatorL2 d (hkP d J V P) v) := by
  have := d.hf
  obtain ⟨ι, f, c, a, h⟩ := hP_tr P
  have k : FiniteConvolutionOperatorL2 d (hkP d J V P) v = FiniteConvolutionOperatorL2 d (S.CompactIdempotent.eK d.μf (K1 J)) (∑ i, c i • (L2f d).ρ ((e0 E (n + 1)).symm (a i))⁻¹ v) :=
    (congrArg (fun g => FiniteConvolutionOperatorL2 d g v) (hkP_eq_hkF d J V P)).trans
      ((op_hP d P c a h (ψ := eps J) (by rw [hkF_eps_eq_compactIdempotent]; exact S.CompactIdempotent.integrable_compactIdempotent d.μf (K1_open J hJ) (K1_compact J hJ)) v).trans
        (congrArg (fun g => FiniteConvolutionOperatorL2 d g _) (hkF_eps_eq_compactIdempotent d J)))
  refine (congrArg (fun g => FiniteConvolutionOperatorL2 d g v) (comp_tr P c a h ψ)).trans ((S.CompactIdempotent.op_tr (L2f d) d.μf c _ hi v).trans ?_)
  exact (S.CompactIdempotent.op_abs (L2f d) d.μf (K1_open J hJ) (K1_compact J hJ) hi (comp_e0_mul_right_invariant hψ) _).symm.trans
    (congrArg (FiniteConvolutionOperatorL2 d (ψ ∘ e0 E (n + 1))) k.symm)
theorem fixedVector_integratedOperator_of_biinvariant {φ : SimpleTraceFormula.GF E (n + 1) → ℂ} (hφ : BiJ J φ) (v : (L2A d).E) :
    S.CompactIdempotent.IsFixedBySubgroup₃ (L2f d) (K1 J) (FiniteConvolutionOperatorL2 d (φ ∘ e0 E (n + 1)) v) := fun k hk => by
  have := d.lgF
  have := d.hf
  refine PlaceKernelCommutation.op_lt (L2f d) d.μf k (fun y => ?_) v
  simp only [Function.comp, map_mul]
  exact (hφ _ ((mem_K1 J).1 hk) _).1
theorem mem_rightInvariant_of_biinvariant {φ : SimpleTraceFormula.GF E (n + 1) → ℂ} (hφ : BiJ J φ) : φ ∈ RightLevelInvariantFunctions J := fun j hj x => (hφ j (TwistedTraceFormula.J.mem_J0.1 hj) x).2
set_option maxHeartbeats 1000000 in
theorem comm_X (hJ : IsLevel J) (hV : ∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) (p : V × Fin (n + 1))
    {φ : SimpleTraceFormula.GF E (n + 1) → ℂ} (hφ : BiJ J φ) (hi : Integrable (φ ∘ e0 E (n + 1)) d.μf) (v : (L2A d).E) :
    FiniteConvolutionOperatorL2 d (φ ∘ e0 E (n + 1)) (HeckeOperatorOnL2 d J V p v) = HeckeOperatorOnL2 d J V p (FiniteConvolutionOperatorL2 d (φ ∘ e0 E (n + 1)) v) := by
  have := d.hf
  have hw := hV _ p.1.2
  have hz := fixedVector_integratedOperator_of_biinvariant d hφ v
  have hy := fixedVector_integratedOperator_of_biinvariant d hφ (HeckeOperatorOnL2 d J V p v)
  have h1 : FiniteConvolutionOperatorL2 d (φ ∘ e0 E (n + 1)) (HeckeOperatorOnL2 d J V p v) =
      ∑ c ∈ (HeckeCommutation.finite_doubleCoset_integralGL p.1.1 (tp p)⁻¹).toFinset, ρw d p.1.1 (LocalHarmonicAnalysis.GelfandKazhdan.trG c.out)⁻¹ (FiniteConvolutionOperatorL2 d (φ ∘ e0 E (n + 1)) v) := by
    have e : hP V (MvPolynomial.X p) φ ∘ e0 E (n + 1) = fun y => ∑ c ∈ (HeckeCommutation.finite_doubleCoset_integralGL p.1.1 (tp p)⁻¹).toFinset,
        (φ ∘ e0 E (n + 1)) ((e0 E (n + 1)).symm (UnitaryTraceFormula.inc p.1.1 (LocalHarmonicAnalysis.GelfandKazhdan.trG c.out)) * y) := by
      funext y
      show hP V (MvPolynomial.X p) φ (e0 E (n + 1) y) = _
      rw [hP_X, HeckeMultiplicativity₂.hT_sum, gl_sum hw hφ]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [Function.comp, map_mul, ContinuousMulEquiv.apply_symm_apply]
    refine (integratedOperator_heckePolynomial d hJ (MvPolynomial.X p) (mem_rightInvariant_of_biinvariant hφ) hi v).symm.trans ?_
    refine (congrArg (fun g => FiniteConvolutionOperatorL2 d g v) e).trans ?_
    refine (integratedOperator_sum_mul_left (L2f d) d.μf _ _ hi v).trans ?_
    exact Finset.sum_congr rfl fun c _ => (ρw_inv d _ _ _).symm
  have hT := fixed_heckeOperator_apply d hJ p (FiniteConvolutionOperatorL2 d (φ ∘ e0 E (n + 1)) v)
  have hu : S.CompactIdempotent.IsFixedBySubgroup₃ (L2f d) (K1 J) (FiniteConvolutionOperatorL2 d (φ ∘ e0 E (n + 1)) (HeckeOperatorOnL2 d J V p v) -
      HeckeOperatorOnL2 d J V p (FiniteConvolutionOperatorL2 d (φ ∘ e0 E (n + 1)) v)) := fixedVector_sub (π := L2f d) hy hT
  have huw := mem_fixK_of_fixed d J hw hu
  have hzw := mem_fixK_of_fixed d J hw hz
  refine eq_pair (Eq.trans ?_ (pair_T d hJ p hu huw hzw).symm)
  refine (congrArg (fun z => ⟪FiniteConvolutionOperatorL2 d (φ ∘ e0 E (n + 1)) (HeckeOperatorOnL2 d J V p v) -
      HeckeOperatorOnL2 d J V p (FiniteConvolutionOperatorL2 d (φ ∘ e0 E (n + 1)) v), z⟫_ℂ) h1).trans ?_
  simp only []
  rw [inner_sum]
  exact sum_tau LocalHarmonicAnalysis.GelfandKazhdan.trG LocalHarmonicAnalysis.GelfandKazhdan.transpose_mem_doubleCoset (HeckeCommutation.finite_doubleCoset_integralGL p.1.1 (tp p)⁻¹) (fun g => ⟪_, ρw d p.1.1 g _⟫_ℂ)
    (fun a ha b hb g => f_bi (ρw d p.1.1) (inner_ρw d p.1.1) huw hzw ha hb g)
theorem comm_Pfx (hJ : IsLevel J) (hV : ∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1)))
    {φ : SimpleTraceFormula.GF E (n + 1) → ℂ} (hφ : BiJ J φ) (hi : Integrable (φ ∘ e0 E (n + 1)) d.μf)
    (P : MvPolynomial (V × Fin (n + 1)) ℂ) : ∀ v : (L2A d).E, S.CompactIdempotent.IsFixedBySubgroup₃ (L2f d) (K1 J) v →
    S.CompactIdempotent.IsFixedBySubgroup₃ (L2f d) (K1 J) (FiniteConvolutionOperatorL2 d (hkP d J V P) v) ∧
    FiniteConvolutionOperatorL2 d (φ ∘ e0 E (n + 1)) (FiniteConvolutionOperatorL2 d (hkP d J V P) v) = FiniteConvolutionOperatorL2 d (hkP d J V P) (FiniteConvolutionOperatorL2 d (φ ∘ e0 E (n + 1)) v) := by
  induction P using MvPolynomial.induction_on
  · rename_i a
    intro v hv
    have h1 : FiniteConvolutionOperatorL2 d (hkP d J V (MvPolynomial.C a)) v = a • v := op_C d hJ hV a hv
    have h2 : FiniteConvolutionOperatorL2 d (hkP d J V (MvPolynomial.C a)) (FiniteConvolutionOperatorL2 d (φ ∘ e0 E (n + 1)) v) = a • FiniteConvolutionOperatorL2 d (φ ∘ e0 E (n + 1)) v :=
      op_C d hJ hV a (fixedVector_integratedOperator_of_biinvariant d hφ v)
    exact ⟨(congrArg (fun z => S.CompactIdempotent.IsFixedBySubgroup₃ (L2f d) (K1 J) z) h1).mpr (fixedVector_smul (π := L2f d) a hv),
      ((congrArg (FiniteConvolutionOperatorL2 d (φ ∘ e0 E (n + 1))) h1).trans ((FiniteConvolutionOperatorL2 d (φ ∘ e0 E (n + 1))).map_smul a v)).trans h2.symm⟩
  · rename_i P Q hP hQ
    intro v hv
    have h1 : ∀ u, FiniteConvolutionOperatorL2 d (hkP d J V (P + Q)) u = FiniteConvolutionOperatorL2 d (hkP d J V P) u + FiniteConvolutionOperatorL2 d (hkP d J V Q) u :=
      fun u => op_add' d hJ hV P Q u
    exact ⟨(congrArg (fun z => S.CompactIdempotent.IsFixedBySubgroup₃ (L2f d) (K1 J) z) (h1 v)).mpr (fixedVector_add (π := L2f d) (hP v hv).1 (hQ v hv).1),
      (congrArg (FiniteConvolutionOperatorL2 d (φ ∘ e0 E (n + 1))) (h1 v)).trans (((FiniteConvolutionOperatorL2 d (φ ∘ e0 E (n + 1))).map_add _ _).trans
        ((congrArg₂ (· + ·) (hP v hv).2 (hQ v hv).2).trans (h1 _).symm))⟩
  · rename_i P p hP
    intro v hv
    have h1 : ∀ u, FiniteConvolutionOperatorL2 d (hkP d J V (P * MvPolynomial.X p)) u = HeckeOperatorOnL2 d J V p (FiniteConvolutionOperatorL2 d (hkP d J V P) u) :=
      fun u => op_mul d hJ hV P (MvPolynomial.X p) u
    exact ⟨(congrArg (fun z => S.CompactIdempotent.IsFixedBySubgroup₃ (L2f d) (K1 J) z) (h1 v)).mpr (fixed_heckeOperator_apply d hJ p _),
      (congrArg (FiniteConvolutionOperatorL2 d (φ ∘ e0 E (n + 1))) (h1 v)).trans ((comm_X d hJ hV p hφ hi _).trans
        ((congrArg (HeckeOperatorOnL2 d J V p) (hP v hv).2).trans (h1 _).symm))⟩
theorem comm_P (hJ : IsLevel J) (hV : ∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1)))
    {φ : SimpleTraceFormula.GF E (n + 1) → ℂ} (hφ : BiJ J φ) (hi : Integrable (φ ∘ e0 E (n + 1)) d.μf)
    (P : MvPolynomial (V × Fin (n + 1)) ℂ) (v : (L2A d).E) :
    FiniteConvolutionOperatorL2 d (φ ∘ e0 E (n + 1)) (FiniteConvolutionOperatorL2 d (hkP d J V P) v) = FiniteConvolutionOperatorL2 d (hkP d J V P) (FiniteConvolutionOperatorL2 d (φ ∘ e0 E (n + 1)) v) := by
  have := d.hf
  have a : FiniteConvolutionOperatorL2 d (φ ∘ e0 E (n + 1)) (FiniteConvolutionOperatorL2 d (S.CompactIdempotent.eK d.μf (K1 J)) v) = FiniteConvolutionOperatorL2 d (φ ∘ e0 E (n + 1)) v :=
    S.CompactIdempotent.op_abs (L2f d) d.μf (K1_open J hJ) (K1_compact J hJ) hi (comp_e0_mul_right_invariant (mem_rightInvariant_of_biinvariant hφ)) v
  have b : FiniteConvolutionOperatorL2 d (hkP d J V P) (FiniteConvolutionOperatorL2 d (S.CompactIdempotent.eK d.μf (K1 J)) v) = FiniteConvolutionOperatorL2 d (hkP d J V P) v :=
    (congrArg (fun g => FiniteConvolutionOperatorL2 d g (FiniteConvolutionOperatorL2 d (S.CompactIdempotent.eK d.μf (K1 J)) v)) (hkP_eq_hkF d J V P)).trans
      ((S.CompactIdempotent.op_abs (L2f d) d.μf (K1_open J hJ) (K1_compact J hJ) (integrable_hkF_hP d J hJ P) (hkF_mul_right_of_mem_K1 d J (hP_eps_mem_rightInvariant J hV P)) v).trans
        (congrArg (fun g => FiniteConvolutionOperatorL2 d g v) (hkP_eq_hkF d J V P).symm))
  have c := (comm_Pfx d hJ hV hφ hi P (FiniteConvolutionOperatorL2 d (S.CompactIdempotent.eK d.μf (K1 J)) v)
    (S.CompactIdempotent.op_inv (L2f d) d.μf (K1_open J hJ) (K1_compact J hJ) v)).2
  have c' : FiniteConvolutionOperatorL2 d (φ ∘ e0 E (n + 1)) (FiniteConvolutionOperatorL2 d (hkP d J V P) (FiniteConvolutionOperatorL2 d (S.CompactIdempotent.eK d.μf (K1 J)) v)) =
      FiniteConvolutionOperatorL2 d (hkP d J V P) (FiniteConvolutionOperatorL2 d (φ ∘ e0 E (n + 1)) (FiniteConvolutionOperatorL2 d (S.CompactIdempotent.eK d.μf (K1 J)) v)) := c
  exact ((congrArg (FiniteConvolutionOperatorL2 d (φ ∘ e0 E (n + 1))) b).symm.trans c').trans (congrArg (FiniteConvolutionOperatorL2 d (hkP d J V P)) a)
end S.GelfandTrickHeckeSum
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S.GelfandTrickHeckeSum
open UnitaryBaseChange UnitaryTraceFormula S S.CompactIdempotent
attribute [local instance] complexPlaceLinearOrder
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n)
  {J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)} {V : Finset (Pl E)}
theorem bi_W (hV : ∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) {φ : SimpleTraceFormula.GF E (n + 1) → ℂ} (hφ : BiJ J φ) : φ ∈ RightInvariantFunctions₅ E (n + 1) V :=
  fun w hw k hk x => (hφ _ (HeckeMultiplicativity₂.inc_J ((hV w hw).symm ▸ hk)) x).2
theorem hP_one (hV : ∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) {φ : SimpleTraceFormula.GF E (n + 1) → ℂ} (hφ : BiJ J φ) : hP V 1 φ = φ := by
  obtain ⟨Ψ, hΨ⟩ := hp_rep (N := n + 1) V
  have := hΨ 1 ⟨φ, bi_W hV hφ⟩
  rw [map_one] at this
  exact this
theorem heckePolynomial_mem_rightInvariant (hV : ∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) (P : MvPolynomial (V × Fin (n + 1)) ℂ)
    {ψ : SimpleTraceFormula.GF E (n + 1) → ℂ} (hψ : ψ ∈ RightLevelInvariantFunctions J) : hP V P ψ ∈ RightLevelInvariantFunctions J :=
  HeckeMultiplicativity₂.hP_mem (S := RightLevelInvariantFunctions J) (fun p ψ hψ => hT_mem_rightInvariant J (hV _ p.1.2) _ hψ) P hψ
theorem op_pow (hJ : IsLevel J) (hV : ∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) {φ : SimpleTraceFormula.GF E (n + 1) → ℂ}
    (hφ : BiJ J φ) (hi : Integrable (φ ∘ e0 E (n + 1)) d.μf) (P : MvPolynomial (V × Fin (n + 1)) ℂ) (m : ℕ) :
    ∀ v : (L2A d).E, FiniteConvolutionOperatorL2 d (hP V (P ^ m) φ ∘ e0 E (n + 1)) v = FiniteConvolutionOperatorL2 d (φ ∘ e0 E (n + 1)) ((FiniteConvolutionOperatorL2 d (hkP d J V P))^[m] v) := by
  induction m with
  | zero =>
    intro v
    have e : hP V (P ^ 0) φ = φ := by rw [pow_zero]; exact hP_one hV hφ
    exact congrArg (fun g => FiniteConvolutionOperatorL2 d (g ∘ e0 E (n + 1)) v) e
  | succ m ih =>
    intro v
    have e : hP V (P ^ (m + 1)) φ = hP V P (hP V (P ^ m) φ) := by
      rw [pow_succ']
      exact (hpMul E (n + 1) V P (P ^ m) φ (bi_W hV hφ)).2
    exact (congrArg (fun g => FiniteConvolutionOperatorL2 d (g ∘ e0 E (n + 1)) v) e).trans
      ((integratedOperator_heckePolynomial d hJ P (heckePolynomial_mem_rightInvariant hV _ (mem_rightInvariant_of_biinvariant hφ)) (int_hP d _ hi) v).trans (ih _))
theorem comm_pow (hJ : IsLevel J) (hV : ∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) {φ : SimpleTraceFormula.GF E (n + 1) → ℂ}
    (hφ : BiJ J φ) (hi : Integrable (φ ∘ e0 E (n + 1)) d.μf) (P : MvPolynomial (V × Fin (n + 1)) ℂ) (m : ℕ)
    (v : (L2A d).E) : FiniteConvolutionOperatorL2 d (φ ∘ e0 E (n + 1)) ((FiniteConvolutionOperatorL2 d (hkP d J V P))^[m] v) =
      (FiniteConvolutionOperatorL2 d (hkP d J V P))^[m] (FiniteConvolutionOperatorL2 d (φ ∘ e0 E (n + 1)) v) :=
  PlaceKernelCommutation.iter_comm _ _ (comm_P d hJ hV hφ hi P) m v
theorem e_fix (hJ : IsLevel J) {φ : SimpleTraceFormula.GF E (n + 1) → ℂ} (hφ : BiJ J φ) (v : (L2A d).E) :
    FiniteConvolutionOperatorL2 d (S.CompactIdempotent.eK d.μf (K1 J)) (FiniteConvolutionOperatorL2 d (φ ∘ e0 E (n + 1)) v) = FiniteConvolutionOperatorL2 d (φ ∘ e0 E (n + 1)) v := by
  have := d.hf
  exact S.CompactIdempotent.op_fix (L2f d) d.μf (K1_open J hJ) (K1_compact J hJ) (fixedVector_integratedOperator_of_biinvariant d hφ v)
theorem idempotent_hecke_iterate_eq_heckePolynomial_pow (hJ : IsLevel J) (hV : ∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) {φ : SimpleTraceFormula.GF E (n + 1) → ℂ}
    (hφ : BiJ J φ) (hi : Integrable (φ ∘ e0 E (n + 1)) d.μf) (P : MvPolynomial (V × Fin (n + 1)) ℂ) (m : ℕ)
    (v : (L2A d).E) : FiniteConvolutionOperatorL2 d (S.CompactIdempotent.eK d.μf (K1 J)) ((FiniteConvolutionOperatorL2 d (hkP d J V P))^[m] (FiniteConvolutionOperatorL2 d (φ ∘ e0 E (n + 1)) v)) =
      FiniteConvolutionOperatorL2 d (hP V (P ^ m) φ ∘ e0 E (n + 1)) v :=
  (congrArg (FiniteConvolutionOperatorL2 d (S.CompactIdempotent.eK d.μf (K1 J))) (comm_pow d hJ hV hφ hi P m v).symm).trans
    ((e_fix d hJ hφ _).trans (op_pow d hJ hV hφ hi P m v).symm)
end S.GelfandTrickHeckeSum
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S
open UnitaryBaseChange UnitaryTraceFormula
attribute [local instance] complexPlaceLinearOrder
theorem GelfandTrickHeckeSum.int_e0 {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n) {φ : SimpleTraceFormula.GF E (n + 1) → ℂ} (h : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ φ) :
    Integrable (φ ∘ e0 E (n + 1)) d.μf := by
  have := d.hf
  have := d.lgF
  exact (h.1.continuous.comp (e0 E (n + 1)).continuous).integrable_of_hasCompactSupport
    (h.2.comp_homeomorph (e0 E (n + 1)).toHomeomorph)
theorem GelfandTrickHeckeSum.clm_pow_apply_eq_iterate {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] (A : X →L[ℂ] X) (m : ℕ) : ∀ x, (A ^ m) x = A^[m] x := by
  induction m with
  | zero => intro x; rfl
  | succ m ih =>
    intro x
    rw [pow_succ]
    exact ih (A x)
set_option maxHeartbeats 1000000 in
theorem heckePowerProductIdentity_holds : HeckePowerProductIdentity := by
  intro E _ _ n d J hJ V u φ _ _ hV _ hφ P m v
  have hi := GelfandTrickHeckeSum.int_e0 d hφ.testFnLocallyConstantCompactSupport
  exact (congrArg (FiniteConvolutionOperatorL2 d (CompactIdempotent.eK d.μf (CompactIdempotent.K1 J))) (GelfandTrickHeckeSum.clm_pow_apply_eq_iterate (FiniteConvolutionOperatorL2 d (hkP d J V P)) m _)).trans
    (GelfandTrickHeckeSum.idempotent_hecke_iterate_eq_heckePolynomial_pow d hJ hV hφ.inv hi P m v)
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S
attribute [local instance] complexPlaceLinearOrder
namespace S
namespace HeckeFoldIteration
theorem fold_inner {α X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] (f g : α → X → X) (l : List α)
    (hn : l.Nodup) (hfg : ∀ a ∈ l, ∀ z y, ⟪z, f a y⟫_ℂ = ⟪g a z, y⟫_ℂ)
    (hg : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ y, g a (g b y) = g b (g a y)) (z y : X) :
    ⟪z, l.foldr f y⟫_ℂ = ⟪l.foldr g z, y⟫_ℂ := by
  induction l generalizing z with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldr_cons]
    have ha : a ∉ t := (List.nodup_cons.1 hn).1
    rw [hfg a (by simp), ih (List.nodup_cons.1 hn).2 (fun b hb => hfg b (by simp [hb]))
      (fun b hb c hc => hg b (by simp [hb]) c (by simp [hc])) (g a z)]
    congr 1
    exact (PlaceKernelCommutation.fold_comm (g a) g t (fun b hb y => hg a (by simp) b (by simp [hb])
      (fun e => ha (e ▸ hb)) y) z).symm
theorem fold_mul {α X : Type} (F G : α → X → X) (l : List α) (hn : l.Nodup)
    (h : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ y, G a (F b y) = F b (G a y)) (y : X) :
    l.foldr (fun i y => F i (G i y)) y = l.foldr F (l.foldr G y) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldr_cons]
    have ha : a ∉ t := (List.nodup_cons.1 hn).1
    rw [ih (List.nodup_cons.1 hn).2 (fun b hb c hc => h b (by simp [hb]) c (by simp [hc])),
      PlaceKernelCommutation.fold_comm (G a) F t (fun b hb y => h a (by simp) b (by simp [hb]) (fun e => ha (e ▸ hb)) y)]
theorem fold_clm {α X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (T : α → X →L[ℂ] X) (B : X →L[ℂ] X)
    (l : List α) (c : X) : (l.foldr (fun i A => (T i).comp A) B) c = l.foldr (fun i y => T i y) (B c) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.foldr_cons, ContinuousLinearMap.comp_apply, ih]
end HeckeFoldIteration
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S
attribute [local instance] complexPlaceLinearOrder
namespace S
namespace HeckeFoldIteration
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n) {δ : (A0 E n).I → Type}
  [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] {w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)} {μ : Measure (GC (n + 1))}
theorem placeOperatorOnCochains_intertwines_of_ne [μ.IsHaarMeasure] {i j : (A0 E n).I} (hij : j ≠ i) {k : GC (n + 1) → CochainMatrix (n + 1) (δ j)}
    (hk : Ker (w j) k) : CwG d δ i (Rc d j (BumpSmoothing.opA (piP d δ j) μ hk)) := by
  rcases isEmpty_or_nonempty (CochainIndex (n + 1) (δ i)) with h | h
  · exact ⟨0, fun g v => by simp, fun c => by ext1 a; exact (h.false a).elim⟩
  · refine PI.isCoordinatewiseIntertwiner_of_comm _ (fun a a' c => placeOperator_opA_commute hk (CwG_Bop_of_comm d hij.symm ?_) c) (fun g c => placeOperator_opA_commute hk (CwG_Bop_of_comm d hij.symm ?_) c)
    · intro P Q g v
      by_cases e : P = a ∧ Q = a'
      · simp [PI.PlaceMatrixUnit, e]
      · simp [PI.PlaceMatrixUnit, e]
    · intro P Q g' v
      by_cases e : P = Q
      · simp only [PI.DiagonalGroupAction, e, if_true]
        exact CochainOperators.rho_comm (L2A d) (jP_comm_of_ne d hij.symm g g') v
      · simp [PI.DiagonalGroupAction, e]
theorem placeKernelOperator_comm [μ.IsHaarMeasure] {i j : (A0 E n).I} (hij : i ≠ j) {k : GC (n + 1) → CochainMatrix (n + 1) (δ i)}
    {k' : GC (n + 1) → CochainMatrix (n + 1) (δ j)} (hk : Ker (w i) k) (hk' : Ker (w j) k') (c : GlobalCochainSpace d δ) :
    placeKernelOperator d μ i k (placeKernelOperator d μ j k' c) = placeKernelOperator d μ j k' (placeKernelOperator d μ i k c) := by
  have e := PlaceKernelCommutation.placeKernelOperator_comm_of_intertwiner d (μ := μ) hk (placeOperatorOnCochains_intertwines_of_ne d (μ := μ) hij.symm hk') c
  rw [placeKernelOperator_eq_placeOperator_opA (d := d) (μ := μ) hk' c, placeKernelOperator_eq_placeOperator_opA (d := d) (μ := μ) hk' (placeKernelOperator d μ i k c)]
  exact e.symm
theorem inner_placeKernelOperator_adjoint [μ.IsHaarMeasure] {i : (A0 E n).I} {k : GC (n + 1) → CochainMatrix (n + 1) (δ i)} (hk : Ker (w i) k)
    (c c' : GlobalCochainSpace d δ) : ⟪placeKernelOperator d μ i k c, c'⟫_ℂ = ⟪c, placeKernelOperator d μ i (ChainKernelAnalysis.kS k) c'⟫_ℂ := by
  calc ⟪placeKernelOperator d μ i k c, c'⟫_ℂ = ⟪eP d δ i (placeKernelOperator d μ i k c), eP d δ i c'⟫_ℂ := (LinearIsometryEquiv.inner_map_map _ _ _).symm
    _ = ⟪opF μ (piP d δ i) k (eP d δ i c), eP d δ i c'⟫_ℂ :=
      congrArg (fun z => ⟪z, eP d δ i c'⟫_ℂ) (PlaceKernelCommutation.eP_placeKernelOperator d (μ := μ) hk c)
    _ = ⟪eP d δ i c, opF μ (piP d δ i) (ChainKernelAnalysis.kS k) (eP d δ i c')⟫_ℂ := by
      have h := ChainKernelAnalysis.inner_opF_left_eq_inner_opF_kS (π := piP d δ i) μ hk (eP d δ i c) (eP d δ i c')
      exact h
    _ = ⟪eP d δ i c, eP d δ i (placeKernelOperator d μ i (ChainKernelAnalysis.kS k) c')⟫_ℂ :=
      congrArg (fun z => ⟪eP d δ i c, z⟫_ℂ) (PlaceKernelCommutation.eP_placeKernelOperator d (μ := μ) (ChainKernelAnalysis.Ker_kS (w := w i) hk) c').symm
    _ = ⟪c, placeKernelOperator d μ i (ChainKernelAnalysis.kS k) c'⟫_ℂ := LinearIsometryEquiv.inner_map_map _ _ _
theorem opFin_placeKernelOperator_comm [μ.IsHaarMeasure] {i : (A0 E n).I} {k : GC (n + 1) → CochainMatrix (n + 1) (δ i)} (hk : Ker (w i) k)
    (φ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ) (c : GlobalCochainSpace d δ) : opFin d δ φ (placeKernelOperator d μ i k c) = placeKernelOperator d μ i k (opFin d δ φ c) :=
  PlaceKernelCommutation.placeKernelOperator_comm_of_intertwiner d (μ := μ) hk (cwG_opFin d φ i) c
theorem kernel_iterate_convolution [μ.IsHaarMeasure] {i : (A0 E n).I} {S : GC (n + 1) → CochainMatrix (n + 1) (δ i)} (hS : Ker (w i) S) (k : ℕ) :
    Ker (w i) ((fun A' => kernelConvolution₂ μ S A')^[k] S) := by
  induction k with
  | zero => exact hS
  | succ k ih => rw [Function.iterate_succ_apply']; exact RingValuedConvolution.ker_conv μ hS ih
theorem placeKernelOperator_iterate_convK [μ.IsHaarMeasure] {i : (A0 E n).I} {S : GC (n + 1) → CochainMatrix (n + 1) (δ i)} (hS : Ker (w i) S) (k : ℕ)
    (c : GlobalCochainSpace d δ) : placeKernelOperator d μ i ((fun A' => kernelConvolution₂ μ S A')^[k] S) c = (placeKernelOperator d μ i S)^[k + 1] c := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', PlaceKernelCommutation.placeKernelOperator_convK d (μ := μ) hS (kernel_iterate_convolution hS k), ih, ← Function.iterate_succ_apply' (placeKernelOperator d μ i S)]
end HeckeFoldIteration
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S
attribute [local instance] complexPlaceLinearOrder
namespace S
namespace HeckeFoldIteration
theorem foldr_iterate_iterate {α X : Type} (F : α → X → X) (l : List α) (hn : l.Nodup)
    (h : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → Function.Commute (F a) (F b)) (a m : ℕ) (y : X) :
    (fun y => l.foldr (fun i y => (F i)^[a] y) y)^[m] y = l.foldr (fun i y => (F i)^[a * m] y) y := by
  induction m with
  | zero => simp only [Function.iterate_zero, id_eq, mul_zero]; induction l with
    | nil => rfl
    | cons b t ih => simp only [List.foldr_cons]; exact ih (List.nodup_cons.1 hn).2 (fun c hc e he => h c (by simp [hc]) e (by simp [he]))
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    show l.foldr (fun i y => (F i)^[a] y) (l.foldr (fun i y => (F i)^[a * m] y) y) = _
    rw [← fold_mul (fun i y => (F i)^[a] y) (fun i y => (F i)^[a * m] y) l hn
      (fun b hb c hc e y => ((h b hb c hc e).iterate_iterate (a * m) a) y)]
    congr 1
    funext i z
    rw [show a * (m + 1) = a + a * m by ring, Function.iterate_add_apply]
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n)
theorem inner_compactIdempotent_symm {J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)} (hJ : IsLevel J) (u v : (L2A d).E) :
    ⟪SimpleTraceFormula.Op (L2f d) d.μf (CompactIdempotent.eK d.μf (CompactIdempotent.K1 J)) u, v⟫_ℂ = ⟪u, SimpleTraceFormula.Op (L2f d) d.μf (CompactIdempotent.eK d.μf (CompactIdempotent.K1 J)) v⟫_ℂ := by
  have := d.lgF
  have := d.hf
  have ho := CompactIdempotent.K1_open J hJ
  have hc := CompactIdempotent.K1_compact J hJ
  have h1 := CompactIdempotent.inner_op (L2f d) d.μf ho hc (CompactIdempotent.op_inv (L2f d) d.μf ho hc u) v
  have h2 := CompactIdempotent.inner_op (L2f d) d.μf ho hc (CompactIdempotent.op_inv (L2f d) d.μf ho hc v) u
  calc _ = ⟪SimpleTraceFormula.Op (L2f d) d.μf (CompactIdempotent.eK d.μf (CompactIdempotent.K1 J)) u, SimpleTraceFormula.Op (L2f d) d.μf (CompactIdempotent.eK d.μf (CompactIdempotent.K1 J)) v⟫_ℂ := h1.symm
    _ = (starRingEnd ℂ) ⟪SimpleTraceFormula.Op (L2f d) d.μf (CompactIdempotent.eK d.μf (CompactIdempotent.K1 J)) v, SimpleTraceFormula.Op (L2f d) d.μf (CompactIdempotent.eK d.μf (CompactIdempotent.K1 J)) u⟫_ℂ :=
      (inner_conj_symm _ _).symm
    _ = (starRingEnd ℂ) ⟪SimpleTraceFormula.Op (L2f d) d.μf (CompactIdempotent.eK d.μf (CompactIdempotent.K1 J)) v, u⟫_ℂ := by rw [h2]
    _ = _ := inner_conj_symm _ _
theorem locallyConstantCompact_compactIdempotent {J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)} (hJ : IsLevel J) :
    SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (CompactIdempotent.eK d.μf (CompactIdempotent.K1 J)) := by
  have := d.lgF
  have := d.hf
  have ho := CompactIdempotent.K1_open J hJ
  have hc := CompactIdempotent.K1_compact J hJ
  have hcl : IsClosed (CompactIdempotent.K1 J : Set (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))) := Subgroup.isClosed_of_isOpen _ ho
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_, HasCompactSupport.intro hc fun x hx => CompactIdempotent.compactIdempotent_eq_zero_of_notMem d.μf hx⟩
  by_cases hx : x ∈ CompactIdempotent.K1 J
  · filter_upwards [ho.mem_nhds hx] with y hy
    simp only [CompactIdempotent.eK, SetLike.mem_coe] at hy ⊢
    simp [hy, hx]
  · filter_upwards [hcl.isOpen_compl.mem_nhds hx] with y hy
    simp only [CompactIdempotent.eK, Set.mem_compl_iff, SetLike.mem_coe] at hy ⊢
    simp [hy, hx]
variable {δ : (A0 E n).I → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]
theorem fin_sa {J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)} (hJ : IsLevel J) (c y : GlobalCochainSpace d δ) :
    ⟪opFin d δ (CompactIdempotent.eK d.μf (CompactIdempotent.K1 J)) c, y⟫_ℂ = ⟪c, opFin d δ (CompactIdempotent.eK d.μf (CompactIdempotent.K1 J)) y⟫_ℂ := by
  have := d.lgF
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun p _ => inner_compactIdempotent_symm d hJ (c p) (y p)
theorem opFin_iterate_apply (f : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ) (m : ℕ) (c : GlobalCochainSpace d δ) (p : IxC E n δ) :
    ((opFin d δ f)^[m] c) p = (SimpleTraceFormula.Op (L2f d) d.μf f)^[m] (c p) := by
  have := d.lgF
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (congrArg (SimpleTraceFormula.Op (L2f d) d.μf f) ih).trans (Function.iterate_succ_apply' _ _ _).symm
theorem opFin_idempotent_hecke_iterate_eq (hK : HeckePowerProductIdentity) {J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)} (hJ : IsLevel J)
    {V : Finset (Pl E)} {u : Pl E} {φ : SimpleTraceFormula.GF E (n + 1) → ℂ} (hu : u ∉ V) (hV : ∀ w ∈ V, AutomorphicTensorProduct.Split w)
    (hVJ : ∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) (hu' : AutomorphicTensorProduct.Split u) (hφ : TestFn J u φ)
    (P : MvPolynomial (V × Fin (n + 1)) ℂ) (m : ℕ) (x : GlobalCochainSpace d δ) :
    opFin d δ (CompactIdempotent.eK d.μf (CompactIdempotent.K1 J)) ((opFin d δ (hkP d J V P))^[m] (opFin d δ (φ ∘ e0 E (n + 1)) x)) =
      opFin d δ (hP V (P ^ m) φ ∘ e0 E (n + 1)) x := by
  have := d.lgF
  ext1 p
  have h := hK E n d J hJ V u φ hu hV hVJ hu' hφ P m (x p)
  rw [FunLike.coe_pow_eq_iterate] at h
  exact (congrArg (SimpleTraceFormula.Op (L2f d) d.μf (CompactIdempotent.eK d.μf (CompactIdempotent.K1 J))) (opFin_iterate_apply d _ m _ p)).trans h
end HeckeFoldIteration
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S
attribute [local instance] complexPlaceLinearOrder
namespace S
namespace KernelPowerReorder
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n) {δ : (A0 E n).I → Type}
  [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] {w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)} {μ : Measure (GC (n + 1))}
  [μ.IsHaarMeasure]
theorem k_pow {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (T : X →L[ℂ] X) (m : ℕ) (y : X) :
    (T ^ m) y = T^[m] y := by rw [FunLike.coe_pow_eq_iterate]
theorem nodup_sort_univ_places : ((Finset.univ : Finset (A0 E n).I).sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
theorem k_cm {i j : (A0 E n).I} (hij : i ≠ j) {k : GC (n + 1) → CochainMatrix (n + 1) (δ i)}
    {k' : GC (n + 1) → CochainMatrix (n + 1) (δ j)} (hk : Ker (w i) k) (hk' : Ker (w j) k') :
    Function.Commute (placeKernelOperator d μ i k) (placeKernelOperator d μ j k') := fun y => HeckeFoldIteration.placeKernelOperator_comm d hij hk hk' y
theorem commute_opFin_placeKernelOperator {i : (A0 E n).I} {k : GC (n + 1) → CochainMatrix (n + 1) (δ i)} (hk : Ker (w i) k) (f : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ) :
    Function.Commute (opFin d δ f) (placeKernelOperator d μ i k) := fun y => HeckeFoldIteration.opFin_placeKernelOperator_comm d hk f y
theorem placeKernelOperator_convolution_iterate {i : (A0 E n).I} {S B : GC (n + 1) → CochainMatrix (n + 1) (δ i)} (kS : Ker (w i) S) (kB : Ker (w i) B) (N : ℕ)
    (y : GlobalCochainSpace d δ) : placeKernelOperator d μ i (kernelConvolution₂ μ ((fun A' => kernelConvolution₂ μ S A')^[N] S) B) y =
      (placeKernelOperator d μ i S)^[N] (placeKernelOperator d μ i (kernelConvolution₂ μ S B) y) := by
  rw [PlaceKernelCommutation.placeKernelOperator_convK d (HeckeFoldIteration.kernel_iterate_convolution (μ := μ) kS N) kB, HeckeFoldIteration.placeKernelOperator_iterate_convK d kS, PlaceKernelCommutation.placeKernelOperator_convK d kS kB,
    Function.iterate_succ_apply]
theorem a_e1 {ι X : Type} (l : List ι) (hn : l.Nodup) (Sop Bop Xop : ι → X → X) (G F U R : X → X) (a m : ℕ)
    (hcS : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → Function.Commute (Sop i) (Sop j))
    (hcSB : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → Function.Commute (Sop i) (Bop j))
    (hG : ∀ i, Function.Commute G (Sop i)) (hGB : ∀ i, Function.Commute G (Bop i))
    (hU : ∀ y, U y = l.foldr (fun i y => (Sop i)^[a] y) (G y)) (hR : ∀ y, R y = l.foldr (fun i y => Bop i y) (F y))
    (hX : ∀ i y, Xop i y = (Sop i)^[a * m] (Bop i y)) (x : X) :
    U^[m] (R x) = l.foldr (fun i y => Xop i y) (G^[m] (F x)) := by
  have hU' : U = (fun y => l.foldr (fun i y => (Sop i)^[a] y) y) ∘ G := funext hU
  have hC : Function.Commute (fun y => l.foldr (fun i y => (Sop i)^[a] y) y) G :=
    fun y => (PlaceKernelCommutation.fold_comm G _ _ (fun i _ y => ((hG i).iterate_right a y)) y).symm
  rw [hU', hC.comp_iterate, Function.comp_apply, HeckeFoldIteration.foldr_iterate_iterate _ _ hn hcS a m, hR x,
    PlaceKernelCommutation.fold_comm (G^[m]) _ _ (fun i _ y => ((hGB i).iterate_left m y)),
    ← HeckeFoldIteration.fold_mul _ _ _ hn (fun b hb c hc e y => (((hcSB c hc b hb (Ne.symm e)).iterate_left (a * m)) y).symm)]
  exact congrArg (fun F => List.foldr F _ _) (funext fun i => funext fun y => (hX i y).symm)
theorem a_e2 {ι X : Type} (l : List ι) (hn : l.Nodup) (Pop Xop : ι → X → X) (Y : X → X)
    (hc : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → Function.Commute (Xop i) (Pop j))
    (hY1 : ∀ i, Function.Commute Y (Pop i)) (hY2 : ∀ i, Function.Commute Y (Xop i)) (y : X) :
    l.foldr (fun i y => Pop i (Xop i y)) (Y y) = Y (l.foldr (fun i y => Pop i y) (l.foldr (fun i y => Xop i y) y)) := by
  rw [HeckeFoldIteration.fold_mul _ _ _ hn (fun a ha b hb e y => hc a ha b hb e y), PlaceKernelCommutation.fold_comm Y _ l (fun i _ y => hY1 i y),
    PlaceKernelCommutation.fold_comm Y _ l (fun i _ y => hY2 i y)]
theorem a_e3 {ι X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] (l : List ι) (hn : l.Nodup)
    (Pop Qop : ι → X → X) (Y : X → X) (AL : X →L[ℂ] X) (hAL : ∀ y, AL y = l.foldr (fun i y => Qop i y) (Y y))
    (hadj : ∀ i ∈ l, ∀ z y, ⟪z, Qop i y⟫_ℂ = ⟪Pop i z, y⟫_ℂ)
    (hc : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → ∀ y, Pop i (Pop j y) = Pop j (Pop i y))
    (hY : ∀ z y, ⟪z, Y y⟫_ℂ = ⟪Y z, y⟫_ℂ) (z : X) :
    ContinuousLinearMap.adjoint AL z = Y (l.foldr (fun i y => Pop i y) z) := by
  refine ext_inner_right ℂ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, hAL, HeckeFoldIteration.fold_inner _ _ _ hn hadj hc, hY]
end KernelPowerReorder
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S
attribute [local instance] complexPlaceLinearOrder
namespace S
namespace KernelPowerReorder
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n) {δ : (A0 E n).I → Type}
  [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] {w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)} {μ : Measure (GC (n + 1))}
  [μ.IsHaarMeasure]
theorem k_e1 {S B : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i)} (kS : ∀ i, Ker (w i) (S i)) (kB : ∀ i, Ker (w i) (B i))
    (a m : ℕ) (f g : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ) (AR Ucl : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ)
    (hAR : opB d μ (fun i => kernelConvolution₂ μ (S i) (B i)) f AR) (hU : ∀ x, Ucl x = Uop d μ S a (opFin d δ g) x)
    (x : GlobalCochainSpace d δ) : (Ucl ^ m) (AR x) = ((Finset.univ : Finset (A0 E n).I).sort (· ≤ ·)).foldr
      (fun i y => placeKernelOperator d μ i (kernelConvolution₂ μ ((fun A' => kernelConvolution₂ μ (S i) A')^[a * m] (S i)) (B i)) y)
      ((opFin d δ g)^[m] (opFin d δ f x)) := by
  rw [k_pow Ucl m (AR x)]
  exact a_e1 _ nodup_sort_univ_places (fun i => placeKernelOperator d μ i (S i)) (fun i => placeKernelOperator d μ i (kernelConvolution₂ μ (S i) (B i)))
    (fun i => placeKernelOperator d μ i (kernelConvolution₂ μ ((fun A' => kernelConvolution₂ μ (S i) A')^[a * m] (S i)) (B i))) (opFin d δ g) (opFin d δ f)
    Ucl AR a m (fun i _ j _ e => k_cm d e (kS i) (kS j)) (fun i _ j _ e => k_cm d e (kS i) (RingValuedConvolution.ker_conv μ (kS j) (kB j)))
    (fun i => commute_opFin_placeKernelOperator d (kS i) g) (fun i => commute_opFin_placeKernelOperator d (RingValuedConvolution.ker_conv μ (kS i) (kB i)) g) (fun y => hU y) (fun y => hAR y)
    (fun i y => placeKernelOperator_convolution_iterate d (kS i) (kB i) _ y) x
theorem k_e2 {X Φ : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i)} (kX : ∀ i, Ker (w i) (X i)) (k1 : ∀ i, Ker (w i) (Φ i))
    (e : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ) (y : GlobalCochainSpace d δ) :
    ((Finset.univ : Finset (A0 E n).I).sort (· ≤ ·)).foldr (fun i y => placeKernelOperator d μ i (Φ i) (placeKernelOperator d μ i (X i) y))
      (opFin d δ e y) = opFin d δ e (((Finset.univ : Finset (A0 E n).I).sort (· ≤ ·)).foldr
        (fun i y => placeKernelOperator d μ i (Φ i) y) (((Finset.univ : Finset (A0 E n).I).sort (· ≤ ·)).foldr
          (fun i y => placeKernelOperator d μ i (X i) y) y)) :=
  a_e2 _ nodup_sort_univ_places (fun i => placeKernelOperator d μ i (Φ i)) (fun i => placeKernelOperator d μ i (X i)) (opFin d δ e)
    (fun i _ j _ e' => k_cm d e' (kX i) (k1 j)) (fun i => commute_opFin_placeKernelOperator d (k1 i) e) (fun i => commute_opFin_placeKernelOperator d (kX i) e) y
theorem exists_clm_adjointKernel_operator {Φ : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i)} (k1 : ∀ i, Ker (w i) (Φ i)) (f : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ) :
    ∃ AL : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ, opB d μ (fun i => ChainKernelAnalysis.kS (Φ i)) f AL :=
  ⟨List.foldr (fun i A => (Rc d i (BumpSmoothing.opA (piP d δ i) μ (ChainKernelAnalysis.Ker_kS (k1 i)))).comp A) (opFin d δ f)
      ((Finset.univ : Finset (A0 E n).I).sort (· ≤ ·)),
    fun y => (HeckeFoldIteration.fold_clm _ _ _ y).trans (congrArg (fun F => List.foldr F (opFin d δ f y) _)
      (funext fun i => funext fun y => (placeKernelOperator_eq_placeOperator_opA (d := d) (μ := μ) (ChainKernelAnalysis.Ker_kS (k1 i)) y).symm))⟩
theorem k_e3 {Φ : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i)} (k1 : ∀ i, Ker (w i) (Φ i))
    {J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)} (hJ : IsLevel J) (AL : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ)
    (hAL : opB d μ (fun i => ChainKernelAnalysis.kS (Φ i)) (CompactIdempotent.eK d.μf (CompactIdempotent.K1 J)) AL) (z : GlobalCochainSpace d δ) :
    ContinuousLinearMap.adjoint AL z = opFin d δ (CompactIdempotent.eK d.μf (CompactIdempotent.K1 J))
      (((Finset.univ : Finset (A0 E n).I).sort (· ≤ ·)).foldr (fun i y => placeKernelOperator d μ i (Φ i) y) z) :=
  a_e3 _ nodup_sort_univ_places (fun i => placeKernelOperator d μ i (Φ i)) (fun i => placeKernelOperator d μ i (ChainKernelAnalysis.kS (Φ i))) (opFin d δ (CompactIdempotent.eK d.μf (CompactIdempotent.K1 J))) AL
    (fun y => hAL y) (fun i _ z y => (HeckeFoldIteration.inner_placeKernelOperator_adjoint d (k1 i) z y).symm) (fun i _ j _ e y => k_cm d e (k1 i) (k1 j) y)
    (fun z y => (HeckeFoldIteration.fin_sa d hJ z y).symm) z
end KernelPowerReorder
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S
attribute [local instance] complexPlaceLinearOrder
namespace S
namespace KernelPowerReorder
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n) {δ : (A0 E n).I → Type}
  [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] {w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)} {μ : Measure (GC (n + 1))}
  [μ.IsHaarMeasure]
theorem k_eq {S Φ' Φ'' : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i)} (kS : ∀ i, Ker (w i) (S i))
    (k1 : ∀ i, Ker (w i) (Φ' i)) (k2 : ∀ i, Ker (w i) (Φ'' i)) {J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)}
    (hJ : IsLevel J) (a m : ℕ) (f g h : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ) (x : GlobalCochainSpace d δ)
    (hH : opFin d δ (CompactIdempotent.eK d.μf (CompactIdempotent.K1 J)) ((opFin d δ g)^[m] (opFin d δ f x)) = opFin d δ h x)
    (AR Ucl AL : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ) (hAR : opB d μ (fun i => kernelConvolution₂ μ (S i) (Φ'' i)) f AR)
    (hU : ∀ x, Ucl x = Uop d μ S a (opFin d δ g) x) (hAL : opB d μ (fun i => ChainKernelAnalysis.kS (Φ' i)) (CompactIdempotent.eK d.μf (CompactIdempotent.K1 J)) AL) :
    ((Finset.univ : Finset (A0 E n).I).sort (· ≤ ·)).foldr (fun i y => placeKernelOperator d μ i (Φ' i)
          (placeKernelOperator d μ i (kernelConvolution₂ μ ((fun A' => kernelConvolution₂ μ (S i) A')^[a * m] (S i)) (Φ'' i)) y)) (opFin d δ h x) =
        ContinuousLinearMap.adjoint AL ((Ucl ^ m) (AR x)) :=
  (congrArg (fun z => List.foldr (fun i y => placeKernelOperator d μ i (Φ' i)
      (placeKernelOperator d μ i (kernelConvolution₂ μ ((fun A' => kernelConvolution₂ μ (S i) A')^[a * m] (S i)) (Φ'' i)) y)) z
      ((Finset.univ : Finset (A0 E n).I).sort (· ≤ ·))) hH).symm.trans
    ((k_e2 d (fun i => RingValuedConvolution.ker_conv μ (HeckeFoldIteration.kernel_iterate_convolution (μ := μ) (kS i) (a * m)) (k2 i)) k1 _ _).trans
      ((k_e3 d k1 hJ AL hAL _).symm.trans
        (congrArg (ContinuousLinearMap.adjoint AL) (k_e1 d kS k2 a m f g AR Ucl hAR hU x).symm)))
theorem k_main {S Φ' Φ'' : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i)} (kS : ∀ i, Ker (w i) (S i))
    (k1 : ∀ i, Ker (w i) (Φ' i)) (k2 : ∀ i, Ker (w i) (Φ'' i)) {J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)}
    (hJ : IsLevel J) (a : ℕ) (f g : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ) (h : ℕ → FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ)
    (hH : ∀ m x, opFin d δ (CompactIdempotent.eK d.μf (CompactIdempotent.K1 J)) ((opFin d δ g)^[m] (opFin d δ f x)) = opFin d δ (h m) x)
    (AR Ucl : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ) (hAR : opB d μ (fun i => kernelConvolution₂ μ (S i) (Φ'' i)) f AR)
    (hU : ∀ x, Ucl x = Uop d μ S a (opFin d δ g) x) :
    ∃ (AL Lf : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ) (Φs : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i)) (ej : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ),
      (∀ i, Ker (w i) (Φs i)) ∧ SimpleTraceFormula.IsLocallyConstantCompactSupport₂ ej ∧ opB d μ Φs ej AL ∧ (∀ x y, ⟪Lf x, y⟫_ℂ = ⟪x, AL y⟫_ℂ) ∧
      ∀ (m : ℕ) (x : GlobalCochainSpace d δ), ((Finset.univ : Finset (A0 E n).I).sort (· ≤ ·)).foldr (fun i y => placeKernelOperator d μ i (Φ' i)
          (placeKernelOperator d μ i (kernelConvolution₂ μ ((fun A' => kernelConvolution₂ μ (S i) A')^[a * m] (S i)) (Φ'' i)) y)) (opFin d δ (h m) x) =
        Lf ((Ucl ^ m) (AR x)) := by
  refine Exists.elim (exists_clm_adjointKernel_operator d (μ := μ) k1 (CompactIdempotent.eK d.μf (CompactIdempotent.K1 J))) fun AL hAL => ?_
  refine ⟨AL, ContinuousLinearMap.adjoint AL, fun i => ChainKernelAnalysis.kS (Φ' i), CompactIdempotent.eK d.μf (CompactIdempotent.K1 J), fun i => ChainKernelAnalysis.Ker_kS (k1 i),
    HeckeFoldIteration.locallyConstantCompact_compactIdempotent d hJ, hAL, fun x y => ContinuousLinearMap.adjoint_inner_left _ _ _, fun m x => ?_⟩
  exact k_eq d kS k1 k2 hJ a m f g (h m) x (hH m x) AR Ucl AL hAR hU hAL
end KernelPowerReorder
theorem heckeConvolutionIdentity_holds : HeckeConvolutionIdentity := by
  intro E _ _ n d l μ hμ hμG hU J hJ V u φ hu hV hVJ hu' hφ P c S Φ' Φ'' ηS a hS h1 h1' AR Ucl hAR hUcl
  have := hμ
  exact KernelPowerReorder.k_main d (w := fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) (fun i => (hS i).2.1.1) (fun i => (h1 i).1.1)
    (fun i => (h1' i).1.1) hJ a (φ ∘ e0 E (n + 1)) (hkP d J V P) (fun m => hP V (P ^ m) φ ∘ e0 E (n + 1))
    (fun m x => HeckeFoldIteration.opFin_idempotent_hecke_iterate_eq d heckePowerProductIdentity_holds hJ hu hV hVJ hu' hφ P m x) AR Ucl hAR hUcl
end S
end TwistedTraceFormula
end
end
