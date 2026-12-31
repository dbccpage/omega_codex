import Gln.Functoriality.SmallRank.TraceFormula.GlobalCochains.TraceIdentity
import Gln.Functoriality.SmallRank.TraceFormula.GlobalCochains.BoundedOperators
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.FrobeniusNorm
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.Convolution
import Gln.Functoriality.SmallRank.TraceFormula.GlobalCochains.ProductKernels
import Gln.Functoriality.SmallRank.TraceFormula.GlobalCochains.Involution
import Gln.Functoriality.SmallRank.LFunctions.DedekindConjecture.CharacterConvolution
import Gln.Functoriality.SmallRank.PadicGroups.Characters.ConvolutionOperators
import Gln.Functoriality.SmallRank.RealGroups.GelfandInvariants.ModulusOfContinuity
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.Differentials
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.HomotopyToIdentity
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.ProductIntegratedOperator
open UnitaryBaseChange UnitaryTraceFormula S
theorem lgC (N : ℕ) : SimpleTraceFormula.LG (GC N) :=
  { toIsTopologicalGroup := inferInstance, toLocallyCompactSpace := inferInstance, toT2Space := inferInstance,
    toSecondCountableTopology := LocalHarmonicAnalysis.NumberFieldFlath.val_emb.secondCountableTopology, toBorelSpace := ⟨rfl⟩ }
attribute [local instance] lgC
theorem uhC {N : ℕ} (μ : Measure (GC N)) [μ.IsHaarMeasure] : SimpleTraceFormula.IsTwoSidedHaarMeasure μ :=
  have := BumpSmoothing.gc_right μ
  { toIsHaarMeasure := inferInstance, toIsMulRightInvariant := inferInstance, toIsInvInvariant := SymplecticTransfer.haar_inv_of_right μ }
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
attribute [local instance] complexPlaceLinearOrder
variable (d : LatticeDatumChoices E n) (μ : Measure (GC (n + 1))) [μ.IsHaarMeasure]
def PlaceScalarOperator (i : (A0 E n).I) (g : GC (n + 1) → ℂ) : (L2A d).E →L[ℂ] (L2A d).E :=
  SimpleTraceFormula.Op ((L2A d).comp (jP d i) (continuous_jP d i)) μ g
variable {δ : (A0 E n).I → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]
theorem placeKernelOperator_ent (i) {w : (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)} {B : GC (n + 1) → CochainMatrix (n + 1) (δ i)} (hB : Ker w B) (c : GlobalCochainSpace d δ) (p) :
    placeKernelOperator d μ i B c p = ∑ t, PlaceScalarOperator d μ i (fun x => B x (p i) t) (c (Function.update p i t)) := by
  have := uhC μ
  have hi : ∀ a b, Integrable (fun x => B x a b) μ := BumpSmoothing.ker_int μ hB
  show ∫ x, ∑ q : CochainIndex (n + 1) (δ i), B x (p i) q • (L2A d).ρ (jP d i x) (c (Function.update p i q)) ∂μ = _
  rw [integral_finsetSum (f := fun (q : CochainIndex (n + 1) (δ i)) x => B x (p i) q • (L2A d).ρ (jP d i x) (c (Function.update p i q))) _
    fun q _ => ((L2A d).comp (jP d i) (continuous_jP d i)).op_int (hi _ _) _]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact (TwistedTraceFormula.ProductIntegratedOperator.Op_comp _ _ _ (hi _ _) _).symm
theorem placeKernelOperator_conv (i) {w : (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)} {A B : GC (n + 1) → CochainMatrix (n + 1) (δ i)} (hA : Ker w A) (hB : Ker w B)
    (c : GlobalCochainSpace d δ) : placeKernelOperator d μ i A (placeKernelOperator d μ i B c) = placeKernelOperator d μ i (kernelConvolution₂ μ A B) c := by
  have hC := RingValuedConvolution.ker_conv μ hA hB
  apply (eP d δ i).injective
  rw [c1 d δ i μ _ (BumpSmoothing.ker_int μ hA), c1 d δ i μ _ (BumpSmoothing.ker_int μ hB), c1 d δ i μ _ (BumpSmoothing.ker_int μ hC),
    RingValuedConvolution.opF_convK μ _ hA hB]
abbrev orderedPlaces (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) : List (A0 E n).I := Finset.univ.sort (· ≤ ·)
theorem mem_orderedPlaces (i) : i ∈ orderedPlaces E n := (Finset.mem_sort _).2 (Finset.mem_univ _)
theorem nodup_orderedPlaces : (orderedPlaces E n).Nodup := Finset.sort_nodup _ _
section ker
variable {w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)} {B' B'' : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i)}
  (hB' : ∀ i, Ker (w i) (B' i)) (hB'' : ∀ i, Ker (w i) (B'' i))
include hB' hB''
theorem st_ent (i) (c : GlobalCochainSpace d δ) (p : IxC E n δ) : placeKernelOperator d μ i (B' i) (placeKernelOperator d μ i (B'' i) c) p =
    ∑ t, PlaceScalarOperator d μ i (fun x => kernelConvolution₂ μ (B' i) (B'' i) x (p i) t) (c (Function.update p i t)) := by
  rw [placeKernelOperator_conv d μ i (hB' i) (hB'' i), placeKernelOperator_ent d μ i (RingValuedConvolution.ker_conv μ (hB' i) (hB'' i))]
theorem fold_eq (y : GlobalCochainSpace d δ) (p : IxC E n δ) :
    ((orderedPlaces E n).foldr (fun i y => placeKernelOperator d μ i (B' i) (placeKernelOperator d μ i (B'' i) y)) y) p =
      ∑ q : IxC E n δ, ((orderedPlaces E n).map fun i => PlaceScalarOperator d μ i fun x => kernelConvolution₂ μ (B' i) (B'' i) x (p i) (q i)).prod (y q) := by
  have := fold_ent (I := (A0 E n).I) (D := fun i => CochainIndex (n + 1) (δ i)) (V := (L2A d).E) (X := GlobalCochainSpace d δ)
    (fun i y => placeKernelOperator d μ i (B' i) (placeKernelOperator d μ i (B'' i) y))
    (fun c p => c p) (fun i a b => PlaceScalarOperator d μ i fun x => kernelConvolution₂ μ (B' i) (B'' i) x a b)
    (st_ent d μ hB' hB'') y (orderedPlaces E n) nodup_orderedPlaces p
  refine this.trans (Finset.sum_congr rfl fun q _ => ?_)
  exact if_pos fun j hj => absurd (mem_orderedPlaces j) hj
end ker
variable [SimpleTraceFormula.LG (A0 E n).ArchimedeanGLProduct] [SimpleTraceFormula.LG (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))]
theorem hj1 : Continuous (d.g.j1) := SimpleTraceFormula.TensorTestFunction.j1_cont d.g.e
variable (hbox : ∀ s : (A0 E n).I → Set (GC (n + 1)), (∀ i, MeasurableSet (s i)) → d.μG (Set.univ.pi s) = ∏ i, μ (s i))
include hbox
theorem list_eq (g : (A0 E n).I → GC (n + 1) → ℂ) (hg : ∀ i, Integrable (g i) μ) :
    ((orderedPlaces E n).map fun i => PlaceScalarOperator d μ i (g i)).prod =
      SimpleTraceFormula.Op ((L2A d).comp d.g.j1 (hj1 d)) d.μG (fun x => ∏ i, g i (x i)) := by
  have := uhC μ
  have l0 := op_list' μ (orderedPlaces E n) nodup_orderedPlaces mem_orderedPlaces d.μG hbox ((L2A d).comp d.g.j1 (hj1 d)) g hg
  rw [l0]
  congr 1
omit hbox
def aT (B : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i)) (s r : IxC E n δ) : (A0 E n).ArchimedeanGLProduct → ℂ := fun x => ∏ i, B i (x i) (s i) (r i)
theorem conv_ent {N : ℕ} {δ' : Type} [Fintype δ'] [DecidableEq δ'] {w : (SymmetricComplexGL N).CoefficientSystem δ'} (μ : Measure (GC N))
    [μ.IsHaarMeasure] {A B : GC N → CochainMatrix N δ'} (a : Ker w A) (b : Ker w B) (x P Q) :
    kernelConvolution₂ μ A B x P Q = ∑ T, SimpleTraceFormula.cv μ (fun y => A y P T) (fun y => B y T Q) x := by
  show ∫ y, (A y * B (y⁻¹ * x)) P Q ∂μ = _
  simp only [Matrix.mul_apply]
  rw [integral_finsetSum (f := fun T y => A y P T * B (y⁻¹ * x) T Q) _ fun T _ => ((BumpSmoothing.ker_cont a P T).mul ((BumpSmoothing.ker_cont b T Q).comp
    (by fun_prop : Continuous fun y : GC N => y⁻¹ * x))).integrable_of_hasCompactSupport (RingValuedConvolution.ecs a P T).mul_right]
  rfl
section ker
variable {w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)} {B : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i)}
theorem aT_cont (hB : ∀ i, Ker (w i) (B i)) (s r) : Continuous (aT B s r : (A0 E n).ArchimedeanGLProduct → ℂ) :=
  continuous_finsetProd _ fun i _ => (BumpSmoothing.ker_cont (hB i) _ _).comp (continuous_apply i)
theorem aT_cs (hB : ∀ i, Ker (w i) (B i)) (s r) : HasCompactSupport (aT B s r : (A0 E n).ArchimedeanGLProduct → ℂ) :=
  HasCompactSupport.intro (isCompact_univ_pi fun i => (RingValuedConvolution.ecs (hB i) (s i) (r i)).isCompact) fun x hx => by
    obtain ⟨i, hi⟩ : ∃ i, x i ∉ tsupport fun y => B i y (s i) (r i) := by simpa [Set.mem_pi] using hx
    have h0 : (fun y => B i y (s i) (r i)) (x i) = 0 := image_eq_zero_of_notMem_tsupport (f := fun y => B i y (s i) (r i)) hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) h0
end ker
theorem kernelEntry_convK_eq_sum {w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)} {B' B'' : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i)}
    (hB' : ∀ i, Ker (w i) (B' i)) (hB'' : ∀ i, Ker (w i) (B'' i)) (hbox : ∀ s : (A0 E n).I → Set (GC (n + 1)),
      (∀ i, MeasurableSet (s i)) → d.μG (Set.univ.pi s) = ∏ i, μ (s i)) (s q : IxC E n δ) (x : (A0 E n).ArchimedeanGLProduct) :
    aT (fun i => kernelConvolution₂ μ (B' i) (B'' i)) s q x = ∑ r : IxC E n δ, SimpleTraceFormula.cv d.μG (aT B' s r) (aT B'' r q) x := by
  have := uhC μ
  simp only [aT, conv_ent μ (hB' _) (hB'' _)]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact (convolution_prod_eq_prod μ d.μG hbox _ _ x).symm
include d in
theorem lgF : HasCompactOpenSubgroupBasis (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))) := fun U hU => by
  have c : ContinuousAt (e0 E (n + 1)).symm 1 := (e0 E (n + 1)).symm.continuous.continuousAt
  obtain ⟨J, oJ, cJ, hJ⟩ := d.hS.tdF ((e0 E (n + 1)).symm ⁻¹' U) (c (by simpa using hU))
  let ee : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) →* SimpleTraceFormula.GF E (n + 1) := (e0 E (n + 1)).toMulEquiv.toMonoidHom
  refine ⟨J.comap ee, oJ.preimage (e0 E (n + 1)).continuous, ?_, fun x hx => ?_⟩
  · have : (J.comap ee : Set (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))) = (e0 E (n + 1)).symm '' J := by
      ext x
      refine ⟨fun h => ⟨_, h, (e0 E (n + 1)).symm_apply_apply x⟩, ?_⟩
      rintro ⟨y, hy, rfl⟩
      show (e0 E (n + 1)) ((e0 E (n + 1)).symm y) ∈ J
      simpa using hy
    rw [this]
    exact cJ.image (e0 E (n + 1)).symm.continuous
  · have h3 : (e0 E (n + 1)).symm (e0 E (n + 1) x) ∈ U := hJ hx
    rwa [ContinuousMulEquiv.symm_apply_apply] at h3
theorem ex_fac [SimpleTraceFormula.IsTwoSidedHaarMeasure d.μf] {φ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ} (hφ : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ φ) : ∃ ε φ' : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ,
    Continuous ε ∧ HasCompactSupport ε ∧ Continuous φ' ∧ HasCompactSupport φ' ∧ SimpleTraceFormula.cv d.μf ε φ' = φ := by
  obtain ⟨K, oK, cK, bK⟩ := (SimpleTraceFormula.operatorDatum (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))) d.μf (lgF d)).1 φ hφ
  have hcl : IsClopen (K : Set (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))) := ⟨Subgroup.isClosed_of_isOpen _ oK, oK⟩
  have c0 : (d.μf.real (K : Set (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))) : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.2 (ENNReal.toReal_ne_zero.2 ⟨(oK.measure_pos d.μf ⟨1, K.one_mem⟩).ne', cK.measure_lt_top.ne⟩)
  refine ⟨(K : Set (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))).indicator 1, fun x => ((d.μf.real (K : Set (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))) : ℂ))⁻¹ * φ x,
    hcl.continuous_indicator continuous_one, HasCompactSupport.intro cK fun x hx => Set.indicator_of_notMem hx _,
    continuous_const.mul hφ.1.continuous, hφ.2.mul_left, ?_⟩
  funext g
  have ac : DedekindConjecture.convolutionStatement_holds.Ac K ((K : Set (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))).indicator 1)
      (fun x => ((d.μf.real (K : Set (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))) : ℂ))⁻¹ * φ x) :=
    ⟨fun x hx => Set.indicator_of_notMem hx _, fun u hu => by
      rw [Set.indicator_of_mem (by exact hu), Set.indicator_of_mem (by exact inv_mem hu)]; simp,
     fun u hu x => by rw [Set.indicator_of_mem (by exact hu), (bK u hu x).1]; simp,
     fun u hu x => by rw [Set.indicator_of_mem (by exact hu), (bK u hu x).2]; simp⟩
  rw [DedekindConjecture.convolutionStatement_holds.conv_left_of_isBiEquivariant d.μf oK.measurableSet ac g]
  field_simp
end TwistedTraceFormula.ProductIntegratedOperator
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
namespace TwistedTraceFormula.ProductIntegratedOperator
open UnitaryBaseChange UnitaryTraceFormula S
attribute [local instance] lgC
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
attribute [local instance] complexPlaceLinearOrder
variable (d : LatticeDatumChoices E n) (μ : Measure (GC (n + 1))) [μ.IsHaarMeasure]
  {δ : (A0 E n).I → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]
  [SimpleTraceFormula.LG (A0 E n).ArchimedeanGLProduct] [SimpleTraceFormula.LG (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))] [SimpleTraceFormula.IsTwoSidedHaarMeasure d.μG] [SimpleTraceFormula.IsTwoSidedHaarMeasure d.μf]
def al (B : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i)) (ε : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ) (s r : IxC E n δ) : d.g.H → ℂ :=
  SimpleTraceFormula.TensorTestFunction.tp d.g.e (aT B s r) ε
theorem continuous_adelicKernelEntry {w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)} {B : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i)} (hB : ∀ i, Ker (w i) (B i))
    {ε : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ} (c : Continuous ε) (s r) : Continuous (al d B ε s r) :=
  SimpleTraceFormula.TensorTestFunction.continuous_tensorTestFunction _ (aT_cont hB s r) c
theorem hasCompactSupport_adelicKernelEntry {w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)} {B : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i)} (hB : ∀ i, Ker (w i) (B i))
    {ε : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ} (c : HasCompactSupport ε) (s r) : HasCompactSupport (al d B ε s r) :=
  SimpleTraceFormula.TensorTestFunction.hasCompactSupport_tensorTestFunction _ (aT_cs hB s r) c
variable {w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)} {B' B'' : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i)}
  (hB' : ∀ i, Ker (w i) (B' i)) (hB'' : ∀ i, Ker (w i) (B'' i))
  (hbox : ∀ s : (A0 E n).I → Set (GC (n + 1)), (∀ i, MeasurableSet (s i)) → d.μG (Set.univ.pi s) = ∏ i, μ (s i))
  {ε φ' φ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ} (hε : SimpleTraceFormula.cv d.μf ε φ' = φ)
include hε in
theorem conv_al_al_eq_tp (s r q : IxC E n δ) : SimpleTraceFormula.cv d.g.μ (al d B' ε s r) (al d B'' φ' r q) =
    SimpleTraceFormula.TensorTestFunction.tp d.g.e (SimpleTraceFormula.cv d.μG (aT B' s r) (aT B'' r q)) φ := by
  rw [al, al, SimpleTraceFormula.TensorTestFunction.cv_tp_tp d.g.e (m := d.μG) (m' := d.μf) d.g.prod, hε]
include hB' hB'' hbox hε
theorem tp_convK_eq_sum_conv (s q : IxC E n δ) : SimpleTraceFormula.TensorTestFunction.tp d.g.e (aT (fun i => kernelConvolution₂ μ (B' i) (B'' i)) s q) φ =
    fun x => ∑ r : IxC E n δ, SimpleTraceFormula.cv d.g.μ (al d B' ε s r) (al d B'' φ' r q) x := by
  funext x
  simp only [conv_al_al_eq_tp d hε]
  rw [SimpleTraceFormula.TensorTestFunction.tp, kernelEntry_convK_eq_sum d μ hB' hB'' hbox, Finset.sum_mul]
  rfl
theorem ent_all (cε : Continuous ε) (sε : HasCompactSupport ε) (cφ' : Continuous φ') (sφ' : HasCompactSupport φ')
    (cφ : Continuous φ) (sφ : HasCompactSupport φ) (s q : IxC E n δ) (v : (L2A d).E) :
    ((orderedPlaces E n).map fun i => PlaceScalarOperator d μ i fun x => kernelConvolution₂ μ (B' i) (B'' i) x (s i) (q i)).prod (SimpleTraceFormula.Op (L2f d) d.μf φ v) =
      ∑ r : IxC E n δ, SimpleTraceFormula.Op (L2A d) d.g.μ (al d B' ε s r) (SimpleTraceFormula.Op (L2A d) d.g.μ (al d B'' φ' r q) v) := by
  have := uhC μ
  have hC : ∀ i, Ker (w i) (kernelConvolution₂ μ (B' i) (B'' i)) := fun i => RingValuedConvolution.ker_conv μ (hB' i) (hB'' i)
  have iC := (aT_cont hC s q).integrable_of_hasCompactSupport (μ := d.μG) (aT_cs hC s q)
  have iφ := cφ.integrable_of_hasCompactSupport (μ := d.μf) sφ
  rw [list_eq d μ hbox _ fun i => BumpSmoothing.ker_int μ (hC i) _ _]
  have ia : ∀ r, Integrable (al d B' ε s r) d.g.μ := fun r =>
    (continuous_adelicKernelEntry d hB' cε s r).integrable_of_hasCompactSupport (hasCompactSupport_adelicKernelEntry d hB' sε s r)
  have ib : ∀ r, Integrable (al d B'' φ' r q) d.g.μ := fun r =>
    (continuous_adelicKernelEntry d hB'' cφ' r q).integrable_of_hasCompactSupport (hasCompactSupport_adelicKernelEntry d hB'' sφ' r q)
  exact op_tail d.g.e (m := d.μG) (m' := d.μf) d.g.prod (L2A d) iC iφ Finset.univ ia ib (tp_convK_eq_sum_conv d μ hB' hB'' hbox hε s q) v
end TwistedTraceFormula.ProductIntegratedOperator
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
open UnitaryBaseChange UnitaryTraceFormula S ProductIntegratedOperator
attribute [local instance] lgC
attribute [local instance] complexPlaceLinearOrder
theorem ProductIntegratedOperator.automorphism_empty_family {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n) :
    SimpleTraceFormula.Aut d.g.Γ (∅ : Set (Subgroup d.g.H)) d.g.μ d.g.θ :=
  ⟨d.g.aut.meas, d.g.aut.lat, fun f _ _ => ⟨fun _ U hU => absurd hU (Set.notMem_empty U),
    fun _ U hU => absurd hU (Set.notMem_empty U)⟩⟩
theorem ProductIntegratedOperator.testFunction_eq_sum_convolution {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n) (μ : Measure (GC (n + 1)))
    [μ.IsHaarMeasure] {δ : (A0 E n).I → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]
    [SimpleTraceFormula.LG (A0 E n).ArchimedeanGLProduct] [SimpleTraceFormula.LG (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))] [SimpleTraceFormula.IsTwoSidedHaarMeasure d.μG] [SimpleTraceFormula.IsTwoSidedHaarMeasure d.μf]
    {w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)} {B' B'' : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i)}
    (hB' : ∀ i, Ker (w i) (B' i)) (hB'' : ∀ i, Ker (w i) (B'' i))
    (hbox : ∀ s : (A0 E n).I → Set (GC (n + 1)), (∀ i, MeasurableSet (s i)) → d.μG (Set.univ.pi s) = ∏ i, μ (s i))
    {ε φ' φ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ} (hε : SimpleTraceFormula.cv d.μf ε φ' = φ) :
    tf d (complexPlacesProduct fun i => fk (w i) (kernelConvolution₂ μ (B' i) (B'' i))) (φ ∘ (e0 E (n + 1)).symm) =
      fun y => ∑ j : IxC E n δ × IxC E n δ × IxC E n δ, (∏ i, sI (w i) (j.1 i) (j.2.1 i)) *
        SimpleTraceFormula.cv d.g.μ (al d B' ε j.2.1 j.2.2) (al d B'' φ' j.2.2 j.1) y := by
  funext y
  have e1 : tf d (complexPlacesProduct fun i => fk (w i) (kernelConvolution₂ μ (B' i) (B'' i))) (φ ∘ (e0 E (n + 1)).symm) y =
      (∏ i, (sI (w i) * kernelConvolution₂ μ (B' i) (B'' i) ((d.g.e y).1 i)).trace) * φ (d.g.e y).2 := by
    simp [tf, Glob.tensorTestFunction₂, complexPlacesProduct, fk]
  rw [e1, prod_tr, Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  have := congrFun (tp_convK_eq_sum_conv d μ hB' hB'' hbox hε s p) y
  simp only [← Finset.mul_sum]
  rw [← this, mul_assoc]
  rfl
theorem ProductIntegratedOperator.componentwise_lift_apply {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (ι : Type) [Fintype ι] (A : V →L[ℂ] V)
    (x : PiLp 2 (fun _ : ι => V)) (p : ι) : cwL ι A x p = A (x p) := rfl
theorem ProductIntegratedOperator.ci_ap {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (I : V ≃ₗᵢ[ℂ] V) (x : V) :
    I.toContinuousLinearEquiv.toContinuousLinearMap x = I x := rfl
theorem ProductIntegratedOperator.sIG_apply {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n) {δ : (A0 E n).I → Type}
    [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] (w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)) (c : GlobalCochainSpace d δ) (p : IxC E n δ) :
    sIG d w c p = ∑ q : IxC E n δ, (∏ i, sI (w i) (p i) (q i)) • c q := rfl
theorem ProductIntegratedOperator.map_sum_smul_rearrange {V P : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Fintype P] (M : V →L[ℂ] V)
    (I : V ≃ₗᵢ[ℂ] V) (S : P → ℂ) (A : P → P → P → V) :
    M (∑ s, S s • I (∑ q, ∑ r, A s q r)) = ∑ q, ∑ z : P × P, S z.1 • M (I (A z.1 q z.2)) := by
  simp only [map_sum, map_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Fintype.sum_prod_type]
theorem ProductIntegratedOperator.twisted_operator_entry_eq_sum {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n) {δ : (A0 E n).I → Type}
    [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] (w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)) (I : (L2A d).E ≃ₗᵢ[ℂ] (L2A d).E)
    (Mh : (L2A d).E →L[ℂ] (L2A d).E) (Y : GlobalCochainSpace d δ) (A : IxC E n δ → IxC E n δ → IxC E n δ → (L2A d).E)
    (key : ∀ s, Y s = ∑ q, ∑ r, A s q r) (p : IxC E n δ) :
    cwL (IxC E n δ) Mh (sIG d w (cwL (IxC E n δ) I.toContinuousLinearEquiv.toContinuousLinearMap Y)) p =
      ∑ q : IxC E n δ, ∑ z : IxC E n δ × IxC E n δ, (∏ i, sI (w i) (p i) (z.1 i)) • Mh (I (A z.1 q z.2)) := by
  refine Eq.trans ?_ (map_sum_smul_rearrange Mh I (fun s : IxC E n δ => ∏ i, sI (w i) (p i) (s i)) A)
  rw [componentwise_lift_apply]
  refine (congrArg Mh (sIG_apply d w (cwL (IxC E n δ) I.toContinuousLinearEquiv.toContinuousLinearMap Y) p)).trans ?_
  refine congrArg Mh (Finset.sum_congr rfl fun s _ => ?_)
  exact congrArg (fun x => (∏ i, sI (w i) (p i) (s i)) • I x) (key s)
theorem ProductIntegratedOperator.kernel_rightSide_entry_eq {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n) (μ : Measure (GC (n + 1)))
    [μ.IsHaarMeasure] {δ : (A0 E n).I → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]
    [SimpleTraceFormula.LG (A0 E n).ArchimedeanGLProduct] [SimpleTraceFormula.LG (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))] [SimpleTraceFormula.IsTwoSidedHaarMeasure d.μG] [SimpleTraceFormula.IsTwoSidedHaarMeasure d.μf]
    {w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)} {B' B'' : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i)}
    (hB' : ∀ i, Ker (w i) (B' i)) (hB'' : ∀ i, Ker (w i) (B'' i))
    (hbox : ∀ s : (A0 E n).I → Set (GC (n + 1)), (∀ i, MeasurableSet (s i)) → d.μG (Set.univ.pi s) = ∏ i, μ (s i))
    {ε φ' φ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ} (hε : SimpleTraceFormula.cv d.μf ε φ' = φ)
    (cε : Continuous ε) (sε : HasCompactSupport ε) (cφ' : Continuous φ') (sφ' : HasCompactSupport φ')
    (cφ : Continuous φ) (sφ : HasCompactSupport φ) (I : (L2A d).E ≃ₗᵢ[ℂ] (L2A d).E) (Mh : (L2A d).E →L[ℂ] (L2A d).E)
    (c : GlobalCochainSpace d δ) (p : IxC E n δ) :
    cwL (IxC E n δ) Mh (sIG d w (cwL (IxC E n δ) I.toContinuousLinearEquiv.toContinuousLinearMap
      ((Finset.univ.sort (· ≤ ·)).foldr (fun i y => placeKernelOperator d μ i (B' i) (placeKernelOperator d μ i (B'' i) y))
        (opFin d δ φ (cwL (IxC E n δ) Mh c))))) p =
    ∑ q : IxC E n δ, ∑ z : IxC E n δ × IxC E n δ, (∏ i, sI (w i) (p i) (z.1 i)) • Mh (I (SimpleTraceFormula.Op (L2A d) d.g.μ (al d B' ε z.1 z.2)
      (SimpleTraceFormula.Op (L2A d) d.g.μ (al d B'' φ' z.2 q) (Mh (c q))))) := by
  have key : ∀ s : IxC E n δ, ((orderedPlaces E n).foldr (fun i y => placeKernelOperator d μ i (B' i) (placeKernelOperator d μ i (B'' i) y))
      (opFin d δ φ (cwL (IxC E n δ) Mh c))) s = ∑ q : IxC E n δ, ∑ r : IxC E n δ,
        SimpleTraceFormula.Op (L2A d) d.g.μ (al d B' ε s r) (SimpleTraceFormula.Op (L2A d) d.g.μ (al d B'' φ' r q) (Mh (c q))) := fun s => by
    refine (fold_eq d μ hB' hB'' _ s).trans (Finset.sum_congr rfl fun q _ => ?_)
    exact ent_all d μ hB' hB'' hbox hε cε sε cφ' sφ' cφ sφ s q (Mh (c q))
  exact twisted_operator_entry_eq_sum d w I Mh _ (fun s q r => SimpleTraceFormula.Op (L2A d) d.g.μ (al d B' ε s r) (SimpleTraceFormula.Op (L2A d) d.g.μ (al d B'' φ' r q) (Mh (c q)))) key p
theorem trId : TrId := by
  intro E _ _ n d μ hμ hbox δ _ _ w B' B'' φ F I Mh hB' hB'' hφ hF0 hFm ⟨C, hC⟩ hFΓ hFθ ⟨Ω, hΩ, hΩs⟩ hI hM
  have := d.lgH
  have := d.lgF
  have := d.hG
  have := d.hf
  have hx := ex_fac d hφ
  obtain ⟨ε, φ', cε, sε, cφ', sφ', hfac⟩ := hx
  have cφ := hφ.1.continuous
  have hy := assemble d.g.hD d.g.disc (automorphism_empty_family d) d.g.vol hI (g := fun x => Real.sqrt (F x))
    (hFm.sqrt) (fun x => Real.sqrt_nonneg _) (C := Real.sqrt C) (fun x => Real.sqrt_le_sqrt (hC x)) hM hΩ
    (fun x h => hΩs x fun e => h (by simp [e]))
    (fun p s : IxC E n δ => ∏ i, sI (w i) (p i) (s i)) (a := al d B' ε) (b := al d B'' φ')
    (continuous_adelicKernelEntry d hB' cε) (hasCompactSupport_adelicKernelEntry d hB' sε) (continuous_adelicKernelEntry d hB'' cφ') (hasCompactSupport_adelicKernelEntry d hB'' sφ')
  obtain ⟨T, hT, hTr⟩ := hy
  refine ⟨T, fun c => ?_, ?_⟩
  · exact PiLp.ext fun p => (hT c p).trans (kernel_rightSide_entry_eq d μ hB' hB'' hbox hfac cε sε cφ' sφ' cφ hφ.2 I Mh c p).symm
  · rw [testFunction_eq_sum_convolution d μ hB' hB'' hbox hfac]
    convert hTr using 1
    refine integral_congr_ae (.of_forall fun x => ?_)
    show (F x : ℂ) * _ = ((Real.sqrt (F x) : ℝ) : ℂ) ^ 2 * _
    rw [← Complex.ofReal_pow, Real.sq_sqrt (hF0 x)]
end TwistedTraceFormula
end
end
section
open MeasureTheory Matrix Filter Topology
open scoped Kronecker Matrix.Norms.Operator InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace TwistedTraceFormula.KernelIntegralOperator
open UnitaryBaseChange UnitaryBaseChange.Sy TwistedTraceFormula.GelfandInvariantAction₂ LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas UnitaryBaseChange.SmoothVectorEstimates TwistedTraceFormula.ChainKernelAnalysis.FirstDerivativeQuadraticForm
section gen
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : Sym G A ι κ} {π : UnitaryContinuousRep G}
  {δ : Type} [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ)
def en (x : Finset ι × δ → SmoothVectorEstimates.SmoothVectors₄ S π) : ℝ := ∑ p, ‖ds π w x p‖ ^ 2 + ∑ p, ‖SmoothVectorEstimates.dd π w x p‖ ^ 2
theorem en_nonneg₂ (x : Finset ι × δ → SmoothVectorEstimates.SmoothVectors₄ S π) : 0 ≤ en w x := by unfold en; positivity
theorem cochainForm_eq_sum_inner_casimir {x} (hx : x ∈ SmoothInvariantCochains π w) :
    (en w x : ℂ) = ∑ p, ⟪(x p).1, (w.cas : ℂ) • (x p).1 - (CasimirOnSmoothVectors S π (x p)).1⟫_ℂ := by
  have := congrArg (ip x) (NelsonBound.kuga' w hx)
  rw [map_add, ip_dd_eq_ip_ds, SmoothVectorEstimates.ip_conj_symm₂ (ds π w (SmoothVectorEstimates.dd π w x)) x, ← ip_dd_eq_ip_ds w (SmoothVectorEstimates.dd π w x), ← SmoothVectorEstimates.ip_conj_symm₂, ip_self_eq_sum_norm_sq, ip_self_eq_sum_norm_sq, ip_eq_sum_inner] at this
  simp only [Pi.sub_apply, Pi.smul_apply, PP_apply₂] at this
  rw [en, Complex.ofReal_add]
  exact this
theorem differential_codifferential_eq_zero {x : Finset ι × δ → SmoothVectorEstimates.SmoothVectors₄ S π} (h : en w x = 0) : SmoothVectorEstimates.dd π w x = 0 ∧ ds π w x = 0 := by
  rw [en, add_eq_zero_iff_of_nonneg (by positivity) (by positivity)] at h
  exact ⟨eq_zero_of_ip_self_eq_zero (by rw [ip_self_eq_sum_norm_sq, h.2]; rfl), eq_zero_of_ip_self_eq_zero (by rw [ip_self_eq_sum_norm_sq, h.1]; rfl)⟩
theorem casimir_eq_smul_of_en_eq_zero {x} (hx : x ∈ SmoothInvariantCochains π w) (h : en w x = 0) : PP _ _ (CasimirOnSmoothVectors S π) x = (w.cas : ℂ) • x := by
  have := NelsonBound.kuga' w hx
  rw [(differential_codifferential_eq_zero w h).1, (differential_codifferential_eq_zero w h).2, map_zero, map_zero, add_zero] at this
  exact (sub_eq_zero.1 this.symm).symm
theorem en_eq_zero_of_casimir_eq_smul {x} (hx : x ∈ SmoothInvariantCochains π w) (h : PP _ _ (CasimirOnSmoothVectors S π) x = (w.cas : ℂ) • x) : en w x = 0 := by
  have e : ∀ p, (CasimirOnSmoothVectors S π (x p)).1 = (w.cas : ℂ) • (x p).1 := fun p => by
    rw [← PP_apply₂ (CasimirOnSmoothVectors S π) x p, h]; rfl
  have := cochainForm_eq_sum_inner_casimir w hx
  simp only [e, sub_self, inner_zero_right, Finset.sum_const_zero] at this
  exact_mod_cast this
end gen
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ)
  (μ : Measure (GC N)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (π : UnitaryContinuousRep (GC N))
theorem fix {k : SmoothCompactKernels N δ} (hk : Ker w k.1) {x} (hx : x ∈ SmoothInvariantCochains π w) (h : en w x = 0)
    (H : ∀ y ∈ SmoothInvariantCochains π w, ds π w y = 0 → ip y (J μ π k x) = ip y x) : J μ π k x = x := by
  have hu : J μ π k x - x ∈ SmoothInvariantCochains π w := sub_mem (J_mem w μ π hk x) hx
  have h0 := en_eq_zero_of_casimir_eq_smul w hu (by rw [map_sub, J_Cas, casimir_eq_smul_of_en_eq_zero w hx h, map_smul, smul_sub])
  exact sub_eq_zero.1 (eq_zero_of_ip_self_eq_zero (by rw [map_sub, H _ hu (differential_codifferential_eq_zero w h0).2, sub_self]))
theorem exA : ∃ a : SmoothCompactKernels N δ, Chain w a.1 ∧ ∀ x ∈ SmoothInvariantCochains π w, en w x = 0 → J μ π a x = x := by
  obtain ⟨V, V1, V2, V3⟩ := eulerPoincare_homotopic_id _ _ _ _ (SymmetricComplexGL N) μ ‹_› ‹_›
  obtain ⟨Φ, hΦ, hV⟩ := (eulerPoincareExists_holds _ _ _ _ (SymmetricComplexGL N) μ ‹_› ‹_›).1 V V1 V2
  have hc := RingValuedConvolution.chain_tW (w := w) hΦ
  refine ⟨⟨tW w Φ, hc.1.sm, hc.1.cs⟩, hc, fun x hx h => fix w μ π hc.1 hx h fun y hy dy => ?_⟩
  rw [ip_J_eq_integral, ← integral_ta_eq_ip w (V3 Φ hΦ hV) hx hy (differential_codifferential_eq_zero w h).1 dy]
  refine integral_congr_ae (.of_forall fun g => ?_)
  simp only [ta, SmoothVectorEstimates.CoefficientTensorAction, leftKroneckerOperator_eq, matrixTensorOperator_mul_apply, ← mul_kronecker_mul, one_mul, mul_one, ip_eq_sum_inner, matrixTensorOperator_apply, inner_sum, inner_smul_right]
  rfl
theorem one {B : GC N → CochainMatrix N δ} (hB : HtOne w μ B) {x} (hx : x ∈ SmoothInvariantCochains π w) (h : en w x = 0) (p) :
    ∫ g, ∑ q, B g p q • π.ρ g (x q) ∂μ = x p := by
  obtain ⟨a, ha, fa⟩ := exA w μ π
  obtain ⟨k, hk, -, e⟩ := hB.2 a.1 ha
  let b : SmoothCompactKernels N δ := ⟨B, hB.1.1.sm, hB.1.1.cs⟩
  have hc := RingValuedConvolution.ker_conv μ hB.1.1 ha.1
  let c : SmoothCompactKernels N δ := ⟨kernelConvolution₂ μ B a.1, hc.sm, hc.cs⟩
  have := fix w μ π (k := b) hB.1.1 hx h fun y hy dy => by
    have t := J_eq_anticommutator_of_eq_dK w μ π ⟨k, hk.sm, hk.cs⟩ (c - a) e x
    rw [map_sub, LinearMap.sub_apply, J_conv w μ π (a := b) (b := a) (c := c) hB.1.1 ha.1 rfl, fa x hx h,
      (differential_codifferential_eq_zero w h).1, map_zero, add_zero] at t
    rw [← sub_eq_zero, ← map_sub, t, ip_dd_eq_ip_ds, dy]; simp
  exact congrArg Subtype.val (congrFun this p)
end TwistedTraceFormula.KernelIntegralOperator
end
end
