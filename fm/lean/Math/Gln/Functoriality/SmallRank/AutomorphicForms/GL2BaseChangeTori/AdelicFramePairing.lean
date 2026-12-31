import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanExtensions.ArchimedeanEmbedding
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.PoissonSummation
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChange.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeTori.Statement
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.WhittakerLaws
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.SplitAndUnramifiedPlaces
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.GaloisGroups
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeTori.GlobalStatement
section
open NumberField Module Filter Topology Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.TorusFrameConstruction
open AutomorphicRepresentationsGL CMBaseChange
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK trI χK_ap χK_rat χK_cont standardAdeleCharacter_nondegenerate finiteAdeleAddChar continuous_finiteAdeleCharacter)
open CyclicBaseChange.InfiniteEmbeddingTrace (ArchimedeanAlgebraMap norm_archimedeanMap)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable (K L) in
def iA : AdeleRingProduct K →+* AdeleRingProduct L := (ArchimedeanAlgebraMap K L).prodMap (FiniteAdeleMap K L)
theorem iA_apply₂ (x : AdeleRingProduct K) : iA K L x = (ArchimedeanAlgebraMap K L x.1, FiniteAdeleMap K L x.2) := rfl
theorem adeleMap_algebraMap₄ (a : K) : iA K L (φK K a) = φK L (algebraMap K L a) := CyclicBaseChange.InfiniteEmbeddingTrace.adelicMap_algebraMap a
theorem continuous_adelic_frame_aux_map : Continuous (ArchimedeanAlgebraMap K L) := (AddMonoidHomClass.isometry_of_norm (ArchimedeanAlgebraMap K L) norm_archimedeanMap).continuous
theorem continuous_adeleMap₃ : Continuous (iA K L) := (continuous_adelic_frame_aux_map.comp continuous_fst).prodMk (continuous_finiteAdeleMap.comp continuous_snd)
theorem addChar_rat_infinite_mul_finite_eq_one {F : Type} [Field F] [NumberField F] (q : F) :
    ((Circle.exp (2 * Real.pi * trI (φK F q).1) : Circle) : ℂ) * (finiteAdeleAddChar (algebraMap F (FiniteAdeles₄ F) q) : Circle) = 1 := by
  have := χK_rat (F := F) q
  rwa [χK_ap] at this
theorem finiteAddChar_mul_eq_trace (z : L) (y : FiniteAdeles₄ K) : finiteAdeleAddChar (algebraMap L (FiniteAdeles₄ L) z * FiniteAdeleMap K L y) = finiteAdeleAddChar (algebraMap K (FiniteAdeles₄ K) (Algebra.trace K L z) * y) := by
  have c1 : Continuous fun y : FiniteAdeles₄ K => finiteAdeleAddChar (algebraMap L (FiniteAdeles₄ L) z * FiniteAdeleMap K L y) := continuous_finiteAdeleCharacter.comp (continuous_const.mul continuous_finiteAdeleMap)
  have c2 : Continuous fun y : FiniteAdeles₄ K => finiteAdeleAddChar (algebraMap K (FiniteAdeles₄ K) (Algebra.trace K L z) * y) := continuous_finiteAdeleCharacter.comp (continuous_const.mul continuous_id)
  refine strongApproximation_finiteAdeles.induction_on y (isClosed_eq c1 c2) fun a => ?_
  rw [Fm_algebraMap, ← map_mul, ← map_mul]
  have e1 := addChar_rat_infinite_mul_finite_eq_one (z * algebraMap K L a)
  have e2 := addChar_rat_infinite_mul_finite_eq_one (Algebra.trace K L z * a)
  rw [← tr_tower] at e1
  refine Circle.ext (mul_left_cancel₀ (Circle.coe_ne_zero _) (e1.trans e2.symm))
theorem adelicAddChar_mul_eq_trace (z : L) (x : AdeleRingProduct K) : χK L (φK L z * iA K L x) = χK K (φK K (Algebra.trace K L z) * x) := by
  rw [χK_ap, χK_ap, Prod.fst_mul, Prod.snd_mul, Prod.fst_mul, Prod.snd_mul, iA_apply₂]
  show _ * ((finiteAdeleAddChar (algebraMap L (FiniteAdeles₄ L) z * FiniteAdeleMap K L x.2) : Circle) : ℂ) = _ * ((finiteAdeleAddChar (algebraMap K (FiniteAdeles₄ K) _ * x.2) : Circle) : ℂ)
  rw [CyclicBaseChange.InfiniteEmbeddingTrace.tr_key, finiteAddChar_mul_eq_trace]
variable {n : ℕ}
def Rb (b : Fin n → L) : (Fin n → AdeleRingProduct K) →+ AdeleRingProduct L where
  toFun x := ∑ i, iA K L (x i) * φK L (b i)
  map_zero' := by simp
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
theorem Rb_apply_eq_sum (b : Fin n → L) (x : Fin n → AdeleRingProduct K) : Rb b x = ∑ i, iA K L (x i) * φK L (b i) := rfl
theorem Rb_smul_eq_iA_mul (b : Fin n → L) (c : AdeleRingProduct K) (x : Fin n → AdeleRingProduct K) : Rb b (c • x) = iA K L c * Rb b x := by
  simp [Rb_apply_eq_sum, Finset.mul_sum, mul_assoc]
theorem Rb_rational_eq_sum (b : Fin n → L) (ξ : Fin n → K) : Rb b (fun i => φK K (ξ i)) = φK L (∑ i, algebraMap K L (ξ i) * b i) := by
  simp [Rb_apply_eq_sum, adeleMap_algebraMap₄]
theorem continuous_adelicFrameMap (b : Fin n → L) : Continuous (Rb (K := K) b) := by
  show Continuous fun x : Fin n → AdeleRingProduct K => ∑ i, iA K L (x i) * φK L (b i)
  exact continuous_finsetSum _ fun i _ => (continuous_adeleMap₃.comp (continuous_apply i)).mul continuous_const
def Dual (b c : Fin n → L) : Prop := ∀ i j, Algebra.trace K L (b i * c j) = if i = j then 1 else 0
theorem pair {b c : Fin n → L} (h : Dual (K := K) b c) (x y : Fin n → AdeleRingProduct K) : χK K (x ⬝ᵥ y) = χK L (Rb b x * Rb c y) := by
  have e : Rb b x * Rb c y = ∑ i, ∑ j, φK L (b i * c j) * iA K L (x i * y j) := by
    rw [Rb_apply_eq_sum, Rb_apply_eq_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_mul]; ring
  rw [e, ac_sum, dotProduct, ac_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ac_sum, Finset.prod_eq_single i (fun j _ hj => ?_) (by simp)]
  · rw [adelicAddChar_mul_eq_trace, h, if_pos rfl, map_one, one_mul]
  · rw [adelicAddChar_mul_eq_trace, h, if_neg hj.symm, map_zero, zero_mul, AddChar.map_zero_eq_one]
theorem adelicFrameMap_injective {b c : Fin n → L} (h : Dual (K := K) b c) : Function.Injective (Rb (K := K) b) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => funext fun i => standardAdeleCharacter_nondegenerate _ fun t => ?_
  have := pair h x (Pi.single i t)
  rw [hx, zero_mul, AddChar.map_zero_eq_one] at this
  rw [← this, dotProduct_single, mul_comm]
end CyclicBaseChange.E.TorusFrameConstruction
end
end
section
open NumberField Module Filter Topology Matrix Set
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.TorusFrameConstruction
open AutomorphicRepresentationsGL CMBaseChange
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector)
open CyclicBaseChange.InfiniteEmbeddingTrace (ArchimedeanAlgebraMap)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n : ℕ}
def FiniteFrameMap (b : Fin n → L) : (Fin n → FiniteAdeles₄ K) →+ FiniteAdeles₄ L where
  toFun x := ∑ i, FiniteAdeleMap K L (x i) * algebraMap L (FiniteAdeles₄ L) (b i)
  map_zero' := by simp
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
theorem finiteFrameMap_apply (b : Fin n → L) (x : Fin n → FiniteAdeles₄ K) : FiniteFrameMap b x = ∑ i, FiniteAdeleMap K L (x i) * algebraMap L (FiniteAdeles₄ L) (b i) := rfl
theorem continuous_finiteFrameMap (b : Fin n → L) : Continuous (FiniteFrameMap (K := K) b) := by
  show Continuous fun x : Fin n → FiniteAdeles₄ K => ∑ i, FiniteAdeleMap K L (x i) * algebraMap L (FiniteAdeles₄ L) (b i)
  exact continuous_finsetSum _ fun i _ => (continuous_finiteAdeleMap.comp (continuous_apply i)).mul continuous_const
theorem Rf_smul_eq_Fm_mul (b : Fin n → L) (c : FiniteAdeles₄ K) (x : Fin n → FiniteAdeles₄ K) : FiniteFrameMap b (c • x) = FiniteAdeleMap K L c * FiniteFrameMap b x := by
  simp [finiteFrameMap_apply, Finset.mul_sum, mul_assoc]
theorem Rf_algebraMap (b : Fin n → L) (ξ : Fin n → K) :
    FiniteFrameMap b (fun i => algebraMap K (FiniteAdeles₄ K) (ξ i)) = algebraMap L (FiniteAdeles₄ L) (∑ i, algebraMap K L (ξ i) * b i) := by
  simp [finiteFrameMap_apply, Fm_algebraMap]
def InfiniteFrameMap (b : Fin n → L) : (Fin n → ArchimedeanCompletionProduct K) →ₗ[ℝ] ArchimedeanCompletionProduct L where
  toFun x := ∑ i, ArchimedeanAlgebraMap K L (x i) * (φK L (b i)).1
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' r x := by simp [CyclicBaseChange.InfiniteEmbeddingTrace.archimedeanMap_smul, Finset.smul_sum]
theorem Ri_apply_eq_sum (b : Fin n → L) (x : Fin n → ArchimedeanCompletionProduct K) : InfiniteFrameMap b x = ∑ i, ArchimedeanAlgebraMap K L (x i) * (φK L (b i)).1 := rfl
theorem Rb_eq_Ri_Rf (b : Fin n → L) (x : AdelicRowVector K (Fin n)) : Rb b x = (InfiniteFrameMap b (RankinSelbergTheory.inf x), FiniteFrameMap b (RankinSelbergTheory.fin x)) := by
  rw [Rb_apply_eq_sum]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]; rfl
  · rw [Prod.snd_sum]; rfl
theorem Rf_injective_of_dual {b c : Fin n → L} (h : Dual (K := K) b c) : Function.Injective (FiniteFrameMap (K := K) b) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have : Rb (K := K) b (fun i => (0, x i)) = 0 := by
    rw [Rb_eq_Ri_Rf, show FiniteFrameMap b (RankinSelbergTheory.fin fun i => ((0, x i) : AdeleRingProduct K)) = 0 from hx]
    refine Prod.ext ?_ rfl
    show InfiniteFrameMap b 0 = 0
    simp
  have := congrFun ((injective_iff_map_eq_zero _).1 (adelicFrameMap_injective h) _ this)
  exact funext fun i => congrArg Prod.snd (this i)
theorem Ri_injective_of_dual {b c : Fin n → L} (h : Dual (K := K) b c) : Function.Injective (InfiniteFrameMap (K := K) b) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have : Rb (K := K) b (fun i => (x i, 0)) = 0 := by
    rw [Rb_eq_Ri_Rf, show InfiniteFrameMap b (RankinSelbergTheory.inf fun i => ((x i, 0) : AdeleRingProduct K)) = 0 from hx]
    refine Prod.ext rfl ?_
    show FiniteFrameMap b 0 = 0
    simp
  have := congrFun ((injective_iff_map_eq_zero _).1 (adelicFrameMap_injective h) _ this)
  exact funext fun i => congrArg Prod.fst (this i)
def dualB (b : Basis (Fin n) K L) : Basis (Fin n) K L :=
  (Algebra.traceForm K L).dualBasis (traceForm_nondegenerate K L) b
theorem dual_l (b : Basis (Fin n) K L) : Dual (K := K) (dualB b) b := fun i j => by
  have := LinearMap.BilinForm.apply_dualBasis_left (traceForm_nondegenerate K L) b i j
  simpa [dualB, Algebra.traceForm_apply, eq_comm] using this
theorem dual_r (b : Basis (Fin n) K L) : Dual (K := K) b (dualB b) := fun i j => by
  rw [mul_comm, dual_l b j i]; simp [eq_comm]
theorem finrank_mixedSpace_eq (F : Type) [Field F] [NumberField F] : finrank ℝ (ArchimedeanCompletionProduct F) = finrank ℚ F := mixedEmbedding.finrank F
theorem n_eq (b : Basis (Fin n) K L) : finrank K L = n := by simpa using finrank_eq_card_basis b
def InfiniteFrameEquiv (b : Basis (Fin n) K L) : (Fin n → ArchimedeanCompletionProduct K) ≃L[ℝ] ArchimedeanCompletionProduct L :=
  (LinearMap.linearEquivOfInjective (InfiniteFrameMap b) (Ri_injective_of_dual (dual_r b)) (by
    rw [finrank_pi_fintype]
    simp only [finrank_mixedSpace_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← finrank_mul_finrank ℚ K L, n_eq b, mul_comm])).toContinuousLinearEquiv
theorem infiniteFrameEquiv_apply (b : Basis (Fin n) K L) (x) : InfiniteFrameEquiv b x = InfiniteFrameMap b x := rfl
theorem int_mult (b : Basis (Fin n) K L) : ∃ N : ℤ, N ≠ 0 ∧ ∀ (a : 𝓞 L) i, IsIntegral ℤ ((N : K) * b.repr (a : L) i) := by
  classical
  let B := RingOfIntegers.basis L
  obtain ⟨y, hy, h⟩ := exists_integral_multiples ℤ ℚ (L := K) (Finset.univ.image fun p : _ × Fin n => b.repr (B p.1 : L) p.2)
  refine ⟨y, hy, fun a i => ?_⟩
  have e : (a : L) = ∑ e, (B.repr a e) • (B e : L) := by
    conv_lhs => rw [← B.sum_repr a]
    simp
  rw [e, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.mul_sum]
  refine IsIntegral.sum _ fun j _ => ?_
  have := h _ (Finset.mem_image.2 ⟨(j, i), Finset.mem_univ _, rfl⟩)
  have e2 : (y : K) * b.repr (B.repr a j • (B j : L)) i = (B.repr a j : K) * (y • b.repr (B j : L) i) := by
    rw [← Int.cast_smul_eq_zsmul K (B.repr a j), map_smul, Finsupp.smul_apply, smul_eq_mul, zsmul_eq_mul, mul_left_comm]
  rw [e2]
  exact (isIntegral_algebraMap (R := ℤ) (x := B.repr a j)).mul this
theorem algebraMap_mem_Ohat_of_isIntegral {a : K} (h : IsIntegral ℤ a) : algebraMap K (FiniteAdeles₄ K) a ∈ IntegralFiniteAdeles₃ K := mem_integralFiniteAdeles.2 fun v => by
  rw [ev_alg]
  exact WeilDeligneTheory.F.nle.2 (WeilDeligneTheory.F.int_le (h.algebraMap (A := K) (B := Fv K v)))
theorem isIntegral_of_algebraMap_mem_Ohat {a : L} (h : algebraMap L (FiniteAdeles₄ L) a ∈ IntegralFiniteAdeles₃ L) : IsIntegral ℤ a := by
  obtain ⟨x, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one L a fun v => by
    rw [← WeilDeligneTheory.F.val_alg]
    exact WeilDeligneTheory.F.nle.1 (mem_integralFiniteAdeles.1 h v)
  exact x.isIntegral_coe
theorem Ohat_subset_closure_inter_range : (IntegralFiniteAdeles₃ L : Set (FiniteAdeles₄ L)) ⊆ closure (IntegralFiniteAdeles₃ L ∩ range (algebraMap L (FiniteAdeles₄ L))) :=
  strongApproximation_finiteAdeles.open_subset_closure_inter isOpen_integralFiniteAdeles₄
def Lam (b : Fin n → L) : Set (FiniteAdeles₄ L) := FiniteFrameMap (K := K) b '' univ.pi fun _ => (IntegralFiniteAdeles₃ K : Set (FiniteAdeles₄ K))
theorem Lam_cpt (b : Fin n → L) : IsCompact (Lam (K := K) b) :=
  (isCompact_univ_pi fun _ => isCompact_integralFiniteAdeles₄).image (continuous_finiteFrameMap b)
theorem sum_repr (b : Basis (Fin n) K L) (a : L) : ∑ i, algebraMap K L (b.repr a i) * b i = a := by
  conv_rhs => rw [← b.sum_repr a]
  simp [Algebra.smul_def]
theorem N_Lam (b : Basis (Fin n) K L) {N : ℤ} (hN : ∀ (a : 𝓞 L) i, IsIntegral ℤ ((N : K) * b.repr (a : L) i)) {y : FiniteAdeles₄ L}
    (hy : y ∈ IntegralFiniteAdeles₃ L) : algebraMap L (FiniteAdeles₄ L) N * y ∈ Lam (K := K) b := by
  have hc : IsClosed (Lam (K := K) b) := (Lam_cpt _).isClosed
  have := map_mem_closure (f := fun y => algebraMap L (FiniteAdeles₄ L) N * y) (t := Lam (K := K) b) (continuous_const.mul continuous_id) (Ohat_subset_closure_inter_range hy) ?_
  · rwa [hc.closure_eq] at this
  rintro z ⟨hz, a, rfl⟩
  have ha := isIntegral_of_algebraMap_mem_Ohat hz
  refine ⟨fun i => algebraMap K (FiniteAdeles₄ K) ((N : K) * b.repr a i), fun i _ => algebraMap_mem_Ohat_of_isIntegral (hN ⟨a, ha⟩ i), ?_⟩
  rw [Rf_algebraMap]
  show _ = algebraMap L (FiniteAdeles₄ L) N * algebraMap L (FiniteAdeles₄ L) a
  rw [← map_mul]
  congr 1
  simp only [map_mul, map_intCast, mul_assoc, ← Finset.mul_sum, sum_repr]
theorem Rf_surjective (b : Basis (Fin n) K L) : Function.Surjective (FiniteFrameMap (K := K) b) := fun y => by
  obtain ⟨N, h0, hN⟩ := int_mult b
  obtain ⟨a, ha⟩ := strongApproximation_finiteAdeles.exists_mem_open (s := {z | y - z ∈ IntegralFiniteAdeles₃ L})
    (isOpen_integralFiniteAdeles₄.preimage (continuous_const.sub continuous_id)) ⟨y, by simp [zero_mem]⟩
  obtain ⟨x, hx, e⟩ := N_Lam b hN ha
  have hK : (N : K) ≠ 0 := by exact_mod_cast h0
  have hL : (N : L) ≠ 0 := by exact_mod_cast h0
  have i1 : algebraMap L (FiniteAdeles₄ L) (algebraMap K L (N : K)⁻¹) * algebraMap L (FiniteAdeles₄ L) (N : L) = 1 := by
    rw [← map_mul, map_inv₀, map_intCast, inv_mul_cancel₀ hL, map_one]
  refine ⟨algebraMap K (FiniteAdeles₄ K) (N : K)⁻¹ • x + fun i => algebraMap K (FiniteAdeles₄ K) (b.repr a i), ?_⟩
  rw [map_add, Rf_smul_eq_Fm_mul, Rf_algebraMap, sum_repr, e, Fm_algebraMap, ← mul_assoc]
  rw [i1, one_mul, sub_add_cancel]
def RfQ (b : Basis (Fin n) K L) : (Fin n → FiniteAdeles₄ K) ≃+ FiniteAdeles₄ L :=
  AddEquiv.ofBijective (FiniteFrameMap b) ⟨Rf_injective_of_dual (dual_r b), Rf_surjective b⟩
theorem finiteFrameEquiv_apply (b : Basis (Fin n) K L) (x) : RfQ b x = FiniteFrameMap b x := rfl
theorem continuous_finiteFrameEquiv_symm (b : Basis (Fin n) K L) : Continuous (RfQ b).symm := by
  refine continuous_of_continuousAt_zero (RfQ b).symm.toAddMonoidHom ?_
  obtain ⟨N, h0, hN⟩ := int_mult b
  let C : Set (Fin n → FiniteAdeles₄ K) := univ.pi fun _ => (IntegralFiniteAdeles₃ K : Set (FiniteAdeles₄ K))
  have : CompactSpace C := isCompact_iff_compactSpace.1 (isCompact_univ_pi fun _ => isCompact_integralFiniteAdeles₄)
  let f : C → FiniteAdeles₄ L := fun x => FiniteFrameMap b x.1
  have hf : IsClosedEmbedding f := Continuous.isClosedEmbedding ((continuous_finiteFrameMap b).comp continuous_subtype_val)
    fun x y e => Subtype.ext (Rf_injective_of_dual (dual_r b) e)
  have hL : (N : L) ≠ 0 := by exact_mod_cast h0
  have hW : range f ∈ 𝓝 (0 : FiniteAdeles₄ L) := by
    refine Filter.mem_of_superset ((isOpen_integralFiniteAdeles₄.preimage (continuous_const.mul continuous_id :
      Continuous fun y : FiniteAdeles₄ L => algebraMap L (FiniteAdeles₄ L) (N : L)⁻¹ * y)).mem_nhds (by simp [zero_mem])) fun y hy => ?_
    obtain ⟨x, hx, e⟩ := N_Lam b hN (show algebraMap L (FiniteAdeles₄ L) (N : L)⁻¹ * y ∈ IntegralFiniteAdeles₃ L from hy)
    refine ⟨⟨x, hx⟩, e.trans ?_⟩
    rw [← mul_assoc]
    have : algebraMap L (FiniteAdeles₄ L) (N : L) * algebraMap L (FiniteAdeles₄ L) (N : L)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hL, map_one]
    rw [this, one_mul]
  refine ContinuousOn.continuousAt ?_ hW
  rw [continuousOn_iff_continuous_domRestrict]
  let e := hf.isEmbedding.toHomeomorph
  have : (range f).domRestrict (RfQ b).symm.toAddMonoidHom = Subtype.val ∘ e.symm := funext fun y => by
    obtain ⟨x, rfl⟩ := e.surjective y
    simp only [Function.comp, Homeomorph.symm_apply_apply]
    exact (RfQ b).symm_apply_apply x.1
  rw [this]
  exact continuous_subtype_val.comp e.symm.continuous
def AdelicFrameEquiv (b : Basis (Fin n) K L) : AdelicRowVector K (Fin n) ≃ₜ+ AdeleRingProduct L where
  toFun := Rb b
  invFun y i := ((InfiniteFrameEquiv b).symm y.1 i, (RfQ b).symm y.2 i)
  left_inv x := adelicFrameMap_injective (dual_r b) (by
    rw [Rb_eq_Ri_Rf, Rb_eq_Ri_Rf]
    exact Prod.ext (by
      show InfiniteFrameMap b ((InfiniteFrameEquiv b).symm (InfiniteFrameMap b (RankinSelbergTheory.inf x), _).1) = _
      exact (InfiniteFrameEquiv b).apply_symm_apply _) ((RfQ b).apply_symm_apply _))
  right_inv y := by
    rw [Rb_eq_Ri_Rf]
    exact Prod.ext ((InfiniteFrameEquiv b).apply_symm_apply _) ((RfQ b).apply_symm_apply _)
  map_add' := map_add _
  continuous_toFun := continuous_adelicFrameMap b
  continuous_invFun := continuous_pi fun i => ((continuous_apply i).comp ((InfiniteFrameEquiv b).symm.continuous.comp continuous_fst)).prodMk
    ((continuous_apply i).comp ((continuous_finiteFrameEquiv_symm b).comp continuous_snd))
theorem adelicFrameEquiv_apply (b : Basis (Fin n) K L) (x) : AdelicFrameEquiv b x = Rb b x := rfl
end CyclicBaseChange.E.TorusFrameConstruction
end
end
section
open NumberField Module Filter Topology Matrix Set MeasureTheory
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.TorusFrameConstruction
open AutomorphicRepresentationsGL CMBaseChange
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector rv μV μR μF AdelicVectorFundamentalDomain AdeleFundamentalDomain existsUnique_add_mem_DV existsUnique_add_mem_DA measurableSet_DV measure_DV_eq_one)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n : ℕ}
@[reducible] def la : AddAction L (AdeleRingProduct L) where
  vadd q x := φK L q + x
  zero_vadd x := by show φK L 0 + x = x; rw [map_zero, zero_add]
  add_vadd a b x := by show φK L (a + b) + x = φK L a + (φK L b + x); rw [map_add, add_assoc]
attribute [local instance] la
local instance : MeasurableConstVAdd L (AdeleRingProduct L) := ⟨fun ξ => measurable_const_add (φK L ξ)⟩
local instance (μ : Measure (AdeleRingProduct L)) [μ.IsAddLeftInvariant] : VAddInvariantMeasure L (AdeleRingProduct L) μ :=
  ⟨fun ξ s _ => measure_preimage_add μ (φK L ξ) s⟩
variable (L) in
abbrev νA : Measure (AdeleRingProduct L) := (μR L).prod (μF L)
theorem fdA (μ : Measure (AdeleRingProduct L)) : IsAddFundamentalDomain L (AdeleFundamentalDomain L) μ :=
  .mk' (((ZSpan.fundamentalDomain_measurableSet _).prod isOpen_integralFiniteAdeles₄.measurableSet).nullMeasurableSet) fun x => existsUnique_add_mem_DA x
theorem fdE (b : Basis (Fin n) K L) (μ : Measure (AdeleRingProduct L)) : IsAddFundamentalDomain L ((AdelicFrameEquiv b).symm ⁻¹' AdelicVectorFundamentalDomain K (Fin n)) μ := by
  have hm : Measurable (AdelicFrameEquiv b).symm := (AdelicFrameEquiv b).symm.continuous.measurable
  refine .mk' ((hm measurableSet_DV).nullMeasurableSet) fun x => ?_
  have key : ∀ q : L, (AdelicFrameEquiv b).symm (φK L q + x) = rv (b.equivFun q) + (AdelicFrameEquiv b).symm x := fun q => by
    rw [map_add]
    congr 1
    refine (AdelicFrameEquiv b).symm_apply_eq.2 ?_
    rw [adelicFrameEquiv_apply]
    refine Eq.symm ((Rb_rational_eq_sum (K := K) (⇑b) (b.equivFun q)).trans ?_)
    congr 1
    simpa using sum_repr b q
  obtain ⟨ξ, h1, h2⟩ := existsUnique_add_mem_DV ((AdelicFrameEquiv b).symm x)
  refine ⟨b.equivFun.symm ξ, ?_, fun q hq => ?_⟩
  · show (AdelicFrameEquiv b).symm (φK L (b.equivFun.symm ξ) + x) ∈ AdelicVectorFundamentalDomain K (Fin n)
    rw [key, LinearEquiv.apply_symm_apply]; exact h1
  · have : rv (b.equivFun q) + (AdelicFrameEquiv b).symm x ∈ AdelicVectorFundamentalDomain K (Fin n) := by rw [← key]; exact hq
    rw [← h2 _ this, LinearEquiv.symm_apply_apply]
theorem measure_adelicFundamentalDomain : νA L (AdeleFundamentalDomain L) = 1 := by
  rw [AdeleFundamentalDomain, Measure.prod_prod, RankinSelbergTheory.μF_one, RankinSelbergTheory.μR_one]; simp
theorem measurePreserving_adelicFrameEquiv (b : Basis (Fin n) K L) : MeasurePreserving (AdelicFrameEquiv b) (μV K (Fin n)) (νA L) := by
  have hm : Measurable (AdelicFrameEquiv b) := (AdelicFrameEquiv b).continuous.measurable
  refine ⟨hm, ?_⟩
  have : ((μV K (Fin n)).map (AdelicFrameEquiv b)).IsAddHaarMeasure :=
    (AdelicFrameEquiv b).toAddEquiv.isAddHaarMeasure_map _ (AdelicFrameEquiv b).continuous (AdelicFrameEquiv b).symm.continuous
  have e := Measure.isAddLeftInvariant_eq_smul ((μV K (Fin n)).map (AdelicFrameEquiv b)) (νA L)
  set c := Measure.addHaarScalarFactor ((μV K (Fin n)).map (AdelicFrameEquiv b)) (νA L)
  have hS : MeasurableSet ((AdelicFrameEquiv b).symm ⁻¹' AdelicVectorFundamentalDomain K (Fin n)) := (AdelicFrameEquiv b).symm.continuous.measurable measurableSet_DV
  have e1 : (μV K (Fin n)).map (AdelicFrameEquiv b) ((AdelicFrameEquiv b).symm ⁻¹' AdelicVectorFundamentalDomain K (Fin n)) = 1 := by
    rw [Measure.map_apply hm hS, ← measure_DV_eq_one (K := K) (ι := Fin n)]
    congr 1
    ext x; simp
  have e2 : νA L ((AdelicFrameEquiv b).symm ⁻¹' AdelicVectorFundamentalDomain K (Fin n)) = 1 := ((fdE b _).measure_eq (fdA _)).trans measure_adelicFundamentalDomain
  rw [e, Measure.smul_apply, e2] at e1
  have : c = 1 := by
    have : (c : ENNReal) = 1 := by simpa using e1
    exact_mod_cast this
  rw [e, this, one_smul]
theorem mp_two (b c : Basis (Fin n) K L) : MeasurePreserving (fun p : AdelicRowVector K (Fin n ⊕ Fin n) => (![AdelicFrameEquiv b (p ∘ .inl), AdelicFrameEquiv c (p ∘ .inr)] : AdelicRowVector L (Fin 2)))
    (μV K _) (μV L _) := by
  have m1 := measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => νA K)
  have m2 := (measurePreserving_adelicFrameEquiv b).prod (measurePreserving_adelicFrameEquiv c)
  have m3 := (measurePreserving_finTwoArrow (νA L)).symm
  have := (m3.comp m2).comp m1
  change MeasurePreserving _ (Measure.pi fun _ => νA K) (Measure.pi fun _ => νA L)
  convert this using 1
  funext p
  funext i
  fin_cases i <;> rfl
end CyclicBaseChange.E.TorusFrameConstruction
end
end
section
open NumberField Module Filter Topology Matrix Set
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.TorusFrameConstruction
open AutomorphicRepresentationsGL CMBaseChange
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK standardAdeleCharacter_nondegenerate)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector rv)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n : ℕ}
variable (b : Basis (Fin n) K L)
theorem adelicFrameEquiv_smul (c : AdeleRingProduct K) (x : AdelicRowVector K (Fin n)) : AdelicFrameEquiv b (c • x) = iA K L c * AdelicFrameEquiv b x := Rb_smul_eq_iA_mul _ c x
theorem adelicFrameEquiv_rational (ξ : Fin n → K) : AdelicFrameEquiv b (rv ξ) = φK L (∑ i, algebraMap K L (ξ i) * b i) := Rb_rational_eq_sum _ ξ
theorem adelicFrameEquiv_single (i : Fin n) : AdelicFrameEquiv b (Pi.single i 1) = φK L (b i) := by
  rw [adelicFrameEquiv_apply, Rb_apply_eq_sum, Finset.sum_eq_single i (fun j _ e => by simp [e]) (by simp)]
  simp
theorem symm_smul (c : AdeleRingProduct K) (y : AdeleRingProduct L) : (AdelicFrameEquiv b).symm (iA K L c * y) = c • (AdelicFrameEquiv b).symm y := by
  rw [(AdelicFrameEquiv b).symm_apply_eq, adelicFrameEquiv_smul, (AdelicFrameEquiv b).apply_symm_apply]
def FrameMulMatrix (u : AdeleRingProduct L) : Matrix (Fin n) (Fin n) (AdeleRingProduct K) := of fun i => (AdelicFrameEquiv b).symm (φK L (b i) * u)
theorem adelicFrameEquiv_vecMul_frameMulMatrix (x : AdelicRowVector K (Fin n)) (u : AdeleRingProduct L) : AdelicFrameEquiv b (x ᵥ* FrameMulMatrix b u) = AdelicFrameEquiv b x * u := by
  rw [vecMul_eq_sum, map_sum]
  have e : ∀ i, AdelicFrameEquiv b (x i • (fun j => FrameMulMatrix b u i j)) = iA K L (x i) * (φK L (b i) * u) := fun i => by
    rw [adelicFrameEquiv_smul]; congr 1; exact (AdelicFrameEquiv b).apply_symm_apply _
  refine (Finset.sum_congr rfl fun i _ => e i).trans ?_
  rw [adelicFrameEquiv_apply, Rb_apply_eq_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc]
def FrameMulMatrixRingHom : AdeleRingProduct L →+* Matrix (Fin n) (Fin n) (AdeleRingProduct K) where
  toFun := FrameMulMatrix b
  map_one' := Matrix.ext fun i j => by
    have : (AdelicFrameEquiv b).symm (φK L (b i) * 1) = Pi.single i 1 := by
      rw [(AdelicFrameEquiv b).symm_apply_eq, mul_one, adelicFrameEquiv_single]
    show (AdelicFrameEquiv b).symm (φK L (b i) * 1) j = _
    rw [this, one_eq_pi_single]
  map_mul' u u' := Matrix.ext fun i j => by
    have : (AdelicFrameEquiv b).symm (φK L (b i) * (u * u')) = FrameMulMatrix b u i ᵥ* FrameMulMatrix b u' := by
      rw [(AdelicFrameEquiv b).symm_apply_eq, adelicFrameEquiv_vecMul_frameMulMatrix]
      show _ = AdelicFrameEquiv b ((AdelicFrameEquiv b).symm _) * u'
      rw [(AdelicFrameEquiv b).apply_symm_apply, mul_assoc]
    show (AdelicFrameEquiv b).symm (φK L (b i) * (u * u')) j = _
    rw [this, mul_apply_eq_vecMul]
  map_zero' := Matrix.ext fun i j => by
    show (AdelicFrameEquiv b).symm (φK L (b i) * 0) j = 0
    simp
  map_add' u u' := Matrix.ext fun i j => by
    show (AdelicFrameEquiv b).symm (φK L (b i) * (u + u')) j = _
    rw [mul_add, map_add]; rfl
theorem Mt_apply_eq_Mr (u : AdeleRingProduct L) : FrameMulMatrixRingHom b u = FrameMulMatrix b u := rfl
theorem adelicFrameEquiv_vecMul_frameMulMatrixRingHom (x : AdelicRowVector K (Fin n)) (u : AdeleRingProduct L) : AdelicFrameEquiv b (x ᵥ* FrameMulMatrixRingHom b u) = AdelicFrameEquiv b x * u := adelicFrameEquiv_vecMul_frameMulMatrix b x u
theorem Mt_iA_mul (c : AdeleRingProduct K) (u : AdeleRingProduct L) : FrameMulMatrixRingHom b (iA K L c * u) = c • FrameMulMatrixRingHom b u := Matrix.ext fun i j => by
  show (AdelicFrameEquiv b).symm (φK L (b i) * (iA K L c * u)) j = c * (AdelicFrameEquiv b).symm (φK L (b i) * u) j
  rw [mul_left_comm, symm_smul]; rfl
theorem commute_Mt (u u' : AdeleRingProduct L) : Commute (FrameMulMatrixRingHom b u) (FrameMulMatrixRingHom b u') := by
  show _ * _ = _ * _
  rw [← map_mul, ← map_mul, mul_comm]
def RowMultiplicationMatrix : L →* Matrix (Fin n) (Fin n) K where
  toFun a := (Algebra.leftMulMatrix b a)ᵀ
  map_one' := by simp
  map_mul' x y := by rw [mul_comm x y, map_mul, transpose_mul]
theorem Lm_ap (a : L) (i j) : RowMultiplicationMatrix b a i j = b.repr (a * b i) j := by
  show Algebra.leftMulMatrix b a j i = _
  rw [Algebra.leftMulMatrix_eq_repr_mul]
theorem Lm_row (a : L) (i) : ∑ j, algebraMap K L (RowMultiplicationMatrix b a i j) * b j = a * b i := by
  simp only [Lm_ap]
  exact sum_repr b _
theorem Lm_inj : Function.Injective (RowMultiplicationMatrix b) := fun x y e =>
  Algebra.leftMulMatrix_injective b (transpose_injective e)
theorem Lm_det (a : L) : (RowMultiplicationMatrix b a).det = Algebra.norm K a := by
  rw [Algebra.norm_eq_matrix_det b]
  exact det_transpose _
theorem Mt_rational_eq_map_Lm (a : L) : FrameMulMatrixRingHom b (φK L a) = (RowMultiplicationMatrix b a).map (φK K) := Matrix.ext fun i j => by
  have : (AdelicFrameEquiv b).symm (φK L (b i) * φK L a) = rv (RowMultiplicationMatrix b a i) := by
    rw [(AdelicFrameEquiv b).symm_apply_eq, adelicFrameEquiv_rational, ← map_mul, Lm_row, mul_comm]
  show (AdelicFrameEquiv b).symm (φK L (b i) * φK L a) j = _
  rw [this]; rfl
theorem Mt_algebraMap_eq_smul_one (c : K) : FrameMulMatrixRingHom b (φK L (algebraMap K L c)) = φK K c • 1 := by
  rw [← adeleMap_algebraMap₄, ← mul_one (iA K L _), Mt_iA_mul, map_one]
theorem comm_all {g : Matrix (Fin n) (Fin n) (AdeleRingProduct K)} {θ : L} (hθ : Algebra.adjoin K {θ} = ⊤)
    (hg : Commute g (FrameMulMatrixRingHom b (φK L θ))) (a : AdeleRingProduct L) : Commute g (FrameMulMatrixRingHom b a) := by
  have h1 : ∀ a : L, Commute g (FrameMulMatrixRingHom b (φK L a)) := fun a => by
    have : a ∈ Algebra.adjoin K {θ} := by rw [hθ]; trivial
    induction this using Algebra.adjoin_induction with
    | mem x hx => rw [mem_singleton_iff.1 hx]; exact hg
    | algebraMap r => rw [Mt_algebraMap_eq_smul_one]; exact (Commute.one_right g).smul_right _
    | add x y _ _ hx hy => rw [map_add, map_add]; exact hx.add_right hy
    | mul x y _ _ hx hy => rw [map_mul, map_mul]; exact hx.mul_right hy
  obtain ⟨x, rfl⟩ := (AdelicFrameEquiv b).surjective a
  rw [adelicFrameEquiv_apply, Rb_apply_eq_sum, map_sum]
  refine Commute.sum_right _ _ _ fun i _ => ?_
  rw [Mt_iA_mul]
  exact (h1 _).smul_right _
theorem comm_eq {g : Matrix (Fin n) (Fin n) (AdeleRingProduct K)} {θ : L} (hθ : Algebra.adjoin K {θ} = ⊤)
    (hg : Commute g (FrameMulMatrixRingHom b (φK L θ))) : g = FrameMulMatrixRingHom b (AdelicFrameEquiv b ((AdelicFrameEquiv b).symm 1 ᵥ* g)) := by
  set e := (AdelicFrameEquiv b).symm 1
  set u := AdelicFrameEquiv b (e ᵥ* g)
  have key : ∀ x : AdelicRowVector K (Fin n), x ᵥ* g = x ᵥ* FrameMulMatrixRingHom b u := fun x => by
    have hx : x = e ᵥ* FrameMulMatrixRingHom b (AdelicFrameEquiv b x) := (AdelicFrameEquiv b).injective (by
      rw [adelicFrameEquiv_vecMul_frameMulMatrixRingHom, show AdelicFrameEquiv b e = 1 from (AdelicFrameEquiv b).apply_symm_apply 1, one_mul])
    have h2 := (comm_all b hθ hg (AdelicFrameEquiv b x)).eq
    refine (AdelicFrameEquiv b).injective ?_
    rw [adelicFrameEquiv_vecMul_frameMulMatrixRingHom]
    conv_lhs => rw [hx, vecMul_vecMul, ← h2, ← vecMul_vecMul, adelicFrameEquiv_vecMul_frameMulMatrixRingHom]
    exact mul_comm _ _
  refine Matrix.ext fun i j => ?_
  have := congrFun (key (Pi.single i 1)) j
  simpa using this
theorem adelicFrameEquiv_dualBasis_mulVec (u : AdeleRingProduct L) (y : AdelicRowVector K (Fin n)) : AdelicFrameEquiv (dualB b) (FrameMulMatrixRingHom b u *ᵥ y) = AdelicFrameEquiv (dualB b) y * u := by
  rw [← sub_eq_zero]
  refine standardAdeleCharacter_nondegenerate _ fun z => ?_
  obtain ⟨x, rfl⟩ := (AdelicFrameEquiv b).surjective z
  have e1 := pair (dual_r b) x (FrameMulMatrixRingHom b u *ᵥ y)
  have e2 := pair (dual_r b) (x ᵥ* FrameMulMatrixRingHom b u) y
  rw [dotProduct_mulVec] at e1
  have e3 : AdelicFrameEquiv b x * (AdelicFrameEquiv (dualB b) (FrameMulMatrixRingHom b u *ᵥ y) - AdelicFrameEquiv (dualB b) y * u) =
      Rb b x * Rb (dualB b) (FrameMulMatrixRingHom b u *ᵥ y) + -(Rb b (x ᵥ* FrameMulMatrixRingHom b u) * Rb (dualB b) y) := by
    show _ = AdelicFrameEquiv b x * AdelicFrameEquiv (dualB b) (FrameMulMatrixRingHom b u *ᵥ y) + -(AdelicFrameEquiv b (x ᵥ* FrameMulMatrixRingHom b u) * AdelicFrameEquiv (dualB b) y)
    rw [adelicFrameEquiv_vecMul_frameMulMatrixRingHom]; ring
  rw [e3, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, ← e1, ← e2]
  exact mul_inv_cancel₀ (by
    intro h
    have := LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_nrm (F := K) ((x ᵥ* FrameMulMatrixRingHom b u) ⬝ᵥ y)
    rw [h] at this
    simp at this)
end CyclicBaseChange.E.TorusFrameConstruction
end
end
section
open NumberField Module Filter Topology Matrix Set
open scoped ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.TorusFrameConstruction
open AutomorphicRepresentationsGL CMBaseChange BaseChangeAndInduction.QuadraticCharacterInduction
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector inf fin)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n : ℕ}
theorem ev_Fm_upd_of_not_mem_plOv {v : Pl K} {w : Pl L} (h : w ∉ placesOver₃ L v) (x) : ev w (FiniteAdeleMap K L (upd v 0 x)) = 0 := by
  have n : w.under (𝓞 K) ≠ v := fun e => h (mem_placesOver_iff₃.2 (congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal e))
  rw [ev_finiteAdeleMap, ev_update_ne n, map_zero, map_zero]
theorem Fm_mem_Ohat {x : FiniteAdeles₄ K} (h : x ∈ IntegralFiniteAdeles₃ K) : FiniteAdeleMap K L x ∈ IntegralFiniteAdeles₃ L :=
  mem_integralFiniteAdeles.2 fun w => by rw [ev_finiteAdeleMap]; exact norm_iL_le_one w (mem_integralFiniteAdeles.1 h _)
theorem update_zero_mem_integralAdeles (v : Pl K) {x : Fv K v} (h : ‖x‖ ≤ 1) : upd v 0 x ∈ IntegralFiniteAdeles₃ K := mem_integralFiniteAdeles.2 fun u => by
  by_cases e : u = v
  · subst e; rwa [ev_update_self]
  · rw [ev_update_ne e, map_zero, norm_zero]; exact zero_le_one
theorem lcm_le {v : Pl K} (w : placesOver₃ L v) {x : Fv K v} (h : ‖x‖ ≤ 1) : ‖lcm w x‖ ≤ 1 := by
  have := mem_integralFiniteAdeles.1 (Fm_mem_Ohat (L := L) (update_zero_mem_integralAdeles v h)) w.1
  rwa [ev_Fm_eq_lcm_ev v w, ev_update_self] at this
theorem eval_finiteAdeleMap_idempotent {v : Pl K} (w : placesOver₃ L v) : ev w.1 (FiniteAdeleMap K L (upd v 0 1)) = 1 := by
  rw [ev_Fm_eq_lcm_ev v w, ev_update_self, map_one]
theorem eval_finiteFrameMap (b : Fin n → L) {v : Pl K} (w : placesOver₃ L v) (x : Fin n → FiniteAdeles₄ K) :
    ev w.1 (FiniteFrameMap b x) = ∑ i, lcm w (ev v (x i)) * toV w.1 (b i) := by
  rw [finiteFrameMap_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, ev_Fm_eq_lcm_ev v w, ev_alg]
theorem Rf_upd_smul_eq_zero (b : Fin n → L) (v : Pl K) (x : Fin n → FiniteAdeles₄ K) (hz : ∀ w ∈ placesOver₃ L v, ev w (FiniteFrameMap b x) = 0) :
    FiniteFrameMap b (upd v 0 1 • x) = 0 := by
  rw [Rf_smul_eq_Fm_mul]
  refine ext_ev fun w => ?_
  by_cases h : w ∈ placesOver₃ L v
  · rw [map_mul, hz w h, mul_zero, map_zero]
  · rw [map_mul, ev_Fm_upd_of_not_mem_plOv h, zero_mul, map_zero]
theorem eval_eq_iff_eval_finiteFrameMap_eq (b : Basis (Fin n) K L) (v : Pl K) (x y : Fin n → FiniteAdeles₄ K) :
    (∀ i, ev v (x i) = ev v (y i)) ↔ ∀ w ∈ placesOver₃ L v, ev w (FiniteFrameMap b x) = ev w (FiniteFrameMap b y) := by
  refine ⟨fun h w hw => ?_, fun h i => ?_⟩
  · rw [eval_finiteFrameMap b ⟨w, hw⟩, eval_finiteFrameMap b ⟨w, hw⟩]
    simp only [h]
  · have hz : ∀ w ∈ placesOver₃ L v, ev w (FiniteFrameMap b (x - y)) = 0 := fun w hw => by rw [map_sub, map_sub, h w hw, sub_self]
    have := congrFun ((injective_iff_map_eq_zero _).1 (Rf_injective_of_dual (dual_r b)) _ (Rf_upd_smul_eq_zero b v _ hz)) i
    have e := congrArg (ev v) this
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, map_mul, ev_update_self, one_mul, map_sub, Pi.zero_apply, map_zero] at e
    exact sub_eq_zero.1 e
theorem below_ev (y : FiniteAdeles₄ L) : ∀ᶠ v : Pl K in cofinite, ∀ w ∈ placesOver₃ L v, ‖ev w y‖ ≤ 1 := by
  refine eventually_cofinite.2 ((Set.Finite.image (fun w : Pl L => w.under (𝓞 K)) (eventually_cofinite.1 (ev_int y))).subset fun v hv => ?_)
  simp only [mem_ofPred_eq, not_forall] at hv
  obtain ⟨w, hw, e⟩ := hv
  exact ⟨w, e, under_of hw⟩
theorem exists_nat_isIntegral_mul_repr (b : Basis (Fin n) K L) : ∃ M : ℕ, 0 < M ∧ ∀ (a : 𝓞 L) i, IsIntegral ℤ (((M : ℤ) : K) * b.repr (a : L) i) := by
  obtain ⟨N, h0, h⟩ := int_mult b
  refine ⟨N.natAbs, Int.natAbs_pos.2 h0, fun a i => ?_⟩
  rcases Int.natAbs_eq N with e | e
  · rw [← e]; exact h a i
  · have := (h a i).neg
    rw [e] at this
    simpa using this
theorem Lam_nat (b : Basis (Fin n) K L) {M : ℕ} (h : ∀ (a : 𝓞 L) i, IsIntegral ℤ (((M : ℤ) : K) * b.repr (a : L) i)) {y : FiniteAdeles₄ L}
    (hy : y ∈ IntegralFiniteAdeles₃ L) : ∃ x, (∀ i, x i ∈ IntegralFiniteAdeles₃ K) ∧ FiniteFrameMap b x = (M : FiniteAdeles₄ L) * y := by
  obtain ⟨x, hx, e⟩ := N_Lam b h hy
  exact ⟨x, fun i => hx i trivial, e.trans (by simp)⟩
theorem eventually_integral_iff_finiteFrameMap_integral (b : Basis (Fin n) K L) : ∀ᶠ v : Pl K in cofinite, ∀ x : Fin n → FiniteAdeles₄ K,
    (∀ i, ‖ev v (x i)‖ ≤ 1) ↔ ∀ w ∈ placesOver₃ L v, ‖ev w (FiniteFrameMap b x)‖ ≤ 1 := by
  obtain ⟨M, hM, h⟩ := exists_nat_isIntegral_mul_repr b
  have hMK : (M : K) ≠ 0 := by exact_mod_cast hM.ne'
  have c1 : ∀ᶠ v : Pl K in cofinite, ‖ev v (algebraMap K (FiniteAdeles₄ K) (M : K)⁻¹)‖ ≤ 1 := ev_int _
  have c2 : ∀ᶠ v : Pl K in cofinite, ∀ i, ∀ w ∈ placesOver₃ L v, ‖ev w (algebraMap L (FiniteAdeles₄ L) (b i))‖ ≤ 1 :=
    eventually_all.2 fun i => below_ev _
  filter_upwards [c1, c2] with v h1 h2 x
  refine ⟨fun hx w hw => ?_, fun hx i => ?_⟩
  · rw [eval_finiteFrameMap b ⟨w, hw⟩, WeilDeligneTheory.F.nle]
    refine Valuation.map_sum_le _ fun i _ => ?_
    rw [map_mul]
    refine mul_le_one' (WeilDeligneTheory.F.nle.1 (lcm_le ⟨w, hw⟩ (hx i))) (WeilDeligneTheory.F.nle.1 ?_)
    have := h2 i w hw
    rwa [ev_alg] at this
  · have hy : FiniteAdeleMap K L (upd v 0 1) * FiniteFrameMap b x ∈ IntegralFiniteAdeles₃ L := mem_integralFiniteAdeles.2 fun w => by
      by_cases hw : w ∈ placesOver₃ L v
      · rw [map_mul, eval_finiteAdeleMap_idempotent ⟨w, hw⟩, one_mul]; exact hx w hw
      · rw [map_mul, ev_Fm_upd_of_not_mem_plOv hw, zero_mul, norm_zero]; exact zero_le_one
    obtain ⟨x', hx', e⟩ := Lam_nat b h hy
    have e2 : FiniteFrameMap b x' = FiniteFrameMap b ((M : FiniteAdeles₄ K) • upd v 0 1 • x) := by
      rw [e, Rf_smul_eq_Fm_mul, Rf_smul_eq_Fm_mul, map_natCast]
    have e3 := congrFun (Rf_injective_of_dual (dual_r b) e2) i
    have e4 := congrArg (ev v) e3
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, ev_update_self, one_mul, map_natCast] at e4
    have e5 : ev v (x i) = ev v (algebraMap K (FiniteAdeles₄ K) (M : K)⁻¹) * ev v (x' i) := by
      have e6 : algebraMap K (FiniteAdeles₄ K) (M : K)⁻¹ * (M : FiniteAdeles₄ K) = 1 := by
        rw [← map_natCast (algebraMap K (FiniteAdeles₄ K)) M, ← map_mul, inv_mul_cancel₀ hMK, map_one]
      rw [e4, ← map_natCast (ev v) M, ← map_mul, ← map_mul, ← mul_assoc, e6, one_mul]
    rw [e5, norm_mul]
    exact mul_le_one₀ h1 (norm_nonneg _) (mem_integralFiniteAdeles.1 (hx' i) v)
end CyclicBaseChange.E.TorusFrameConstruction
end
end
section
open NumberField Module Filter Topology Matrix Set
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.TorusFrameConstruction
open AutomorphicRepresentationsGL CMBaseChange
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector inf fin)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n : ℕ}
theorem den (b : Fin n → L) : ∃ D : ℕ, 0 < D ∧ ∀ c : Fin n → FiniteAdeles₄ K, (∀ i, c i ∈ IntegralFiniteAdeles₃ K) → (D : FiniteAdeles₄ L) * FiniteFrameMap b c ∈ IntegralFiniteAdeles₃ L := by
  classical
  obtain ⟨y, hy, h⟩ := exists_integral_multiples ℤ ℚ (L := L) (Finset.univ.image b)
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy, fun c hc => ?_⟩
  have hi : ∀ i, IsIntegral ℤ ((y.natAbs : L) * b i) := fun i => by
    have t := h _ (Finset.mem_image_of_mem b (Finset.mem_univ i))
    rw [zsmul_eq_mul] at t
    rcases Int.natAbs_eq y with e | e
    · rw [e] at t; simpa using t
    · have := t.neg
      rw [e] at this
      simpa using this
  rw [finiteFrameMap_apply, Finset.mul_sum]
  refine sum_mem fun i _ => ?_
  rw [mul_left_comm, ← map_natCast (algebraMap L (FiniteAdeles₄ L)) y.natAbs, ← map_mul]
  exact mul_mem (Fm_mem_Ohat (hc i)) (algebraMap_mem_Ohat_of_isIntegral (hi i))
theorem den' (b : Basis (Fin n) K L) : ∃ D : ℕ, 0 < D ∧ ∀ c : FiniteAdeles₄ L, c ∈ IntegralFiniteAdeles₃ L → ∀ i, (D : FiniteAdeles₄ K) * (RfQ b).symm c i ∈ IntegralFiniteAdeles₃ K := by
  obtain ⟨M, hM, h⟩ := exists_nat_isIntegral_mul_repr b
  refine ⟨M, hM, fun c hc i => ?_⟩
  obtain ⟨x, hx, e⟩ := Lam_nat b h hc
  have : (RfQ b).symm ((M : FiniteAdeles₄ L) * c) = x := by rw [AddEquiv.symm_apply_eq, finiteFrameEquiv_apply, e]
  have e2 : (M : FiniteAdeles₄ L) * c = M • c := by rw [nsmul_eq_mul]
  rw [e2, map_nsmul] at this
  have := congrFun this i
  rw [Pi.smul_apply, nsmul_eq_mul] at this
  rw [this]; exact hx i
variable (b c : Basis (Fin n) K L)
def E2 : (Fin n ⊕ Fin n → FiniteAdeles₄ K) ≃+ (Fin 2 → FiniteAdeles₄ L) where
  toFun y := ![FiniteFrameMap b (y ∘ .inl), FiniteFrameMap c (y ∘ .inr)]
  invFun q := Sum.elim ((RfQ b).symm (q 0)) ((RfQ c).symm (q 1))
  left_inv y := funext fun i => by
    rcases i with i | i
    · exact congrFun ((RfQ b).symm_apply_apply (y ∘ .inl)) i
    · exact congrFun ((RfQ c).symm_apply_apply (y ∘ .inr)) i
  right_inv q := funext fun i => by
    fin_cases i
    · show FiniteFrameMap b ((RfQ b).symm (q 0)) = _
      exact (RfQ b).apply_symm_apply _
    · show FiniteFrameMap c ((RfQ c).symm (q 1)) = _
      exact (RfQ c).apply_symm_apply _
  map_add' x y := funext fun i => by
    fin_cases i
    · exact map_add (FiniteFrameMap b) (x ∘ .inl) (y ∘ .inl)
    · exact map_add (FiniteFrameMap c) (x ∘ .inr) (y ∘ .inr)
def A2 : ArchimedeanRowVector K (Fin n ⊕ Fin n) ≃L[ℝ] ArchimedeanRowVector L (Fin 2) := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun y => ![InfiniteFrameEquiv b (y ∘ .inl), InfiniteFrameEquiv c (y ∘ .inr)]
    invFun := fun q => Sum.elim ((InfiniteFrameEquiv b).symm (q 0)) ((InfiniteFrameEquiv c).symm (q 1))
    left_inv := fun y => funext fun i => by
      rcases i with i | i
      · exact congrFun ((InfiniteFrameEquiv b).symm_apply_apply (y ∘ .inl)) i
      · exact congrFun ((InfiniteFrameEquiv c).symm_apply_apply (y ∘ .inr)) i
    right_inv := fun q => funext fun i => by
      fin_cases i
      · exact (InfiniteFrameEquiv b).apply_symm_apply _
      · exact (InfiniteFrameEquiv c).apply_symm_apply _
    map_add' := fun x y => funext fun i => by
      fin_cases i
      · exact map_add (InfiniteFrameEquiv b) (x ∘ .inl) (y ∘ .inl)
      · exact map_add (InfiniteFrameEquiv c) (x ∘ .inr) (y ∘ .inr)
    map_smul' := fun r x => funext fun i => by
      fin_cases i
      · exact map_smul (InfiniteFrameEquiv b) r (x ∘ .inl)
      · exact map_smul (InfiniteFrameEquiv c) r (x ∘ .inr) }
theorem pair_eq (p : AdelicRowVector K (Fin n ⊕ Fin n)) :
    (![AdelicFrameEquiv b (p ∘ .inl), AdelicFrameEquiv c (p ∘ .inr)] : AdelicRowVector L (Fin 2)) = CyclicBaseChange.E.jn (A2 b c (inf p)) (E2 b c (fin p)) := funext fun i => by
  fin_cases i
  · exact Rb_eq_Ri_Rf b (p ∘ .inl)
  · exact Rb_eq_Ri_Rf c (p ∘ .inr)
theorem schwartz_iff_comp_RE (Φ : AdelicRowVector L (Fin 2) → ℂ) : CyclicBaseChange.E.IsAdelicSchwartzBruhat Φ ↔ CyclicBaseChange.E.IsAdelicSchwartzBruhat fun p : AdelicRowVector K (Fin n ⊕ Fin n) => Φ ![AdelicFrameEquiv b (p ∘ .inl), AdelicFrameEquiv c (p ∘ .inr)] := by
  obtain ⟨D₁, p₁, h₁⟩ := den (K := K) b
  obtain ⟨D₂, p₂, h₂⟩ := den (K := K) c
  obtain ⟨D₃, p₃, h₃⟩ := den' b
  obtain ⟨D₄, p₄, h₄⟩ := den' c
  have i1 : ∀ x : Fin n ⊕ Fin n → FiniteAdeles₄ K, (∀ i, x i ∈ IntegralFiniteAdeles₃ K) → ∀ j, ((D₁ * D₂ : ℕ) : FiniteAdeles₄ L) * E2 b c x j ∈ IntegralFiniteAdeles₃ L := fun x hx j => by
    fin_cases j
    · have := h₁ (x ∘ .inl) fun i => hx _
      show ((D₁ * D₂ : ℕ) : FiniteAdeles₄ L) * FiniteFrameMap b (x ∘ .inl) ∈ IntegralFiniteAdeles₃ L
      rw [Nat.cast_mul, mul_comm (D₁ : FiniteAdeles₄ L), mul_assoc]
      exact mul_mem (natCast_mem _ _) this
    · have := h₂ (x ∘ .inr) fun i => hx _
      show ((D₁ * D₂ : ℕ) : FiniteAdeles₄ L) * FiniteFrameMap c (x ∘ .inr) ∈ IntegralFiniteAdeles₃ L
      rw [Nat.cast_mul, mul_assoc]
      exact mul_mem (natCast_mem _ _) this
  have i2 : ∀ x : Fin 2 → FiniteAdeles₄ L, (∀ i, x i ∈ IntegralFiniteAdeles₃ L) → ∀ j, ((D₃ * D₄ : ℕ) : FiniteAdeles₄ K) * (E2 b c).symm x j ∈ IntegralFiniteAdeles₃ K := fun x hx j => by
    rcases j with j | j
    · have := h₃ (x 0) (hx 0) j
      show ((D₃ * D₄ : ℕ) : FiniteAdeles₄ K) * (RfQ b).symm (x 0) j ∈ IntegralFiniteAdeles₃ K
      rw [Nat.cast_mul, mul_comm (D₃ : FiniteAdeles₄ K), mul_assoc]
      exact mul_mem (natCast_mem _ _) this
    · have := h₄ (x 1) (hx 1) j
      show ((D₃ * D₄ : ℕ) : FiniteAdeles₄ K) * (RfQ c).symm (x 1) j ∈ IntegralFiniteAdeles₃ K
      rw [Nat.cast_mul, mul_assoc]
      exact mul_mem (natCast_mem _ _) this
  simp only [pair_eq]
  refine ⟨fun h => schwartz_comp_jn_inf_fin (A2 b c) (E2 b c) (Nat.mul_pos p₁ p₂) (Nat.mul_pos p₃ p₄) i1 i2 h, fun h => ?_⟩
  have := schwartz_comp_jn_inf_fin (A2 b c).symm (E2 b c).symm (Nat.mul_pos p₃ p₄) (Nat.mul_pos p₁ p₂) i2 (by simpa using i1) h
  convert this using 2 with x
  refine congrArg Φ ?_
  show x = CyclicBaseChange.E.jn (A2 b c ((A2 b c).symm (inf x))) (E2 b c ((E2 b c).symm (fin x)))
  rw [ContinuousLinearEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  rfl
end CyclicBaseChange.E.TorusFrameConstruction
end
end
section
open NumberField Module Filter Topology Matrix Set
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.TorusFrameConstruction
open AutomorphicRepresentationsGL CMBaseChange BaseChangeAndInduction.QuadraticCharacterInduction
open AdelicSymplecticBasics (Pl Fv toV)
open WeilDeligneTheory.F (Ex)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n : ℕ}
variable (b : Basis (Fin n) K L) (v : Pl K)
theorem lcm_ex (w : placesOver₃ L v) : Ex (algebraMap K L) (lcm w) := (exists_completion_hom_of_mem_plOv w.2).choose_spec
theorem lcm_alg (w : placesOver₃ L v) (a : K) : lcm w (toV v a) = toV w.1 (algebraMap K L a) := (lcm_ex v w).2 a
def LocalFrameMap (x : Fin n → Fv K v) (w : placesOver₃ L v) : Fv L w.1 := ∑ i, lcm w (x i) * toV w.1 (b i)
theorem Ly_injective : Function.Injective (LocalFrameMap b v) := fun x y e => by
  have h := (eval_eq_iff_eval_finiteFrameMap_eq b v (fun i => upd v 0 (x i)) (fun i => upd v 0 (y i))).2 fun w hw => by
    rw [eval_finiteFrameMap b ⟨w, hw⟩, eval_finiteFrameMap b ⟨w, hw⟩]
    simp only [ev_update_self]
    exact congrFun e ⟨w, hw⟩
  exact funext fun i => by simpa [ev_update_self] using h i
theorem Ly_surjective : Function.Surjective (LocalFrameMap b v) := fun x => by
  classical
  let Y : FiniteAdeles₄ L := ∑ w : placesOver₃ L v, upd w.1 0 (x w)
  refine ⟨fun i => ev v ((RfQ b).symm Y i), funext fun w => ?_⟩
  have : ev w.1 (FiniteFrameMap b ((RfQ b).symm Y)) = x w := by
    have e : FiniteFrameMap b ((RfQ b).symm Y) = Y := (RfQ b).apply_symm_apply Y
    rw [e, map_sum, Finset.sum_eq_single w (fun u _ h => by
      rw [ev_update_ne (fun e => h (Subtype.ext e.symm)), map_zero]) (by simp), ev_update_self]
  rw [← this, eval_finiteFrameMap b w]; rfl
section fin
variable {v}
def IsCompletelySplitAt (L : Type) [Field L] [NumberField L] [Algebra K L] (v : Pl K) : Prop := ∀ w : placesOver₃ L v, Function.Surjective (lcm w)
@[reducible] def lA (w : placesOver₃ L v) : Algebra (Fv K v) (Fv L w.1) := (lcm w).toAlgebra
attribute [local instance] lA
theorem moduleFinite_Fv_of_plOv (w : placesOver₃ L v) : Module.Finite (Fv K v) (Fv L w.1) := (lcm_ex v w).fin
attribute [local instance] moduleFinite_Fv_of_plOv
variable (v) in
def LyE : (Fin n → Fv K v) ≃ₗ[Fv K v] (∀ w : placesOver₃ L v, Fv L w.1) := LinearEquiv.ofBijective
  { toFun := LocalFrameMap b v
    map_add' := fun x y => funext fun w => by simp [LocalFrameMap, add_mul, Finset.sum_add_distrib]
    map_smul' := fun c x => funext fun w => by
      show ∑ i, lcm w (c * x i) * _ = lcm w c * ∑ i, lcm w (x i) * _
      simp [Finset.mul_sum, mul_assoc] } ⟨Ly_injective b v, Ly_surjective b v⟩
variable (v) in
include b in
theorem sum_d : ∑ w : placesOver₃ L v, finrank (Fv K v) (Fv L w.1) = n := by
  have h1 := (LyE b v).finrank_eq
  rw [finrank_fin_fun, finrank_pi_fintype] at h1
  exact h1.symm
theorem d_one {w : placesOver₃ L v} : finrank (Fv K v) (Fv L w.1) = 1 ↔ Function.Surjective (lcm w) := by
  rw [finrank_eq_one_iff_of_nonzero' (1 : Fv L w.1) one_ne_zero]
  refine ⟨fun h z => ?_, fun h z => ?_⟩
  · obtain ⟨c, hc⟩ := h z
    exact ⟨c, by rw [← hc, Algebra.smul_def, mul_one]; rfl⟩
  · obtain ⟨c, hc⟩ := h z
    exact ⟨c, by rw [Algebra.smul_def, mul_one]; exact hc⟩
variable (v) in
include b in
theorem split_iff_card_placesOver_eq : IsCompletelySplitAt L v ↔ (placesOver₃ L v).card = n := by
  have hs := sum_d (L := L) b v
  have hp : ∀ w : placesOver₃ L v, 1 ≤ finrank (Fv K v) (Fv L w.1) := fun w => finrank_pos
  constructor
  · intro h
    rw [← hs, Finset.sum_congr rfl fun w _ => d_one.2 (h w)]
    simp
  · intro h w
    refine d_one.1 ?_
    have e : ∑ w : placesOver₃ L v, 1 = ∑ w : placesOver₃ L v, finrank (Fv K v) (Fv L w.1) := by rw [hs]; simp [h]
    exact ((Finset.sum_eq_sum_iff_of_le fun w _ => hp w).1 e w (Finset.mem_univ _)).symm
def gE {w : placesOver₃ L v} (h : Function.Surjective (lcm w)) : Fv K v ≃+* Fv L w.1 :=
  RingEquiv.ofBijective (lcm w) ⟨(lcm w).injective, h⟩
theorem gE_ap {w : placesOver₃ L v} (h : Function.Surjective (lcm w)) (x) : gE h x = lcm w x := rfl
theorem localNorm_eq_of_surjective {w : placesOver₃ L v} (h : Function.Surjective (lcm w)) (z : Fv L w.1) : nmL v w.1 z = (gE h).symm z := by
  obtain ⟨a, rfl⟩ := h z
  rw [localNorm_eq (lcm_ex v w), ← gE_ap h, RingEquiv.symm_apply_apply, gE_ap]
  show Algebra.norm (Fv K v) (algebraMap (Fv K v) (Fv L w.1) a) = a
  rw [Algebra.norm_algebraMap, d_one.2 h, pow_one]
end fin
end CyclicBaseChange.E.TorusFrameConstruction
end
end
section
open NumberField Module Filter Topology Matrix Set
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.TorusFrameConstruction
open AutomorphicRepresentationsGL CMBaseChange
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG tG jG_tG_eq_self isClosedEmbedding_jG continuous_vG ideleToAdele injective_vI continuous_vI eR eC continuous_realComponent continuous_complexComponent)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector rv G)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n : ℕ}
def adeleUnitToIdele (u : (AdeleRingProduct L)ˣ) : IdeleGroup₃ L := ((fun w => Units.map (eR w).toMonoidHom u, fun w => Units.map (eC w).toMonoidHom u),
  Units.map (RingHom.snd _ _).toMonoidHom u)
theorem vI_adeleUnitToIdele (u : (AdeleRingProduct L)ˣ) : ideleToAdele (adeleUnitToIdele u) = u.val := rfl
theorem continuous_adeleUnitToIdele : Continuous (adeleUnitToIdele (L := L)) :=
  ((continuous_pi fun w => Continuous.units_map _ (continuous_realComponent w)).prodMk (continuous_pi fun w => Continuous.units_map _ (continuous_complexComponent w))).prodMk
    (Continuous.units_map _ continuous_snd)
variable (b : Basis (Fin n) K L)
theorem continuous_Mt : Continuous (FrameMulMatrixRingHom b) := continuous_matrix fun i j =>
  (continuous_apply j).comp ((AdelicFrameEquiv b).symm.continuous.comp (continuous_const.mul continuous_id))
def τ₀ : IdeleGroup₃ L →* G K n where
  toFun t := tG (Units.map (FrameMulMatrixRingHom b).toMonoidHom (ideleToAdele.toHomUnits t))
  map_one' := isClosedEmbedding_jG.injective (by rw [jG_tG_eq_self, map_one, map_one, map_one])
  map_mul' x y := isClosedEmbedding_jG.injective (by rw [map_mul jG, jG_tG_eq_self, jG_tG_eq_self, jG_tG_eq_self, map_mul, map_mul])
theorem vG_tauZero_eq_Mt (t : IdeleGroup₃ L) : adelicMatrixHom₂ (τ₀ b t) = FrameMulMatrixRingHom b (ideleToAdele t) := congrArg Units.val (jG_tG_eq_self _)
theorem τ₀_cont : Continuous (τ₀ (K := K) b) := by
  refine isClosedEmbedding_jG.continuous_iff.2 (Units.continuous_iff.2 ⟨?_, ?_⟩)
  · exact ((continuous_Mt b).comp continuous_vI).congr fun t => (vG_tauZero_eq_Mt b t).symm
  · refine ((continuous_Mt b).comp (continuous_vI.comp continuous_inv)).congr fun t => ?_
    show FrameMulMatrixRingHom b (ideleToAdele t⁻¹) = ((jG (τ₀ b t))⁻¹).val
    rw [← map_inv jG, ← map_inv]
    exact (vG_tauZero_eq_Mt b t⁻¹).symm
variable {θ : L} {γ : CyclicBaseChange.E.SquareMatrix₅ K n} (hγ : RowMultiplicationMatrix b θ = γ) (hθ : Algebra.adjoin K {θ} = ⊤)
include hγ
theorem γ_map : γ.map (φK K) = FrameMulMatrixRingHom b (φK L θ) := by rw [Mt_rational_eq_map_Lm, hγ]
theorem τ₀_mem (t : IdeleGroup₃ L) : τ₀ b t ∈ CyclicBaseChange.E.AdelicCentraliser γ := by
  show Commute (adelicMatrixHom₂ (τ₀ b t)) (γ.map (φK K))
  rw [vG_tauZero_eq_Mt, γ_map b hγ]
  exact commute_Mt b _ _
include hθ
def uu (g : CyclicBaseChange.E.AdelicCentraliser γ) : AdeleRingProduct L := AdelicFrameEquiv b ((AdelicFrameEquiv b).symm 1 ᵥ* adelicMatrixHom₂ g.1)
theorem vG_eq_Mt_uu (g : CyclicBaseChange.E.AdelicCentraliser γ) : adelicMatrixHom₂ g.1 = FrameMulMatrixRingHom b (uu b g) :=
  comm_eq b hθ (by rw [← γ_map b hγ]; exact g.2)
theorem uu_eq_of_vG_eq_Mt {u : AdeleRingProduct L} {g : CyclicBaseChange.E.AdelicCentraliser γ} (h : adelicMatrixHom₂ g.1 = FrameMulMatrixRingHom b u) : uu b g = u := by
  rw [uu, h, adelicFrameEquiv_vecMul_frameMulMatrixRingHom, (AdelicFrameEquiv b).apply_symm_apply, one_mul]
theorem centraliserAdele_mul_inv (g : CyclicBaseChange.E.AdelicCentraliser γ) : uu b g * uu b g⁻¹ = 1 := by
  have : adelicMatrixHom₂ (1 : CyclicBaseChange.E.AdelicCentraliser γ).1 = FrameMulMatrixRingHom b (uu b g * uu b g⁻¹) := by
    rw [map_mul, ← vG_eq_Mt_uu b hγ hθ, ← vG_eq_Mt_uu b hγ hθ, ← map_mul]
    simp
  rw [← uu_eq_of_vG_eq_Mt b hγ hθ this]
  simp [uu, (AdelicFrameEquiv b).apply_symm_apply]
def τE : IdeleGroup₃ L ≃ₜ* CyclicBaseChange.E.AdelicCentraliser γ where
  toFun t := ⟨τ₀ b t, τ₀_mem b hγ t⟩
  invFun g := adeleUnitToIdele ⟨uu b g, uu b g⁻¹, centraliserAdele_mul_inv b hγ hθ g, by rw [mul_comm]; exact centraliserAdele_mul_inv b hγ hθ g⟩
  left_inv t := injective_vI (by
    rw [vI_adeleUnitToIdele]
    exact uu_eq_of_vG_eq_Mt b hγ hθ (vG_tauZero_eq_Mt b t))
  right_inv g := Subtype.ext (isClosedEmbedding_jG.injective (Units.ext ((vG_tauZero_eq_Mt b _).trans (by
    rw [vI_adeleUnitToIdele]; exact (vG_eq_Mt_uu b hγ hθ g).symm))))
  map_mul' x y := Subtype.ext (map_mul _ x y)
  continuous_toFun := (τ₀_cont b).subtype_mk _
  continuous_invFun := by
    have c : Continuous fun g : CyclicBaseChange.E.AdelicCentraliser γ => uu b g := (AdelicFrameEquiv b).continuous.comp
      (continuous_const.matrix_vecMul (continuous_vG.comp continuous_subtype_val))
    exact continuous_adeleUnitToIdele.comp (Units.continuous_iff.2 ⟨c, c.comp continuous_inv⟩)
theorem τE_ap (t : IdeleGroup₃ L) : (τE b hγ hθ t).1 = τ₀ b t := rfl
theorem vG_tauE_eq_Mt (t : IdeleGroup₃ L) : adelicMatrixHom₂ (τE b hγ hθ t).1 = FrameMulMatrixRingHom b (ideleToAdele t) := vG_tauZero_eq_Mt b t
theorem Rτ (x t) : AdelicFrameEquiv b (x ᵥ* adelicMatrixHom₂ (τE b hγ hθ t).1) = AdelicFrameEquiv b x * ideleToAdele t := by rw [vG_tauE_eq_Mt, adelicFrameEquiv_vecMul_frameMulMatrixRingHom]
theorem Cτ (y t) : AdelicFrameEquiv (dualB b) (adelicMatrixHom₂ (τE b hγ hθ t).1 *ᵥ y) = AdelicFrameEquiv (dualB b) y * ideleToAdele t := by rw [vG_tauE_eq_Mt, adelicFrameEquiv_dualBasis_mulVec]
omit hθ in
theorem Rγ (x) : AdelicFrameEquiv b (x ᵥ* γ.map (φK K)) = AdelicFrameEquiv b x * φK L θ := by rw [γ_map b hγ, adelicFrameEquiv_vecMul_frameMulMatrixRingHom]
end CyclicBaseChange.E.TorusFrameConstruction
end
end
section
open NumberField Module Filter Topology Matrix Set IntermediateField
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.TorusFrameConstruction
open AutomorphicRepresentationsGL CMBaseChange
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG tG jG_tG_eq_self isClosedEmbedding_jG adelicEmbedding_rational_eq_map continuous_vG ideleToAdele injective_vI)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector rv G)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n : ℕ}
theorem fin_KL : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
theorem ex_adj {γ : CyclicBaseChange.E.SquareMatrix₅ K n} {θ : L} (hn : finrank K L = n) (hi : Irreducible γ.charpoly)
    (h0 : Polynomial.aeval θ γ.charpoly = 0) : minpoly K θ = γ.charpoly ∧ Algebra.adjoin K {θ} = ⊤ := by
  have := fin_KL (K := K) (L := L)
  have hm := (minpoly.eq_of_irreducible_of_monic hi h0 (charpoly_monic γ)).symm
  have hint : IsIntegral K θ := Algebra.IsIntegral.isIntegral θ
  refine ⟨hm, ?_⟩
  have hT : K⟮θ⟯ = ⊤ := by
    refine IntermediateField.eq_of_le_of_finrank_eq le_top ?_
    rw [IntermediateField.adjoin.finrank hint, hm, charpoly_natDegree_eq_dim, Fintype.card_fin, IntermediateField.finrank_top', hn]
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, hT]
  rfl
theorem ex_basis {γ : CyclicBaseChange.E.SquareMatrix₅ K n} {θ : L} (hn : finrank K L = n) (hi : Irreducible γ.charpoly)
    (h0 : Polynomial.aeval θ γ.charpoly = 0) : ∃ b : Basis (Fin n) K L, RowMultiplicationMatrix b θ = γ := by
  have := fin_KL (K := K) (L := L)
  obtain ⟨hm, hadj⟩ := ex_adj hn hi h0
  have hint : IsIntegral K θ := Algebra.IsIntegral.isIntegral θ
  let pb := PowerBasis.ofAdjoinEqTop hint hadj
  have hg : pb.gen = θ := PowerBasis.ofAdjoinEqTop_gen hint hadj
  have hy : Polynomial.aeval γ (minpoly K pb.gen) = 0 := by rw [hg, hm]; exact aeval_self_charpoly γ
  let Λ : L →ₐ[K] Matrix (Fin n) (Fin n) K := pb.lift γ hy
  have hΛ : Λ θ = γ := by rw [← hg]; exact pb.lift_gen γ hy
  have hpos : 0 < n := hn ▸ finrank_pos
  let v₀ : Fin n → K := Pi.single ⟨0, hpos⟩ 1
  have hv : v₀ ≠ 0 := fun e => one_ne_zero (α := K) (by simpa [v₀] using congrFun e ⟨0, hpos⟩)
  let ψ : L →ₗ[K] (Fin n → K) :=
    { toFun := fun a => v₀ ᵥ* Λ a
      map_add' := fun x y => by rw [map_add, vecMul_add]
      map_smul' := fun r x => by simp [vecMul_smul] }
  have inj : Function.Injective ψ := (injective_iff_map_eq_zero _).2 fun a ha => by
    by_contra c
    refine hv ?_
    have : v₀ ᵥ* (Λ a * Λ a⁻¹) = 0 := by rw [← vecMul_vecMul]; exact (congrArg (· ᵥ* Λ a⁻¹) ha).trans (zero_vecMul _)
    rwa [← map_mul, mul_inv_cancel₀ c, map_one, vecMul_one] at this
  let E := LinearMap.linearEquivOfInjective ψ inj (by simp [hn])
  refine ⟨(Pi.basisFun K (Fin n)).map E.symm, ?_⟩
  set b := (Pi.basisFun K (Fin n)).map E.symm
  have hr : ∀ z, b.repr z = Finsupp.equivFunOnFinite.symm (ψ z) := fun z => by
    ext j; simp [b, E]
  refine Matrix.ext fun i j => ?_
  rw [Lm_ap, hr]
  have hb : ψ (b i) = Pi.single i 1 := by
    show E (E.symm _) = _
    rw [LinearEquiv.apply_symm_apply]; simp
  have : ψ (θ * b i) = γ i := by
    show v₀ ᵥ* Λ (θ * b i) = _
    rw [mul_comm, map_mul, ← vecMul_vecMul, hΛ]
    show ψ (b i) ᵥ* γ = _
    rw [hb]; simp; rfl
  simp [this]
variable (b : Basis (Fin n) K L)
theorem repr_vecMul_leftMulMatrix (a x : L) : b.repr x ᵥ* RowMultiplicationMatrix b a = b.repr (a * x) := funext fun j => by
  have e : a * x = ∑ i, b.repr x i • (a * b i) := by
    conv_lhs => rw [← b.sum_repr x]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_smul_comm _ _ _
  conv_rhs => rw [e]
  simp [vecMul, dotProduct, Lm_ap, Finsupp.finsetSum_apply]
theorem repr_tr (c : Basis (Fin n) K L) (h : Dual (K := K) c b) (z : L) (i) : c.repr z i = Algebra.trace K L (z * b i) := by
  conv_rhs => rw [← c.sum_repr z]
  rw [Finset.sum_mul, map_sum, Finset.sum_eq_single i (fun j _ e => ?_) (by simp)]
  · rw [smul_mul_assoc, map_smul, h, if_pos rfl, smul_eq_mul, mul_one]
  · rw [smul_mul_assoc, map_smul, h, if_neg e, smul_zero]
theorem rep_mv (a x : L) : RowMultiplicationMatrix b a *ᵥ (dualB b).repr x = (dualB b).repr (a * x) := funext fun i => by
  show ∑ j, RowMultiplicationMatrix b a i j * (dualB b).repr x j = _
  rw [repr_tr b (dualB b) (dual_l b) (a * x) i]
  have e : a * x * b i = a * b i * x := by ring
  rw [e]
  conv_rhs => rw [← (dualB b).sum_repr x]
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Lm_ap, repr_tr (dualB b) b (dual_r b), mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
theorem rep_det (c : Basis (Fin n) K L) {θ : L} (hadj : Algebra.adjoin K {θ} = ⊤) : IsUnit (of fun i : Fin n => (⇑(c.repr (θ ^ i.val)) : Fin n → K)).det := by
  have := fin_KL (K := K) (L := L)
  have hint : IsIntegral K θ := Algebra.IsIntegral.isIntegral θ
  let pb := PowerBasis.ofAdjoinEqTop hint hadj
  have hg : pb.gen = θ := PowerBasis.ofAdjoinEqTop_gen hint hadj
  have hd : pb.dim = n := by rw [← pb.finrank, n_eq c]
  let B : Basis (Fin n) K L := pb.basis.reindex (finCongr hd)
  have hB : ∀ i : Fin n, B i = θ ^ i.val := fun i => by
    simp [B, pb.coe_basis, hg]
  have e : (of fun i : Fin n => (⇑(c.repr (θ ^ i.val)) : Fin n → K)) = (c.toMatrix B)ᵀ := Matrix.ext fun i j => by
    simp [Basis.toMatrix_apply, hB]
  rw [e, det_transpose]
  exact isUnit_det_of_right_inverse (c.toMatrix_mul_toMatrix_flip B)
variable {θ : L} {γ : CyclicBaseChange.E.SquareMatrix₅ K n} (hγ : RowMultiplicationMatrix b θ = γ) (hθ : Algebra.adjoin K {θ} = ⊤)
include hγ hθ
theorem reg : CyclicBaseChange.E.Reg (CyclicBaseChange.E.mk γ (b.repr 1) ((dualB b).repr 1)) := by
  constructor
  · have : (fun i : Fin n => b.repr 1 ᵥ* γ ^ i.val) = fun i : Fin n => (⇑(b.repr (θ ^ i.val)) : Fin n → K) := funext fun i => by
      rw [← hγ, ← map_pow, repr_vecMul_leftMulMatrix, mul_one]
    show IsUnit (of fun i : Fin n => b.repr 1 ᵥ* γ ^ i.val).det
    rw [this]; exact rep_det b hθ
  · have : (fun i : Fin n => γ ^ i.val *ᵥ (dualB b).repr 1) = fun i : Fin n => (⇑((dualB b).repr (θ ^ i.val)) : Fin n → K) := funext fun i => by
      rw [← hγ, ← map_pow, rep_mv, mul_one]
    show IsUnit (of fun i : Fin n => γ ^ i.val *ᵥ (dualB b).repr 1).det
    rw [this]; exact rep_det (dualB b) hθ
omit hγ hθ in
theorem adelicFrameEquiv_repr_one : AdelicFrameEquiv b (rv (b.repr 1)) = 1 := by
  rw [adelicFrameEquiv_rational, sum_repr, map_one]
omit hγ hθ in
theorem rationalVector_vecMul_map (ξ : Fin n → K) (M : Matrix (Fin n) (Fin n) K) : rv ξ ᵥ* M.map (φK K) = rv (ξ ᵥ* M) := funext fun j => by
  simp [rv, vecMul, dotProduct, map_sum]
def rE : Lˣ → CyclicBaseChange.E.RationalCentraliser γ := fun a => ⟨Units.map (RowMultiplicationMatrix b) a, by
  show RowMultiplicationMatrix b a * γ = γ * RowMultiplicationMatrix b a
  rw [← hγ, ← map_mul, ← map_mul, mul_comm]⟩
theorem rE_bij : Function.Bijective (rE b hγ) := by
  refine ⟨fun x y e => Units.ext (Lm_inj b (congrArg (fun g : CyclicBaseChange.E.RationalCentraliser γ => g.1.val) e)), fun g => ?_⟩
  have hg : rationalToAdelicGL₄ K (Fin n) g.1 ∈ CyclicBaseChange.E.AdelicCentraliser γ := by
    show Commute (adelicMatrixHom₂ (rationalToAdelicGL₄ K (Fin n) g.1)) (γ.map (φK K))
    have e : adelicMatrixHom₂ (rationalToAdelicGL₄ K (Fin n) g.1) = g.1.val.map (φK K) := congrArg Units.val (adelicEmbedding_rational_eq_map g.1)
    rw [e]
    show g.1.val.map (φK K) * γ.map (φK K) = γ.map (φK K) * g.1.val.map (φK K)
    rw [← Matrix.map_mul, ← Matrix.map_mul, g.2.eq]
  have e1 := vG_eq_Mt_uu b hγ hθ ⟨_, hg⟩
  have e2 : (AdelicFrameEquiv b).symm 1 = rv (b.repr 1) := by rw [(AdelicFrameEquiv b).symm_apply_eq, adelicFrameEquiv_repr_one]
  have e3 : adelicMatrixHom₂ (rationalToAdelicGL₄ K (Fin n) g.1) = g.1.val.map (φK K) := congrArg Units.val (adelicEmbedding_rational_eq_map g.1)
  set l : L := ∑ i, algebraMap K L ((b.repr 1 ᵥ* g.1.val) i) * b i
  have e4 : uu b (⟨_, hg⟩ : CyclicBaseChange.E.AdelicCentraliser γ) = φK L l := by
    rw [uu, e2]
    show AdelicFrameEquiv b (rv (b.repr 1) ᵥ* adelicMatrixHom₂ (rationalToAdelicGL₄ K (Fin n) g.1)) = _
    rw [e3, rationalVector_vecMul_map, adelicFrameEquiv_rational]
  have e5 : g.1.val = RowMultiplicationMatrix b l := by
    have : g.1.val.map (φK K) = (RowMultiplicationMatrix b l).map (φK K) := by
      rw [← e3, ← Mt_rational_eq_map_Lm, ← e4]; exact e1
    exact Matrix.map_injective (φK K).injective this
  have hl : l ≠ 0 := fun e => by
    have hpos : 0 < n := by rw [← n_eq b]; exact finrank_pos (R := K) (M := L)
    have : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
    refine g.1.ne_zero ?_
    rw [e5, e]
    exact Matrix.ext fun i j => by simp [Lm_ap]
  refine ⟨Units.mk0 l hl, Subtype.ext (Units.ext ?_)⟩
  exact e5.symm
def rEq : Lˣ ≃ CyclicBaseChange.E.RationalCentraliser γ := Equiv.ofBijective (rE b hγ) (rE_bij b hγ hθ)
theorem rEq_ap (a : Lˣ) : rationalToAdelicGL₄ K (Fin n) (rEq b hγ hθ a).1 = (τE b hγ hθ (principalIdele₂ L a)).1 := isClosedEmbedding_jG.injective (Units.ext (by
  rw [τE_ap, adelicEmbedding_rational_eq_map]
  show ((RowMultiplicationMatrix b a.val).map (φK K)) = adelicMatrixHom₂ (τ₀ b (principalIdele₂ L a))
  rw [vG_tauZero_eq_Mt, LocalHarmonicAnalysis.FlathNumberField.vI_ratI_eq, Mt_rational_eq_map_Lm]))
end CyclicBaseChange.E.TorusFrameConstruction
end
end
section
open NumberField Module Filter Topology Matrix Set Polynomial
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.TorusFrameConstruction
open AutomorphicRepresentationsGL CMBaseChange BaseChangeAndInduction.QuadraticCharacterInduction
open AdelicSymplecticBasics (Pl Fv toV)
open WeilDeligneTheory.F (Ex)
open CyclicBaseChange.E (gL SplSep D2 mk act)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n : ℕ}
variable (b : Basis (Fin n) K L) {v : Pl K} (hs : IsCompletelySplitAt L v) (e : Fin n ≃ placesOver₃ L v)
def LocalCoordinateChange : Matrix (Fin n) (Fin n) (Fv K v) := of fun j i => (gE (hs (e i))).symm (toV (e i).1 (b j))
theorem vecMul_localCoordinateChange (x : Fin n → Fv K v) (i) : (x ᵥ* LocalCoordinateChange b hs e) i = (gE (hs (e i))).symm (LocalFrameMap b v x (e i)) := by
  rw [LocalFrameMap, map_sum]
  show ∑ j, x j * LocalCoordinateChange b hs e j i = _
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, ← gE_ap (hs (e i)), RingEquiv.symm_apply_apply]
  rfl
theorem Y_unit : IsUnit (LocalCoordinateChange b hs e) := vecMul_injective_iff_isUnit.1 fun x y h => Ly_injective b v (funext fun w => by
  obtain ⟨i, rfl⟩ := e.surjective w
  have := congrFun h i
  exact (gE (hs (e i))).symm.injective (by rw [← vecMul_localCoordinateChange, ← vecMul_localCoordinateChange]; exact this))
def lv (θ : L) (i : Fin n) : Fv K v := (gE (hs (e i))).symm (toV (e i).1 θ)
variable {θ : L} {γ : CyclicBaseChange.E.SquareMatrix₅ K n} (hγ : RowMultiplicationMatrix b θ = γ)
include hγ
theorem γ_Y : gL v γ * LocalCoordinateChange b hs e = LocalCoordinateChange b hs e * diagonal (lv hs e θ) := Matrix.ext fun j i => by
  rw [mul_diagonal, Matrix.mul_apply]
  show ∑ k, toV v (γ j k) * (gE (hs (e i))).symm (toV (e i).1 (b k)) = (gE (hs (e i))).symm (toV (e i).1 (b j)) * (gE (hs (e i))).symm (toV (e i).1 θ)
  rw [← map_mul, ← map_mul, mul_comm (b j) θ, ← Lm_row b θ j, hγ, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_mul, ← lcm_alg, ← gE_ap (hs (e i)), RingEquiv.symm_apply_apply]
theorem char_eq : (gL v γ).charpoly = ∏ i, (Polynomial.X - Polynomial.C (lv hs e θ i)) := by
  obtain ⟨U, hU⟩ := Y_unit b hs e
  have h := γ_Y b hs e hγ
  rw [← hU] at h
  have : gL v γ = U.val * diagonal (lv hs e θ) * (U⁻¹).val := by
    rw [← h, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rw [this, coe_units_inv, charpoly_units_conj, charpoly_diagonal]
theorem localEigenvalues_injective (hi : Irreducible γ.charpoly) : Function.Injective (lv hs e θ) := by
  have h1 : (gL v γ).charpoly.Separable := by
    rw [gL, charpoly_map]
    exact hi.separable.map
  rw [char_eq b hs e hγ] at h1
  exact separable_prod_X_sub_C_iff.1 h1
include hs e in
theorem spl1 (hi : Irreducible γ.charpoly) : SplSep (gL v γ) := ⟨_, localEigenvalues_injective b hs e hγ hi, char_eq b hs e hγ⟩
omit hγ in
theorem split_of_splitSeparable (hθ : Algebra.adjoin K {θ} = ⊤) (h0 : aeval θ γ.charpoly = 0) (hS : SplSep (gL v γ)) : IsCompletelySplitAt L v := fun w => by
  obtain ⟨l, hl, hc⟩ := hS
  let σ : K →+* Fv L w.1 := (algebraMap L (Fv L w.1)).comp (algebraMap K L)
  have h1 : γ.charpoly.map σ = (∏ i, (Polynomial.X - Polynomial.C (l i))).map (lcm w) := by
    rw [← hc, gL, charpoly_map, Polynomial.map_map]
    congr 1
    exact RingHom.ext fun a => (lcm_alg v w a).symm
  have h2 : eval (toV w.1 θ) (γ.charpoly.map σ) = 0 := by
    rw [eval_map]
    have := congrArg (algebraMap L (Fv L w.1)) h0
    rw [aeval_def, hom_eval₂, map_zero] at this
    exact this
  rw [h1, Polynomial.map_prod, eval_prod, Finset.prod_eq_zero_iff] at h2
  obtain ⟨i, -, hi⟩ := h2
  have hθw : toV w.1 θ = lcm w (l i) := by simpa [sub_eq_zero] using hi
  have hP : ∀ a : L, toV w.1 a ∈ (lcm w).range := fun a => by
    have : a ∈ Algebra.adjoin K {θ} := by rw [hθ]; trivial
    induction this using Algebra.adjoin_induction with
    | mem x hx => rw [mem_singleton_iff.1 hx, hθw]; exact ⟨_, rfl⟩
    | algebraMap r => exact ⟨toV v r, lcm_alg v w r⟩
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  let _ := lA w
  have := moduleFinite_Fv_of_plOv w
  have : ContinuousSMul (Fv K v) (Fv L w.1) := (lcm_ex v w).smul
  let S : Submodule (Fv K v) (Fv L w.1) := LinearMap.range (Algebra.linearMap _ _)
  have hc : IsClosed (S : Set (Fv L w.1)) := Submodule.closed_of_finiteDimensional S
  intro z
  have : z ∈ S := (IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap L w.1).induction_on z hc fun a => by
    obtain ⟨c, hc⟩ := hP a
    exact ⟨c, hc⟩
  obtain ⟨c, hc⟩ := this
  exact ⟨c, hc⟩
theorem exists_diagonal_coordinates {ξ w₀ : Fin n → K} (hw : IsUnit (D2 (mk γ ξ w₀))) : ∃ (y : GL (Fin n) (Fv K v)) (ρ : Fin n → (Fv K v)ˣ),
    ∀ x : Fin n → Fv K v, act y (mk (gL v γ) x fun i => toV v (w₀ i)) =
      mk (diagonal (lv hs e θ)) (fun i => (gE (hs (e i))).symm (LocalFrameMap b v x (e i)) * (ρ i).val) 1 := by
  obtain ⟨U, hU⟩ := Y_unit b hs e
  have h := γ_Y b hs e hγ
  rw [← hU] at h
  set w' : Fin n → Fv K v := fun i => toV v (w₀ i)
  set c := (U⁻¹).val *ᵥ w'
  have hc : U.val *ᵥ c = w' := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  have hp : ∀ k : ℕ, U.val * diagonal (lv hs e θ) ^ k = gL v γ ^ k * U.val := fun k =>
    (SemiconjBy.pow_right (a := U.val) (x := diagonal (lv hs e θ)) (y := gL v γ) h.symm k)
  have hA : (of fun k : Fin n => gL v γ ^ k.val *ᵥ w') = (of fun (k i : Fin n) => lv hs e θ i ^ k.val * c i) * U.valᵀ :=
    Matrix.ext fun k j => by
      rw [Matrix.mul_apply]
      show (gL v γ ^ k.val *ᵥ w') j = _
      rw [← hc, mulVec_mulVec, ← hp, ← mulVec_mulVec, diagonal_pow]
      show ∑ i, U.val j i * (diagonal (lv hs e θ ^ k.val) *ᵥ c) i = _
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mulVec_diagonal, of_apply, transpose_apply, mul_comm, Pi.pow_apply]
  have hne : ∀ i, c i ≠ 0 := fun i hci => by
    have d0 : (of fun k : Fin n => gL v γ ^ k.val *ᵥ w').det = 0 := by
      rw [hA, det_mul, det_eq_zero_of_column_eq_zero i (fun k => by simp [hci]), zero_mul]
    have d1 : (of fun k : Fin n => gL v γ ^ k.val *ᵥ w').det = toV v (D2 (mk γ ξ w₀)) := by
      show _ = algebraMap K (Fv K v) (of fun k : Fin n => γ ^ k.val *ᵥ w₀).det
      rw [RingHom.map_det]
      congr 1
      refine Matrix.ext fun k j => ?_
      have e1 : gL v γ ^ k.val = (γ ^ k.val).map (algebraMap K (Fv K v)) := (map_pow (RingHom.mapMatrix (algebraMap K (Fv K v))) γ k.val).symm
      show (gL v γ ^ k.val *ᵥ w') j = algebraMap K (Fv K v) ((γ ^ k.val *ᵥ w₀) j)
      rw [e1, RingHom.map_mulVec]
      rfl
    rw [d0] at d1
    exact hw.ne_zero ((map_eq_zero _).1 d1.symm)
  let Dm : GL (Fin n) (Fv K v) := ⟨diagonal c, diagonal fun i => (c i)⁻¹, by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact mul_inv_cancel₀ (hne i), by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact inv_mul_cancel₀ (hne i)⟩
  refine ⟨U * Dm, fun i => Units.mk0 (c i) (hne i), fun x => ?_⟩
  have e0 : (U⁻¹).val * gL v γ * U.val = diagonal (lv hs e θ) := by
    rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  have e1 : ((U * Dm)⁻¹).val * gL v γ * (U * Dm).val = diagonal (lv hs e θ) := by
    rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul]
    calc _ = (Dm⁻¹).val * ((U⁻¹).val * gL v γ * U.val) * Dm.val := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [e0]
        show diagonal (fun i => (c i)⁻¹) * diagonal (lv hs e θ) * diagonal c = _
        rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
        congr 1; funext i
        field_simp [hne i]
  have e2 : x ᵥ* (U * Dm).val = fun i => (gE (hs (e i))).symm (LocalFrameMap b v x (e i)) * (Units.mk0 (c i) (hne i)).val := funext fun i => by
    rw [Units.val_mul, ← vecMul_vecMul, hU]
    show (x ᵥ* LocalCoordinateChange b hs e ᵥ* diagonal c) i = _
    rw [vecMul_diagonal, vecMul_localCoordinateChange]; rfl
  have e3 : ((U * Dm)⁻¹).val *ᵥ w' = 1 := by
    rw [_root_.mul_inv_rev, Units.val_mul, ← mulVec_mulVec]
    funext i
    show (diagonal (fun i => (c i)⁻¹) *ᵥ c) i = 1
    rw [mulVec_diagonal]
    exact inv_mul_cancel₀ (hne i)
  show mk (((U * Dm)⁻¹).val * gL v γ * (U * Dm).val) (x ᵥ* (U * Dm).val) (((U * Dm)⁻¹).val *ᵥ w') = _
  rw [e1, e2, e3]
end CyclicBaseChange.E.TorusFrameConstruction
end
end
section
open NumberField Module Filter Topology Matrix Set
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.TorusFrameConstruction
open AutomorphicRepresentationsGL CMBaseChange
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG tG jG_tG_eq_self isClosedEmbedding_jG continuous_vG ideleToAdele injective_vI continuous_vI eR eC continuous_realComponent continuous_complexComponent det_jG_eq_vI_detA)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector rv G)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n : ℕ}
variable (b : Basis (Fin n) K L)
theorem pow_mul_det_frameMulMatrixRingHom_congr {c : AdeleRingProduct K} {u u' : AdeleRingProduct L} (h : iA K L c * u = iA K L c * u') :
    c ^ n * (FrameMulMatrixRingHom b u).det = c ^ n * (FrameMulMatrixRingHom b u').det := by
  have := congrArg (fun M => M.det) ((Mt_iA_mul b c u).symm.trans ((congrArg (FrameMulMatrixRingHom b) h).trans (Mt_iA_mul b c u')))
  simpa [det_smul] using this
theorem det_snd {u u' : AdeleRingProduct L} (h : u.2 = u'.2) : (FrameMulMatrixRingHom b u).det.2 = (FrameMulMatrixRingHom b u').det.2 := by
  have := congrArg Prod.snd (pow_mul_det_frameMulMatrixRingHom_congr b (c := (0, 1)) (u := u) (u' := u') (Prod.ext (by simp [iA_apply₂]) (by simp [iA_apply₂, h])))
  simpa using this
theorem det_fst {u u' : AdeleRingProduct L} (h : u.1 = u'.1) : (FrameMulMatrixRingHom b u).det.1 = (FrameMulMatrixRingHom b u').det.1 := by
  have := congrArg Prod.fst (pow_mul_det_frameMulMatrixRingHom_congr b (c := (1, 0)) (u := u) (u' := u') (Prod.ext (by simp [iA_apply₂, h]) (by simp [iA_apply₂])))
  simpa using this
theorem det_rat (a : L) : (FrameMulMatrixRingHom b (φK L a)).det = φK K (Algebra.norm K a) := by
  rw [Mt_rational_eq_map_Lm, ← Lm_det b a, RingHom.map_det]; rfl
theorem det_cont : Continuous fun u : AdeleRingProduct L => (FrameMulMatrixRingHom b u).det := (continuous_Mt b).matrix_det
theorem det_F (u : AdeleRingProduct L) : (FrameMulMatrixRingHom b u).det.2 = finiteAdeleNorm₂ K u.2 := ext_ev fun v => by
  have e : ∀ y : FiniteAdeles₄ L, ev v ((FrameMulMatrixRingHom b ((0, y) : AdeleRingProduct L)).det.2) = ev v (finiteAdeleNorm₂ K y) := fun y => by
    have c1 : Continuous fun y : FiniteAdeles₄ L => ev v ((FrameMulMatrixRingHom b ((0, y) : AdeleRingProduct L)).det.2) :=
      (ev_cont v).comp (continuous_snd.comp ((det_cont b).comp (continuous_const.prodMk continuous_id)))
    have c2 : Continuous fun y : FiniteAdeles₄ L => ev v (finiteAdeleNorm₂ K y) := by
      simp only [eval_finiteAdeleNorm]
      exact continuous_finsetProd _ fun w hw => (continuous_localNorm hw).comp (ev_cont w)
    refine strongApproximation_finiteAdeles.induction_on y (isClosed_eq c1 c2) fun a => ?_
    rw [det_snd b (u := (0, algebraMap L (FiniteAdeles₄ L) a)) (u' := φK L a) rfl, det_rat, finiteAdeleNorm_algebraMap]; rfl
  rw [det_snd b (u := u) (u' := (0, u.2)) rfl, e]
theorem ex_f (τ : K →+* ℂ) : ∃ f : ArchimedeanCompletionProduct K →+* ℂ, Continuous f ∧ (∀ x : IdeleGroup₃ K, f (ideleToAdele x).1 = embeddingComponent x τ) ∧ ∀ a, f (φK K a).1 = τ a := by
  rcases emb_tri τ with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩
  · refine ⟨Complex.ofRealHom.comp ((Pi.evalRingHom _ w).comp (RingHom.fst _ _)),
      Complex.continuous_ofReal.comp ((continuous_apply w).comp continuous_fst), fun x => ?_, fun a => ?_⟩
    · rw [embeddingComponent_real]; rfl
    · exact InfinitePlace.embedding_of_isReal_apply w.2 a
  · refine ⟨(Pi.evalRingHom _ w).comp (RingHom.snd _ _), (continuous_apply w).comp continuous_snd, fun x => ?_, fun a => rfl⟩
    rw [embeddingComponent_complex]; rfl
  · refine ⟨(starRingEnd ℂ).comp ((Pi.evalRingHom _ w).comp (RingHom.snd _ _)),
      Complex.continuous_conj.comp ((continuous_apply w).comp continuous_snd), fun x => ?_, fun a => rfl⟩
    rw [embeddingComponent_complex_conj]; rfl
theorem map_norm_eq_prod_embeddings (τ : K →+* ℂ) (a : L) :
    τ (Algebra.norm K a) = ∏ σ : L →+* ℂ, if σ.comp (algebraMap K L) = τ then σ a else 1 := by
  let _ := τ.toAlgebra
  rw [← Finset.prod_filter]
  refine (Algebra.norm_eq_prod_embeddings K ℂ a).trans ?_
  refine Finset.prod_bij (fun σ _ => σ.toRingHom) (fun σ _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, σ.comp_algebraMap⟩)
    (fun _ _ _ _ e => AlgHom.coe_ringHom_injective e) (fun σ h => ⟨⟨σ, fun r => ?_⟩, Finset.mem_univ _, rfl⟩)
    fun σ _ => rfl
  exact DFunLike.congr_fun (Finset.mem_filter.1 h).2 r
theorem dense_inf : DenseRange fun a : L => (φK L a).1 := by
  have h := UnitaryConverseTheorem.dense_R (K := L) (S := ∅)
  exact (Prod.fst_surjective (α := ArchimedeanCompletionProduct L) (β := ∀ v : (∅ : Finset (Pl L)), Fv L v.1)).denseRange.comp h continuous_fst
theorem det_τ (t : IdeleGroup₃ L) : adelicDet (τ₀ b t) = nmI K t := by
  have hv : ideleToAdele (adelicDet (τ₀ b t)) = (FrameMulMatrixRingHom b (ideleToAdele t)).det := by
    rw [← det_jG_eq_vI_detA]
    exact congrArg Matrix.det (vG_tauZero_eq_Mt b t)
  refine idele_ext_embeddingComponent (fun τ => Units.ext ?_) (Units.ext ?_)
  · obtain ⟨f, c, h1, h2⟩ := ex_f τ
    choose F cF hF1 hF2 using fun σ : L →+* ℂ => ex_f σ
    have key : ∀ y : ArchimedeanCompletionProduct L, f (FrameMulMatrixRingHom b ((y, 0) : AdeleRingProduct L)).det.1 = ∏ σ : L →+* ℂ, if σ.comp (algebraMap K L) = τ then F σ y else 1 := fun y => by
      have c1 : Continuous fun y : ArchimedeanCompletionProduct L => f (FrameMulMatrixRingHom b ((y, 0) : AdeleRingProduct L)).det.1 :=
        c.comp (continuous_fst.comp ((det_cont b).comp (continuous_id.prodMk continuous_const)))
      have c2 : Continuous fun y : ArchimedeanCompletionProduct L => ∏ σ : L →+* ℂ, if σ.comp (algebraMap K L) = τ then F σ y else 1 :=
        continuous_finsetProd _ fun σ _ => by
          split_ifs
          exacts [cF σ, continuous_const]
      refine dense_inf.induction_on y (isClosed_eq c1 c2) fun a => ?_
      rw [det_fst b (u := ((φK L a).1, 0)) (u' := φK L a) rfl, det_rat, h2, map_norm_eq_prod_embeddings]
      exact Finset.prod_congr rfl fun σ _ => by rw [hF2]
    rw [← h1, hv, det_fst b (u := ideleToAdele t) (u' := ((ideleToAdele t).1, 0)) rfl, key, embeddingComponent_nmI, Units.coe_prod]
    refine Finset.prod_congr rfl fun σ _ => ?_
    split_ifs
    · exact hF1 σ t
    · rfl
  · have : (adelicDet (τ₀ b t)).2.val = (ideleToAdele (adelicDet (τ₀ b t))).2 := rfl
    rw [this, hv, det_F, relativeIdeleNorm_finite]; rfl
end CyclicBaseChange.E.TorusFrameConstruction
end
end
section
open NumberField Module Filter Topology Matrix Set
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.TorusFrameConstruction
open AutomorphicRepresentationsGL CMBaseChange BaseChangeAndInduction.QuadraticCharacterInduction
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG tG jG_tG_eq_self isClosedEmbedding_jG ideleToAdele)
open AutomorphicComparison (GLv)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n : ℕ}
variable (b : Basis (Fin n) K L)
theorem mul_frameMulMatrixRingHom_eq_mul_one {c : AdeleRingProduct K} {u : AdeleRingProduct L} (h : iA K L c * u = iA K L c) (i j : Fin n) :
    c * FrameMulMatrixRingHom b u i j = c * (1 : Matrix (Fin n) (Fin n) (AdeleRingProduct K)) i j := by
  have e : FrameMulMatrixRingHom b (iA K L c) = c • (1 : Matrix (Fin n) (Fin n) (AdeleRingProduct K)) := by
    rw [← map_one (FrameMulMatrixRingHom b), ← Mt_iA_mul, mul_one]
  have : c • FrameMulMatrixRingHom b u = c • (1 : Matrix (Fin n) (Fin n) (AdeleRingProduct K)) := by rw [← Mt_iA_mul, h, e]
  exact congrFun (congrFun this i) j
theorem τv_ex {v : Pl K} {w : Pl L} (hw : w ∈ placesOver₃ L v) (u : (Fv L w)ˣ) : ∃ t : GLv (Fin n) v,
    τ₀ b (localIdeleEmbedding₂ w u) = finitePlaceEmbeddingGL v t ∧ GeneralLinearGroup.det t = Units.map (nmL v w) u := by
  set g := τ₀ b (localIdeleEmbedding₂ w u) with hg
  set M := FrameMulMatrixRingHom b (ideleToAdele (localIdeleEmbedding₂ w u)) with hM
  have hvg : adelicMatrixHom₂ g = M := vG_tauZero_eq_Mt b _
  let t : GLv (Fin n) v := GeneralLinearGroup.map (ev v) g.2
  have hfst : ∀ i j, (M i j).1 = ((1 : Matrix (Fin n) (Fin n) (AdeleRingProduct K)) i j).1 := fun i j => by
    have := mul_frameMulMatrixRingHom_eq_mul_one b (c := (1, 0)) (u := ideleToAdele (localIdeleEmbedding₂ w u)) (Prod.ext (by simp [iA_apply₂]; rfl) (by simp [iA_apply₂])) i j
    simpa using congrArg Prod.fst this
  have hsnd : ∀ v' ≠ v, ∀ i j, ev v' (M i j).2 = ev v' ((1 : Matrix (Fin n) (Fin n) (AdeleRingProduct K)) i j).2 := fun v' hv i j => by
    have h1 : iA K L ((0, upd v' 0 1) : AdeleRingProduct K) * ideleToAdele (localIdeleEmbedding₂ w u) = iA K L ((0, upd v' 0 1) : AdeleRingProduct K) := by
      refine Prod.ext (by simp [iA_apply₂]) (ext_ev fun w' => ?_)
      show ev w' (FiniteAdeleMap K L (upd v' 0 1) * upd w 1 u.val) = ev w' (FiniteAdeleMap K L (upd v' 0 1))
      by_cases h : w' ∈ placesOver₃ L v'
      · have : w' ≠ w := fun e => hv ((under_of (e ▸ h)).symm.trans (under_of hw))
        rw [map_mul, ev_update_ne this, map_one, mul_one]
      · rw [map_mul, ev_Fm_upd_of_not_mem_plOv h, zero_mul]
    have := congrArg (fun z : AdeleRingProduct K => ev v' z.2) (mul_frameMulMatrixRingHom_eq_mul_one b h1 i j)
    simpa [ev_update_self] using this
  have hgt : g = finitePlaceEmbeddingGL v t := isClosedEmbedding_jG.injective (Units.ext (Matrix.ext fun i j => by
    show adelicMatrixHom₂ g i j = adelicMatrixHom₂ (finitePlaceEmbeddingGL v t) i j
    rw [hvg]
    refine Prod.ext ?_ (ext_ev fun v' => ?_)
    · rw [hfst]
      refine Prod.ext (funext fun x => ?_) (funext fun x => ?_) <;> by_cases h : i = j <;> simp [adelicMatrixHom₂, finitePlaceEmbeddingGL, h, one_apply]
    · by_cases hv : v' = v
      · subst hv
        show _ = ev v' (upd v' _ (t.val i j))
        rw [ev_update_self]
        show ev v' (M i j).2 = ev v' (g.2.val i j)
        rw [← hvg]; rfl
      · rw [hsnd v' hv]
        show _ = ev v' (upd v _ (t.val i j))
        rw [ev_update_ne hv]
        by_cases h : i = j <;> simp [h, one_apply]))
  refine ⟨t, hgt, ?_⟩
  have e1 := det_τ b (localIdeleEmbedding₂ w u)
  rw [← hg, hgt, Loc.adelicDet_finiteEmbedding, relativeIdeleNorm_localInclusion hw] at e1
  have := congrArg (fun z : IdeleGroup₃ K => ev v z.2.val) e1
  exact Units.ext (by simpa [localIdeleEmbedding₂, ev_update_self] using this)
end CyclicBaseChange.E.TorusFrameConstruction
end
end
section
open NumberField Module Filter Topology Matrix Set
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.TorusFrameConstruction
open AutomorphicRepresentationsGL CMBaseChange BaseChangeAndInduction.QuadraticCharacterInduction
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG tG jG_tG_eq_self isClosedEmbedding_jG ideleToAdele)
open AutomorphicComparison (GLv)
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct BaseChangeAndInduction
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector rv)
variable {k L : Fld} [NumberField k] [NumberField L] (h : k ≤ L)
theorem fin_rel : (letI := (incl h).toAlgebra; finrank k L) = k.relfinrank L :=
  (BaseChangeAndInduction.Q.finrank_eq h).trans (CharactersWithLocalConditions.relfinrank_eq h).1.symm
theorem split_card (v : AutomorphicTensorProduct.Pl k) : SplitIn h v ↔ (ov h v).card = k.relfinrank L := by
  have : {w | und h w = v} = (↑(ov h v) : Set (AutomorphicTensorProduct.Pl L)) := by ext w; simp [AutomorphicTensorProduct.mem_placesOver₅]
  rw [SplitIn, this, Set.ncard_coe_finset]
end CyclicBaseChange.E.TorusFrameConstruction
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL CMBaseChange BaseChangeAndInduction.QuadraticCharacterInduction CyclicBaseChange.E.TorusFrameConstruction
open AdelicSymplecticBasics (Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG tG jG_tG_eq_self isClosedEmbedding_jG ideleToAdele)
open AutomorphicComparison (GLv)
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct BaseChangeAndInduction
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector rv)
theorem TorusFrameConstruction.frEx0 : FrEx := fun k L _ _ h n θ γ hn hi h0 => by
  let _ := (incl h).toAlgebra
  have hfin : finrank k L = n := (fin_rel h).trans hn
  have h0' : Polynomial.aeval θ γ.charpoly = 0 := h0
  obtain ⟨-, hadj⟩ := ex_adj hfin hi h0'
  obtain ⟨b, hγ⟩ := ex_basis hfin hi h0'
  have hc : ∀ v : AutomorphicTensorProduct.Pl k, ∀ x : AdelicRowVector k (Fin n), ‖cv v x‖ ≤ 1 ↔ ∀ i, ‖ev v (x i).2‖ ≤ 1 := fun v x =>
    pi_norm_le_iff_of_nonneg zero_le_one
  have hsnd : ∀ (b' : Module.Basis (Fin n) k L) x, (AdelicFrameEquiv b' x).2 = FiniteFrameMap b' (RankinSelbergTheory.fin x) := fun b' x => congrArg Prod.snd (Rb_eq_Ri_Rf b' x)
  have hfst : ∀ (b' : Module.Basis (Fin n) k L) x, (AdelicFrameEquiv b' x).1 = InfiniteFrameEquiv b' (RankinSelbergTheory.inf x) := fun b' x => congrArg Prod.fst (Rb_eq_Ri_Rf b' x)
  have hloc : ∀ (b' : Module.Basis (Fin n) k L) (v : AutomorphicTensorProduct.Pl k) (x y : AdelicRowVector k (Fin n)),
      cv v x = cv v y ↔ ∀ w ∈ ov h v, ev w (AdelicFrameEquiv b' x).2 = ev w (AdelicFrameEquiv b' y).2 := fun b' v x y => by
    simp only [hsnd]
    rw [funext_iff]
    exact eval_eq_iff_eval_finiteFrameMap_eq b' v (RankinSelbergTheory.fin x) (RankinSelbergTheory.fin y)
  have hsp : ∀ v, IsCompletelySplitAt L v ↔ (ov h v).card = n := fun v => split_iff_card_placesOver_eq b v
  refine ⟨{ R := AdelicFrameEquiv b, Cc := AdelicFrameEquiv (dualB b), τ := τE b hγ hadj, v₀ := b.repr 1, w₀ := (dualB b).repr 1,
            reg := reg b hγ hadj, R1 := adelicFrameEquiv_repr_one b, C1 := adelicFrameEquiv_repr_one (dualB b),
            Rτ := Rτ b hγ hadj, Cτ := Cτ b hγ hadj, Rγ := Rγ b hγ,
            RowColumnMapSmul := fun c x => ⟨?_, ?_⟩, pair := pair (dual_r b), mp := mp_two b (dualB b),
            det := det_τ b, rat := ⟨rEq b hγ hadj, rEq_ap b hγ hadj⟩, sch := schwartz_iff_comp_RE b (dualB b),
            RI := InfiniteFrameEquiv b, CI := InfiniteFrameEquiv (dualB b), inf := fun x => ⟨hfst b x, hfst (dualB b) x⟩,
            loc := hloc b, locC := hloc (dualB b), int := ?_, τv := ?_, spl := ?_, existsLocalDiagonalisation := ?_ }⟩
  · rw [adelicFrameEquiv_smul, adeleMap_algebraMap₄]; rfl
  · rw [adelicFrameEquiv_smul, adeleMap_algebraMap₄]; rfl
  · filter_upwards [eventually_integral_iff_finiteFrameMap_integral b, eventually_integral_iff_finiteFrameMap_integral (dualB b)] with v h1 h2 x
    simp only [hsnd, hc]
    exact ⟨h1 _, h2 _⟩
  · intro v w hw u
    exact τv_ex b hw u
  · intro v
    rw [split_card, hn, ← hsp v]
    refine ⟨split_of_splitSeparable hadj h0', fun hs => ?_⟩
    exact spl1 b hs (Finset.equivFinOfCardEq ((hsp v).1 hs)).symm hγ hi
  · intro v e θ' hθ'
    have hs : IsCompletelySplitAt L v := (hsp v).2 (by simpa using (Fintype.card_congr e).symm)
    obtain ⟨y, ρ, H⟩ := exists_diagonal_coordinates b hs e hγ (ξ := b.repr 1) (reg b hγ hadj).2
    refine ⟨y, ρ, fun a => ?_⟩
    refine (H _).trans ?_
    congr 1
    · congr 1
      funext i
      show (gE (hs (e i))).symm (toV (e i).1 θ) = nmL v (e i).1 (algebraMap L (Fv L (e i).1) θ'.val)
      rw [localNorm_eq_of_surjective (hs (e i)), hθ']
      rfl
    · funext i
      show _ = nmL v (e i).1 (ev (e i).1 a.2.val) * (ρ i).val
      rw [localNorm_eq_of_surjective (hs (e i))]
      congr 2
      have e1 : (AdelicFrameEquiv b ((AdelicFrameEquiv b).symm (ideleToAdele a))).2 = a.2.val := by rw [(AdelicFrameEquiv b).apply_symm_apply]; rfl
      rw [← e1, hsnd, eval_finiteFrameMap b (e i)]
      rfl
end CyclicBaseChange.E
end
end
section
open NumberField Module Filter Topology Matrix Set
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.TorusFrameConstruction
open AutomorphicRepresentationsGL CMBaseChange BaseChangeAndInduction.QuadraticCharacterInduction
open AdelicSymplecticBasics (Fv toV)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n : ℕ}
theorem gen_of_inj {v : AdelicSymplecticBasics.Pl K} (hs : IsCompletelySplitAt L v) (e : Fin n ≃ placesOver₃ L v) (hfin : finrank K L = n) {θ : L}
    (hl : Function.Injective fun i => nmL v (e i).1 (toV (e i).1 θ)) : (minpoly K θ).natDegree = n := by
  have := fin_KL (K := K) (L := L)
  have hint : IsIntegral K θ := Algebra.IsIntegral.isIntegral θ
  refine le_antisymm (hfin ▸ minpoly.natDegree_le θ) ?_
  set g := (minpoly K θ).map (algebraMap K (Fv K v))
  have hg : g ≠ 0 := ((minpoly.monic hint).map _).ne_zero
  have hr : ∀ i, nmL v (e i).1 (toV (e i).1 θ) ∈ g.roots.toFinset := fun i => by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hg, Polynomial.IsRoot.def, Polynomial.eval_map]
    let ψ : L →+* Fv K v := ((gE (hs (e i))).symm : Fv L (e i).1 →+* Fv K v).comp (algebraMap L (Fv L (e i).1))
    have hψ : ψ.comp (algebraMap K L) = algebraMap K (Fv K v) := RingHom.ext fun a => by
      show (gE (hs (e i))).symm (toV (e i).1 (algebraMap K L a)) = _
      rw [← lcm_alg, ← gE_ap (hs (e i)), RingEquiv.symm_apply_apply]
      rfl
    have := congrArg ψ (minpoly.aeval K θ)
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, hψ, map_zero] at this
    rw [localNorm_eq_of_surjective (hs (e i))]
    exact this
  have h1 : (Finset.univ.image fun i => nmL v (e i).1 (toV (e i).1 θ)).card = n := by
    rw [Finset.card_image_of_injective _ hl]; simp
  calc n = _ := h1.symm
    _ ≤ g.roots.toFinset.card := Finset.card_le_card (Finset.image_subset_iff.2 fun i _ => hr i)
    _ ≤ g.roots.card := Multiset.toFinset_card_le _
    _ ≤ g.natDegree := Polynomial.card_roots' _
    _ ≤ _ := Polynomial.natDegree_map_le
theorem char_min (b : Basis (Fin n) K L) {θ : L} (hd : (minpoly K θ).natDegree = n) : (RowMultiplicationMatrix b θ).charpoly = minpoly K θ := by
  have := fin_KL (K := K) (L := L)
  have hint : IsIntegral K θ := Algebra.IsIntegral.isIntegral θ
  set M := Algebra.leftMulMatrix b θ
  have e0 : (RowMultiplicationMatrix b θ).charpoly = M.charpoly := charpoly_transpose M
  rw [e0]
  have h0 : Polynomial.aeval θ M.charpoly = 0 := by
    refine Algebra.leftMulMatrix_injective b ?_
    rw [← Polynomial.aeval_algHom_apply, map_zero]
    exact aeval_self_charpoly M
  refine Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (charpoly_monic M) (minpoly.dvd K θ h0) ?_
  rw [charpoly_natDegree_eq_dim, hd, Fintype.card_fin]
end CyclicBaseChange.E.TorusFrameConstruction
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL CMBaseChange BaseChangeAndInduction.QuadraticCharacterInduction CyclicBaseChange.E.TorusFrameConstruction
open AdelicSymplecticBasics (Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK)
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct BaseChangeAndInduction
theorem TorusFrameConstruction.theta0 : Theta := fun k L _ _ h n hn hpos => by
  let _ := (incl h).toAlgebra
  have hfin : finrank k L = n := (fin_rel h).trans hn
  refine ⟨fun B N => ?_, fun v hv => ?_, fun S e O hS hO => ?_⟩
  · have hT : {v : AutomorphicTensorProduct.Pl k | SymplecticTransfer.qv v ≤ N}.Finite := by
      refine ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 k) ⌊N⌋₊).preimage (f := IsDedekindDomain.HeightOneSpectrum.asIdeal)
        fun _ _ _ _ e => IsDedekindDomain.HeightOneSpectrum.ext e).subset fun v hv => ?_
      exact Nat.le_floor hv
    obtain ⟨v, hv, hn'⟩ := ((BaseChangeAndInduction.splInf_le h).sdiff (B.finite_toSet.union hT)).nonempty
    exact ⟨v, fun m => hn' (.inl m), hv, not_le.1 fun m => hn' (.inr m)⟩
  · exact ⟨(Finset.equivFinOfCardEq (((split_card h v).1 hv).trans hn)).symm⟩
  have := fin_KL (K := k) (L := L)
  let b : Basis (Fin n) k L := Module.finBasisOfFinrankEq k L hfin
  have hs : ∀ v : S, IsCompletelySplitAt L v.1 := fun v => (split_iff_card_placesOver_eq b v.1).2 (((split_card h v.1).1 (hO v.1 v.2).1).trans hn)
  have hm : ∀ (v : S) i, (e v i).1 ∈ CyclicBaseChange.E.ovS h S := fun v i => Finset.mem_biUnion.2 ⟨v.1, v.2, (e v i).2⟩
  let F : UnitaryConverseTheorem.RS (CyclicBaseChange.E.ovS h S) → ∀ v : S, Fin n → Fv k v.1 := fun y v i => nmL v.1 (e v i).1 (y.2 ⟨(e v i).1, hm v i⟩)
  let U : Set (UnitaryConverseTheorem.RS (CyclicBaseChange.E.ovS h S)) := {y | ∀ v : S, F y v ∈ O v.1}
  have hUo : IsOpen U := by
    have : U = ⋂ v : S, (fun y => F y v) ⁻¹' O v.1 := by ext y; simp [U]
    rw [this]
    refine isOpen_iInter_of_finite fun v => ?_
    have hc : Continuous fun y : UnitaryConverseTheorem.RS (CyclicBaseChange.E.ovS h S) => F y v := continuous_pi fun i =>
      (continuous_localNorm (e v i).2).comp ((continuous_apply (⟨(e v i).1, hm v i⟩ : ↥(CyclicBaseChange.E.ovS h S))).comp continuous_snd)
    exact (hO v.1 v.2).2.1.preimage hc
  choose l hl using fun v : S => (hO v.1 v.2).2.2.1
  have hUn : U.Nonempty := by
    let Y : FiniteAdeles₄ L := ∑ v : S, ∑ i, upd (e v i).1 0 (lcm (e v i) (l v i))
    refine ⟨UnitaryConverseTheorem.ρS _ (0, Y), fun v => ?_⟩
    have hY : ∀ i, ev (e v i).1 Y = lcm (e v i) (l v i) := fun i => by
      rw [map_sum, Finset.sum_eq_single v (fun v' _ hv' => ?_) (by simp), map_sum, Finset.sum_eq_single i (fun i' _ hi' => ?_) (by simp), ev_update_self]
      · rw [ev_update_ne (fun c => hi' ((e v).injective (Subtype.ext c.symm))), map_zero]
      · rw [map_sum]
        refine Finset.sum_eq_zero fun i' _ => ?_
        rw [ev_update_ne, map_zero]
        intro c
        exact hv' (Subtype.ext (((under_of (e v' i').2).symm.trans (by rw [c])).trans (under_of (e v i).2)))
    have : F (UnitaryConverseTheorem.ρS _ (0, Y)) v = l v := funext fun i => by
      show nmL v.1 (e v i).1 (ev (e v i).1 Y) = _
      rw [hY, localNorm_eq_of_surjective (hs v (e v i)), ← gE_ap (hs v (e v i)), RingEquiv.symm_apply_apply]
    rw [this]
    exact hl v
  obtain ⟨θ₁, h₁⟩ := UnitaryConverseTheorem.dense_R.exists_mem_open hUo hUn
  have hθ : ∃ θ : L, θ ≠ 0 ∧ UnitaryConverseTheorem.ρS (CyclicBaseChange.E.ovS h S) (φK L θ) ∈ U := by
    by_cases c : θ₁ = 0
    · obtain ⟨a, a0, ha⟩ := UnitaryConverseTheorem.exists_small (K := L) (CyclicBaseChange.E.ovS h S)
      have h0 : (0 : UnitaryConverseTheorem.RS (CyclicBaseChange.E.ovS h S)) ∈ U := by
        have := h₁
        rwa [c, map_zero, map_zero] at this
      obtain ⟨m, hm'⟩ := (ha.eventually (hUo.mem_nhds h0)).exists
      exact ⟨a m, a0 m, hm'⟩
    · exact ⟨θ₁, c, h₁⟩
  obtain ⟨θ, t0, hU⟩ := hθ
  obtain ⟨v₀, hv₀⟩ := hS
  have hint : IsIntegral k θ := Algebra.IsIntegral.isIntegral θ
  have hd : (minpoly k θ).natDegree = n :=
    gen_of_inj (hs ⟨v₀, hv₀⟩) (e ⟨v₀, hv₀⟩) hfin ((hO v₀ hv₀).2.2.2 _ (hU ⟨v₀, hv₀⟩))
  refine ⟨Units.mk0 θ t0, RowMultiplicationMatrix b θ, ?_, ?_, ?_, fun v => hU v⟩
  · rw [char_min b hd]; exact minpoly.irreducible hint
  · rw [char_min b hd]; exact minpoly.aeval k θ
  · exact (isUnit_det_of_right_inverse (B := RowMultiplicationMatrix b θ⁻¹) (by rw [← map_mul, mul_inv_cancel₀ t0, map_one])).ne_zero
end CyclicBaseChange.E
end
end
section
namespace CyclicBaseChange.E
theorem frEx : FrEx := TorusFrameConstruction.frEx0
theorem theta (I : AutomorphicTensorProduct.In) : Theta := TorusFrameConstruction.theta0
end CyclicBaseChange.E
end
