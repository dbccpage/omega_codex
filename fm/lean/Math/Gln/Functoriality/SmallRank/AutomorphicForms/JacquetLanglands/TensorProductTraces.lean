import Gln.Functoriality.SmallRank.PadicGroups.Characters.ConvolutionOperators
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglandsSpectral.Statement
import Gln.Functoriality.SmallRank.TraceFormula.Globalisation.RationalPointsInSupport
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.MinusculeOperators
section
open scoped Classical SimpleTraceFormula
open MeasureTheory Filter
open SimpleTraceFormula (IsTwoSidedHaarMeasure LG IsLocallyConstantCompactSupport₂ opR trR finiteRankTrace₃)
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.TensorProductTraces
open SimpleTraceFormula.SmoothConvolutionOperator
section lin
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
theorem finiteRank_trace_eq_of_injective (i : W →ₗ[ℂ] V) (hi : Function.Injective i) (A : Module.End ℂ V) (B : Module.End ℂ W)
    [FiniteDimensional ℂ (LinearMap.range A)] (hr : ∀ x, A x ∈ LinearMap.range i) (hc : ∀ w, A (i w) = i (B w)) :
    finiteRankTrace₃ A = finiteRankTrace₃ B := by
  let U := (LinearMap.range A).comap i
  have eU : U.map i = LinearMap.range A := le_antisymm (Submodule.map_comap_le _ _) fun x hx => by
    obtain ⟨z, rfl⟩ := hx
    obtain ⟨w, hw⟩ := hr z
    exact ⟨w, (show i w ∈ LinearMap.range A by rw [hw]; exact ⟨z, rfl⟩), hw⟩
  have : FiniteDimensional ℂ U := by
    have e := Submodule.equivMapOfInjective i hi U
    exact LinearEquiv.finiteDimensional (e.trans (LinearEquiv.ofEq _ _ eU)).symm
  have hB : ∀ w, B w ∈ U := fun w => by
    change i (B w) ∈ LinearMap.range A
    rw [← hc]; exact ⟨_, rfl⟩
  have hA : ∀ x, A x ∈ LinearMap.range A := fun x => ⟨x, rfl⟩
  rw [finiteRankTrace_eq_trace_restrict₂ B U hB, finiteRankTrace_eq_trace_restrict₂ A _ hA]
  let e : U ≃ₗ[ℂ] LinearMap.range A := (Submodule.equivMapOfInjective i hi U).trans (LinearEquiv.ofEq _ _ eU)
  rw [← LinearMap.trace_conj' _ e]
  congr 1
  ext x
  obtain ⟨u, rfl⟩ := e.surjective x
  rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  change A (i u) = i (B u)
  exact hc u
end lin
section ten
variable {ι : Type} [Fintype ι] {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
theorem trace_map_fd [∀ i, FiniteDimensional ℂ (M i)] (f : ∀ i, Module.End ℂ (M i)) :
    LinearMap.trace ℂ (PiTensorProduct ℂ M) (PiTensorProduct.map f) = ∏ i, LinearMap.trace ℂ (M i) (f i) := by
  let b := fun i => Module.finBasis ℂ (M i)
  let B := Basis.piTensorProduct b
  rw [LinearMap.trace_eq_matrix_trace ℂ B]
  simp_rw [fun i => LinearMap.trace_eq_matrix_trace ℂ (b i) (f i), Matrix.trace, Finset.prod_univ_sum,
    Matrix.diag, LinearMap.toMatrix_apply, B, Basis.piTensorProduct_apply, PiTensorProduct.map_tprod,
    Basis.piTensorProduct_repr_tprod_apply]
  rw [Fintype.piFinset_univ]
theorem finiteRank_trace_piTensorProduct_map (f : ∀ i, Module.End ℂ (M i)) [∀ i, FiniteDimensional ℂ (LinearMap.range (f i))] :
    finiteRankTrace₃ (PiTensorProduct.map f) = ∏ i, finiteRankTrace₃ (f i) := by
  let b := fun i => (LinearMap.range (f i)).subtype
  let c := fun i => (f i).rangeRestrict
  have e : PiTensorProduct.map f = PiTensorProduct.map b ∘ₗ PiTensorProduct.map c := by
    rw [← PiTensorProduct.map_comp]; rfl
  rw [e, finiteRankTrace_comp, ← PiTensorProduct.map_comp, trace_map_fd]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (finiteRankTrace_comp (b i) (c i)).symm
end ten
end QuaternionJacquetLanglands.TensorProductTraces
end
end
section
open scoped Classical SimpleTraceFormula
open MeasureTheory Filter
open SimpleTraceFormula (IsTwoSidedHaarMeasure LG IsLocallyConstantCompactSupport₂ opR trR finiteRankTrace₃)
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.TensorProductTraces
open SimpleTraceFormula.SmoothConvolutionOperator
open LocalHarmonicAnalysis.GelfandKazhdan (dual_ext orb_lc)
section one
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] {μ : Measure G} [IsTwoSidedHaarMeasure μ]
theorem dec {ρ : Rp G} (hs : SymplecticTransfer.Smooth ρ.π) {f : G → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) (y : ρ.Y) : ∃ R : Finset ρ.Y,
    (∀ a ∈ R, IsLocallyConstantCompactSupport₂ fun g => if f g • ρ.π g y = a then (1 : ℂ) else 0) ∧
    (∀ g, f g • ρ.π g y = ∑ a ∈ R, (if f g • ρ.π g y = a then (1 : ℂ) else 0) • a) ∧
    opR μ ρ f y = ∑ a ∈ R, (∫ g, (if f g • ρ.π g y = a then (1 : ℂ) else 0) ∂μ) • a := by
  set h : G → ρ.Y := fun g => f g • ρ.π g y with hh
  have hl : IsLocallyConstant h := IsLocallyConstant.comp₂ hf.1 (orb_lc hs y) (fun a b => a • b)
  have ht : IsCompact (tsupport f) := hf.2
  have : CompactSpace (tsupport f) := isCompact_iff_compactSpace.1 ht
  have fin : (Set.range fun x : tsupport f => h x).Finite := (hl.comp_continuous continuous_subtype_val).range_finite
  let R := fin.toFinset.erase 0
  have z : ∀ g, g ∉ tsupport f → h g = 0 := fun g hg => by
    simp [hh, image_eq_zero_of_notMem_tsupport hg]
  have mem : ∀ g, h g ≠ 0 → h g ∈ R := fun g hg => by
    refine Finset.mem_erase.2 ⟨hg, fin.mem_toFinset.2 ⟨⟨g, ?_⟩, rfl⟩⟩
    by_contra n; exact hg (z g n)
  have sm : ∀ g, h g = ∑ a ∈ R, (if h g = a then (1 : ℂ) else 0) • a := fun g => by
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq]
    split_ifs with hm
    · rfl
    · by_contra n; exact hm (mem g n)
  have lc : ∀ a ∈ R, IsLocallyConstantCompactSupport₂ fun g => if h g = a then (1 : ℂ) else 0 := fun a ha =>
    ⟨hl.comp fun b => if b = a then (1 : ℂ) else 0, HasCompactSupport.intro ht fun g hg => by
      rw [if_neg]; rw [z g hg]; exact fun e => (Finset.mem_erase.1 ha).1 e.symm⟩
  refine ⟨R, lc, sm, dual_ext fun l => ?_⟩
  rw [isOp hs hf l y, map_sum]
  simp only [map_smul, smul_eq_mul]
  have : ∀ g, f g * l (ρ.π g y) = ∑ a ∈ R, (if h g = a then (1 : ℂ) else 0) * l a := fun g => by
    rw [← smul_eq_mul, ← map_smul]
    change l (h g) = _
    nth_rewrite 1 [sm g]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
  simp only [this]
  rw [integral_finsetSum _ fun a ha => (IsLocallyConstantCompactSupport.int (lc a ha)).mul_const _]
  simp only [integral_mul_const]
  rfl
end one
variable {ι : Type} [Fintype ι] {G : ι → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, MeasurableSpace (G i)] [∀ i, LG (G i)] {μ : ∀ i, Measure (G i)} [∀ i, IsTwoSidedHaarMeasure (μ i)]
theorem int_multi (ρ : ∀ i, Rp (G i)) (hs : ∀ i, SymplecticTransfer.Smooth (ρ i).π) (f : ∀ i, G i → ℂ) (hf : ∀ i, IsLocallyConstantCompactSupport₂ (f i))
    (L : MultilinearMap ℂ (fun i => (ρ i).Y) ℂ) (y : ∀ i, (ρ i).Y) :
    ∫ x, (∏ i, f i (x i)) * L (fun i => (ρ i).π (x i) (y i)) ∂(Measure.pi μ) =
      L (fun i => opR (μ i) (ρ i) (f i) (y i)) := by
  choose R hl hs' ho using fun i => dec (μ := μ i) (hs i) (hf i) (y i)
  have e1 : ∀ x : ∀ i, G i, (∏ i, f i (x i)) * L (fun i => (ρ i).π (x i) (y i)) =
      ∑ r ∈ Fintype.piFinset R, (∏ i, (if f i (x i) • (ρ i).π (x i) (y i) = r i then (1 : ℂ) else 0)) * L r := fun x => by
    rw [← smul_eq_mul, ← L.map_smul_univ, show (fun i => f i (x i) • (ρ i).π (x i) (y i)) =
      fun i => ∑ a ∈ R i, (if f i (x i) • (ρ i).π (x i) (y i) = a then (1 : ℂ) else 0) • a from
      funext fun i => hs' i (x i), L.map_sum_finset]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [L.map_smul_univ, smul_eq_mul]
  simp only [e1, ho]
  rw [L.map_sum_finset]
  simp only [L.map_smul_univ, smul_eq_mul]
  rw [integral_finsetSum _ fun r hr => (Integrable.fintype_prod_dep fun i =>
    IsLocallyConstantCompactSupport.int (hl i (r i) (Fintype.mem_piFinset.1 hr i))).mul_const _]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [integral_mul_const]
  congr 1
  exact integral_fintype_prod_eq_prod (fun i (g : G i) => if f i g • (ρ i).π g (y i) = r i then (1 : ℂ) else 0)
end QuaternionJacquetLanglands.TensorProductTraces
end
end
section
open scoped Classical SimpleTraceFormula
open MeasureTheory Filter
open SimpleTraceFormula (IsTwoSidedHaarMeasure LG IsLocallyConstantCompactSupport₂ cp BiInv opR trR finiteRankTrace₃ IsSpl FiniteAdelicGLAwayFrom₂ one)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.TensorProductTraces
open SimpleTraceFormula.SmoothConvolutionOperator
section fd
variable {ι : Type} [Fintype ι] {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
theorem fd_map (f : ∀ i, Module.End ℂ (M i)) [∀ i, FiniteDimensional ℂ (LinearMap.range (f i))] :
    FiniteDimensional ℂ (LinearMap.range (PiTensorProduct.map f)) := by
  let b := fun i => (LinearMap.range (f i)).subtype
  let c := fun i => (f i).rangeRestrict
  have e : PiTensorProduct.map f = PiTensorProduct.map b ∘ₗ PiTensorProduct.map c := by
    rw [← PiTensorProduct.map_comp]; rfl
  rw [e]
  exact Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range _ _)
end fd
variable {F : Type} [Field F] [NumberField F]
theorem cp_jf_self₂ (v : Pl F) (h : GLv (Fin 2) v) : cp v (localToFiniteAdelicGL2 v h) = h := AutomorphicRepresentationsGL.Loc.cp_jF_snd v h
theorem cp_jf_of_ne {v w : Pl F} (e : w ≠ v) (h : GLv (Fin 2) v) : cp w (localToFiniteAdelicGL2 v h) = 1 := AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ e h
theorem finite_adelic_group_ext {g h : FiniteAdelicGL2 F} (e : ∀ p, cp p g = cp p h) : g = h := AutomorphicRepresentationsGL.Loc.gl_ext e
theorem mem_KS_of_cp {S : Finset (Pl F)} {k : FiniteAdelicGL2 F} (h1 : ∀ w ∈ S, cp w k = 1)
    (h2 : ∀ w ∉ S, cp w k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) : k ∈ IntegralLevelAwayFrom S := by
  simp only [IntegralLevelAwayFrom, productLevelSubgroup, Subgroup.mem_iInf, Subgroup.mem_comap, Subgroup.mem_inf]
  intro w
  by_cases hw : w ∈ S
  · simp only [hw, if_true, Subgroup.mem_bot]; exact ⟨h1 w hw, by rw [h1 w hw]; exact one_mem _⟩
  · simp only [hw, if_false]; exact ⟨Subgroup.mem_top _, h2 w hw⟩
theorem cp_of_mem_KS {S : Finset (Pl F)} {k : FiniteAdelicGL2 F} (hk : k ∈ IntegralLevelAwayFrom S) :
    (∀ w ∈ S, cp w k = 1) ∧ ∀ w ∉ S, cp w k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2) := by
  simp only [IntegralLevelAwayFrom, productLevelSubgroup, Subgroup.mem_iInf, Subgroup.mem_comap, Subgroup.mem_inf] at hk
  refine ⟨fun w hw => ?_, fun w _ => (hk w).2⟩
  have := (hk w).1
  simp only [hw, if_true, Subgroup.mem_bot] at this
  exact this
theorem biInv_KS_tenS (S : Finset (Pl F)) (f : ∀ w : Pl F, GLv (Fin 2) w → ℂ) : BiInv (IntegralLevelAwayFrom S) (tensorUnramifiedOutside S f) := fun k hk x => by
  obtain ⟨h1, h2⟩ := cp_of_mem_KS hk
  have e1 : (∀ w ∉ S, cp w k * cp w x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) ↔ (∀ w ∉ S, cp w x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) :=
    forall_congr' fun w => imp_congr_right fun hw => Subgroup.mul_mem_cancel_left _ (h2 w hw)
  have e2 : (∀ w ∉ S, cp w x * cp w k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) ↔ (∀ w ∉ S, cp w x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) :=
    forall_congr' fun w => imp_congr_right fun hw => Subgroup.mul_mem_cancel_right _ (h2 w hw)
  have p1 : ∏ w ∈ S, f w (cp w k * cp w x) = ∏ w ∈ S, f w (cp w x) :=
    Finset.prod_congr rfl fun w hw => by rw [h1 w hw, one_mul]
  have p2 : ∏ w ∈ S, f w (cp w x * cp w k) = ∏ w ∈ S, f w (cp w x) :=
    Finset.prod_congr rfl fun w hw => by rw [h1 w hw, mul_one]
  exact ⟨by simp only [tensorUnramifiedOutside, map_mul, e1, p1], by simp only [tensorUnramifiedOutside, map_mul, e2, p2]⟩
variable {S : Finset (Pl F)} {e : FiniteAdelicGL2 F ≃ₜ* FiniteAdelicGLAwayFrom₂ 2 S × ∀ v : S, GLv (Fin 2) v.1}
theorem splitting_apply_localToFiniteAdelic (he : IsSpl (n := 2) S e) (v : S) (a : GLv (Fin 2) v.1) : e (localToFiniteAdelicGL2 v.1 a) = (1, Pi.mulSingle v a) := by
  refine Prod.ext (Subtype.ext (finite_adelic_group_ext fun w => ?_)) (funext fun u => ?_)
  · change cp w (e (localToFiniteAdelicGL2 v.1 a)).1.1 = cp w (1 : FiniteAdelicGL2 F)
    by_cases hw : w ∈ S
    · rw [SimpleTraceFormula.Glob.component_awayFrom_eq_one _ hw, map_one]
    · rw [(he _).2 w hw, cp_jf_of_ne (fun h : w = v.1 => hw (by rw [h]; exact v.2)), map_one]
  · change (e (localToFiniteAdelicGL2 v.1 a)).2 u = (Pi.mulSingle v a : ∀ v : S, GLv (Fin 2) v.1) u
    rw [(he _).1 u]
    by_cases h : u = v
    · subst h; simp [cp_jf_self₂]
    · rw [Pi.mulSingle_eq_of_ne h, cp_jf_of_ne fun e => h (Subtype.ext e)]
theorem tau_J (he : IsSpl (n := 2) S e) {τ : Rp (FiniteAdelicGL2 F)} {ρ : ∀ w : Pl F, Rp (GLv (Fin 2) w)}
    (T : MultilinearMap ℂ (fun v : S => (ρ v.1).Y) τ.Y)
    (hT : ∀ y (v : S) g, T (Function.update y v ((ρ v.1).π g (y v))) = τ.π (localToFiniteAdelicGL2 v.1 g) (T y))
    (x : ∀ v : S, GLv (Fin 2) v.1) (y : ∀ v : S, (ρ v.1).Y) :
    τ.π (e.symm (1, x)) (T y) = T (fun v => (ρ v.1).π (x v) (y v)) := by
  have key : ∀ s : Finset S, ∀ x : ∀ v : S, GLv (Fin 2) v.1, (∀ v ∉ s, x v = 1) →
      τ.π (e.symm (1, x)) (T y) = T (fun v => (ρ v.1).π (x v) (y v)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro x hx
      have : x = 1 := funext fun v => hx v (Finset.notMem_empty v)
      subst this
      have : ((1 : FiniteAdelicGLAwayFrom₂ 2 S), (1 : ∀ v : S, GLv (Fin 2) v.1)) = 1 := rfl
      simp [this]
    | insert a s ha ih =>
      intro x hx
      have hx' : ∀ v ∉ s, Function.update x a 1 v = 1 := fun v hv => by
        by_cases h : v = a
        · subst h; simp
        · rw [Function.update_of_ne h]; exact hx v (by simp [h, hv])
      have sp : ((1 : FiniteAdelicGLAwayFrom₂ 2 S), x) = (1, Pi.mulSingle a (x a)) * (1, Function.update x a 1) := by
        refine Prod.ext (by simp) (funext fun v => ?_)
        by_cases h : v = a
        · subst h; simp
        · simp [h]
      have ej : e.symm (1, Pi.mulSingle a (x a)) = localToFiniteAdelicGL2 a.1 (x a) := e.symm_apply_eq.2 (splitting_apply_localToFiniteAdelic he a (x a)).symm
      rw [sp, map_mul, ej, map_mul, Module.End.mul_apply, ih _ hx', ← hT]
      congr 1
      funext v
      by_cases h : v = a
      · subst h; simp
      · simp [h]
  exact key Finset.univ x fun v hv => absurd (Finset.mem_univ v) hv
end QuaternionJacquetLanglands.TensorProductTraces
end
end
section
open scoped Classical SimpleTraceFormula
open MeasureTheory Filter
open SimpleTraceFormula (IsTwoSidedHaarMeasure LG IsLocallyConstantCompactSupport₂ cp BiInv opR trR finiteRankTrace₃ IsSpl FiniteAdelicGLAwayFrom₂ one)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.TensorProductTraces
open SimpleTraceFormula.SmoothConvolutionOperator
open LocalHarmonicAnalysis.GelfandKazhdan (dual_ext)
theorem int_split {H A ι : Type} [Fintype ι] {B : ι → Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H]
    [Group A] [TopologicalSpace A] [MeasurableSpace A] [LG A] [∀ i, Group (B i)] [∀ i, TopologicalSpace (B i)]
    [∀ i, MeasurableSpace (B i)] [∀ i, LG (B i)] (e : H ≃ₜ* A × ∀ i, B i) (mf : Measure H) [IsTwoSidedHaarMeasure mf]
    (μ : ∀ i, Measure (B i)) [∀ i, IsTwoSidedHaarMeasure (μ i)] (m0 : Measure A) [IsTwoSidedHaarMeasure m0] : ∃ c0 : ℝ, 0 < c0 ∧
    ∀ (a : A → ℂ) (b : (∀ i, B i) → ℂ), ∫ g, a (e g).1 * b (e g).2 ∂mf = c0 * ((∫ x, a x ∂m0) * ∫ x, b x ∂(Measure.pi μ)) := by
  have : (mf.map e).IsHaarMeasure := ContinuousMulEquiv.isHaarMeasure_map mf e
  obtain ⟨c, c0p, hc⟩ : ∃ c : NNReal, 0 < c ∧ mf.map e = c • m0.prod (Measure.pi μ) :=
    ⟨_, Measure.haarScalarFactor_pos_of_isHaarMeasure (mf.map e) (m0.prod (Measure.pi μ)),
      Measure.isMulLeftInvariant_eq_smul (mf.map e) (m0.prod (Measure.pi μ))⟩
  refine ⟨c, by exact_mod_cast c0p, fun a b => ?_⟩
  have i1 := integral_map_equiv (μ := mf) e.toHomeomorph.toMeasurableEquiv (fun p => a p.1 * b p.2)
  have i2 : ∫ g, a (e g).1 * b (e g).2 ∂mf = ∫ p, a p.1 * b p.2 ∂(mf.map e) := i1.symm
  refine i2.trans ?_
  rw [hc, integral_smul_nnreal_measure, integral_prod_mul, NNReal.smul_def, Complex.real_smul]
variable {F : Type} [Field F] [NumberField F] {S : Finset (Pl F)} {e : FiniteAdelicGL2 F ≃ₜ* FiniteAdelicGLAwayFrom₂ 2 S × ∀ v : S, GLv (Fin 2) v.1}
theorem integrand (he : IsSpl (n := 2) S e) {τ : Rp (FiniteAdelicGL2 F)} {ρ : ∀ w : Pl F, Rp (GLv (Fin 2) w)}
    (T : MultilinearMap ℂ (fun v : S => (ρ v.1).Y) τ.Y)
    (hT : ∀ y (v : S) g, T (Function.update y v ((ρ v.1).π g (y v))) = τ.π (localToFiniteAdelicGL2 v.1 g) (T y))
    (hfix : ∀ z, ∀ k ∈ IntegralLevelAwayFrom S, τ.π k (T z) = T z) (f : ∀ w : Pl F, GLv (Fin 2) w → ℂ) (l : τ.Y →ₗ[ℂ] ℂ)
    (y : ∀ v : S, (ρ v.1).Y) (g : FiniteAdelicGL2 F) :
    tensorUnramifiedOutside S f g * l (τ.π g (T y)) = one S (e g).1 * ((∏ v : S, f v.1 ((e g).2 v)) *
      (l.compMultilinearMap T) (fun v => (ρ v.1).π ((e g).2 v) (y v))) := by
  have g_eq : g = e.symm ((e g).1, 1) * e.symm (1, (e g).2) := by
    rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul, Prod.mk.eta, ContinuousMulEquiv.symm_apply_apply]
  rw [SimpleTraceFormula.Glob.one_e he g, SimpleTraceFormula.Glob.In]
  by_cases hc : ∀ w ∉ S, cp w g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2)
  · simp only [tensorUnramifiedOutside, if_pos hc, mul_one, one_mul]
    rw [← Finset.prod_coe_sort S]
    congr 1
    · exact Finset.prod_congr rfl fun v _ => by rw [(he g).1 v]
    · have ek : e (e.symm ((e g).1, 1)) = ((e g).1, 1) := ContinuousMulEquiv.apply_symm_apply _ _
      have hk : e.symm ((e g).1, 1) ∈ IntegralLevelAwayFrom S := mem_KS_of_cp (fun w hw => by
          rw [← (he _).1 ⟨w, hw⟩, ek]; rfl) (fun w hw => by
          rw [← (he _).2 w hw, ek]
          change cp w (e g).1.1 ∈ _
          rw [(he g).2 w hw]; exact hc w hw)
      rw [LinearMap.compMultilinearMap_apply]
      congr 1
      nth_rewrite 1 [g_eq]
      rw [map_mul, Module.End.mul_apply, tau_J he T hT, hfix _ _ hk]
  · simp only [tensorUnramifiedOutside, if_neg hc, mul_zero, zero_mul]
end QuaternionJacquetLanglands.TensorProductTraces
namespace QuaternionJacquetLanglands
open TensorProductTraces SimpleTraceFormula.SmoothConvolutionOperator
open LocalHarmonicAnalysis.GelfandKazhdan (dual_ext)
theorem tensorFunctionTrace_holds (sf : SimpleTraceFormula.AdelicGroupProperties) (hF : FlG) : TensorFunctionTrace := by
  intro F _ _ mf μ S hmf hμ
  have s := sf F 2
  have := s.lgF
  have := s.lgS S
  have : ∀ v, LG (GLv (Fin 2) v) := s.hasCompactOpenSubgroupBasis_local
  have : IsTwoSidedHaarMeasure mf := s.uhF mf hmf
  have : ∀ v, IsTwoSidedHaarMeasure (μ v) := fun v => s.localHaarTwoSided v (μ v) (hμ v)
  obtain ⟨e, he⟩ := s.spl S
  let m0 : Measure (FiniteAdelicGLAwayFrom₂ 2 S) := Measure.haar
  have : IsTwoSidedHaarMeasure m0 := s.uhS S m0 inferInstance
  obtain ⟨c0, c0p, hc⟩ := int_split e mf (fun v : S => μ v.1) m0
  have l1 := s.one_locConstCompact S
  let Z : Set (FiniteAdelicGLAwayFrom₂ 2 S) := one S ⁻¹' {1}
  have Zo : IsOpen Z := l1.1.isOpen_fiber 1
  have Z1 : (1 : FiniteAdelicGLAwayFrom₂ 2 S) ∈ Z := by
    change one S 1 = 1
    exact if_pos fun w => by simp [one_mem]
  have Zc : m0 Z < ⊤ := (measure_mono fun k hk => subset_tsupport _ (by
    have : one S k = 1 := hk
    rw [Function.mem_support, this]; exact one_ne_zero)).trans_lt (l1.2.isCompact.measure_lt_top)
  have Zp : 0 < m0.real Z := ENNReal.toReal_pos (Zo.measure_pos m0 ⟨1, Z1⟩).ne' Zc.ne
  have ione : ∫ k, one S k ∂m0 = (m0.real Z : ℂ) := by
    have : one S = Z.indicator (fun _ => (1 : ℂ)) := funext fun k => by
      by_cases h : k ∈ Z
      · rw [Set.indicator_of_mem h]; exact h
      · rw [Set.indicator_of_notMem h]
        unfold one
        refine if_neg fun n => h ?_
        change one S k = 1
        exact if_pos n
    rw [this, integral_indicator_const _ Zo.measurableSet]
    simp
  refine ⟨c0 * m0.real Z, mul_pos c0p Zp, fun f hf => ?_⟩
  have hl : IsLocallyConstantCompactSupport₂ (tensorUnramifiedOutside S f) := by
    have : tensorUnramifiedOutside S f = SimpleTraceFormula.Glob.FiniteTestFunction S f := funext fun g => mul_comm _ _
    rw [this]; exact SimpleTraceFormula.Glob.finiteTestFunction_isLocallyConstantCompactSupport s hf
  refine ⟨hl, fun τ ρ hg ha hL hsph => ?_⟩
  obtain ⟨T, hinj, -, hr, hT⟩ := ((hF F τ hg ha).2.2 ρ hL).1 S hsph
  have hadm : ∀ v, SymplecticTransfer.Admis (ρ v).π := fun v => ((hF F τ hg ha).2.1 v (ρ v) (hL v)).1
  have hfix : ∀ z, ∀ k ∈ IntegralLevelAwayFrom S, τ.π k (T z) = T z := fun z =>
    (hr (T z)).1 ⟨PiTensorProduct.tprod ℂ z, PiTensorProduct.lift.tprod _⟩
  set A := opR mf τ (tensorUnramifiedOutside S f) with hA
  set O : ∀ v : S, Module.End ℂ (ρ v.1).Y := fun v => opR (μ v.1) (ρ v.1) (f v.1) with hO
  have core : ∀ z, A (T z) = ((c0 * m0.real Z : ℝ) : ℂ) • T (fun v => O v (z v)) := fun z => dual_ext fun l => by
    rw [isOp hg.1 hl l, map_smul, smul_eq_mul]
    simp only [integrand he T hT hfix f l z]
    let Ψ : (∀ v : S, GLv (Fin 2) v.1) → ℂ := fun x => (∏ v : S, f v.1 (x v)) *
      (l.compMultilinearMap T) (fun v => (ρ v.1).π (x v) (z v))
    have i3 : ∫ x, Ψ x ∂(Measure.pi fun v : S => μ v.1) = l (T fun v => O v (z v)) :=
      int_multi (fun v : S => ρ v.1) (fun v => (hL v.1).1.1) (fun v : S => f v.1) (fun v => hf v.1 v.2)
        (l.compMultilinearMap T) z
    refine (hc (one S) Ψ).trans ?_
    rw [ione, i3]
    simp only [Complex.ofReal_mul, mul_assoc]
  set M : Module.End ℂ (PiTensorProduct ℂ fun v : S => (ρ v.1).Y) := PiTensorProduct.map O with hM
  have fdA : FiniteDimensional ℂ (LinearMap.range A) := op_fd s.tdF ha hl
  have fdO : ∀ v : S, FiniteDimensional ℂ (LinearMap.range (O v)) := fun v =>
    op_fd SimpleTraceFormula.Iw.localGL_locallyProfinite (hadm v.1) (hf v.1 v.2)
  have fdM : FiniteDimensional ℂ (LinearMap.range M) := fd_map O
  have fd0 : FiniteDimensional ℂ (LinearMap.range (0 : Module.End ℂ (PiTensorProduct ℂ fun v : S => (ρ v.1).Y))) := by
    rw [LinearMap.range_zero]; infer_instance
  have t1 : finiteRankTrace₃ A = finiteRankTrace₃ (((c0 * m0.real Z : ℝ) : ℂ) • M) := finiteRank_trace_eq_of_injective (PiTensorProduct.lift T) hinj A _
    (fun x => (hr _).2 fun k hk => (op_fix hg.1 hl (biInv_KS_tenS S f) hk x).1) fun t => by
    induction t using PiTensorProduct.induction_on with
    | smul_tprod r z =>
      simp only [map_smul, LinearMap.smul_apply, PiTensorProduct.lift.tprod, hM, PiTensorProduct.map_tprod, core]
    | add a b ha hb => simp only [map_add, ha, hb]
  have t2 := finiteRankTrace_smul_add (A := M) (B := 0) ((c0 * m0.real Z : ℝ) : ℂ)
  rw [add_zero, finiteRankTrace_zero, add_zero] at t2
  rw [trR, ← hA, t1, t2, hM, finiteRank_trace_piTensorProduct_map O, ← Finset.prod_coe_sort S]
  rfl
end QuaternionJacquetLanglands
end
end
