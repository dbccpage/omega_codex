import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.StrongApproximation
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.GeneralLinearStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.UnipotentQuotient
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductFormula
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {b0 : ℝ}
abbrev LocalFunctionFamily₅ (S0 : Finset (Pl F)) (n : ℕ) := (v : Pf F S0) → GL (Fin n) (Fv F v.1) → ℂ
def Datum.Pure (φ : Datum F S0 n b0) (ψ : GlobalAddCharacter F S0) (W : LocalFunctionFamily₅ S0 n) : Prop :=
  (∀ v, W v ∈ φ.P ψ v) ∧ ∀ᶠ v in cofinite, IsNormalizedSphericalGL (W v)
theorem IsNormalizedSphericalGL.apply_K {v : Pl F} {W : GL (Fin n) (Fv F v) → ℂ} (h : IsNormalizedSphericalGL W) {k}
    (hk : k ∈ IntegralGLSubgroup v (Fin n)) : W k = 1 := by
  have := congrFun (h.2 k hk) 1
  rw [rightTranslate_apply₂, one_mul] at this
  exact this.trans h.1
theorem eventually_whittaker_finiteAdeleEval_eq_one {W : LocalFunctionFamily₅ S0 n} (hW : ∀ᶠ v in cofinite, IsNormalizedSphericalGL (W v)) (a : FiniteAdelicGL₅ F S0 n) :
    ∀ᶠ v in cofinite, W v (GeneralLinearGroup.map (finiteAdeleEval v) a) = 1 := by
  filter_upwards [hW, eventually_map_finiteAdeleEval_mem_integralGL a] with v h1 h2 using h1.apply_K h2
theorem finite_mulSupport_localFactors {W : LocalFunctionFamily₅ S0 n} (hW : ∀ᶠ v in cofinite, IsNormalizedSphericalGL (W v)) (a : FiniteAdelicGL₅ F S0 n) :
    (Function.mulSupport fun v => W v (GeneralLinearGroup.map (finiteAdeleEval v) a)).Finite := eventually_whittaker_finiteAdeleEval_eq_one hW a
theorem rightTranslate_pureTensor₂ (h : FiniteAdelicGL₅ F S0 n) (W : LocalFunctionFamily₅ S0 n) :
    rt h (whittakerEulerProduct W) = whittakerEulerProduct fun v => rt (GeneralLinearGroup.map (finiteAdeleEval v) h) (W v) := by
  funext a; simp only [whittakerEulerProduct, rightTranslate_apply₂, map_mul]
theorem eventually_spherical_rightTranslate₂ {W : LocalFunctionFamily₅ S0 n} (hW : ∀ᶠ v in cofinite, IsNormalizedSphericalGL (W v)) (h : FiniteAdelicGL₅ F S0 n) :
    ∀ᶠ v in cofinite, IsNormalizedSphericalGL (rt (GeneralLinearGroup.map (finiteAdeleEval v) h) (W v)) := by
  filter_upwards [hW, eventually_map_finiteAdeleEval_mem_integralGL h] with v h1 h2
  rw [h1.2 _ h2]; exact h1
variable {φ : Datum F S0 n b0} {ψ : GlobalAddCharacter F S0}
theorem Datum.Pure.rt {W : LocalFunctionFamily₅ S0 n} (hW : φ.Pure ψ W) (h : FiniteAdelicGL₅ F S0 n) :
    φ.Pure ψ fun v => rt (GeneralLinearGroup.map (finiteAdeleEval v) h) (W v) :=
  ⟨fun v => Fam.rInv_whittakerModel _ _ _ _ (hW.1 v), eventually_spherical_rightTranslate₂ hW.2 h⟩
theorem Datum.Pure.mem {W : LocalFunctionFamily₅ S0 n} (hW : φ.Pure ψ W) : whittakerEulerProduct W ∈ φ.Pif ψ :=
  Submodule.subset_span ⟨W, hW.1, hW.2, rfl⟩
theorem Datum.Pif_eq : φ.Pif ψ = Submodule.span ℂ (whittakerEulerProduct '' {W | φ.Pure ψ W}) := by
  unfold Datum.Pif; congr 1; ext P
  exact ⟨fun ⟨W, a, b, c⟩ => ⟨W, ⟨a, b⟩, c.symm⟩, fun ⟨W, ⟨a, b⟩, c⟩ => ⟨W, a, b, c.symm⟩⟩
theorem Datum.Pif_ind {p : (FiniteAdelicGL₅ F S0 n → ℂ) → Prop} (h1 : ∀ W, φ.Pure ψ W → p (whittakerEulerProduct W)) (h0 : p 0)
    (ha : ∀ x ∈ φ.Pif ψ, ∀ y ∈ φ.Pif ψ, p x → p y → p (x + y))
    (hs : ∀ (c : ℂ), ∀ x ∈ φ.Pif ψ, p x → p (c • x)) {ξ} (hξ : ξ ∈ φ.Pif ψ) : p ξ := by
  induction hξ using Submodule.span_induction with
  | mem x hx => obtain ⟨W, a, b, rfl⟩ := hx; exact h1 W ⟨a, b⟩
  | zero => exact h0
  | add x y hx hy a b => exact ha x hx y hy a b
  | smul c x hx a => exact hs c x hx a
theorem Datum.exists_pure {Z : Type} [AddCommGroup Z] [Module ℂ Z] (T : (FiniteAdelicGL₅ F S0 n → ℂ) →ₗ[ℂ] Z)
    (h : ∃ ξ ∈ φ.Pif ψ, T ξ ≠ 0) : ∃ W, φ.Pure ψ W ∧ T (whittakerEulerProduct W) ≠ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨ξ, hξ, h⟩ := h
  exact h (Datum.Pif_ind (p := fun ξ => T ξ = 0) hc (map_zero T)
    (fun x _ y _ a b => by rw [map_add, a, b, add_zero]) (fun c x _ a => by rw [map_smul, a, smul_zero]) hξ)
theorem Datum.rightInvariant_finitePartSpace : IsRightInvariantSpace (φ.Pif ψ) := fun h _ hξ =>
  Datum.Pif_ind (p := fun ξ => rt h ξ ∈ φ.Pif ψ) (fun W hW => by rw [rightTranslate_pureTensor₂]; exact (hW.rt h).mem)
    (zero_mem _) (fun _ _ _ _ a b => add_mem a b) (fun c _ _ a => Submodule.smul_mem _ c a) hξ
theorem smooth_pureTensor {W : LocalFunctionFamily₅ S0 n} (hW : ∀ᶠ v in cofinite, IsNormalizedSphericalGL (W v)) (hs : ∀ v, FSmooth (W v)) :
    FSmooth (whittakerEulerProduct W) := by
  refine smooth_of_eventually_rightTranslate_eq ?_
  have h1 : ∀ᶠ j in 𝓝 (1 : FiniteAdelicGL₅ F S0 n), j ∈ KfL S0 (Fin n) 0 :=
    (isOpen_adelicCongruenceGL (by simp)).mem_nhds (one_mem _)
  have h2 : ∀ᶠ j in 𝓝 (1 : FiniteAdelicGL₅ F S0 n), ∀ v ∈ {v | ¬ IsNormalizedSphericalGL (W v)},
      rt (GeneralLinearGroup.map (finiteAdeleEval v) j) (W v) = W v :=
    (eventually_all_finite hW).2 fun v _ =>
      ((hs v).preimage (glMap_cont (continuous_finiteAdeleEval v))).mem_nhds (by simp)
  filter_upwards [h1, h2] with j h1 h2
  rw [rightTranslate_pureTensor₂]; congr 1; funext v
  by_cases h : IsNormalizedSphericalGL (W v)
  · exact h.2 _ (mem_adelicCongruenceGL_zero_iff.1 h1 v)
  · exact h2 v h
theorem loc_fin (ψ : GlobalAddCharacter F S0) (x : Af F S0) :
    (Function.mulSupport fun v => (ψ.loc v (finiteAdeleEval v x) : ℂ)).Finite := by
  have : ∀ᶠ v in cofinite, (ψ.loc v (finiteAdeleEval v x) : ℂ) = 1 := by
    filter_upwards [eventually_norm_finiteAdeleEval_le_one x] with v h
    rw [ψ.loc_triv v _ h]; rfl
  exact this
theorem prod_whittaker_unipotent_mul {W : LocalFunctionFamily₅ S0 n} (hW : ∀ᶠ v in cofinite, IsNormalizedSphericalGL (W v))
    (hs : ∀ v, IsWhittakerFunctionGL (ψ.loc v) (W v)) {u : FiniteAdelicGL₅ F S0 n} (hu : UniT u) (a) :
    whittakerEulerProduct W (u * a) = (∏ᶠ v, (ψ.loc v (finiteAdeleEval v (supA u.val)) : ℂ)) * whittakerEulerProduct W a := by
  unfold whittakerEulerProduct
  rw [← finprod_mul_distrib (loc_fin ψ _) (finite_mulSupport_localFactors hW a)]
  congr 1; funext v
  rw [map_mul, hs v _ (hu.map _), ← superdiagonalSum_map₂]; rfl
section upd
open Classical
theorem sph_update {W : LocalFunctionFamily₅ S0 n} (hW : ∀ᶠ v in cofinite, IsNormalizedSphericalGL (W v)) (v : Pf F S0) (ξ) :
    ∀ᶠ v' in cofinite, IsNormalizedSphericalGL (Function.update W v ξ v') := by
  filter_upwards [hW, ev_ne v] with v' h1 h2
  rwa [Function.update_of_ne h2]
theorem Datum.Pure.update {W : LocalFunctionFamily₅ S0 n} (hW : φ.Pure ψ W) (v : Pf F S0) {ξ} (hξ : ξ ∈ φ.P ψ v) :
    φ.Pure ψ (Function.update W v ξ) := ⟨fun v' => by
  by_cases h : v' = v
  · subst h; rwa [Function.update_self]
  · rw [Function.update_of_ne h]; exact hW.1 v', sph_update hW.2 v ξ⟩
theorem pureTensor_update₂ {W : LocalFunctionFamily₅ S0 n} (hW : ∀ᶠ v in cofinite, IsNormalizedSphericalGL (W v)) (v : Pf F S0) (ξ) (a) :
    whittakerEulerProduct (Function.update W v ξ) a =
      ξ (GeneralLinearGroup.map (finiteAdeleEval v) a) * whittakerEulerProduct (Function.update W v 1) a := by
  unfold whittakerEulerProduct
  rw [← mul_finprod_cond_ne v (finite_mulSupport_localFactors (sph_update hW v ξ) a),
    ← mul_finprod_cond_ne v (finite_mulSupport_localFactors (sph_update hW v 1) a)]
  simp only [Function.update_self, Pi.one_apply, one_mul]
  congr 1
  exact finprod_congr fun v' => finprod_congr fun h => by simp only [Function.update_of_ne h]
def tensorExtendAtPlace (W : LocalFunctionFamily₅ S0 n) (v : Pf F S0) : (GL (Fin n) (Fv F v.1) → ℂ) →ₗ[ℂ] (FiniteAdelicGL₅ F S0 n → ℂ) where
  toFun ξ a := ξ (GeneralLinearGroup.map (finiteAdeleEval v) a) * whittakerEulerProduct (Function.update W v 1) a
  map_add' _ _ := funext fun _ => add_mul _ _ _
  map_smul' _ _ := funext fun _ => mul_assoc _ _ _
theorem tensorExtendAtPlace_eq_pureTensor_update {W : LocalFunctionFamily₅ S0 n} (hW : ∀ᶠ v in cofinite, IsNormalizedSphericalGL (W v)) (v : Pf F S0) (ξ) :
    tensorExtendAtPlace W v ξ = whittakerEulerProduct (Function.update W v ξ) := funext fun a => (pureTensor_update₂ hW v ξ a).symm
theorem tensorExtendAtPlace_self {W : LocalFunctionFamily₅ S0 n} (hW : ∀ᶠ v in cofinite, IsNormalizedSphericalGL (W v)) (v : Pf F S0) :
    tensorExtendAtPlace W v (W v) = whittakerEulerProduct W := by rw [tensorExtendAtPlace_eq_pureTensor_update hW, Function.update_eq_self]
theorem Datum.Pure.tensorExtendAtPlace_mem {W : LocalFunctionFamily₅ S0 n} (hW : φ.Pure ψ W) (v : Pf F S0) {ξ} (hξ : ξ ∈ φ.P ψ v) :
    tensorExtendAtPlace W v ξ ∈ φ.Pif ψ := by rw [tensorExtendAtPlace_eq_pureTensor_update hW.2]; exact (hW.update v hξ).mem
theorem rightTranslate_embP_prod_whittaker (W : LocalFunctionFamily₅ S0 n) (v : Pf F S0) (g) :
    rt (localToFiniteAdelicGL₂ v g) (whittakerEulerProduct W) = whittakerEulerProduct (Function.update W v (rt g (W v))) := by
  rw [rightTranslate_pureTensor₂]; congr 1; funext v'
  by_cases h : v' = v
  · subst h; rw [Function.update_self, (finitePlaceEmbeddingGL_spec _ g).1]
  · rw [Function.update_of_ne h, (finitePlaceEmbeddingGL_spec v g).2 v' h, rightTranslate_one₃]
theorem rightTranslate_embP_extL (W : LocalFunctionFamily₅ S0 n) (v : Pf F S0) (g ξ) :
    rt (localToFiniteAdelicGL₂ v g) (tensorExtendAtPlace W v ξ) = tensorExtendAtPlace W v (rt g ξ) := by
  funext a
  have := congrFun (rightTranslate_embP_prod_whittaker (Function.update W v 1) v g) a
  rw [Function.update_self, Function.update_idem] at this
  show ξ _ * rt (localToFiniteAdelicGL₂ v g) (whittakerEulerProduct _) a = ξ _ * _
  rw [this, map_mul, (finitePlaceEmbeddingGL_spec v g).1]; rfl
end upd
theorem Datum.exists_pure_one (e7 : StandardModuleWhittakerExistence F n) (φ : Datum F S0 n b0) (ψ : GlobalAddCharacter F S0) :
    ∃ W, φ.Pure ψ W ∧ whittakerEulerProduct W 1 ≠ 0 := by
  have : ∀ v, ∃ W ∈ φ.P ψ v, W 1 ≠ 0 ∧ ((φ.fam v).Unr → Unram v.1 (ψ.loc v) → IsNormalizedSphericalGL W) := fun v => by
    obtain ⟨⟨W, h, h'⟩, h2⟩ := e7 v.1 (ψ.loc v) (φ.fam v) (φ.z v) (ψ.loc_cont v) (ψ.ne v)
    by_cases hu : (φ.fam v).Unr ∧ Unram v.1 (ψ.loc v)
    · obtain ⟨W, h, -, k, e, -⟩ := h2 hu.1 (φ.lang v)
      exact ⟨W, h, by rw [e hu.2]; exact one_ne_zero, fun _ _ => ⟨e hu.2, k⟩⟩
    · exact ⟨W, h, h', fun a b => absurd ⟨a, b⟩ hu⟩
  choose W h1 h2 h3 using this
  have hs : ∀ᶠ v in cofinite, IsNormalizedSphericalGL (W v) := by
    filter_upwards [φ.unr, ψ.unram] with v a b using h3 v a b
  refine ⟨W, ⟨h1, hs⟩, ?_⟩
  rw [whittakerEulerProduct, finprod_eq_prod _ (finite_mulSupport_localFactors hs 1)]
  exact Finset.prod_ne_zero_iff.2 fun v _ => by rw [map_one]; exact h2 v
theorem Datum.fsmooth_Pif {ξ} (hξ : ξ ∈ φ.Pif ψ) : FSmooth ξ :=
  Datum.Pif_ind (fun W hW => smooth_pureTensor hW.2 fun v => Fam.fSmooth_of_mem_whittakerModel (hW.1 v)) FSmooth.zero
    (fun _ _ _ _ a b => a.add b) (fun c _ _ a => a.smul c) hξ
theorem Datum.whittaker_equivariant_of_mem_finitePartSpace {ξ} (hξ : ξ ∈ φ.Pif ψ) {u : FiniteAdelicGL₅ F S0 n} (hu : UniT u) (a) :
    ξ (u * a) = (∏ᶠ v, (ψ.loc v (finiteAdeleEval v (supA u.val)) : ℂ)) * ξ a :=
  Datum.Pif_ind (p := fun ξ => ξ (u * a) = _ * ξ a)
    (fun W hW => prod_whittaker_unipotent_mul hW.2 (fun v => Fam.isWhittakerFunctionGL_of_mem_WM (hW.1 v)) hu a) (by simp)
    (fun _ _ _ _ a b => by simp only [Pi.add_apply, a, b, mul_add])
    (fun c _ _ a => by simp only [Pi.smul_apply, a, smul_eq_mul]; ring) hξ
theorem stPif (e7 : StandardModuleWhittakerExistence F n) : FiniteWhittakerSpaceProperties F S0 n := fun _ ψ φ =>
  ⟨Datum.rightInvariant_finitePartSpace, fun _ h => ⟨Datum.fsmooth_Pif h, fun _ a hu => Datum.whittaker_equivariant_of_mem_finitePartSpace h hu a⟩, by
    obtain ⟨W, h, h'⟩ := φ.exists_pure_one e7 ψ
    exact ⟨_, h.mem, h'⟩⟩
end SymplecticTransfer
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {b0 : ℝ}
open CellEstimates.MirabolicSeriesAndConstantTerms
attribute [local instance] algebraPlaceProduct
variable {m : ℕ}
def evalRealPlace (w : InfinitePlace F) : RR F S0 →+* ℝ := (Pi.evalRingHom _ w).comp (RingHom.fst _ _)
def evalFinitePlace (v : S0) : RR F S0 →+* Fv F v.1 :=
  (Pi.evalRingHom (fun v : S0 => Fv F v.1) v).comp (RingHom.snd _ _)
def siegelLeviHom : GL (Fin n) (RR F S0) →* SAdicSymplecticGroup F S0 n :=
  (MonoidHom.pi fun w => siegelLeviHom₂.comp (GeneralLinearGroup.map (evalRealPlace w))).prod
    (MonoidHom.pi fun v => siegelLeviHom₂.comp (GeneralLinearGroup.map (evalFinitePlace v)))
theorem siegelLeviHom_cont : Continuous (siegelLeviHom : GL (Fin n) (RR F S0) → _) :=
  (continuous_pi fun w => continuous_siegelLevi₂.comp (glMap_cont (f := evalRealPlace w)
    ((continuous_apply w).comp continuous_fst))).prodMk
  (continuous_pi fun v => continuous_siegelLevi₂.comp (glMap_cont (f := evalFinitePlace v)
    ((continuous_apply v).comp continuous_snd)))
theorem siegelLeviMatrix_map {R : Type} [Field R] (f : F →+* R) (a : GL (Fin n) F) :
    (siegelLeviBlockMatrix a).map f = (mS (GeneralLinearGroup.map f a)).val := by
  rw [siegelLevi_val, ← map_inv]
  ext (i | i) (j | j) <;> first | rfl | exact map_zero f
theorem semilocalWhittaker_eq_semilocalProductFunction (wre : InfinitePlace F → Mat n ℝ → ℂ) (wS : (v : S0) → Mat n (Fv F v) → ℂ)
    (a : GL (Fin n) F) (g) : wR wre wS (siegelLeviBlockMatrix a) g = semilocalProductFunction wre wS (siegelLeviHom (glAlgebraMap (RR F S0) a) * g) := by
  simp only [wR, semilocalProductFunction, siegelLeviMatrix_map]; rfl
def x1psi0 (ψ : GlobalAddCharacter F S0) : AddChar (RR F S0 × Af F S0) ℂ where
  toFun x := ψ.rr x.1 * ψ.af x.2
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by simp only [Prod.fst_add, Prod.snd_add, ψ.semilocalChar_add, ψ.finiteAdelicChar_add]; ring
theorem isPsi_standard_character (ψ : GlobalAddCharacter F S0) : IsPsi F (x1psi0 ψ) := by
  refine ⟨fun h => ?_, (ψ.continuous_semilocalChar.comp continuous_fst).mul (ψ.continuous_finiteAdelicChar.comp continuous_snd),
    fun x => ?_, ψ.semilocalChar_mul_finiteAdelicChar_eq_one⟩
  · classical
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    have := DFunLike.congr_fun h ((Pi.single w (2 * ψ.α w)⁻¹, 0), 0)
    change ψ.rr _ * ψ.af _ = 1 at this
    rw [GlobalAddCharacter.finiteAdelicChar_zero, mul_one, GlobalAddCharacter.rr, Finset.prod_eq_single w (fun w' _ h => by
      simp [Pi.single_eq_of_ne h]) (by simp)] at this
    have e : ψ.α w * (2 * ψ.α w)⁻¹ = 2⁻¹ := by have := ψ.neR w; field_simp
    simp only [Pi.single_eq_same, GlobalAddCharacter.re, e, Pi.zero_apply, AddChar.map_zero_eq_one, Circle.coe_one,
      Finset.prod_const_one, mul_one] at this
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((2⁻¹ : ℝ) : ℂ) = Real.pi * Complex.I by
      push_cast; ring, Complex.exp_pi_mul_I] at this
    norm_num at this
  · show ‖ψ.rr _ * ψ.af _‖ = 1
    rw [norm_mul, ψ.norm_semilocalChar₂, ψ.norm_finiteAdelicChar, one_mul]
def toPlacewiseVector (x : Fin n → RR F S0) : Rn F S0 n := (fun w i => (x i).1 w, fun v i => (x i).2 v)
theorem toPlacewiseVector_cont : Continuous (toPlacewiseVector : (Fin n → RR F S0) → _) := by unfold toPlacewiseVector; fun_prop
theorem x1dense_ne (hd : DenseRange (emb S0 : (Fin (m + 1) → F) → Rn F S0 (m + 1)))
    (f g : (Fin (m + 1) → RR F S0) → ℂ) (hf : ContinuousOn f Set.univ) (hg : ContinuousOn g Set.univ)
    (h : ∀ r : Fin (m + 1) → F, r ≠ 0 → f (fun i => algebraMap F _ (r i)) =
      g (fun i => algebraMap F _ (r i))) : Set.EqOn f g Set.univ := by
  have h1 : DenseRange fun (r : Fin (m + 1) → F) (i : Fin (m + 1)) => algebraMap F (RR F S0) (r i) :=
    DenseRange.comp (g := fun (y : Rn F S0 (m + 1)) (i : Fin (m + 1)) =>
      ((fun w => y.1 w i, fun v => y.2 v i) : RR F S0))
      (Function.Surjective.denseRange fun x => ⟨toPlacewiseVector x, rfl⟩) hd (by fun_prop)
  have : (𝓝[≠] (0 : Fin (m + 1) → RR F S0)).NeBot := by
    refine Tendsto.neBot (f := fun t : ℝ => fun _ => ((fun _ => t, 0) : RR F S0)) (x := 𝓝[≠] 0) ?_
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
      (Continuous.tendsto' (by fun_prop) _ _ rfl), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht e
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    exact ht (congrFun (congrArg Prod.fst (congrFun e 0)) w)
  intro x _
  refine congrFun (Continuous.ext_on (Dense.sdiff_singleton h1 0) (continuousOn_univ.1 hf)
    (continuousOn_univ.1 hg) ?_) x
  rintro _ ⟨⟨r, rfl⟩, hr⟩
  refine h r ?_
  rintro rfl
  exact hr (funext fun i => map_zero _)
theorem exists_cosEquiv {Rep : (Fin (m + 1) → F) → Set (GL (Fin (m + 1)) F)} (hR : IsReps Rep) (r) :
    ∃ e : Rep r ≃ Cos m F r, ∀ a, ∃ δ ∈ NN (m + 1) F, (e a).1.out = δ * a.1 := by
  have he : lastBasisVector (m + 1) F = ee m F := eA_succ_eq_single_last m
  let f : Rep r → Cos m F r := fun a => ⟨Quotient.mk _ a.1, by
    obtain ⟨δ, hδ, e⟩ := out_mk a.1
    rw [e, lastBasisRow_vecMul_unipotent_mul hδ, ← he]; exact (hR r).1 _ a.2⟩
  refine ⟨Equiv.ofBijective f ⟨fun a b h => ?_, fun y => ?_⟩, fun a => out_mk a.1⟩
  · have h' := QuotientGroup.rightRel_apply.1 (Quotient.exact (congrArg Subtype.val h))
    obtain ⟨c, -, hc⟩ := (hR r).2 b.1 ((hR r).1 _ b.2)
    exact Subtype.ext ((hc a.1 ⟨a.2, _, upperUni_iff.2 (mem_unipotentGroup_iff_unitriangular.1 h'), by
      rw [← Units.val_mul, inv_mul_cancel_right]⟩).trans
      (hc b.1 ⟨b.2, _, upperUni_iff.2 UniT.one, by simp⟩).symm)
  · obtain ⟨a, ⟨ha, ν, hν, e⟩, -⟩ := (hR r).2 y.1.out (by rw [he]; exact y.2)
    refine ⟨⟨a, ha⟩, Subtype.ext ?_⟩
    rw [← Quotient.out_eq y.1]
    refine Quotient.sound (QuotientGroup.rightRel_apply.2 (mem_unipotentGroup_iff_unitriangular.2 (upperUni_iff.1 ?_)))
    rwa [Units.val_mul, e, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.mul_one]
variable {ψ : GlobalAddCharacter F S0} {φ : Datum F S0 (m + 1) b0}
def BasicIdentityHypotheses.ChosenExtensionFunction (h : BasicIdentityHypotheses ψ φ) (ξ : φ.Pif ψ) : Rn F S0 (m + 1) → SAdicSymplecticGroup F S0 (m + 1) → ℝ → ℂ :=
  (h.ext ξ.1 ξ.2).choose_spec.choose
def BasicIdentityHypotheses.obj (h : BasicIdentityHypotheses ψ φ) : Obj m (RR F S0) (Af F S0) (SAdicSymplecticGroup F S0 (m + 1)) (φ.Pif ψ) where
  ψ₀ := x1psi0 ψ
  m := siegelLeviHom
  Pi := Datum.rightInvariant_finitePartSpace.rep
  Lam := LinearMap.proj 1 ∘ₗ (φ.Pif ψ).subtype
  w := semilocalProductFunction h.wre h.wS
  k := h.k
  aR := ⟨⟨fun x => semilocalAbs F S0 x.val, semilocalAbs_one⟩, fun _ _ => semilocalAbs_mul _ _⟩
  af := ⟨⟨fun x => finiteAdelicAbs F S0 x.val, finiteAdelicAbs_one⟩, fun x y => finiteAdelicAbs_mul x.isUnit y.isUnit⟩
  C x g ξ u := h.ChosenExtensionFunction ξ (toPlacewiseVector x) g u
variable (h : BasicIdentityHypotheses ψ φ)
theorem BasicIdentityHypotheses.hL : ∀ υ ∈ NN (m + 1) (Af F S0), ∀ ξ, h.obj.Lam (h.obj.Pi υ ξ) =
    unipotentGenericCharacter (fun x => h.obj.ψ₀ (0, x)) υ * h.obj.Lam ξ := fun υ hυ ξ => by
  have := Datum.whittaker_equivariant_of_mem_finitePartSpace ξ.2 (mem_unipotentGroup_iff_unitriangular.1 hυ) 1
  rw [unipotentCharacter_eq_superdiagonalSum]
  show ξ.1 (1 * υ) = ψ.rr 0 * ψ.af _ * ξ.1 1
  rw [one_mul, GlobalAddCharacter.semilocalChar_zero, one_mul, ← mul_one υ, this, mul_one]; rfl
theorem BasicIdentityHypotheses.hw : ∀ υ ∈ NN (m + 1) (RR F S0), ∀ g, h.obj.w (h.obj.m υ * g) =
    unipotentGenericCharacter (fun x => h.obj.ψ₀ (x, 0)) υ * h.obj.w g := fun υ hυ g => by
  have hu := mem_unipotentGroup_iff_unitriangular.1 hυ
  have := h.w_N (siegelLeviHom υ, 1) (mem_adelicRadicalSp_iff_unipotentRadicalSp.2 ⟨fun w => siegelLevi_mem_unipotentRadical_wtB_iff.2 (hu.map (evalRealPlace w)),
    fun v => siegelLevi_mem_unipotentRadical_wtB_iff.2 (hu.map (evalFinitePlace v)), one_mem _⟩) g
  refine this.trans ?_
  rw [unipotentCharacter_eq_superdiagonalSum, GlobalAddCharacter.N_eq, genericCharacterArg_one]
  congr 3
  refine Prod.ext (funext fun w => ?_) (funext fun v => ?_)
  · exact (genericCharacterArg_siegelLevi _ _).trans (superdiagonalSum_map₂ (evalRealPlace w) υ.val)
  · exact (genericCharacterArg_siegelLevi _ _).trans (superdiagonalSum_map₂ (evalFinitePlace v) υ.val)
theorem BasicIdentityHypotheses.term_eq (a : GL (Fin (m + 1)) F) (g) (ξ : φ.Pif ψ) (u) : h.obj.term F a g ξ u =
    wR h.wre h.wS (siegelLeviBlockMatrix a) g * (finiteAbsAway S0 a.val.det ^ (1 + ((m + 1 : ℕ) : ℝ) / 2 : ℝ) : ℝ) *
      h.k (u * finiteAbsAway S0 a.val.det) * ξ.1 (GeneralLinearGroup.map (toFiniteAdelesAway F S0) a) := by
  have e : h.obj.detAbsAwayFromPlaces (glAlgebraMap (Af F S0) a) = finiteAbsAway S0 a.val.det := by
    rw [← finiteAdelicAbs_toFiniteAdelesAway, RingHom.map_det]; rfl
  rw [Obj.term, e, semilocalWhittaker_eq_semilocalProductFunction, ex, Nat.cast_succ]
  congr 1
  show ξ.1 (1 * _) = _
  rw [one_mul]; rfl
theorem BasicIdentityHypotheses.term_unipotent_mul {δ} (hδ : δ ∈ NN (m + 1) F) (a g ξ u) :
    h.obj.term F (δ * a) g ξ u = h.obj.term F a g ξ u := by
  rw [CellEstimates.MirabolicSeriesAndConstantTerms.term_eq, map_mul, V_equiv _ h.hL h.hw _ _ _ _ (glAlgebraMap_mem_unitriangular hδ), unipotentGenericCharacter_glAlgebraMap (ψ := h.obj.ψ₀) (isPsi_standard_character ψ).2.2.2,
    one_mul, ← CellEstimates.MirabolicSeriesAndConstantTerms.term_eq]
theorem BasicIdentityHypotheses.hC : ∀ r ≠ 0, ∀ g ξ, ∀ u > 0,
    h.obj.C (fun i => algebraMap F _ (r i)) g ξ u = h.obj.c F r g ξ u := fun r hr g ξ u hu => by
  obtain ⟨e, he⟩ := exists_cosEquiv h.hRep r
  refine ((h.ext ξ.1 ξ.2).choose_spec.choose_spec.2.1 r g u hu).trans ?_
  rw [cr, if_neg hr, leviWhittakerSum, Obj.c, ← e.tsum_eq]
  refine tsum_congr fun a => ?_
  obtain ⟨δ, hδ, h'⟩ := he a
  rw [h', h.term_unipotent_mul hδ, h.term_eq, show siegelLeviBlockMatrix (1 : GL (Fin (m + 1)) F) = 1 by simp [siegelLeviBlockMatrix], mul_one]
theorem BasicIdentityHypotheses.hS : ∀ ξ, ∀ u > 0, ∃ S : SAdicSymplecticGroup F S0 (m + 1) → ℝ, TendstoLocallyUniformly
    (fun (s : Finset (Cos m F (ee m F))) g => ∑ y ∈ s, ‖h.obj.term F y.1.out g ξ u‖) S atTop := by
  intro ξ u hu
  obtain ⟨S, hS⟩ := h.conv ξ.1 ξ.2 u hu
  rw [show lastBasisVector (m + 1) F = ee m F from eA_succ_eq_single_last m] at hS
  obtain ⟨e, he⟩ := exists_cosEquiv h.hRep (ee m F)
  have ht : Tendsto (Finset.map e.symm.toEmbedding) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b.map e.toEmbedding, fun a ha x hx => by
      simpa using ha (Finset.mem_map_of_mem e.toEmbedding hx)⟩
  refine ⟨S, fun U hU x => ?_⟩
  obtain ⟨t, h1, h2⟩ := hS U hU x
  refine ⟨t, h1, (ht.eventually h2).mono fun s hs y hy => ?_⟩
  convert hs y hy using 2
  beta_reduce
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun c _ => ?_
  obtain ⟨δ, hδ, h'⟩ := he (e.symm c)
  rw [e.apply_symm_apply] at h'
  rw [h', h.term_unipotent_mul hδ, h.term_eq]; rfl
theorem BasicIdentityHypotheses.cC (ξ) : ContinuousOn (fun t : (Fin (m + 1) → RR F S0) × SAdicSymplecticGroup F S0 (m + 1) × ℝ =>
    h.obj.C t.1 t.2.1 ξ t.2.2) (Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0) :=
  (h.ext ξ.1 ξ.2).choose_spec.choose_spec.1.comp 
    (f := fun t : (Fin (m + 1) → RR F S0) × SAdicSymplecticGroup F S0 (m + 1) × ℝ => (toPlacewiseVector t.1, t.2))
    ((toPlacewiseVector_cont.comp continuous_fst).prodMk continuous_snd).continuousOn fun _ ht => ht.2.2
end SymplecticTransfer
end
end
