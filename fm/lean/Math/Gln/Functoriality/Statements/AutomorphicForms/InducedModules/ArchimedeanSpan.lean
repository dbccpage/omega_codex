import Gln.Functoriality.Statements.Statements.LanglandsQuotients.GlobalBlocks
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.LocalComponent
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.ArchimedeanPlace
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.SchurTest
import Gln.Functoriality.Statements.AutomorphicForms.FiniteVectors.StandardModules
section
open NumberField Matrix MeasureTheory
open scoped Classical ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.ArchimedeanSpan
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.ShintaniLocalBaseChange LocalHarmonicAnalysis.Lr.B LocalHarmonicAnalysis.Lr.P LocalHarmonicAnalysis.Lr
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent InIndI Fin' IsAdelicLieCompactSubmodule)
open RamanujanSelberg (GK Pl)
theorem prod_span {r : ℕ} {X : Fin r → Type} {S : ∀ i, Set (X i → ℂ)} {φ : ∀ i, X i → ℂ}
    (h : ∀ i, φ i ∈ Submodule.span ℂ (S i)) : (fun l : ∀ i, X i => ∏ i, φ i (l i)) ∈ prods S := by
  choose s a ψ e using fun i => Submodule.mem_span_set'.1 (h i)
  have : (fun l : ∀ i, X i => ∏ i, φ i (l i)) =
      ∑ p : ∀ i, Fin (s i), (∏ i, a i (p i)) • fun l : ∀ i, X i => ∏ i, (ψ i (p i)).1 (l i) := funext fun l => by
    simp only [← e, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.prod_sum, Finset.prod_mul_distrib]
  rw [this]
  exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun i => (ψ i (p i)).2, rfl⟩)
theorem prods_fd {r : ℕ} {X : Fin r → Type} (U : ∀ i, Submodule ℂ (X i → ℂ)) [∀ i, FiniteDimensional ℂ (U i)] :
    FiniteDimensional ℂ (prods fun i => (U i : Set (X i → ℂ))) := by
  choose s hs using fun i => (Module.Finite.iff_fg.1 inferInstance : (U i).FG)
  have : FiniteDimensional ℂ (prods fun i => (s i : Set (X i → ℂ))) := FiniteDimensional.span_of_finite ℂ
    ((Set.finite_range fun (p : ∀ i, s i) (l : ∀ i, X i) => ∏ i, (p i).1 (l i)).subset (by
      rintro _ ⟨φ, a, rfl⟩; exact ⟨fun i => ⟨φ i, a i⟩, rfl⟩))
  refine Submodule.finiteDimensional_of_le (S₂ := prods fun i => (s i : Set (X i → ℂ))) (Submodule.span_le.2 ?_)
  rintro _ ⟨φ, a, rfl⟩
  exact prod_span fun i => (hs i).symm ▸ a i
def ContinuousFunctionSubmodule₅ (X : Type) [TopologicalSpace X] : Submodule ℂ (X → ℂ) where
  carrier := {f | Continuous f}
  zero_mem' := continuous_zero
  add_mem' := fun a b => Continuous.add a b
  smul_mem' := fun c _ a => Continuous.const_smul a c
theorem exists_averaging_operator {H Y : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Group Y] [TopologicalSpace Y]
    [IsTopologicalGroup Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    [μ.IsMulLeftInvariant] (ι : Y →* H) (c : Continuous ι) {G : H → ℂ} (cG : Continuous G) (U : Submodule ℂ (H → ℂ))
    [FiniteDimensional ℂ U] (hU : ∀ y, rt (ι y) G ∈ U) : ∃ S : (H → ℂ) →ₗ[ℂ] (H → ℂ), ∀ h ∈ ContinuousFunctionSubmodule₅ H, S h ∈ U ∧
      (∀ y, S (rt (ι y) h) = rt (ι y) (S h)) ∧ ∀ (X : Type) (T : (H → ℂ) →ₗ[ℂ] (X → ℂ)) x,
        Continuous (fun y => h (ι y⁻¹) * T (rt (ι y) G) x) ∧ T (S h) x = ∫ y, h (ι y⁻¹) * T (rt (ι y) G) x ∂μ := by
  have ct (h : H → ℂ) (hh : Continuous h) (x) : Continuous fun y => h (ι y⁻¹) * G (x * ι y) := by fun_prop
  let S' : ContinuousFunctionSubmodule₅ H →ₗ[ℂ] (H → ℂ) :=
    { toFun := fun h x => ∫ y, h.1 (ι y⁻¹) * G (x * ι y) ∂μ
      map_add' := fun u w => funext fun x => by
        have i (w : ContinuousFunctionSubmodule₅ H) : Integrable (fun y => w.1 (ι y⁻¹) * G (x * ι y)) μ :=
          (ct _ w.2 x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        rw [Pi.add_apply, ← integral_add (i u) (i w)]
        congr 1; funext k
        exact add_mul _ _ _
      map_smul' := fun c w => funext fun x => by
        rw [RingHom.id_apply, Pi.smul_apply, ← integral_smul]
        congr 1; funext k
        exact mul_assoc _ _ _ }
  obtain ⟨S, hS⟩ := S'.exists_extend
  have e (w) (hw : w ∈ ContinuousFunctionSubmodule₅ H) : S w = fun x => ∫ y, w (ι y⁻¹) * G (x * ι y) ∂μ := LinearMap.congr_fun hS ⟨w, hw⟩
  refine ⟨S, fun h hh => ?_⟩
  have hc : Continuous h := hh
  have v (X : Type) := avg (X' := X) μ U (fun y => h (ι y⁻¹) • rt (ι y) G) (fun y => U.smul_mem _ (hU y)) (ct h hh)
  refine ⟨e h hh ▸ (v H).1, fun y => funext fun x => ?_, fun X T x => ⟨?_, ?_⟩⟩
  · rw [e h hh, e (rt (ι y) h) (show Continuous fun g => h (g * ι y) by fun_prop)]
    simp only [rt]
    rw [← integral_mul_left_eq_self _ y]
    congr 1; funext k
    simp [mul_assoc]
  · obtain ⟨s, h1, h2⟩ := interp U
    simp only [fun y => rep (h2 _ (hU y)) T x, rt]
    exact Continuous.mul (by fun_prop) (continuous_finsetSum _ fun t _ => by fun_prop)
  · rw [e h hh]
    refine ((v X).2 T x).trans ?_
    simp
section blocks
variable {𝕜 : Type} [RCLike 𝕜] {r : ℕ} {m : Fin r → ℕ} (h : ∀ i, 0 < m i)
theorem inParabolic_blocks_iff_levi (l : LeviProductGL 𝕜 m) (p) : InP (blks h) (blockOrderIso h) l p ↔ HasLeviBlocks p l :=
  ⟨fun a => ⟨fun x y e => a.1 x y e, a.2⟩, fun a => ⟨fun x y e => a.1 e, a.2⟩⟩
theorem rho_eq (i) : (blks h).rho i = (rho m i : ℝ) := by
  have k (p : Fin r → Prop) [DecidablePred p] :
      (Finset.univ.filter fun a : Fin (∑ i, m i) => p (finSigmaFinEquiv.symm a).1).card = ∑ j with p j, m j := by
    rw [Finset.card_filter, ← finSigmaFinEquiv.sum_comp, Fintype.sum_sigma, Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ => by by_cases e : p j <;> simp [e]
  rw [SymplecticTransfer.Blocks.rho, rho, ← k (i < ·), ← k (· < i)]
  push_cast
  rfl
end blocks
variable {K : Type} [Field K] [NumberField K]
structure Env {𝕜 : Type} [RCLike 𝕜] (J : ∀ n, GLn n 𝕜 →* GK K n) (R : ∀ n, GK K n →* GLn n 𝕜) : Prop where
  plc : PlaceInclusionData J R fun n => UnitaryMaximalCompact 𝕜 (Fin n)
  sm : ∀ n (φ : Fa K n), Fin' φ → ∀ g, SmoothG fun x => φ (g * J n x)
  ab : ∀ n y, abI (adelicDet (J n y)) = nu y
  fin : ∀ n (d : GLFunction n 𝕜), SmoothG d → IsRightTranslationFinite (UnitaryMaximalCompact 𝕜 (Fin n)) d → Fin' fun g : GK K n => d (R n g)
  st : ∀ n (U : Submodule ℂ (Fa K n)), IsAdelicLieCompactSubmodule U → ∀ φ ∈ U, ∀ X, lieDerivativeAlong (J n) X φ ∈ U
theorem smooth_local_orbit_of_smooth {n : ℕ} {𝕜 : Type} [RCLike 𝕜] (j : GLn n 𝕜 →* GK K n) (c0 : RankinSelbergTheory.ArchimedeanMatrixAlgebra₂ K n) (L : (Fin n → Fin n → 𝕜) →L[ℝ] RankinSelbergTheory.ArchimedeanMatrixAlgebra₂ K n)
    (e : ∀ x : GLn n 𝕜, c0 + L x.val = RankinSelbergTheory.rI (j x).1) (hj : ∀ x, (j x).2 = 1) {φ : Fa K n} (h : RankinSelbergTheory.Sm φ)
    (g : GK K n) : SmoothG (fun x : GLn n 𝕜 => φ (g * j x)) := by
  refine ⟨fun x => RankinSelbergTheory.lc φ g (c0 + L x), (h g).comp (contDiff_const.add L.contDiff).contDiffOn fun x hx => ?_, fun x => ?_⟩
  · exact ⟨_, (e (GeneralLinearGroup.mkOfDetNeZero (of x) hx)).symm⟩
  · have e1 : c0 + L (fun a b => x.val a b) = RankinSelbergTheory.rI (j x).1 := e x
    show _ = RankinSelbergTheory.lc φ g (c0 + L (fun a b => x.val a b))
    rw [e1, RankinSelbergTheory.A1.localChart_matrixRealisation]
    have e2 : j x = ((j x).1, 1) := Prod.ext rfl (hj x)
    exact congrArg (fun z => φ (g * z)) e2
theorem env (hF : SmoothKFiniteClosure₂) (hP : PlaceStructureHolds) : AtInfinitePlacesWithProjection (K := K) fun 𝕜 _ J R => Env J R :=
  ⟨fun w => ⟨(hP K).1.1 w, fun n φ h => smooth_local_orbit_of_smooth _ _ (AutomorphicRepComparison.LocalComponent.lR w).toContinuousLinearMap (AutomorphicRepComparison.LocalComponent.eR w) (fun _ => rfl) h.sm,
      fun n y => (RankinSelbergTheory.H.R.ad_jR_eq_norm_det w y).trans (by simp [nu]), fun n => (hF K n).2.2.2.1.1 w, fun n U s φ a => (s φ a).1.1 w⟩,
    fun w => ⟨(hP K).1.2 w, fun n φ h => smooth_local_orbit_of_smooth _ _ (AutomorphicRepComparison.LocalComponent.lC w).toContinuousLinearMap (AutomorphicRepComparison.LocalComponent.eC w) (fun _ => rfl) h.sm,
      fun n y => (RankinSelbergTheory.H.ad_jC_eq_norm_det_sq w y).trans (by simp [nu]), fun n => (hF K n).2.2.2.1.2 w, fun n U s φ a => ((s φ a).1.2 w).1⟩⟩
end InducedModule.ArchimedeanSpan
end
end
section
open NumberField Matrix MeasureTheory
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.ArchimedeanSpan
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.ShintaniLocalBaseChange LocalHarmonicAnalysis.Lr.B LocalHarmonicAnalysis.Lr.P LocalHarmonicAnalysis.Lr
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent InIndI Fin' IsAdelicLieCompactSubmodule)
open RamanujanSelberg (GK Pl)
variable {K : Type} [Field K] [NumberField K] {𝕜 : Type} [RCLike 𝕜] {r : ℕ} {m : Fin r → ℕ}
  {J : ∀ n, GLn n 𝕜 →* GK K n} {R : ∀ n, GK K n →* GLn n 𝕜}
variable (J) in
def LeviEmbedding₂ : LeviProductGL 𝕜 m →* AdelicLevi K m := MonoidHom.pi fun i => (J _).comp (Pi.evalMonoidHom _ i)
variable (R) in
def LeviPlaceProjection : AdelicLevi K m →* LeviProductGL 𝕜 m := MonoidHom.pi fun i => (R _).comp (Pi.evalMonoidHom _ i)
theorem JL_apply₂ (l : LeviProductGL 𝕜 m) (i) : LeviEmbedding₂ J l i = J _ (l i) := rfl
theorem RL_apply₂ (y : AdelicLevi K m) (i) : LeviPlaceProjection R y i = R _ (y i) := rfl
theorem JL_mulSingle (i) (y : GLn (m i) 𝕜) : LeviEmbedding₂ J (Pi.mulSingle i y : LeviProductGL 𝕜 m) = Pi.mulSingle i (J _ y) := funext fun j => by
  by_cases e : j = i
  · subst e; simp [JL_apply₂]
  · simp [JL_apply₂, e]
def DvL (i) (Y : Matrix (Fin (m i)) (Fin (m i)) 𝕜) (F F' : LeviProductGL 𝕜 m → ℂ) : Prop :=
  ∀ l, HasDerivAt (fun t => F (l * Pi.mulSingle i (matrixExpGL Y t))) (F' l) 0
variable (J) in
def LieDerivativeRelation (i) (Y : Matrix (Fin (m i)) (Fin (m i)) 𝕜) (u u' : AdelicLeviFunction K m) : Prop :=
  ∀ y, HasDerivAt (fun t => u (y * LeviEmbedding₂ J (Pi.mulSingle i (matrixExpGL Y t)))) (u' y) 0
variable (J) in
def IntertwinesLeviLieDerivatives (A : Submodule ℂ (LeviProductGL 𝕜 m → ℂ)) (W : (LeviProductGL 𝕜 m → ℂ) →ₗ[ℂ] AdelicLeviFunction K m) : Prop :=
  ∀ F ∈ A, ∀ i Y, ∃ F' ∈ A, DvL i Y F F' ∧ LieDerivativeRelation J i Y (W F) (W F')
variable (J) in
structure TensorDecompositionData (π : ∀ i, Cusp K (Fin (m i))) (A : Submodule ℂ (LeviProductGL 𝕜 m → ℂ)) (W : (LeviProductGL 𝕜 m → ℂ) →ₗ[ℂ] AdelicLeviFunction K m) : Prop where
  mem : ∀ F ∈ A, W F ∈ finiteVectorTensor π
  eqv : ∀ F ∈ A, ∀ c : LeviProductGL 𝕜 m, (∀ i, c i ∈ UnitaryMaximalCompact 𝕜 (Fin (m i))) → W (rt c F) = rt (LeviEmbedding₂ J c) (W F)
  lie : IntertwinesLeviLieDerivatives J A W
theorem hasDerivAt_prod_mul_mulSingle {H : Fin r → Type} [∀ i, Group (H i)] (φ : ∀ i, H i → ℂ) (i) (γ : ℝ → H i) {ψ}
    (h : ∀ g, HasDerivAt (fun t => φ i (g * γ t)) (ψ g) 0) (l : ∀ i, H i) :
    HasDerivAt (fun t => ∏ j, φ j ((l * Pi.mulSingle i (γ t) : ∀ i, H i) j)) (∏ j, Function.update φ i ψ j (l j)) 0 := by
  refine (((h (l i)).mul_const (∏ j ∈ Finset.univ.erase i, φ j (l j))).congr_of_eventuallyEq
    (.of_forall fun t => ?_)).congr_deriv (Eq.symm ?_)
  · simp only
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Pi.mul_apply, Pi.mulSingle_eq_same]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by
      rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hj), mul_one]
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
variable {h : ∀ i, 0 < m i} {π : ∀ i, Cusp K (Fin (m i))} {P : ∀ i, Submodule ℂ (GLFunction (m i) 𝕜)}
theorem exists_tensor_datum (hE : Env J R) (hP : ∀ i, IsGK (P i)) (T : ∀ i, GLFunction (m i) 𝕜 →ₗ[ℂ] Fa K (m i))
    (t : ∀ i, IsGKModuleMap (J _) (P i) (π i).1 (T i) ∧ ∀ f ∈ P i, T i f ∈ (π i).fin) :
    ∃ W, TensorDecompositionData J π (tn (β := blks h) P) W ∧ ∀ φ : ∀ i, GLFunction (m i) 𝕜,
      W (fun l => ∏ i, φ i (l i)) = fun y => ∏ i, T i (φ i) (y i) := by
  obtain ⟨TT, e⟩ := exists_tensor_operator_pi fun i => T i ∘ₗ LinearMap.funLeft ℂ ℂ (J (m i))
  let W : (LeviProductGL 𝕜 m → ℂ) →ₗ[ℂ] AdelicLeviFunction K m := TT ∘ₗ LinearMap.funLeft ℂ ℂ (LeviPlaceProjection R)
  have e' (φ : ∀ i, GLFunction (m i) 𝕜) : W (fun l => ∏ i, φ i (l i)) = fun y => ∏ i, T i (φ i) (y i) :=
    (e fun i g => φ i (R _ g)).trans (funext fun y => Finset.prod_congr rfl fun i _ => congrArg (T i · (y i))
      (funext fun x => congrArg (φ i) (hE.plc.sec _ x)))
  refine ⟨W, ⟨tn_induction (β := blks h) (fun φ a => e' φ ▸ Submodule.subset_span ⟨_, fun i => (t i).2 _ (a i), rfl⟩) (by simp)
    (fun x y a b => by rw [map_add]; exact add_mem a b) fun c x a => by rw [map_smul]; exact Submodule.smul_mem _ c a,
    tn_induction (β := blks h) (fun φ a c hc => ?_) (fun c _ => by rw [map_zero]; exact W.map_zero) (fun x y a b c hc => ?_) fun z x a c hc => ?_, ?_⟩, e'⟩
  · rw [e']
    refine (e' fun i => rt (c i) (φ i)).trans (funext fun l => Finset.prod_congr rfl fun i _ => ?_)
    rw [((t i).1 _ (a i)).2.1 _ (hc i)]; rfl
  · exact (W.map_add (rt c x) (rt c y)).trans (by rw [a c hc, b c hc, map_add]; rfl)
  · exact (W.map_smul z (rt c x)).trans (by rw [a c hc, map_smul]; rfl)
  · exact tn_induction (β := blks h) (fun φ a i Y => ⟨_, prod_mem_tn (β := blks h) (φ := Function.update φ i (lD Y (φ i))) fun j => by
      by_cases c : j = i
      · subst c; rw [Function.update_self]; exact (hP _ _ (a j)).2.2.2 Y
      · rw [Function.update_of_ne c]; exact a j, hasDerivAt_prod_mul_mulSingle φ i _ (hasDerivAt_lD_of_smoothG (hP _ _ (a i)).1 Y), fun y => by
      rw [e', e']
      simp only [JL_mulSingle]
      convert hasDerivAt_prod_mul_mulSingle (fun j => T j (φ j)) i _ (((t i).1 _ (a i)).2.2 Y) y using 3 with j
      by_cases c : j = i
      · subst c; simp only [Function.update_self]
      · simp only [Function.update_of_ne c]⟩)
      (fun i Y => ⟨0, zero_mem _, fun _ => hasDerivAt_const _ _, by rw [map_zero]; exact fun _ => hasDerivAt_const _ _⟩)
      (fun x y a b i Y => let ⟨_, a1, a2, a3⟩ := a i Y; let ⟨_, b1, b2, b3⟩ := b i Y
        ⟨_, add_mem a1 b1, fun l => (a2 l).add (b2 l), by rw [map_add, map_add]; exact fun l => (a3 l).add (b3 l)⟩)
      fun c x a i Y => let ⟨_, a1, a2, a3⟩ := a i Y
        ⟨_, Submodule.smul_mem _ c a1, fun l => (a2 l).const_mul c, by
          rw [map_smul, map_smul]; exact fun l => (a3 l).const_mul c⟩
variable (J π) in
def Spn (A : Submodule ℂ (LeviProductGL 𝕜 m → ℂ)) : Prop := finiteVectorTensor π ≤ Submodule.span ℂ {u | ∃ W, TensorDecompositionData J π A W ∧ ∃ F ∈ A, u = W F}
theorem spn (hE : Env J R) (hP : ∀ i, IsGK (P i)) (u : ∀ i, (π i).fin ⊆ Submodule.span ℂ
    {φ | ∃ T, IsGKModuleMap (J _) (P i) (π i).1 T ∧ (∀ f ∈ P i, T f ∈ (π i).fin) ∧ φ ∈ (P i).map T}) :
    Spn J π (tn (β := blks h) P) := Submodule.span_le.2 (by
  rintro _ ⟨φ, a, rfl⟩
  refine Submodule.span_mono ?_ (prod_span fun i => u i (a i))
  rintro _ ⟨ψ, b, rfl⟩
  choose T t1 t2 f hf e using b
  obtain ⟨W, w, e'⟩ := exists_tensor_datum (h := h) hE hP T fun i => ⟨t1 i, t2 i⟩
  exact ⟨W, w, _, prod_mem_tn (β := blks h) hf, by rw [e']; simp only [e]⟩)
theorem LieDerivativeRelation.uniq {i Y} {u a b : AdelicLeviFunction K m} (p : LieDerivativeRelation J i Y u a) (q : LieDerivativeRelation J i Y u b) : a = b :=
  funext fun y => (p y).unique (q y)
theorem exD {A : Submodule ℂ (LeviProductGL 𝕜 m → ℂ)} (s : Spn J π A) (i) (Y : Matrix (Fin (m i)) (Fin (m i)) 𝕜) :
    ∃ D : AdelicLeviFunction K m →ₗ[ℂ] AdelicLeviFunction K m, ∀ u ∈ finiteVectorTensor π, D u ∈ finiteVectorTensor π ∧ LieDerivativeRelation J i Y u (D u) := by
  have k (u) (hu : u ∈ finiteVectorTensor π) : ∃ u' ∈ finiteVectorTensor π, LieDerivativeRelation J i Y u u' := by
    have := s hu
    clear hu
    induction this using Submodule.span_induction with
    | mem _ e =>
      obtain ⟨W, w, F, hF, rfl⟩ := e
      obtain ⟨F', a, -, b⟩ := w.lie F hF i Y
      exact ⟨_, w.mem _ a, b⟩
    | zero => exact ⟨0, zero_mem _, fun _ => hasDerivAt_const _ _⟩
    | add _ _ _ _ x y =>
      obtain ⟨_, a1, a2⟩ := x
      obtain ⟨_, b1, b2⟩ := y
      exact ⟨_, add_mem a1 b1, fun l => (a2 l).add (b2 l)⟩
    | smul c _ _ x =>
      obtain ⟨_, a1, a2⟩ := x
      exact ⟨_, Submodule.smul_mem _ c a1, fun l => (a2 l).const_mul c⟩
  choose d d1 d2 using k
  let D' : finiteVectorTensor π →ₗ[ℂ] AdelicLeviFunction K m :=
    { toFun := fun u => d u.1 u.2
      map_add' := fun u w => (d2 _ (u + w).2).uniq fun l => (d2 _ u.2 l).add (d2 _ w.2 l)
      map_smul' := fun c w => (d2 _ (c • w).2).uniq fun l => (d2 _ w.2 l).const_mul c }
  obtain ⟨D, e⟩ := D'.exists_extend
  refine ⟨D, fun u hu => ?_⟩
  rw [show D u = d u hu from LinearMap.congr_fun e ⟨u, hu⟩]
  exact ⟨d1 u hu, d2 u hu⟩
theorem JL_mul_comm_of_eq_one (hE : Env J R) (l : LeviProductGL 𝕜 m) {y : AdelicLevi K m} (hy : ∀ i, R _ (y i) = 1) : LeviEmbedding₂ J l * y = y * LeviEmbedding₂ J l :=
  funext fun i => hE.plc.commuteOfEqOne₂ _ _ _ (hy i)
theorem lieDerivativeRelation_map_of_bic (hE : Env J R) (hI : InducedModuleBasicProperties) (h : ∀ i, 0 < m i) {A : Submodule ℂ (LeviProductGL 𝕜 m → ℂ)} (s : Spn J π A) {B} (b : Bic π R B)
    {i Y u u'} (hu : u ∈ finiteVectorTensor π) (d : LieDerivativeRelation J i Y u u') : LieDerivativeRelation J i Y (B u) (B u') := by
  obtain ⟨D, hD⟩ := exD s i Y
  rw [d.uniq (hD u hu).2, b.2 D (fun w hw => ⟨(hD w hw).1, fun y hy => ?_⟩) u hu]
  · exact (hD _ (b.1 u hu)).2
  · refine (hD _ (((hI K r m h π).2.2.2.2.2 w hw).2.2 y fun i => .inl (hy i).1)).2.uniq fun x => ?_
    have := (hD w hw).2 (x * y)
    simp only [rt, mul_assoc, JL_mul_comm_of_eq_one hE _ fun i => (hy i).2] at this ⊢
    exact this
theorem map_rt_JL_of_bic (hE : Env J R) (hI : InducedModuleBasicProperties) (h : ∀ i, 0 < m i) {B} (b : Bic π R B) {c : LeviProductGL 𝕜 m}
    (hc : ∀ i, c i ∈ UnitaryMaximalCompact 𝕜 (Fin (m i))) {u} (hu : u ∈ finiteVectorTensor π) : B (rt (LeviEmbedding₂ J c) u) = rt (LeviEmbedding₂ J c) (B u) :=
  b.2 (rtL (LeviEmbedding₂ J c)) (fun w hw => ⟨((hI K r m h π).2.2.2.2.2 w hw).2.2 _ fun i => .inl (hE.plc.kJ _ _ (hc i)),
    fun y hy => (Loc.rightTranslate_mul_eq _ _ _).symm.trans (JL_mul_comm_of_eq_one hE c (fun i => (hy i).2) ▸ Loc.rightTranslate_mul_eq _ _ _)⟩) u hu
end InducedModule.ArchimedeanSpan
end
end
section
open NumberField Matrix MeasureTheory
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.ArchimedeanSpan
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.ShintaniLocalBaseChange LocalHarmonicAnalysis.Lr.B LocalHarmonicAnalysis.Lr.P LocalHarmonicAnalysis.Lr
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent InIndI Fin' IsAdelicLieCompactSubmodule)
open RamanujanSelberg (GK Pl)
variable {K : Type} [Field K] [NumberField K] {𝕜 : Type} [RCLike 𝕜] {r : ℕ} {m : Fin r → ℕ}
  {J : ∀ n, GLn n 𝕜 →* GK K n} {R : ∀ n, GK K n →* GLn n 𝕜}
variable {π : ∀ i, Cusp K (Fin (m i))} (h : ∀ i, 0 < m i)
abbrev LeviRestrictionMap : GLFunction (∑ i, m i) 𝕜 →ₗ[ℂ] (LeviProductGL 𝕜 m → ℂ) := E (β := blks h) (blockOrderIso h)
abbrev BlockInducedSubmodule (A : Submodule ℂ (LeviProductGL 𝕜 m → ℂ)) : Submodule ℂ (GLFunction (∑ i, m i) 𝕜) := InducedFromLeviSubmodule (β := blks h) (blockOrderIso h) A
abbrev Lo : LeviProductGL 𝕜 m →* GLn (∑ i, m i) 𝕜 := lev (β := blks h) (blockOrderIso h)
abbrev InBlockParabolic (l : LeviProductGL 𝕜 m) (p : GLn (∑ i, m i) 𝕜) : Prop := InP (blks h) (blockOrderIso h) l p
theorem slice_eq_inv_modulus_mul (f : Fa K (∑ i, m i)) (y) : slc f y = (dlt y)⁻¹ * f (adelicBlockDiagonal₂ y) := rfl
theorem lieDeriv_apply_eq_local {n : ℕ} (j : GLn n 𝕜 →* GK K n) (X) (f : Fa K n) (g) : lieDerivativeAlong j X f g = lD X (fun x => f (g * j x)) 1 := by
  simp [lieDerivativeAlong]
variable (hE : Env J R)
include hE
theorem dlt_JL_eq_dl_blks (l : LeviProductGL 𝕜 m) : dlt (LeviEmbedding₂ J l) = dl (blks h) l := by
  rw [dlt, dl, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [JL_apply₂, hE.ab, rho_eq, Complex.ofReal_cpow (nu_pos _).le]; rfl
theorem has_lie {n : ℕ} {f : Fa K n} (hf : Fin' f) (X) (g) :
    HasDerivAt (fun t => f (g * J n (matrixExpGL X t))) (lieDerivativeAlong (J n) X f g) 0 := by
  have := hasDerivAt_lD_of_smoothG (hE.sm n f hf g) X 1
  simp only [one_mul] at this
  rwa [lieDeriv_apply_eq_local]
theorem lie_add {n : ℕ} {f : Fa K n} (hf : Fin' f) (X Y) :
    lieDerivativeAlong (J n) (X + Y) f = lieDerivativeAlong (J n) X f + lieDerivativeAlong (J n) Y f := funext fun g => by
  simp only [Pi.add_apply, lieDeriv_apply_eq_local]
  exact congrFun ((lX (hE.sm n f hf g)).map_add X Y) 1
theorem lie_zero {n : ℕ} {f : Fa K n} : lieDerivativeAlong (J n) 0 f = 0 := funext fun g => by
  have (t : ℝ) : matrixExpGL (0 : Matrix (Fin n) (Fin n) 𝕜) t = 1 := Units.ext (by simp [expG_val])
  simp [lieDerivativeAlong, this]
variable (hG : Grp) (hI : InducedModuleBasicProperties)
include hG hI h
theorem sl_ev {f} (hf : f ∈ globalInducedModule π) {l p} (q : InBlockParabolic h l p) (y : AdelicLevi K m) (g) :
    f (adelicBlockDiagonal₂ y * J _ p * g) = f (adelicBlockDiagonal₂ (y * LeviEmbedding₂ J l) * g) :=
  (hI K r m h π).2.2.1 f hf _ _ ((hG K r m).2.2.2.2.2.2.1 _ _ _ _ ((hG K r m).2.1 y)
    (hE.plc.levJ r m p l ((inParabolic_blocks_iff_levi h l p).1 q))) g
theorem sl_ev' {f} (hf : f ∈ globalInducedModule π) {l p} (q : InBlockParabolic h l p) (y : AdelicLevi K m) :
    f (adelicBlockDiagonal₂ y * J _ p) = dlt y * (dl (blks h) l * slc f (y * LeviEmbedding₂ J l)) := by
  have := sl_ev h hE hG hI hf q y 1
  rw [mul_one, mul_one] at this
  rw [this, ← dlt_JL_eq_dl_blks h hE, ← mul_assoc, ← ((hG K r m).2.2.1 _ _).2.1, slice_eq_inv_modulus_mul,
    mul_inv_cancel_left₀ ((hG K r m).2.2.1 _ 1).2.2]
theorem slice_lieDeriv_eq_zero_of_block_lt {f} (hf : f ∈ globalInducedModule π) {a b} (e : (blks h).blk a < (blks h).blk b) (z : 𝕜) :
    slc (lieDerivativeAlong (J _) (single a b z) f) = 0 := funext fun y => by
  have : lieDerivativeAlong (J _) (single a b z) f (adelicBlockDiagonal₂ y) = 0 := by
    simp only [lieDerivativeAlong, fun t => sl_ev' h hE hG hI hf (exp_N (β := blks h) (blockOrderIso h) e z t) y, deriv_const]
  rw [slice_eq_inv_modulus_mul, this]; simp
theorem slice_lieDeriv_levi_block {f} (hf : f ∈ globalInducedModule π) {i} {a b : Fin (m i)} {z : 𝕜} {u'} (d : LieDerivativeRelation J i (single a b z) (slc f) u') :
    slc (lieDerivativeAlong (J _) (single (blockOrderIso h i a).1 (blockOrderIso h i b).1 z) f) =
      lD (single a b z) (nuCpow ((blks h).rho i)) 1 • slc f + u' := funext fun y => by
  have := ((hasDerivAt_lD_of_smoothG (smoothG_nuCpow (𝕜 := 𝕜) ((blks h).rho i)) (single a b z) 1).mul (d y)).const_mul (dlt y)
  have e : lieDerivativeAlong (J _) (single (blockOrderIso h i a).1 (blockOrderIso h i b).1 z) f (adelicBlockDiagonal₂ y) = _ :=
    HasDerivAt.deriv (this.congr_of_eventuallyEq (.of_forall fun t => by
      simp only [Pi.mul_apply]
      rw [← lev_exp (β := blks h), sl_ev' h hE hG hI hf (lev_P (β := blks h) (blockOrderIso h) _), leviModulus_mulSingle, one_mul]))
  rw [slice_eq_inv_modulus_mul, e, inv_mul_cancel_left₀ ((hG K r m).2.2.1 _ 1).2.2]
  simp [expG_zero]
theorem slice_lieDeriv_eq_leviRestrictionMap {A : Submodule ℂ (LeviProductGL 𝕜 m → ℂ)} {W : (LeviProductGL 𝕜 m → ℂ) →ₗ[ℂ] AdelicLeviFunction K m} (H : IntertwinesLeviLieDerivatives J A W) {F} (hF : F ∈ BlockInducedSubmodule h A)
    {f} (hf : f ∈ globalInducedModule π) (e : ∀ c ∈ UnitaryMaximalCompact 𝕜 (Fin (∑ i, m i)), slc (rt (J _ c) f) = W (LeviRestrictionMap h (rt c F))) (X) :
    slc (lieDerivativeAlong (J _) X f) = W (LeviRestrictionMap h (lD X F)) := by
  have ff : Fin' f := (((hI K r m h π).1 f).1 hf).1
  have e1 : slc f = W (LeviRestrictionMap h F) := by
    have := e 1 (one_mem _)
    rwa [map_one, show rt 1 f = f from funext fun g => congrArg f (mul_one g),
      show rt 1 F = F from funext fun g => congrArg F (mul_one g)] at this
  let Q (X) := slc (lieDerivativeAlong (J _) X f) = W (LeviRestrictionMap h (lD X F))
  have ad (X Y) (a : Q X) (b : Q Y) : Q (X + Y) := by
    simp only [Q]
    rw [show lD (X + Y) F = lD X F + lD Y F from (lX hF.1).map_add X Y, lie_add hE ff, map_add, map_add, map_add, a, b]
  have z : Q 0 := by
    simp only [Q]
    rw [show lD 0 F = 0 from (lX hF.1).map_zero, lie_zero hE]; simp
  have N {a b} (e : (blks h).blk a < (blks h).blk b) (z : 𝕜) : Q (single a b z) := by
    simp only [Q]
    rw [slice_lieDeriv_eq_zero_of_block_lt h hE hG hI hf e, E_N hF.2.2.1 e, map_zero]
  have S (Y) (s : Yᴴ = -Y) : Q Y := funext fun y => by
    have : FiniteDimensional ℂ (sK F) := hF.2.1
    obtain ⟨-, b⟩ := dif (X' := AdelicLevi K m) (sK F) (fun t => rt (matrixExpGL Y t) F) (fun t => rightTranslate_mem_span_translates F (sk_K s t)) (hasDerivAt_lD_of_smoothG hF.1 Y)
    have := b (W ∘ₗ LeviRestrictionMap h) y
    simp only [LinearMap.comp_apply, fun t => (e _ (sk_K s t)).symm] at this
    exact ((has_lie hE ff Y (adelicBlockDiagonal₂ y)).const_mul (dlt y)⁻¹).unique this
  rw [matrix_eq_sum_single X]
  refine Finset.sum_induction _ Q ad z fun a _ => Finset.sum_induction _ Q ad z fun b _ => ?_
  generalize X a b = z
  rcases lt_trichotomy ((blks h).blk a) ((blks h).blk b) with e | e | e
  · exact N e z
  · obtain ⟨j, a, rfl⟩ := ex_o (β := blks h) (blockOrderIso h) a
    obtain ⟨j', b, rfl⟩ := ex_o (β := blks h) (blockOrderIso h) b
    obtain rfl : j = j' := by rwa [blk_o (β := blks h), blk_o (β := blks h)] at e
    obtain ⟨F', a1, a2, a3⟩ := H _ (Id_E hF) j (single a b z)
    simp only [Q]
    rw [E_L (β := blks h) a2, slice_lieDeriv_levi_block h hE hG hI hf (e1 ▸ a3), map_add, map_smul, e1]
  · rw [← sub_add_cancel (single a b z) (single b a (star z))]
    exact ad _ _ (S _ (by simp [conjTranspose_single])) (N e _)
end InducedModule.ArchimedeanSpan
end
end
section
open NumberField Matrix MeasureTheory
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.ArchimedeanSpan
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.ShintaniLocalBaseChange LocalHarmonicAnalysis.Lr.B LocalHarmonicAnalysis.Lr.P LocalHarmonicAnalysis.Lr
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent InIndI Fin' IsAdelicLieCompactSubmodule)
open RamanujanSelberg (GK Pl)
variable {K : Type} [Field K] [NumberField K] {𝕜 : Type} [RCLike 𝕜] {r : ℕ} {m : Fin r → ℕ}
  {J : ∀ n, GLn n 𝕜 →* GK K n} {R : ∀ n, GK K n →* GLn n 𝕜}
variable {π : ∀ i, Cusp K (Fin (m i))} (h : ∀ i, 0 < m i) {A : Submodule ℂ (LeviProductGL 𝕜 m → ℂ)}
theorem exists_induced_slice_translate_eq (hX : InducedSectionExtension) (h : ∀ i, 0 < m i) {ι : Type} [Fintype ι] (c : ι → Fa K (∑ i, m i)) (u : ι → AdelicLeviFunction K m)
    (a : ∀ a, Fin' (c a) ∧ u a ∈ finiteVectorTensor π) (ψ : GK K (∑ i, m i) → AdelicLeviFunction K m) (e : ∀ k ∈ StandardMaximalCompactAdelic K _, ψ k = ∑ a, c a k • u a)
    (q : ∀ κ ∈ StandardMaximalCompactAdelic K _, ∀ y, HasAdelicLeviComponent κ y → ∀ k ∈ StandardMaximalCompactAdelic K _, ψ (κ * k) = rt y (ψ k)) :
    ∃ f ∈ globalInducedModule π, ∀ k ∈ StandardMaximalCompactAdelic K _, slc (rt k f) = ψ k := by
  let t := (Fintype.equivFin ι).symm
  have e' (k) (hk : k ∈ StandardMaximalCompactAdelic K _) : ∑ a, c (t a) k • u (t a) = ψ k := by
    rw [e k hk]; exact t.sum_comp fun a => c a k • u a
  obtain ⟨f, hf, p⟩ := hX K r m h π _ (fun a => c (t a)) (fun a => u (t a)) (fun _ => a _) fun κ hκ y l k hk => by
    rw [e' _ (mul_mem hκ hk), e' k hk, q κ hκ y l k hk]
  exact ⟨f, hf, fun k hk => (p k hk).trans (e' k hk)⟩
theorem E_lev {F : GLFunction (∑ i, m i) 𝕜} (hF : IsUnipotentRadicalInvariant₂ (β := blks h) (blockOrderIso h) F) {l p} (q : InBlockParabolic h l p) (hp : p ∈ UnitaryMaximalCompact 𝕜 _) (k) :
    LeviRestrictionMap h (rt (p * k) F) = rt l (LeviRestrictionMap h (rt k F)) := funext fun x => by
  have d1 : dl (blks h) l = 1 := Finset.prod_eq_one fun i _ => detNormPow_eq_one_of_mem_maximalCompact _ (mem_KU_of_inP q hp i)
  change _ * F (_ * (p * k)) = (dl (blks h) (x * l))⁻¹ * F (Lo h (x * l) * k)
  rw [leviModulus_mul, d1, mul_one, ← mul_assoc, hF _ _ ((lev_P (β := blks h) (blockOrderIso h) x).mul q)]
theorem lt_fin {n : ℕ} {F : GLFunction n 𝕜} (s : SmoothG F) (f : IsRightTranslationFinite (UnitaryMaximalCompact 𝕜 (Fin n)) F) (a : GLn n 𝕜) :
    SmoothG (fun x => F (a * x)) ∧ IsRightTranslationFinite (UnitaryMaximalCompact 𝕜 (Fin n)) fun x => F (a * x) := by
  have : FiniteDimensional ℂ (sK F) := f
  refine ⟨smooth_comp_of_smooth_entries s fun i j => ?_, BadulescuRenardClassification.finiteUnder_of_rightTranslate_mem ((sK F).map (LinearMap.funLeft ℂ ℂ (a * ·))) fun k hk =>
    ⟨_, rightTranslate_mem_span_translates F hk, funext fun x => congrArg F (mul_assoc _ _ _)⟩⟩
  simp only [Units.val_mul, mul_apply]
  exact smS _ fun c _ => (LocalHarmonicAnalysis.Lr.B.IsSmoothInEntries₂.of (F := fun _ => _) contDiff_const).mul (LocalHarmonicAnalysis.Lr.B.IsSmoothInEntries₂.of (F := fun x => x c j) (by fun_prop))
variable (hE : Env J R) {Q : GK K (∑ i, m i) → AdelicLeviFunction K m →ₗ[ℂ] AdelicLeviFunction K m} (hQ : Kern π J R Q)
include hE in
theorem away {n : ℕ} (g : GK K n) : R n (g * (J n (R n g))⁻¹) = 1 := by simp [hE.plc.sec]
include hE in
theorem mul_inclusion_eq_conj_mul {n : ℕ} (k : GK K n) (e) : k * J n e = J n (R n k * e * (R n k)⁻¹) * k := by
  have := congrArg (· * J n (R n k)) (hE.plc.commuteOfEqOne₂ _ (R _ k * e * (R _ k)⁻¹) _ (away hE k))
  simpa [mul_assoc] using this.symm
include hQ
theorem Q_J (g a) : Q (g * J _ a) = Q g := by
  obtain ⟨s, c, B, b, e⟩ := hQ.rep
  simp only [e, fun t => (b t).2.1]
theorem Q_mem (g) {u} (hu : u ∈ finiteVectorTensor π) : Q g u ∈ finiteVectorTensor π := by
  obtain ⟨s, c, B, b, e⟩ := hQ.rep
  simp only [e, LinearMap.sum_apply, LinearMap.smul_apply]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ ((b t).2.2.1 u hu)
include hE
theorem Q_J' (x g a) : Q (x * (J _ a * g)) = Q (x * g) := by
  have e : g = g * (J _ (R _ g))⁻¹ * J _ (R _ g) := by simp
  rw [e, ← mul_assoc (J _ a), hE.plc.commuteOfEqOne₂ _ a _ (away hE g)]
  simp only [← mul_assoc, Q_J hQ]
variable (hG : Grp) (hI : InducedModuleBasicProperties)
include hG hI h
theorem operator_comm_translate_leviEmbedding (g) {c : LeviProductGL 𝕜 m} (hc : ∀ i, c i ∈ UnitaryMaximalCompact 𝕜 (Fin (m i))) {u} (hu : u ∈ finiteVectorTensor π) :
    Q g (rt (LeviEmbedding₂ J c) u) = rt (LeviEmbedding₂ J c) (Q g u) := by
  obtain ⟨s, c', B, b, e⟩ := hQ.rep
  simp only [e, LinearMap.sum_apply, LinearMap.smul_apply, fun t => map_rt_JL_of_bic hE hI h (b t).2.2 hc hu]
  funext y
  simp [rt]
theorem lieDerivativeRelation_map_operator (s : Spn J π A) (g) {i Y u u'} (hu : u ∈ finiteVectorTensor π) (d : LieDerivativeRelation J i Y u u') : LieDerivativeRelation J i Y (Q g u) (Q g u') := fun y => by
  obtain ⟨_, c', B, b, e⟩ := hQ.rep
  simp only [e, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact HasDerivAt.fun_sum fun t _ => (lieDerivativeRelation_map_of_bic hE hI h s (b t).2.2 hu d y).const_mul _
variable (hF : SmoothKFiniteClosure₂) (hX : InducedSectionExtension) {W : (LeviProductGL 𝕜 m → ℂ) →ₗ[ℂ] AdelicLeviFunction K m} (hW : TensorDecompositionData J π A W)
include hF hX hW
theorem ex1 {F} (a : F ∈ BlockInducedSubmodule h A) : ∃ f ∈ globalInducedModule π, ∀ k ∈ StandardMaximalCompactAdelic K _, slc (rt k f) = Q k (W (LeviRestrictionMap h (rt (R _ k) F))) := by
  obtain ⟨s, c, B, b, e⟩ := hQ.rep
  have : FiniteDimensional ℂ (sK F) := a.2.1
  obtain ⟨q, h1, h2⟩ := interp (sK F)
  have M (k) (hk : k ∈ StandardMaximalCompactAdelic K _) : LeviRestrictionMap h (rt (R _ k) F) ∈ A := a.2.2.2 _ (hE.plc.kR _ k hk)
  refine exists_induced_slice_translate_eq hX h (fun x : Fin s × q => c x.1 * fun g => F (x.2.1.1 * R _ g)) (fun x => B x.1 (W (LeviRestrictionMap h x.2.1.2)))
    (fun x => ⟨((hF K _).1 _ _ (b _).1 ?_).2, (b _).2.2.1 _ (hW.mem _ (Id_E (sK_le_of_rt_mem (fun _ => rt_mem_inducedFromLevi a) (h1 _ x.2.2))))⟩) _
    (fun k hk => funext fun y => ?_) fun κ hκ y l k hk => ?_
  · exact hE.fin _ _ (lt_fin a.1 a.2.1 _).1 (lt_fin a.1 a.2.1 _).2
  · simp only [e, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
      Pi.mul_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    have := rep (h2 _ (rightTranslate_mem_span_translates F (hE.plc.kR _ k hk))) (B t ∘ₗ W ∘ₗ LeviRestrictionMap h) y
    simp only [LinearMap.comp_apply] at this
    rw [this, Finset.mul_sum, ← Finset.sum_coe_sort q]
    exact Finset.sum_congr rfl fun x _ => (mul_assoc _ _ _).symm
  · have l1 : InBlockParabolic h (LeviPlaceProjection R y) (R _ κ) := (inParabolic_blocks_iff_levi h _ _).2 (hE.plc.levR r m κ y l)
    have kK := hE.plc.kR _ κ hκ
    have l2 := (hG K r m).2.2.2.2.2.2.1 _ _ _ _ l ((hG K r m).2.2.2.2.2.2.2.1 _ _
      (hE.plc.levJ r m _ _ ((inParabolic_blocks_iff_levi h _ _).1 l1))).1
    have e2 : Q (κ * k) = Q (κ * (J _ (R _ κ))⁻¹ * k) := by
      rw [← Q_J' hE hQ (κ * (J _ (R _ κ))⁻¹) k (R _ κ)]; simp [mul_assoc]
    have cK := mem_KU_of_inP l1 kK
    rw [map_mul, E_lev h a.2.2.1 l1 kK, hW.eqv _ (M k hk) _ cK, e2, operator_comm_translate_leviEmbedding h hE hQ hG hI _ cK (hW.mem _ (M k hk)),
      hQ.eqv _ (mul_mem hκ (inv_mem (hE.plc.kJ _ _ kK))) _ l2 (away hE κ) k hk _ (hW.mem _ (M k hk)), ← Loc.rightTranslate_mul_eq]
    congr 1
    have := JL_mul_comm_of_eq_one hE (LeviPlaceProjection R y) (y := y * (LeviEmbedding₂ J (LeviPlaceProjection R y))⁻¹) fun i => away hE (y i)
    exact this.trans (by simp)
theorem exTh (hS : IndSt) (s : Spn J π A) (gk : IsGK (BlockInducedSubmodule h A)) : ∃ T, IsArchimedeanModuleMap (J _) (BlockInducedSubmodule h A) (globalInducedModule π) T ∧
    ∀ F ∈ BlockInducedSubmodule h A, ∀ k ∈ StandardMaximalCompactAdelic K _, slc (rt k (T F)) = Q k (W (LeviRestrictionMap h (rt (R _ k) F))) := by
  choose d d1 d2 using fun F a => ex1 h hE hQ hG hI hF hX hW (F := F) a
  have un {f f'} (a : f ∈ globalInducedModule π) (b : f' ∈ globalInducedModule π) (e : ∀ k ∈ StandardMaximalCompactAdelic K _, slc (rt k f) = slc (rt k f')) : f = f' :=
    sub_eq_zero.1 ((hI K r m h π).2.2.2.1 _ (sub_mem a b) fun k hk => by
      rw [show rt k (f - f') = rt k f - rt k f' from rfl, map_sub, e k hk, sub_self])
  let T' : BlockInducedSubmodule h A →ₗ[ℂ] Fa K (∑ i, m i) :=
    { toFun := fun u => d u.1 u.2
      map_add' := fun u w => un (d1 _ _) (add_mem (d1 _ _) (d1 _ _)) fun k hk => by
        rw [d2 _ _ k hk, SymplecticTransfer.rightTranslate_add, map_add, d2 _ _ k hk, d2 _ _ k hk, Submodule.coe_add, SymplecticTransfer.rightTranslate_add, map_add, map_add, map_add]
      map_smul' := fun c w => un (d1 _ _) (Submodule.smul_mem _ _ (d1 _ _)) fun k hk => by
        rw [d2 _ _ k hk, show ∀ f : Fa K (∑ i, m i), rt k (RingHom.id ℂ c • f) = c • rt k f from fun _ => rfl, map_smul,
          d2 _ _ k hk, show rt (R _ k) (c • w).1 = c • rt (R _ k) w.1 from rfl, map_smul, map_smul, map_smul] }
  obtain ⟨T, e⟩ := T'.exists_extend
  have t (F) (a : F ∈ BlockInducedSubmodule h A) : T F ∈ globalInducedModule π ∧ ∀ k ∈ StandardMaximalCompactAdelic K _, slc (rt k (T F)) = Q k (W (LeviRestrictionMap h (rt (R _ k) F))) := by
    rw [show T F = d F a from LinearMap.congr_fun e ⟨F, a⟩]
    exact ⟨d1 F a, d2 F a⟩
  have st {f} (a : f ∈ globalInducedModule π) {k} (hk : k ∈ StandardMaximalCompactAdelic K _) := ((hI K r m h π).2.1 f a k hk).1
  refine ⟨T, fun F a => ⟨(t F a).1, fun c hc => ?_, fun X => ?_⟩, fun F a => (t F a).2⟩
  · refine un (t _ (rt_mem_inducedFromLevi a hc)).1 (st (t F a).1 (hE.plc.kJ _ _ hc)) fun k hk => ?_
    rw [← Loc.rightTranslate_mul_eq, (t _ (rt_mem_inducedFromLevi a hc)).2 k hk, (t F a).2 _ (mul_mem hk (hE.plc.kJ _ _ hc)), Q_J hQ, map_mul, hE.plc.sec,
      Loc.rightTranslate_mul_eq]
  · refine un (t _ ((gk F a).2.2.2 X)).1 (hE.st _ _ (hS K r m h π) _ (t F a).1 X) fun k hk => ?_
    have kK := hE.plc.kR _ k hk
    have e1 : rt k (lieDerivativeAlong (J _) X (T F)) = lieDerivativeAlong (J _) ((R _ k).val * X * (R _ k)⁻¹.val) (rt k (T F)) := funext fun g => by
      simp only [rt, lieDerivativeAlong, expG_conj]
      congr 1; funext u; congr 1
      rw [mul_assoc g, mul_assoc g, mul_inclusion_eq_conj_mul hE]
    rw [(t _ ((gk F a).2.2.2 X)).2 k hk, e1, rt_lD_eq_lD_conj]
    refine (slice_lieDeriv_eq_leviRestrictionMap h hE hG hI (W := Q k ∘ₗ W) (fun F' b i Y => ?_) (rt_mem_inducedFromLevi a kK) (st (t F a).1 hk) (fun c hc => ?_) _).symm
    · obtain ⟨F'', b1, b2, b3⟩ := hW.lie F' b i Y
      exact ⟨F'', b1, b2, lieDerivativeRelation_map_operator h hE hQ hG hI s k (hW.mem _ b) b3⟩
    · have := Q_J' hE hQ 1 k c
      rw [one_mul, one_mul] at this
      rw [← Loc.rightTranslate_mul_eq, (t F a).2 _ (mul_mem (hE.plc.kJ _ _ hc) hk), this, map_mul, hE.plc.sec, Loc.rightTranslate_mul_eq]
      rfl
end InducedModule.ArchimedeanSpan
end
end
section
open NumberField Matrix MeasureTheory
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.ArchimedeanSpan
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.ShintaniLocalBaseChange LocalHarmonicAnalysis.Lr.B LocalHarmonicAnalysis.Lr.P LocalHarmonicAnalysis.Lr
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent InIndI Fin' IsAdelicLieCompactSubmodule)
open RamanujanSelberg (GK Pl)
variable {K : Type} [Field K] [NumberField K] {𝕜 : Type} [RCLike 𝕜] {r : ℕ} {m : Fin r → ℕ}
  {J : ∀ n, GLn n 𝕜 →* GK K n} {R : ∀ n, GK K n →* GLn n 𝕜}
section gen
variable {n : ℕ} {β : SymplecticTransfer.Blocks n} {m : Fin β.r → ℕ} (o : ∀ i, Fin (m i) ≃o β.B i) {P : ∀ i, Submodule ℂ (GLFunction (m i) 𝕜)}
theorem continuous_of_mem_tn (hP : ∀ i, IsGK (P i)) : ∀ F ∈ tn P, Continuous F :=
  tn_induction (p := fun F => Continuous F)
    (fun φ a => continuous_finsetProd _ fun i _ => (G.continuous_of_smoothG (hP i _ (a i)).1).comp (continuous_apply i))
    continuous_zero (fun x y a b => a.add b) fun c x a => a.const_smul c
def IsKFiniteWithin (A : Submodule ℂ (LeviProductGL 𝕜 m → ℂ)) (F : LeviProductGL 𝕜 m → ℂ) : Prop := ∃ U ≤ A,
  FiniteDimensional ℂ U ∧ ∀ c : LeviProductGL 𝕜 m, (∀ i, c i ∈ UnitaryMaximalCompact 𝕜 (Fin (m i))) → rt c F ∈ U
theorem FU_of_mem_tn (hP : ∀ i, IsGK (P i)) : ∀ F ∈ tn P, IsKFiniteWithin (tn P) F := by
  refine tn_induction (p := IsKFiniteWithin (tn P)) (fun φ a => ?_) ?_ (fun x y a b => ?_) fun c x a => ?_
  · have : ∀ i, FiniteDimensional ℂ (sK (φ i)) := fun i => (hP i _ (a i)).2.1
    refine ⟨prods fun i => (sK (φ i) : Set (G 𝕜 (m i) → ℂ)), Submodule.span_le.2 ?_, prods_fd fun i => sK (φ i), fun c hc =>
      Submodule.subset_span ⟨fun i => rt (c i) (φ i), fun i => rightTranslate_mem_span_translates _ (hc i), rfl⟩⟩
    rintro _ ⟨ψ, b, rfl⟩
    exact prod_mem_tn fun i => sK_le_of_rt_mem (hP i _ (a i)).2.2.1 (b i)
  · exact ⟨⊥, bot_le, inferInstance, fun _ _ => Submodule.zero_mem _⟩
  · obtain ⟨U, a1, a2, a3⟩ := a
    obtain ⟨V, b1, b2, b3⟩ := b
    exact ⟨U ⊔ V, sup_le a1 b1, inferInstance, fun c hc => Submodule.add_mem_sup (a3 c hc) (b3 c hc)⟩
  · obtain ⟨U, a1, a2, a3⟩ := a
    exact ⟨U, a1, a2, fun d hd => U.smul_mem c (a3 d hd)⟩
theorem datI (hP : ∀ i, IsGK (P i)) : Dat o (tn P) (tn P) LinearMap.id :=
  dat o (T := fun _ => LinearMap.id) hP (fun i f a => ⟨a, fun _ _ => rfl⟩) fun _ => rfl
theorem gkI (hP : ∀ i, IsGK (P i)) : IsGK (InducedFromLeviSubmodule o (tn P)) :=
  isGK_inducedFromLevi (datI o hP) (lie (M := P) (T := fun _ => LinearMap.id) hP
    (fun i f a => ⟨a, fun _ _ => rfl, hasDerivAt_lD_of_smoothG (hP i f a).1⟩) fun _ => rfl)
end gen
variable {π : ∀ i, Cusp K (Fin (m i))} (h : ∀ i, 0 < m i) {P : ∀ i, Submodule ℂ (GLFunction (m i) 𝕜)}
theorem exFam {A : Submodule ℂ (LeviProductGL 𝕜 m → ℂ)} (s : Spn J π A) (U : Submodule ℂ (AdelicLeviFunction K m)) [FiniteDimensional ℂ U]
    (le : U ≤ finiteVectorTensor π) : ∃ (ι : Type) (_ : Fintype ι) (x : ι → AdelicLevi K m) (W : ι → _) (G : ι → _),
      (∀ b, TensorDecompositionData J π A (W b) ∧ G b ∈ A) ∧ ∀ u ∈ U, ∀ y, u y = ∑ b, u (x b) * W b (G b) y := by
  obtain ⟨q, h1, h2⟩ := interp U
  choose N a v e using fun t : q => Submodule.mem_span_set'.1 (s (le (h1 _ t.2)))
  choose W w F f e' using fun t j => (v t j).2
  refine ⟨Σ t : q, Fin (N t), inferInstance, fun b => b.1.1.1, fun b => W b.1 b.2, fun b => a b.1 b.2 • F b.1 b.2,
    fun b => ⟨w _ _, A.smul_mem _ (f _ _)⟩, fun u hu y => ?_⟩
  rw [show u y = _ from rep (h2 u hu) LinearMap.id y, Fintype.sum_sigma, ← Finset.sum_coe_sort q]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← e t]
  simp [e', Finset.mul_sum]
abbrev sA {n : ℕ} (φ : Fa K n) : Submodule ℂ (Fa K n) := Submodule.span ℂ ((fun k => rt k φ) '' (StandardMaximalCompactAdelic K n : Set (GK K n)))
theorem sA_fd (hF : SmoothKFiniteClosure₂) {n : ℕ} {φ : Fa K n} (ff : Fin' φ) : FiniteDimensional ℂ (sA φ) := ((hF K n).2.2.1 φ ff).2.1
variable (J) in
def normalizedLeviTranslate (φ : Fa K (∑ i, m i)) (x : AdelicLevi K m) : GLFunction (∑ i, m i) 𝕜 := fun g => (dlt x)⁻¹ * φ (adelicBlockDiagonal₂ x * J _ g)
variable (hE : Env J R) (hG : Grp) (hI : InducedModuleBasicProperties) (hF : SmoothKFiniteClosure₂)
include hE hG hI hF
theorem dE {φ} (hφ : φ ∈ globalInducedModule π) (x : AdelicLevi K m) (k) (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin (∑ i, m i))) (l) :
    LeviRestrictionMap h (rt k (normalizedLeviTranslate J φ x)) l = slc (rt (J _ k) φ) (x * LeviEmbedding₂ J l) := by
  have := sl_ev' h hE hG hI ((hI K r m h π).2.1 φ hφ _ (hE.plc.kJ _ k hk)).1 (lev_P (β := blks h) (blockOrderIso h) l) x
  rw [E_ap, rt, normalizedLeviTranslate, map_mul, ← mul_assoc (adelicBlockDiagonal₂ x)]
  rw [rt] at this
  rw [this, inv_mul_cancel_left₀ ((hG K r m).2.2.1 _ 1).2.2, inv_mul_cancel_left₀ (leviModulus_ne_zero _)]
theorem smooth_and_finite_normalizedLeviTranslate {φ : Fa K (∑ i, m i)} (ff : Fin' φ) (x : AdelicLevi K m) :
    SmoothG (normalizedLeviTranslate J φ x) ∧ IsRightTranslationFinite (UnitaryMaximalCompact 𝕜 (Fin (∑ i, m i))) (normalizedLeviTranslate J φ x) := by
  have := sA_fd hF ff
  refine ⟨smoothG_smul (dlt x)⁻¹ (hE.sm _ φ ff (adelicBlockDiagonal₂ x)), BadulescuRenardClassification.finiteUnder_of_rightTranslate_mem ((sA φ).map
    ((dlt x)⁻¹ • LinearMap.funLeft ℂ ℂ fun g => adelicBlockDiagonal₂ x * J _ g)) fun k hk =>
      ⟨_, rightTranslate_mem_span_translates φ (hE.plc.kJ _ k hk), funext fun g => ?_⟩⟩
  simp [rt, normalizedLeviTranslate, LinearMap.funLeft, mul_assoc]
theorem dfn_mem_induced {φ} (hφ : φ ∈ globalInducedModule π) (x : AdelicLevi K m) : normalizedLeviTranslate J φ x ∈ BlockInducedSubmodule h (ContinuousFunctionSubmodule₅ (LeviProductGL 𝕜 m)) := by
  have ff : Fin' φ := (((hI K r m h π).1 φ).1 hφ).1
  refine ⟨(smooth_and_finite_normalizedLeviTranslate hE hG hI hF ff x).1, (smooth_and_finite_normalizedLeviTranslate hE hG hI hF ff x).2, fun l p q g => ?_, fun k hk => ?_⟩
  · simp only [normalizedLeviTranslate, map_mul, ← mul_assoc]
    rw [sl_ev h hE hG hI hφ q, sl_ev h hE hG hI hφ (lev_P (β := blks h) (blockOrderIso h) l)]
  · have c : Continuous (LeviEmbedding₂ J : LeviProductGL 𝕜 m → AdelicLevi K m) := continuous_pi fun i => (hE.plc.cJ _).comp (continuous_apply i)
    have c' := ((hI K r m h π).2.2.2.2.2 _ ((hI K r m h π).2.1 φ hφ _ (hE.plc.kJ _ k hk)).2.1).1
    have e : LeviRestrictionMap h (rt k (normalizedLeviTranslate J φ x)) = fun l => slc (rt (J _ k) φ) (x * LeviEmbedding₂ J l) := funext (dE h hE hG hI hF hφ x k hk)
    change Continuous (LeviRestrictionMap h (rt k (normalizedLeviTranslate J φ x)))
    rw [e]
    exact c'.comp (continuous_const.mul c)
end InducedModule.ArchimedeanSpan
end
end
section
open NumberField Matrix MeasureTheory
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.ArchimedeanSpan
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.ShintaniLocalBaseChange LocalHarmonicAnalysis.Lr.B LocalHarmonicAnalysis.Lr.P LocalHarmonicAnalysis.Lr
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent InIndI Fin' IsAdelicLieCompactSubmodule)
open RamanujanSelberg (GK Pl)
variable {K : Type} [Field K] [NumberField K] {𝕜 : Type} [RCLike 𝕜] {r : ℕ} {m : Fin r → ℕ}
  {J : ∀ n, GLn n 𝕜 →* GK K n} {R : ∀ n, GK K n →* GLn n 𝕜}
variable {π : ∀ i, Cusp K (Fin (m i))} (h : ∀ i, 0 < m i) {P : ∀ i, Submodule ℂ (GLFunction (m i) 𝕜)}
variable (hE : Env J R) (hG : Grp) (hI : InducedModuleBasicProperties) (hF : SmoothKFiniteClosure₂)
include hE hG hI hF
theorem span1 (hP : ∀ i, IsGK (P i)) (s : Spn J π (tn (β := blks h) P)) {φ} (hφ : φ ∈ globalInducedModule π) :
    ∃ (ι : Type) (_ : Fintype ι) (W : ι → _) (F : ι → _), (∀ b, TensorDecompositionData J π (tn (β := blks h) P) (W b) ∧
      F b ∈ BlockInducedSubmodule h (tn (β := blks h) P)) ∧ ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin (∑ i, m i)), slc (rt (J _ k) φ) = ∑ b, W b (LeviRestrictionMap h (rt k (F b))) := by
  have ff : Fin' φ := (((hI K r m h π).1 φ).1 hφ).1
  have := sA_fd hF ff
  obtain ⟨ι, _, x, W, G, w, e⟩ := exFam s ((sA φ).map slc)
    (Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 (by
      rintro _ ⟨k, hk, rfl⟩; exact ((hI K r m h π).2.1 φ hφ k hk).2.1)))
  let Y := ∀ i, MaximalCompactGL 𝕜 (m i)
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  let μ : Measure Y := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  let j : Y →* LeviProductGL 𝕜 m := MonoidHom.pi fun i => (MaximalCompactGL 𝕜 (m i)).subtype.comp (Pi.evalMonoidHom _ i)
  have jc : Continuous j := continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  have jK (y : Y) (i) : j y i ∈ UnitaryMaximalCompact 𝕜 (Fin (m i)) := (y i).2
  have c (b) := continuous_of_mem_tn (β := blks h) hP _ (w b).2
  choose U u1 u2 u3 using fun b => FU_of_mem_tn (β := blks h) hP _ (w b).2
  choose S hS using fun b => exists_averaging_operator μ j jc (c b) (U b) fun y => u3 b _ (jK y)
  have D (b) : Dat (β := blks h) (blockOrderIso h) (ContinuousFunctionSubmodule₅ (LeviProductGL 𝕜 m)) (tn (β := blks h) P) (S b) :=
    ⟨fun F a => u1 b (hS b F a).1, fun F a c hc => (hS b F a).2.1 fun i => ⟨c i, hc i⟩, (datI (β := blks h) (blockOrderIso h) hP).sm⟩
  have dm (b) := dfn_mem_induced h hE hG hI hF hφ (x b)
  refine ⟨ι, inferInstance, W, fun b => Φ (β := blks h) (blockOrderIso h) (S b) (normalizedLeviTranslate J φ (x b)), fun b => ⟨(w b).1, Φ_mem (D b) (dm b)⟩,
    fun k hk => funext fun z => ?_⟩
  have v (b) := (hS b _ ((dm b).2.2.2 k hk)).2.2 _ (W b) z
  rw [Finset.sum_apply]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun b _ => (congrArg (W b · z) (E_Φ (D b) (dm b) hk)).trans (v b).2).symm
  rw [← integral_finsetSum _ fun b _ => (v b).1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
  refine Eq.symm ((integral_congr_ae (.of_forall fun y => ?_)).trans
    (by simp : ∫ y : Y, slc (rt (J _ k) φ) z ∂μ = _))
  have yK (i) : LeviEmbedding₂ J (j y⁻¹) i ∈ StandardMaximalCompactAdelic K _ := hE.plc.kJ _ _ (jK _ i)
  have lK := (hG K r m).2.2.2.2.2.2.2.2.1 _ yK
  have e2 (t) : slc (rt (adelicBlockDiagonal₂ (LeviEmbedding₂ J (j y⁻¹)) * J _ k) φ) t = slc (rt (J _ k) φ) (t * LeviEmbedding₂ J (j y⁻¹)) := by
    have := (hG K r m).2.2.1 t (LeviEmbedding₂ J (j y⁻¹))
    rw [slice_eq_inv_modulus_mul, slice_eq_inv_modulus_mul, this.1, this.2.1, (((hG K r m).2.2.2.2.2.2.2.1 _ _ ((hG K r m).2.1 _)).2.2 lK).2, mul_one]
    simp only [rt, mul_assoc]
  have := e _ ⟨_, rightTranslate_mem_span_translates φ (mul_mem lK (hE.plc.kJ _ k hk)), rfl⟩ (z * LeviEmbedding₂ J (j y))
  simp only [e2] at this
  rw [mul_assoc, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one, mul_one] at this
  rw [this]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [(w b).1.eqv _ (w b).2 _ (jK y)]
  exact congrArg (· * _) (dE h hE hG hI hF hφ _ k hk _)
theorem spanA (hS : IndSt) (hX : InducedSectionExtension) (hA : AveragingAwayFromPlace) (hP : ∀ i, IsGK (P i)) (s : Spn J π (tn (β := blks h) P)) :
    IsSpannedByArchimedeanImages (J _) (BlockInducedSubmodule h (tn (β := blks h) P)) (globalInducedModule π) := fun f hf => by
  obtain ⟨N, φ, Q, q, e⟩ := hA K r m h π 𝕜 J R _ hE.plc f hf
  choose ι _ W F w e' using fun a => span1 h hE hG hI hF hP s (q a).1
  choose T t e'' using fun a b => exTh h hE (q a).2 hG hI hF hX (w a b).1 hS s (gkI (β := blks h) (blockOrderIso h) hP)
  have : f = ∑ a, ∑ b, T a b (F a b) :=
    sub_eq_zero.1 ((hI K r m h π).2.2.2.1 _ (sub_mem hf (Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
      (t a b _ (w a b).2).1)) fun k hk => by
      refine (congrArg slc ((rtL k).map_sub _ _)).trans ?_
      rw [map_sub, sub_eq_zero]
      refine (e k hk).trans ?_
      simp only [map_sum, e' _ _ (hE.plc.kR _ k hk)]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => (e'' a b _ (w a b).2 k hk).symm)
  rw [this]
  exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
    Submodule.subset_span ⟨T a b, t a b, _, (w a b).2, rfl⟩
theorem induced_spanned_by_archimedean_induced (hS : IndSt) (hX : InducedSectionExtension) (hA : AveragingAwayFromPlace) (u : ∀ n, 0 < n → ∀ π : Cusp K (Fin n), ∀ P, IsGK P → Maps (J n) P π.1 →
    π.fin ⊆ Submodule.span ℂ {φ | ∃ T, IsGKModuleMap (J n) P π.1 T ∧ (∀ f ∈ P, T f ∈ π.fin) ∧ φ ∈ P.map T})
    (π : ∀ i, Cusp K (Fin (m i))) (P : ∀ i, Submodule ℂ (GLFunction (m i) 𝕜)) (p : ∀ i, IsGK (P i) ∧ Maps (J _) (P i) (π i).1) :
    IsSpannedByArchimedeanImages (J _) (InducedFromLeviSubmodule (β := blks h) (blockOrderIso h) (tn (β := blks h) P)) (globalInducedModule π) :=
  spanA h hE hG hI hF hS hX hA (fun i => (p i).1)
    (spn (h := h) hE (fun i => (p i).1) fun i => u _ (h i) (π i) _ (p i).1 (p i).2)
end InducedModule.ArchimedeanSpan
namespace InducedModule
open ArchimedeanSpan
open AutomorphicRepresentationsGL (jR jC)
theorem asIs : AsIs := by
  intro hG hF hP hI hS hX hA K _ _ r m h π
  have hE := env (K := K) hF hP
  refine ⟨fun w => ?_, fun w => ?_⟩
  · exact induced_spanned_by_archimedean_induced (J := fun _ => jR w) (R := fun _ => pRe w) h (hE.1 w) hG hI hF hS hX hA
      (fun n hn π => (AutomorphicRepComparison.u6 K n hn π).2.1 w) π
  · exact induced_spanned_by_archimedean_induced (J := fun _ => jC w) (R := fun _ => complexPlaceProjection w) h (hE.2 w) hG hI hF hS hX hA
      (fun n hn π => ((AutomorphicRepComparison.u6 K n hn π).2.2 w).1) π
end InducedModule
end
end
