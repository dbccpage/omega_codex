import Gln.Functoriality.SmallRank.RealGroups.KFiniteVectors.Admissibility
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Statement
open Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace ContDiff Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace KFiniteVectors.HarishChandraIrreducibility
open SymplecticTransfer WhittakerFunctionals LocalHarmonicAnalysis LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL LocalHarmonicAnalysis.GlobalFlathSymplectic LocalHarmonicAnalysis.NumberFieldFlath ContinuousLinearMap
open AutomorphicRepresentationsGL.Loc (mem_adelicMaximalCompact isCompact_adelicMaximalCompact₄ Kf mem_Kf cp isCompact_unitaryMaximalCompact Kf_compact expG_add expG_zero continuous_expG lD)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {π : Cusp K (Fin n)} (D : Dat π)
def CuspFiniteVectorSpan (π : Cusp K (Fin n)) : Submodule ℂ (AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) := Submodule.span ℂ π.fin
theorem mem_FS {f} : f ∈ CuspFiniteVectorSpan π ↔ f ∈ π.fin := by
  obtain ⟨D⟩ := dat π
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  obtain ⟨φ, a, rfl⟩ := (Submodule.span_le (p := ((KFiniteSubmodule (ur D.E) (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n)).comap D.i).map π.1.subtype)).2
    (fun f hf => ⟨⟨f, hf.1⟩, (D.fin_iff _).1 hf, rfl⟩) h
  exact (D.fin_iff _).2 a
theorem FS_le : CuspFiniteVectorSpan π ≤ π.1 := fun _ h => (mem_FS.1 h).1
def I : CuspFiniteVectorSpan π →ₗ[ℂ] D.E.E := D.i ∘ₗ Submodule.inclusion FS_le
theorem I_inj : Injective (I D) := D.inj.comp (Submodule.inclusion_injective _)
theorem I_kf (f : CuspFiniteVectorSpan π) : IsKFiniteVector₂ (ur D.E) (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) (I D f) := (D.fin_iff ⟨f.1, FS_le f.2⟩).1 (mem_FS.1 f.2)
theorem I_on {x} (h : IsKFiniteVector₂ (ur D.E) (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) x) : ∃ f, I D f = x := by
  obtain ⟨φ, rfl⟩ := D.range tp h
  exact ⟨⟨φ.1, mem_FS.2 ((D.fin_iff φ).2 h)⟩, rfl⟩
theorem embedding_right_translate (g) (f f' : CuspFiniteVectorSpan π) (e : f'.1 = rt g f.1) : I D f' = Complex.exp (D.s * tG g) • D.E.ρ g (I D f) :=
  (congrArg D.i (Subtype.ext e)).trans (D.eqv g ⟨f.1, FS_le f.2⟩)
theorem rt_mem_FS {g} (h : ∀ (D : Dat π) x, IsKFiniteVector₂ (ur D.E) (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) x → IsKFiniteVector₂ (ur D.E) (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) (D.E.ρ g x)) {f}
    (hf : f ∈ CuspFiniteVectorSpan π) : rt g f ∈ CuspFiniteVectorSpan π := by
  obtain ⟨D⟩ := dat π
  refine mem_FS.2 ((D.fin_iff ⟨_, π.rinv g _ (FS_le hf)⟩).2 ?_)
  rw [D.eqv g ⟨f, FS_le hf⟩]
  exact (KFiniteSubmodule (ur D.E) (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n)).smul_mem _ (h D _ (I_kf D ⟨f, hf⟩))
theorem kf_mul {H : Type} [Group H] [TopologicalSpace H] (σ : UnitaryContinuousRep H) {S : Subgroup H} {k} (hk : k ∈ S) {x}
    (hx : IsKFiniteVector₂ σ S x) : IsKFiniteVector₂ σ S (σ.ρ k x) :=
  have : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => σ.ρ k x) '' S)) := hx
  Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ ((fun k => σ.ρ k x) '' S))
    (Submodule.span_mono (by rintro _ ⟨k', h, rfl⟩; exact ⟨k' * k, mul_mem h hk, σ.mul _ _ _⟩))
theorem FS_K {k} (hk : k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) {f} (hf : f ∈ CuspFiniteVectorSpan π) : rt k f ∈ CuspFiniteVectorSpan π :=
  rt_mem_FS (fun D x hx => kf_mul (ur D.E) hk hx) hf
theorem FS_f (h) {f} (hf : f ∈ CuspFiniteVectorSpan π) : rt (1, h) f ∈ CuspFiniteVectorSpan π := rt_mem_FS (fun D x hx => kf_fin D hx h) hf
variable {D} {w : AutomorphicRepresentationsGL.RP K} {A : URep (GL (Fin n) ℝ)} {ι : A.E →L[ℂ] D.E.E}
def KFiniteToCuspMap (h : Good D w A ι) : KFiniteVectorSpace A →ₗ[ℂ] CuspFiniteVectorSpan π :=
 {toFun v := (I_on D (h.2 v)).choose
  map_add' a b := I_inj D (by
    rw [map_add, (I_on D (h.2 _)).choose_spec, (I_on D (h.2 _)).choose_spec, (I_on D (h.2 _)).choose_spec]; simp)
  map_smul' a b := I_inj D (by rw [map_smul, (I_on D (h.2 _)).choose_spec, (I_on D (h.2 _)).choose_spec]; simp)}
theorem embedding_kFiniteToCuspMap (h : Good D w A ι) (v) : I D (KFiniteToCuspMap h v) = ι v.1 := (I_on D (h.2 v)).choose_spec
variable (D w) in
theorem ind : ∃ A : URep (GL (Fin n) ℝ), ∀ P : Submodule ℂ (CuspFiniteVectorSpan π),
    (∀ ι (h : Good D w A ι) v, KFiniteToCuspMap h v ∈ P) → ∀ f, f ∈ P := by
  obtain ⟨A, h⟩ := dec D w
  refine ⟨A, fun P hP f => ?_⟩
  obtain ⟨f', a, e⟩ := (Submodule.span_le (p := P.map (I D))).2 (by
    rintro _ ⟨ι, g, v, rfl⟩; exact ⟨_, hP ι g v, embedding_kFiniteToCuspMap g v⟩) (h _ (I_kf D f))
  exact I_inj D e ▸ a
variable (D w) in
def χw (g : GL (Fin n) ℝ) : ℂ := Complex.exp (D.s * tG (AutomorphicRepresentationsGL.jR w g))
theorem tG_jR_eq_inv_mul_log_norm_det (g : GL (Fin n) ℝ) : tG (AutomorphicRepresentationsGL.jR w g) = (Fintype.card (Fin n) * dK K : ℝ)⁻¹ * Real.log ‖g.val.det‖ := by
  rw [AutomorphicRepresentationsGL.tG, ideleNorm_eq_prod, div_eq_inv_mul, Finset.prod_eq_single w (fun u _ e => by simp [adelicDet, AutomorphicRepresentationsGL.jR, e]) (by simp)]
  simp [adelicDet, finiteIdelicNorm_one, AutomorphicRepresentationsGL.jR]
variable (D w) in
theorem isCharacter_placeCharacter : Ch (χw D w) := ⟨⟨fun x => Complex.exp (D.s * ((Fintype.card (Fin n) * dK K : ℝ)⁻¹ * Real.log ‖(of x).det‖ : ℝ)),
    fun x hx => (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_const.mul
        ((Loc.contDiff_det_matrixOf.contDiffAt.norm ℝ hx).log (norm_ne_zero_iff.2 hx))))).cexp.contDiffWithinAt,
      fun g => congrArg (fun t : ℝ => Complex.exp (D.s * t)) (tG_jR_eq_inv_mul_log_norm_det g)⟩,
    fun a b => by simp only [χw, map_mul, logNormDet_mul, ← Complex.exp_add]; push_cast; ring_nf,
    fun k hk => by simp [χw, tG_eq_zero_of_mem_KA (jR_mem_KA_of_mem_KU w hk)]⟩
theorem hasDerivAt_JV_expG (h : Good D w A ι) (X v g) : HasDerivAt (fun t => (KFiniteToCuspMap h v).1 (g * AutomorphicRepresentationsGL.jR w (matrixExpGL X t)))
    ((KFiniteToCuspMap h (DL A X v + lD X (χw D w) 1 • v)).1 g) 0 := by
  refine D.hasDerivAt_pointwise (γ := fun t => AutomorphicRepresentationsGL.jR w (matrixExpGL X t)) (φ := ⟨_, FS_le (KFiniteToCuspMap h v).2⟩)
    (ψ := ⟨_, FS_le (KFiniteToCuspMap h (DL A X v + lD X (χw D w) 1 • v)).2⟩) ((continuous_realPlaceEmbedding₂ w).comp (continuous_expG X))
    (by simp [expG_zero]) (fun t => ?_) g
  have e := der A (isCharacter_placeCharacter D w) ι (fun g => D.E.ρ (AutomorphicRepresentationsGL.jR w g)) h.1 X v t
  rwa [← embedding_kFiniteToCuspMap h, ← embedding_kFiniteToCuspMap h] at e
theorem smoothG_JV_mul_jR (h : Good D w A ι) (v g) : SmoothG fun x => (KFiniteToCuspMap h v).1 (g * AutomorphicRepresentationsGL.jR w x) := by
  borelize (GL (Fin n) ℝ)
  have := (generalLinearMatrixGroup₂ ℝ n).emb.secondCountableTopology
  let μ : Measure (GL (Fin n) ℝ) := Measure.haar
  obtain ⟨α, a, a1, a2, a3, -, -, a4⟩ := exists_smooth_conjInvariant_fixing_kFinite μ (generalLinearMatrixGroup₂ ℝ n) A (fun _ : Unit => v.1) (fun _ => v.2) univ_mem
  have ca : Continuous α := by rw [funext a2]; exact a1.continuous.comp (generalLinearMatrixGroup₂ ℝ n).emb.continuous
  have H := isCharacter_placeCharacter D w
  have cχ : Continuous fun x => (χw D w x)⁻¹ := (Continuous.cexp (continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_logNormDet.comp (continuous_realPlaceEmbedding₂ w))))).inv₀ H.ne
  obtain ⟨ψ, e1, e2⟩ := conv' D μ (continuous_realPlaceEmbedding₂ w) (ca.mul cχ) a3.mul_right ⟨_, FS_le (KFiniteToCuspMap h v).2⟩
  have e3 : ψ = ⟨_, FS_le (KFiniteToCuspMap h v).2⟩ := D.inj (e2.trans (by
    show ∫ x, (α x * (χw D w x)⁻¹ * χw D w x) • D.E.ρ _ (I D (KFiniteToCuspMap h v)) ∂μ = I D (KFiniteToCuspMap h v)
    rw [embedding_kFiniteToCuspMap]
    conv_rhs => rw [← a4 (), ← ι.integral_comp_comm (integrable_compactSupport_smul_action μ A ca a3 _)]
    simp [H.ne, h.1]))
  subst e3
  have := smooth_of_eq_integral_test_function μ (c := fun y => (χw D w y)⁻¹ * (KFiniteToCuspMap h v).1 (g * AutomorphicRepresentationsGL.jR w y)) a1 a2 a3
    (cχ.mul ((π.cont (FS_le (KFiniteToCuspMap h v).2)).comp (continuous_const.mul (continuous_realPlaceEmbedding₂ w)))) fun y => by
      rw [congrFun e1 (g * AutomorphicRepresentationsGL.jR w y), ← integral_const_mul]
      simp only [H.mul, map_mul, mul_assoc, _root_.mul_inv_rev, Pi.mul_apply]
      exact integral_congr_ae (.of_forall fun x => by ring)
  convert Loc.smoothG_mul H.sm this using 1
  funext x; simp [H.ne]
variable (w)
theorem smooth_of_mem_cuspFiniteVectorSpan {f} (hf : f ∈ CuspFiniteVectorSpan π) (g) : SmoothG fun x => f (g * AutomorphicRepresentationsGL.jR w x) := by
  obtain ⟨D⟩ := dat π
  obtain ⟨A, h⟩ := ind D w
  exact h ((Loc.SmS ℝ (Fin n)).comap (LinearMap.funLeft ℂ ℂ (fun x => g * AutomorphicRepresentationsGL.jR w x) ∘ₗ (CuspFiniteVectorSpan π).subtype))
    (fun ι a v => smoothG_JV_mul_jR a v g) ⟨f, hf⟩
theorem lie_eq (X) (f : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) (g x) :
    lieDerivativeAlong (AutomorphicRepresentationsGL.jR w) X f (g * AutomorphicRepresentationsGL.jR w x) = lD X (fun x => f (g * AutomorphicRepresentationsGL.jR w x)) x := by simp [lieDerivativeAlong, mul_assoc]
theorem lie_eq1 (X) (f : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) (g) :
    lieDerivativeAlong (AutomorphicRepresentationsGL.jR w) X f g = lD X (fun x => f (g * AutomorphicRepresentationsGL.jR w x)) 1 := by simp [lieDerivativeAlong]
def L0 (X : Mx ℝ n) : CuspFiniteVectorSpan π →ₗ[ℂ] (AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) where
  toFun f := lieDerivativeAlong (AutomorphicRepresentationsGL.jR w) X f.1
  map_add' a b := funext fun g => by
    simp only [Pi.add_apply, lie_eq1]
    exact congrFun ((Loc.lL X).map_add ⟨_, smooth_of_mem_cuspFiniteVectorSpan w a.2 g⟩ ⟨_, smooth_of_mem_cuspFiniteVectorSpan w b.2 g⟩) 1
  map_smul' c a := funext fun g => by
    simp only [Pi.smul_apply, lie_eq1]
    exact congrFun ((Loc.lL X).map_smul c ⟨_, smooth_of_mem_cuspFiniteVectorSpan w a.2 g⟩) 1
theorem lieDerivative_kFiniteToCuspMap_val (h : Good D w A ι) (X v) : L0 w X (KFiniteToCuspMap h v) = (KFiniteToCuspMap h (DL A X v + lD X (χw D w) 1 • v)).1 :=
  funext fun g => (hasDerivAt_JV_expG h X v g).deriv
theorem FS_lie (X) {f} (hf : f ∈ CuspFiniteVectorSpan π) : lieDerivativeAlong (AutomorphicRepresentationsGL.jR w) X f ∈ CuspFiniteVectorSpan π := by
  obtain ⟨D⟩ := dat π
  obtain ⟨A, h⟩ := ind D w
  exact h ((CuspFiniteVectorSpan π).comap (L0 w X)) (fun ι a v => by rw [Submodule.mem_comap, lieDerivative_kFiniteToCuspMap_val]; exact Subtype.prop _) ⟨f, hf⟩
def L1 (X : Mx ℝ n) : Module.End ℂ (CuspFiniteVectorSpan π) := (L0 w X).codRestrict _ fun f => FS_lie w X f.2
theorem lieDerivative_kFiniteToCuspMap (h : Good D w A ι) (X v) : L1 w X (KFiniteToCuspMap h v) = KFiniteToCuspMap h (DL A X v + lD X (χw D w) 1 • v) :=
  Subtype.ext (lieDerivative_kFiniteToCuspMap_val w h X v)
attribute [local instance 100] LieRing.ofAssociativeRing in
def L2 : Mx ℝ n →ₗ⁅ℝ⁆ Module.End ℝ (CuspFiniteVectorSpan π) where
  toFun X := (L1 w X).restrictScalars ℝ
  map_add' X Y := LinearMap.ext fun f => Subtype.ext (funext fun g => by
    show lieDerivativeAlong _ _ f.1 g = lieDerivativeAlong _ _ f.1 g + lieDerivativeAlong _ _ f.1 g
    simp only [lie_eq1]
    exact congrFun ((Loc.lX (smooth_of_mem_cuspFiniteVectorSpan w f.2 g)).map_add X Y) 1)
  map_smul' c X := LinearMap.ext fun f => Subtype.ext (funext fun g => by
    show lieDerivativeAlong _ _ f.1 g = c • lieDerivativeAlong _ _ f.1 g
    simp only [lie_eq1]
    exact congrFun ((Loc.lX (smooth_of_mem_cuspFiniteVectorSpan w f.2 g)).map_smul c X) 1)
  map_lie' {X Y} := LinearMap.ext fun f => Subtype.ext (funext fun g => by
    show lieDerivativeAlong _ (X * Y - Y * X) f.1 g = lieDerivativeAlong _ X (lieDerivativeAlong _ Y f.1) g - lieDerivativeAlong _ Y (lieDerivativeAlong _ X f.1) g
    simp only [lie_eq1 w _ _ g, lie_eq]
    exact eq_sub_of_add_eq (congrFun (Lr.F.lD_lD_eq_commutator_add (smooth_of_mem_cuspFiniteVectorSpan w f.2 g) Y X) 1).symm)
variable (D)
def UnitaryLieAction (X : Mx ℝ n) : Module.End ℂ (CuspFiniteVectorSpan π) := L1 w X - lD X (χw D w) 1 • 1
theorem Lu_pow_JV_eq_JV_DL_pow (h : Good D w A ι) (X v) (m : ℕ) : (UnitaryLieAction D w X ^ m) (KFiniteToCuspMap h v) = KFiniteToCuspMap h ((DL A X ^ m) v) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', pow_succ', Module.End.mul_apply, ih]; simp [UnitaryLieAction, lieDerivative_kFiniteToCuspMap]
theorem hasDerivAt_rho_expG_Lu (X) (f : CuspFiniteVectorSpan π) (t : ℝ) : HasDerivAt (fun t => D.E.ρ (AutomorphicRepresentationsGL.jR w (matrixExpGL X t)) (I D f))
    (D.E.ρ (AutomorphicRepresentationsGL.jR w (matrixExpGL X t)) (I D (UnitaryLieAction D w X f))) t := by
  obtain ⟨A, h⟩ := ind D w
  refine h
    { carrier := {f | HasDerivAt (fun t => D.E.ρ (AutomorphicRepresentationsGL.jR w (matrixExpGL X t)) (I D f))
        (D.E.ρ (AutomorphicRepresentationsGL.jR w (matrixExpGL X t)) (I D (UnitaryLieAction D w X f))) t}
      zero_mem' := by simpa using hasDerivAt_const t (0 : D.E.E)
      add_mem' := fun a b => by simpa using HasDerivAt.fun_add a b
      smul_mem' := fun c _ a => by simpa using HasDerivAt.fun_const_smul c a } (fun ι a v => ?_) f
  have e := Lu_pow_JV_eq_JV_DL_pow D w a X v 1
  rw [pow_one, pow_one] at e
  show HasDerivAt _ _ _
  simp only [e, embedding_kFiniteToCuspMap, ← a.1]
  exact (ι.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_rho_expG A X v t)
theorem norm_Lu_pow_le_pow_mul_factorial (X) (f : CuspFiniteVectorSpan π) : ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ m, ‖I D ((UnitaryLieAction D w X ^ m) f)‖ ≤ C * R ^ m * m.factorial := by
  obtain ⟨A, h⟩ := ind D w
  refine h
    { carrier := {f | ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ m, ‖I D ((UnitaryLieAction D w X ^ m) f)‖ ≤ C * R ^ m * m.factorial}
      zero_mem' := ⟨0, 1, le_rfl, one_pos, by simp⟩
      add_mem' := fun ⟨C, R, a, b, c⟩ ⟨C', R', a', b', c'⟩ => ⟨C + C', R + R', by positivity, by positivity, fun m => by
        rw [map_add, map_add, add_mul, add_mul]
        exact (norm_add_le _ _).trans (add_le_add ((c m).trans (by gcongr; linarith)) ((c' m).trans (by gcongr; linarith)))⟩
      smul_mem' := fun z _ ⟨C, R, a, b, c⟩ => ⟨‖z‖ * C, R, by positivity, b, fun m => by
        rw [map_smul, map_smul, norm_smul, mul_assoc, mul_assoc, ← mul_assoc C]
        exact mul_le_mul_of_nonneg_left (c m) (norm_nonneg _)⟩ } (fun ι a v => ?_) f
  obtain ⟨R, hR, k⟩ := UnitaryTraceComparison.Arc.pow_bd A X v
  refine ⟨‖ι‖ * ‖v‖, R, by positivity, hR, fun m => ?_⟩
  rw [Lu_pow_JV_eq_JV_DL_pow, embedding_kFiniteToCuspMap, mul_assoc, mul_assoc, ← mul_assoc ‖v‖]
  exact (ι.le_opNorm _).trans (mul_le_mul_of_nonneg_left (k m) (norm_nonneg _))
theorem inner_expG_eq_zero_of_inner_Lu_pow (X) (f : CuspFiniteVectorSpan π) (v : D.E.E) (h : ∀ m, ⟪v, I D ((UnitaryLieAction D w X ^ m) f)⟫_ℂ = 0) :
    ⟪v, D.E.ρ (AutomorphicRepresentationsGL.jR w (matrixExpGL X 1)) (I D f)⟫_ℂ = 0 := by
  obtain ⟨C, R, hC, hR, k⟩ := norm_Lu_pow_le_pow_mul_factorial D w X f
  refine eq_zero_of_factorial_deriv_bound (f := fun m t => ⟪v, D.E.ρ (AutomorphicRepresentationsGL.jR w (matrixExpGL X t)) (I D ((UnitaryLieAction D w X ^ m) f))⟫_ℂ) (C := ‖v‖ * C) (R := R)
    (fun m t => ?_) hR (fun m t => (norm_inner_le_norm _ _).trans ?_) fun m => by simpa [expG_zero] using h m
  · simpa [pow_succ'] using (hasDerivAt_const t v).inner ℂ (hasDerivAt_rho_expG_Lu D w X ((UnitaryLieAction D w X ^ m) f) t)
  · rw [LinearIsometryEquiv.norm_map, mul_assoc, mul_assoc, ← mul_assoc C]
    exact mul_le_mul_of_nonneg_left (k m) (norm_nonneg _)
end KFiniteVectors.HarishChandraIrreducibility
