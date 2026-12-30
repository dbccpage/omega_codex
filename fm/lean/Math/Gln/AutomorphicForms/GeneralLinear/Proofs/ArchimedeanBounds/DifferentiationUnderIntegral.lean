import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanBounds.HaarMeasure
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.PrincipalSeries

open Filter Complex RamanujanSelberg Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanBounds_der
open GeneralLinearForms.RankinSelbergDefinitions hiding IsSmoothVector₃
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Proofs₂.MatrixDerivatives GeneralLinearForms.Proofs₂.FirstRowExpansion GeneralLinearForms.Proofs₂.RealCapelliEigenvalues GeneralLinearForms.Proofs₂.ArchimedeanBounds_res GeneralLinearForms.Proofs₂.CapelliProducts GeneralLinearForms.Proofs₂.ArchimedeanHaarMeasure

variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}

def IsWordDifferentialOperator (T : (GL (Fin n) 𝕜 → ℂ) → GL (Fin n) 𝕜 → ℂ) : Prop :=
  ∃ (S : Finset (List (VectorFieldIndex n))) (q : List (VectorFieldIndex n) → ℂ), ∀ f, Sm f → ∀ g, T f g = ∑ w ∈ S, q w * wordDerivative w f g

theorem dop_of_forall_apply_eq {T : (GL (Fin n) 𝕜 → ℂ) → GL (Fin n) 𝕜 → ℂ} (D : W 𝕜 n) (h : ∀ f : V 𝕜 n, (D.1 f).1 = T f.1) : IsWordDifferentialOperator T := by
  obtain ⟨q, hq⟩ := act D
  exact ⟨q.support, q, fun f hf g => by rw [← h ⟨f, hf⟩]; exact hq _ le_rfl _ g⟩

theorem dop_wd_list (L : List (Fin n × Fin n)) : IsWordDifferentialOperator (AdaptedFunctions.wd (𝕜 := 𝕜) L) := by
  refine dop_of_forall_apply_eq (L.map fun p => ComplexifiedBasisField p.1 p.2).prod fun f => ?_
  induction L with
  | nil => rfl
  | cons p L ih => exact (Ev_val p.1 p.2 _).trans (congrArg _ ih)

theorem dop_caps_list (u : List ℂ) : IsWordDifferentialOperator (caps (𝕜 := 𝕜) (n := n) u) := by
  refine dop_of_forall_apply_eq (u.map fun a => capelliDeterminant ComplexifiedBasisField a).prod fun f => ?_
  induction u with
  | nil => rfl
  | cons a u ih =>
    have e : (capelliDeterminant ComplexifiedBasisField a : W 𝕜 n).1 = capelliDeterminant ElementaryMatrixOperator₃ a := map_capelliDet₂ (W 𝕜 n).val ComplexifiedBasisField a
    rw [List.map_cons, List.prod_cons, MulMemClass.coe_mul, Module.End.mul_apply, e, cap_val, ih]; rfl

theorem smooth_wordDerivative {f : GL (Fin n) 𝕜 → ℂ} (h : Sm f) (w : List (VectorFieldIndex n)) : Sm (wordDerivative w f) := by
  rw [← wp_val w ⟨f, h⟩]; exact (wp w ⟨f, h⟩).2

theorem wdk_const_mul_comp_mul_left (w : List (VectorFieldIndex n)) (c : ℂ) (f : GL (Fin n) 𝕜 → ℂ) (y : GL (Fin n) 𝕜) : wordDerivative w (fun z => c * f (y * z)) = fun x => c * wordDerivative w f (y * x) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    funext x
    change fld p (wordDerivative w _) x = c * fld p _ _
    rw [ih]
    simp only [fld, lie, MonoidHom.id_apply, mul_assoc]
    exact deriv_const_mul_field c

theorem wdk_eq_zero_of_notMem_closed {S : Set (GL (Fin n) 𝕜)} (hS : IsClosed S) {f : GL (Fin n) 𝕜 → ℂ} (h : ∀ g ∉ S, f g = 0) (w : List (VectorFieldIndex n)) : ∀ g ∉ S, wordDerivative w f g = 0 := by
  induction w with
  | nil => exact h
  | cons p w ih =>
    intro g hg
    change deriv (fun t : ℝ => wordDerivative w f (g * ex _ t)) 0 = 0
    generalize single p.1 p.2.1 (if p.2.2 then (RCLike.I : 𝕜) else 1) = X
    have hc : ContinuousAt (fun t => g * ex X t) 0 := continuousAt_const.mul (emb.isInducing.continuousAt_iff.2 (ex_deriv X).continuousAt)
    have : ∀ᶠ t in 𝓝 (0 : ℝ), g * ex X t ∈ Sᶜ := hc (hS.isOpen_compl.mem_nhds (by simpa only [ex_zero, mul_one, mem_compl_iff] using hg))
    rw [Filter.EventuallyEq.deriv_eq (f := fun _ => 0) (this.mono fun t ht => ih _ ht), deriv_const]

def K2 (A : GL (Fin n) 𝕜 → GL (Fin n) 𝕜 → ℂ) : Prop :=
  ∃ Φ : Mx n 𝕜 × Mx n 𝕜 → ℂ, ContDiffOn ℝ ∞ Φ (U n 𝕜 ×ˢ U n 𝕜) ∧ ∀ x g, A x g = Φ (vl x, vl g)

theorem K2.kernel_class_word_derivative {A : GL (Fin n) 𝕜 → GL (Fin n) 𝕜 → ℂ} (h : K2 A) (w : List (VectorFieldIndex n)) : K2 fun x => wordDerivative w (A x) := by
  induction w with
  | nil => exact h
  | cons p w ih =>
    obtain ⟨Φ, h1, h2⟩ := ih
    have hO : IsOpen (U n 𝕜 ×ˢ U n 𝕜) := U_open.prod U_open
    change K2 fun x g => deriv (fun t : ℝ => ArchimedeanWhittaker.wordDerivative w (A x) (g * ex _ t)) 0
    generalize single p.1 p.2.1 (if p.2.2 then (RCLike.I : 𝕜) else 1) = X
    refine ⟨fun y => fderiv ℝ Φ y (0, FirstRowExpansion.mulR X y.2), (contDiffOn_fderiv_smooth hO h1).clm_apply
      (contDiff_const.prodMk ((FirstRowExpansion.mulR X).contDiff.comp contDiff_snd)).contDiffOn, fun x g => ?_⟩
    have a1 : HasDerivAt (fun t : ℝ => vl (g * ex X t)) (mulL g.val X) 0 := (mulL g.val).hasFDerivAt.comp_hasDerivAt 0 (ex_deriv X)
    have a2 : DifferentiableAt ℝ Φ (vl x, vl (g * ex X 0)) := dat hO h1 ⟨mem_U x, mem_U (g * ex X 0)⟩
    have a3 := a2.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_const (0 : ℝ) (vl x)).prodMk a1)
    rw [ex_zero, mul_one] at a3
    simp only [h2]
    exact a3.deriv

theorem jc {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (w : List (VectorFieldIndex n)) : Continuous fun p : GL (Fin n) 𝕜 × GL (Fin n) 𝕜 => wordDerivative w (fun y => f (y * p.1)) p.2 := by
  have h : K2 fun x y : GL (Fin n) 𝕜 => f (y * x) := by
    refine ⟨fun p => ex0 f fun a b => ∑ c, p.2 a c * p.1 c b, ((smooth_iff_contDiffOn_extendZero f).1 hf).comp ?_ fun p hp => ?_, fun x g => (extendZero_apply_toMatrix f (g * x)).symm⟩
    · refine ContDiff.contDiffOn ?_; fun_prop
    · show (Matrix.of p.2 * Matrix.of p.1).det ≠ 0
      rw [Matrix.det_mul]; exact mul_ne_zero hp.2 hp.1
  obtain ⟨Φ, h1, h2⟩ := h.kernel_class_word_derivative w
  simp only [h2]
  exact h1.continuousOn.comp_continuous ((emb.continuous.comp continuous_fst).prodMk (emb.continuous.comp continuous_snd)) fun p => ⟨mem_U _, mem_U _⟩

theorem isCompact_setOf_bounded (C : ℝ) : IsCompact {g : GL (Fin n) 𝕜 | HasEntriesBoundedBy C g} := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have h1 : IsCompact {x : Matrix (Fin n) (Fin n) 𝕜 | ∀ a b, x a b ∈ Metric.closedBall (0 : 𝕜) C} :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  have := Units.isClosedEmbedding_embedProduct.isCompact_preimage (h1.prod (h1.image MulOpposite.continuous_op))
  refine this.of_isClosed_subset ?_ fun g hg => ⟨fun a b => by simpa using (hg a b).1, g.inv, fun a b => by simpa using (hg a b).2, rfl⟩
  simp only [HasEntriesBoundedBy, setOf_forall, setOf_and]
  refine isClosed_iInter fun a => isClosed_iInter fun b => IsClosed.inter (isClosed_le ?_ continuous_const) (isClosed_le ?_ continuous_const)
  · exact ((Units.continuous_val : Continuous fun x : GL (Fin n) 𝕜 => x.val).matrix_elem a b).norm
  · exact ((Units.continuous_coe_inv : Continuous fun x : GL (Fin n) 𝕜 => (x⁻¹).val).matrix_elem a b).norm

theorem auxiliary_property_holds (hd : ArchimedeanRankinSelberg.LieDerivativeUnderIntegral) (ν : Measure (GL (Fin n) 𝕜)) [IsFiniteMeasureOnCompacts ν] (A : GL (Fin n) 𝕜 → GL (Fin n) 𝕜 → ℂ) (h1 : ∀ z, Sm (A z))
    (h2 : ∀ w, Continuous fun p : GL (Fin n) 𝕜 × GL (Fin n) 𝕜 => wordDerivative w (A p.1) p.2)
    (h3 : ∀ Ω, IsCompact Ω → ∃ K, IsCompact K ∧ ∀ w, ∀ g ∈ Ω, ∀ z ∉ K, wordDerivative w (A z) g = 0) :
    Sm (fun g => ∫ z, A z g ∂ν) ∧ ∀ T, IsWordDifferentialOperator T → ∀ g, T (fun g => ∫ z, A z g ∂ν) g = ∫ z, T (A z) g ∂ν := by
  have := borel₂ (𝕜 := 𝕜) (n := n)
  have hi : ∀ w g, Integrable (fun z => wordDerivative w (A z) g) ν := fun w g => by
    obtain ⟨K, hK, h⟩ := h3 {g} isCompact_singleton
    exact ((h2 w).comp (Continuous.prodMk_left g)).integrable_of_hasCompactSupport (HasCompactSupport.intro hK (h w g rfl))
  obtain ⟨a1, a2⟩ := hd 𝕜 n _ ν A h1 (fun w g => (hi w g).1) (fun w C => by
    obtain ⟨K, hK, h⟩ := h3 _ (isCompact_setOf_bounded C)
    obtain ⟨M, hM⟩ := (hK.prod (isCompact_setOf_bounded C)).exists_bound_of_continuousOn (h2 w).continuousOn
    refine ⟨K.indicator fun _ => M, (integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hK.measure_lt_top.ne enorm_ne_top), fun x g hg => ?_⟩
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]; exact hM (x, g) ⟨hx, hg⟩
    · rw [indicator_of_notMem hx, h w g hg x hx, norm_zero])
  refine ⟨a1, fun T ⟨S, q, hT⟩ g => ?_⟩
  simp only [hT _ a1, hT _ (h1 _), a2]
  rw [integral_finsetSum _ fun w _ => (hi w g).const_mul _]
  exact Finset.sum_congr rfl fun w _ => (integral_const_mul _ _).symm

end GeneralLinearForms.Proofs₂.ArchimedeanBounds_der
