import Gln.AutomorphicForms.GeneralLinear.Proofs.GlobalArchimedeanVectors.LevelClass

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_pkg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_cjC
open scoped Pointwise

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {M : (Ad k)ˣ} {α : G k n → ℝ}

theorem kernel_integrable (K : KernelsHeckeCharacters.Ker M α) : Integrable (fun y => (α y : ℂ)) Measure.haar :=
  (continuous_ofReal.comp K.cont).integrable_of_hasCompactSupport (K.cpt.comp_left Complex.ofReal_zero)

def T (K : KernelsHeckeCharacters.Ker M α) (w : AdelicBoundedContinuous k n) : AdelicBoundedContinuous k n := cb (kernel_integrable K) measurable_id w

theorem T_eq (K : KernelsHeckeCharacters.Ker M α) (w : AdelicBoundedContinuous k n) : ⇑(T K w) = cv α w := rfl

omit [AdeleTopologyProperties k] in
theorem translate_eq_archComponent (K : KernelsHeckeCharacters.Ker M α) {F : G k n → ℂ} (h : Lev Set.univ M F) {y : G k n} (hy : (α y : ℂ) ≠ 0) (g : G k n) : F (g * y) = F (g * jE (glInfiniteComponent y)) := by
  rw [← h _ (g * jE (glInfiniteComponent y)) (K.fin y fun e => hy (by rw [e]; rfl)), mul_assoc, mul_inv_cancel_left]

theorem T_mem (b : ConverseTheoremPreliminaries.St_base) (hsp : SmoothVectors₃.LevelEigenspaceClosed) (K : KernelsHeckeCharacters.Ker M α) {η S a} {w : AdelicBoundedContinuous k n} (h : In η S a w) (hl : Lev Set.univ M w) : In η S a (T K w) ∧ Lev Set.univ M (T K w) := by
  have s := (hsp k n η S Set.univ a M fun v hv => (h.2.2 v hv).1).2 w
  have e : ∀ y, (α y : ℂ) ≠ 0 → RightTranslationOperator₂ (id y) w = RightTranslationOperator₂ (jE (glInfiniteComponent y)) w := fun y hy => BoundedContinuousFunction.ext fun g => translate_eq_archComponent K hl hy g
  exact ⟨in_cb_of_in_translate b _ _ w η S a (fun v hv => (h.2.2 v hv).1) fun y hy => by rw [e y hy]; exact s.1 _ (fun v _ => ((b.cmp k n).jE _).2 v) h,
    lev_cb_of_lev_translate _ _ w _ M fun y hy => by rw [e y hy]; exact s.2 _ hl⟩

theorem T_co (b : ConverseTheoremPreliminaries.St_base) (K : KernelsHeckeCharacters.Ker M α) (w : AdelicBoundedContinuous k n) : co 1 0 (T K w) = cv α (co 1 0 w) := funext fun g => co_cb_eq_integral_co b _ _ 1 w g

theorem bd_step (K : KernelsHeckeCharacters.Ker M α) {F : G k n → ℂ} (h : Lev Set.univ M F) (Ω : Set (GL (Fin n) (EE k))) (B : ℝ) (hB : ∀ y ∈ Ω * glInfiniteComponent '' tsupport α, ‖F (jE y)‖ ≤ B) :
    ∀ y ∈ Ω, ‖cv α F (jE y)‖ ≤ (∫ x, ‖(α x : ℂ)‖ ∂Measure.haar) * B := fun y hy => bd (kernel_integrable K) _ B fun z hz => by
  rw [translate_eq_archComponent K h hz, ← map_mul]
  exact hB _ (Set.mul_mem_mul hy ⟨z, subset_tsupport _ fun e => hz (by rw [show α z = 0 from e]; rfl), rfl⟩)

theorem pos_step (K : KernelsHeckeCharacters.Ker M α) {F : G k n → ℂ} (hF : Continuous F) (h : Lev Set.univ M F) (c : ℂ) (g : G k n) (hp : ∀ z, α z ≠ 0 → 0 < (c * F (g * jE (glInfiniteComponent z))).re) :
    0 < (c * cv α F g).re := by
  have c1 : Continuous fun z => α z * (c * F (g * z)).re := K.cont.mul (continuous_re.comp (continuous_const.mul (hF.comp (continuous_const_mul g))))
  have c2 : Continuous fun z => (α z : ℂ) * (c * F (g * z)) := (continuous_ofReal.comp K.cont).mul (continuous_const.mul (hF.comp (continuous_const_mul g)))
  have e : (c * cv α F g).re = ∫ z, α z * (c * F (g * z)).re ∂Measure.haar := by
    unfold cv
    rw [← integral_const_mul]
    simp only [mul_left_comm c]
    refine (integral_re (c2.integrable_of_hasCompactSupport (K.cpt.comp_left (g := ofReal) Complex.ofReal_zero).mul_right)).symm.trans ?_
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
  have p : ∀ z, α z ≠ 0 → 0 < α z * (c * F (g * z)).re := fun z hz => mul_pos (lt_of_le_of_ne (K.pos.2 z) hz.symm) (by
    rw [translate_eq_archComponent K h (by exact_mod_cast hz)]; exact hp z hz)
  rw [e]
  refine c1.integral_pos_of_hasCompactSupport_nonneg_nonzero K.cpt.mul_right (fun z => ?_) (p 1 K.pos.1.ne').ne'
  by_cases hz : α z = 0
  · simp [hz]
  · exact (p z hz).le

theorem convolution_translate₂ (F : G k n → ℂ) (x z : G k n) : cv α F (x * z) = ∫ y, (α (z⁻¹ * y) : ℂ) * F (x * y) ∂Measure.haar := by
  unfold cv
  rw [← integral_mul_left_eq_self (fun y => (α (z⁻¹ * y) : ℂ) * F (x * y)) z]
  simp only [inv_mul_cancel_left, mul_assoc]

theorem T_cs (K : KernelsHeckeCharacters.Ker M α) (w : AdelicBoundedContinuous k n) : Continuous fun z => RightTranslationOperator₂ z (T K w) := by
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  obtain ⟨N, hN, hN'⟩ := exists_compact_mem_nhds z₀
  have hs : ∀ z ∈ N, ∀ y, y ∉ N * tsupport α → α (z⁻¹ * y) = 0 := fun z hz y hy => by
    by_contra e
    exact hy ⟨z, hz, _, subset_tsupport _ e, mul_inv_cancel_left z y⟩
  have ca : ∀ z : G k n, Continuous fun y => (α (z⁻¹ * y) : ℂ) := fun z => continuous_ofReal.comp (K.cont.comp (continuous_const_mul _))
  have ia : ∀ z : G k n, Integrable (fun y => (α (z⁻¹ * y) : ℂ)) Measure.haar := fun z => (kernel_integrable K).comp_mul_left z⁻¹
  have h1 := (continuousOn_integral_of_compact_support (μ := (Measure.haar : Measure (G k n))) (f := fun z y => ‖(α (z⁻¹ * y) : ℂ) - α (z₀⁻¹ * y)‖) (s := N) (hN.mul K.cpt.isCompact)
    (((continuous_ofReal.comp (K.cont.comp (continuous_fst.inv.mul continuous_snd))).sub ((ca z₀).comp continuous_snd)).norm.continuousOn)
    fun z y hz hy => by rw [hs z hz y hy, hs z₀ (mem_of_mem_nhds hN') y hy]; simp).continuousAt hN'
  have h2 := h1.tendsto.mul_const ‖w‖
  simp only [sub_self, norm_zero, integral_zero, zero_mul] at h2
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun z => (BoundedContinuousFunction.norm_le (by positivity)).2 fun x => ?_) h2)
  have := bd ((ia z).sub (ia z₀)) (fun y => w (x * y)) ‖w‖ fun y _ => w.norm_coe_le_norm _
  refine le_trans (le_of_eq ?_) this
  congr 1
  show cv α w (x * z) - cv α w (x * z₀) = _
  rw [convolution_translate₂, convolution_translate₂]
  refine (integral_sub (itg (ia z) measurable_id w x) (itg (ia z₀) measurable_id w x)).symm.trans ?_
  simp only [Pi.sub_apply, sub_mul, id]

theorem T_ne (K : KernelsHeckeCharacters.Ker M α) (v : AdelicBoundedContinuous k n) (h : T K v ≠ 0) : ∃ ε : ℝ, 0 < ε ∧ ∀ s, ‖s - v‖ ≤ ε → T K s ≠ 0 := by
  obtain ⟨g, hg⟩ : ∃ g, T K v g ≠ 0 := by
    by_contra e
    push Not at e
    exact h (BoundedContinuousFunction.ext e)
  have hA : 0 ≤ ∫ x, ‖(α x : ℂ)‖ ∂Measure.haar := integral_nonneg fun _ => norm_nonneg _
  have h0 := norm_pos_iff.2 hg
  refine ⟨‖T K v g‖ / ((∫ x, ‖(α x : ℂ)‖ ∂Measure.haar) + 1), by positivity, fun s hs e => ?_⟩
  have := bd (kernel_integrable K) (fun y => (s - v) (g * y)) _ fun y _ => ((s - v).norm_coe_le_norm _).trans hs
  have e2 : ∫ y, (α y : ℂ) * (s - v) (g * y) ∂Measure.haar = T K s g - T K v g := by
    simp only [BoundedContinuousFunction.sub_apply, mul_sub]
    exact integral_sub (itg (kernel_integrable K) measurable_id s g) (itg (kernel_integrable K) measurable_id v g)
  rw [e2, e, ← mul_div_assoc, le_div_iff₀ (by positivity)] at this
  simp only [BoundedContinuousFunction.coe_zero, Pi.zero_apply, zero_sub, norm_neg] at this
  nlinarith

def ipL [IsFiniteMeasure (mu0 k n)] (w : AdelicBoundedContinuous k n) : AdelicBoundedContinuous k n →L[ℂ] ℂ := LinearMap.mkContinuous
  { toFun := fun u => ip u w
    map_add' := fun u v => by
      unfold ip
      simp only [BoundedContinuousFunction.coe_add, Pi.add_apply, add_mul]
      exact integral_add ((u * star w).integrable _) ((v * star w).integrable _)
    map_smul' := fun c u => by
      unfold ip
      rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
      simp only [BoundedContinuousFunction.coe_smul, smul_eq_mul, mul_assoc] }
  (‖w‖ * (mu0 k n).real Set.univ) fun u => (norm_integral_le_of_norm_le_const (C := ‖u‖ * ‖w‖) (.of_forall fun g => by
    rw [norm_mul, RCLike.norm_conj]; exact mul_le_mul (u.norm_coe_le_norm _) (w.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)

end GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_pkg
