import Gln.AutomorphicForms.GeneralLinear.GlobalArchimedeanVectors.Statement
import Gln.AutomorphicForms.GeneralLinear.PoincareParseval.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.SmoothVectors.CongruenceNeighbourhoods
import Gln.AutomorphicForms.GeneralLinear.Proofs.Round.Help
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ConstantTerms.Basic

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_cjC
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Proofs₂.NearIdentityTestVectors GeneralLinearForms.Proofs₂.RoundPart1

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {X : Type} [MeasurableSpace X] {m : Measure X} {β : X → ℂ} {j : X → G k n}

theorem itg (hβ : Integrable β m) (hj : Measurable j) (φ : AdelicBoundedContinuous k n) (g : G k n) : Integrable (fun x => β x * φ (g * j x)) m :=
  hβ.mul_bdd (c := ‖φ‖) (φ.continuous.measurable.comp (hj.const_mul g)).aestronglyMeasurable (.of_forall fun _ => φ.norm_coe_le_norm _)

theorem bd (hβ : Integrable β m) (F : X → ℂ) (B : ℝ) (h : ∀ x, β x ≠ 0 → ‖F x‖ ≤ B) : ‖∫ x, β x * F x ∂m‖ ≤ (∫ x, ‖β x‖ ∂m) * B := by
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hβ.norm.mul_const B) (.of_forall fun x => ?_)
  by_cases h0 : β x = 0
  · simp [h0]
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (h x h0) (norm_nonneg _)

def cb (hβ : Integrable β m) (hj : Measurable j) (φ : AdelicBoundedContinuous k n) : AdelicBoundedContinuous k n := .ofNormedAddCommGroup (fun g => ∫ x, β x * φ (g * j x) ∂m) (continuous_of_dominated
  (fun g => (itg hβ hj φ g).1) (fun g => .of_forall fun x => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm _) (norm_nonneg _)) (hβ.norm.mul_const ‖φ‖)
  (.of_forall fun x => continuous_const.mul (φ.continuous.comp (continuous_mul_const _)))) _ fun g => bd hβ _ ‖φ‖ fun x _ => φ.norm_coe_le_norm _

theorem cb_apply_eq_integral (hβ : Integrable β m) (hj : Measurable j) (φ : AdelicBoundedContinuous k n) (g : G k n) : cb hβ hj φ g = ∫ x, β x * φ (g * j x) ∂m := rfl

theorem fubini_integral_weighted_integral_swap [SFinite m] (hβ : Integrable β m) {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ] (H : Y → X → ℂ) (hH : Measurable (Function.uncurry H)) (B : ℝ)
    (h : ∀ y x, ‖H y x‖ ≤ B) : ∫ y, ∫ x, β x * H y x ∂m ∂μ = ∫ x, β x * ∫ y, H y x ∂μ ∂m := by
  have hf : Integrable (Function.uncurry fun y x => β x * H y x) (μ.prod m) :=
    (hβ.comp_snd μ).mul_bdd (c := B) hH.aestronglyMeasurable (.of_forall fun z => h _ _)
  rw [integral_integral_swap hf]
  simp only [integral_const_mul]

theorem avg_cb_eq_integral_avg [SFinite m] (hβ : Integrable β m) (hj : Measurable j) {ι : Type} [Fintype ι] (V : AdelicAverageProperties k ι) (φ : AdelicBoundedContinuous k n) {u : (ι → Ad k) → G k n} {e : (ι → Ad k) → ℂ}
    (uc : Continuous u) (ec : Continuous e) (e1 : ∀ x, ‖e x‖ = 1) (g) :
    avg (fun y => cb hβ hj φ (u y * g) * e y) = ∫ x, β x * avg (fun y => φ (u y * (g * j x)) * e y) ∂m := by
  have := V.prob
  simp only [avg]
  rw [← fubini_integral_weighted_integral_swap hβ _ (fun y x => φ (u y * (g * j x)) * e y) ((φ.continuous.measurable.comp ((uc.measurable.comp measurable_fst).mul
    ((hj.comp measurable_snd).const_mul g))).mul (ec.measurable.comp measurable_fst)) ‖φ‖ fun y x => by simpa [e1] using φ.norm_coe_le_norm _]
  simp only [cb_apply_eq_integral, ← integral_mul_const, mul_assoc]

theorem co_cb_eq_integral_co [SFinite m] (b : ConverseTheoremPreliminaries.St_base) (hβ : Integrable β m) (hj : Measurable j) (c : k) (φ : AdelicBoundedContinuous k n) (g : G k n) :
    co c 0 (cb hβ hj φ) g = ∫ x, β x * co c 0 φ (g * j x) ∂m := by
  have h1 := b.co1 k n c
  have cw : ∀ p ≤ n - 1, co c p (cb hβ hj φ) = fun g => ∫ x, β x * co c p φ (g * j x) ∂m := fun p hp' => by
    induction hp' using Nat.decreasingInduction with
    | self => rw [h1.top _ _ (by omega), h1.top _ _ (by omega)]; rfl
    | of_succ p hp ih =>
      obtain ⟨L, -, hL⟩ := h1.clm (p + 1)
      have st := fun F => show co c p F = _ from h1.step (p + 1) F p.succ_pos (by omega)
      rw [st, st, ih, ← hL]
      exact funext fun x => avg_cb_eq_integral_avg hβ hj (b.avg k _) (L φ) cont_col (continuous_conj.comp ((b.psi k).2.2.1.comp (by
        simp only [lst_eq_apply_last₂]; exact continuous_const.mul (continuous_apply _)))) (fun x => by simp [(b.psi k).2.1]) x
  rw [cw 0 (Nat.zero_le _)]

theorem cong (F F' : X → ℂ) (h : ∀ x, β x ≠ 0 → F x = F' x) : ∫ x, β x * F x ∂m = ∫ x, β x * F' x ∂m := by
  congr 1
  funext x
  by_cases h0 : β x = 0
  · simp [h0]
  · rw [h x h0]

theorem cong' (F F' : X → ℂ) (e : ℂ) (h : ∀ x, β x ≠ 0 → F x = e * F' x) : ∫ x, β x * F x ∂m = e * ∫ x, β x * F' x ∂m := by
  rw [cong F _ h, ← integral_const_mul]
  simp only [mul_left_comm e]

theorem lev_cb_of_lev_translate (hβ : Integrable β m) (hj : Measurable j) (φ : AdelicBoundedContinuous k n) (S : Set (Pl k)) (M) (h : ∀ x, β x ≠ 0 → Lev S M (RightTranslationOperator₂ (j x) φ)) : Lev S M (cb hβ hj φ) :=
  fun y g hy => cong _ _ fun x hx => h x hx y g hy

theorem in_cb_of_in_translate [SFinite m] (b : ConverseTheoremPreliminaries.St_base) (hβ : Integrable β m) (hj : Measurable j) (φ : AdelicBoundedContinuous k n) η (S : Set (Pl k)) (a : Sys k) (hc : ∀ v ∉ S, (a v).card = n)
    (h : ∀ x, β x ≠ 0 → In η S a (RightTranslationOperator₂ (j x) φ)) : In η S a (cb hβ hj φ) := by
  refine ⟨⟨fun γ g e => cong _ _ fun x hx => (h x hx).1.1 γ g e, fun i a1 a2 g => ?_⟩, fun z g => cong' _ _ _ fun x hx => (h x hx).2.1 z g,
    fun v e => ⟨hc v e, fun κ hκ g => cong _ _ fun x hx => ((h x hx).2.2 v e).2.1 κ hκ g, fun ϖ hϖ i d g => ?_⟩⟩
  · have := avg_cb_eq_integral_avg hβ hj (b.avg k (Blk n i)) φ cont_uni (continuous_const (y := (1 : ℂ))) (by simp) g
    simp only [mul_one] at this
    rw [this, cong _ (fun _ => 0) fun x hx => by simp only [← mul_assoc]; exact (h x hx).1.2 i a1 a2 g]
    simp
  · have f := GodementJacquet.ConstantTermProperties.orb_fin b.cos v i ϖ hϖ d
    refine Eq.trans ?_ (cong' (m := m) (fun x => hecke v (blockScalarDiagonal i ϖ) (RightTranslationOperator₂ (j x) φ) g) _ _ fun x hx => ((h x hx).2.2 v e).2.2 ϖ hϖ i d g)
    simp only [hecke, finsum_mem_eq_finite_toFinset_sum _ f, Finset.mul_sum]
    exact (integral_finsetSum _ fun h _ => itg hβ hj φ _).symm

theorem ip_cb_left_eq_integral [SFinite m] [IsFiniteMeasure (mu0 k n)] (hβ : Integrable β m) (hj : Measurable j) (φ ψ : AdelicBoundedContinuous k n) :
    ip (cb hβ hj φ) ψ = ∫ x, β x * ip (fun g => φ (g * j x)) ψ ∂m := by
  unfold ip
  rw [← fubini_integral_weighted_integral_swap hβ _ (fun y x => φ (y * j x) * conj (ψ y)) ((φ.continuous.measurable.comp (measurable_fst.mul (hj.comp measurable_snd))).mul
    ((continuous_conj.comp ψ.continuous).measurable.comp measurable_fst)) (‖φ‖ * ‖ψ‖) fun y x => by
      rw [norm_mul, RCLike.norm_conj]; exact mul_le_mul (φ.norm_coe_le_norm _) (ψ.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)]
  simp only [cb_apply_eq_integral, ← integral_mul_const, mul_assoc]

theorem innerProduct_conj_symm (F F' : G k n → ℂ) : ip F F' = conj (ip F' F) := by
  unfold ip
  rw [← integral_conj]
  simp only [map_mul, Complex.conj_conj, mul_comm]

theorem innerProduct_convolution_right [SFinite m] [IsFiniteMeasure (mu0 k n)] (hβ : Integrable β m) (hj : Measurable j) (φ ψ : AdelicBoundedContinuous k n) :
    ip φ (cb hβ hj ψ) = ∫ x, conj (β x) * ip φ (fun g => ψ (g * j x)) ∂m := by
  rw [innerProduct_conj_symm, ip_cb_left_eq_integral, ← integral_conj]
  simp only [map_mul, ← innerProduct_conj_symm]

theorem exists_boundedContinuous_of_cuspForm {φ : G k n → ℂ} (h : IsCuspForm φ) : ∃ w : AdelicBoundedContinuous k n, ⇑w = φ := by
  obtain ⟨C, hC⟩ := h.bdd
  exact ⟨.ofNormedAddCommGroup φ h.cont C hC, rfl⟩

theorem cl_data (b : ConverseTheoremPreliminaries.St_base) (f : Form k) (w : G k f.n → ℂ) (h : InCuspidalClass f w) : ∃ η S a M, In η S a w ∧ IsModulus₂ Set.univ M ∧ Lev Set.univ M w ∧
    ∀ w' : AdelicBoundedContinuous k f.n, ∀ M', In η S a w' → IsModulus₂ Set.univ M' → Lev Set.univ M' w' → ⇑w' ≠ 0 → InCuspidalClass f w' := by
  obtain ⟨hc, hs, M, hM, hL⟩ := h
  obtain ⟨η, -, h2, -⟩ := (b.chr k).1 ⟨f.n, f.pos, w, hc⟩
  have : ∀ v, ∃ a, (∃ a, Sat v f.φ a ∧ Sat v w a) → Sat v f.φ a ∧ Sat v w a := fun v => by
    by_cases e : ∃ a, Sat v f.φ a ∧ Sat v w a
    · exact e.imp fun a ha _ => ha
    · exact ⟨0, fun e' => absurd e' e⟩
  choose a ha using this
  refine ⟨η, {v | ¬ ∃ a, Sat v f.φ a ∧ Sat v w a}, a, M, ⟨(b.cusp k f.n w).1 hc, h2, fun v hv => (ha v (not_not.1 hv)).2⟩, hM, hL, fun w' M' h1 h2 h3 h4 =>
    ⟨(b.cusp k f.n w').2 w'.continuous h1.1 (fun z => ⟨_, h1.2.1 z⟩) ⟨_, w'.norm_coe_le_norm⟩ h4, ?_, M', h2, h3⟩⟩
  exact Filter.Eventually.mono hs fun v hv => ⟨a v, (ha v hv).1, h1.2.2 v (not_not.2 hv)⟩

end GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_cjC
