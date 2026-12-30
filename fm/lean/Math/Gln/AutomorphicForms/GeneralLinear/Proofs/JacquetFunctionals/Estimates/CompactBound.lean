import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.TranslationContinuity
import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.WhittakerUniqueness

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetDifferentiationUnderIntegral
open GeneralLinearForms.Proofs₂.SmoothFunctionsOnGL GeneralLinearForms.Proofs₂.LieDerivativeTranslation GeneralLinearForms.Proofs₂.SmoothTranslationBounds GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem exp_entry_at (X : Matrix (Fin n) (Fin n) 𝕜) (a b : Fin n) (t : ℝ) :
    HasDerivAt (fun t : ℝ => (NormedSpace.exp (((t : 𝕜)) • X)) a b) ((NormedSpace.exp (((t : 𝕜)) • X) * X) a b) t := by
  let _ : NormedRing (Matrix (Fin n) (Fin n) 𝕜) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) 𝕜) := Matrix.linftyOpNormedAlgebra
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) X t
  let Lm : Matrix (Fin n) (Fin n) 𝕜 →L[ℝ] 𝕜 := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ 𝕜 a b)
  have h2 := Lm.hasFDerivAt.comp_hasDerivAt t h
  have e : (fun t : ℝ => (NormedSpace.exp (((t : 𝕜)) • X)) a b) = (⇑Lm ∘ fun u : ℝ => NormedSpace.exp (u • X)) := by
    funext t
    rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜) t X]
    rfl
  rw [e, ← RCLike.real_smul_eq_coe_smul (K := 𝕜) t X]; exact h2

theorem hasDerivAt_vl_exq (X : Matrix (Fin n) (Fin n) 𝕜) (t : ℝ) : HasDerivAt (fun t : ℝ => vl (oneParameterExp X t)) (uv ((oneParameterExp X t).val * X)) t :=
  hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun b => exp_entry_at X a b t

theorem curve_at (x : GL (Fin n) 𝕜) (X : Matrix (Fin n) (Fin n) 𝕜) (t : ℝ) :
    HasDerivAt (fun t : ℝ => vl (x * oneParameterExp X t)) (uv ((x * oneParameterExp X t).val * X)) t := by
  have := (mulL x.val 1).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_vl_exq X t)
  have e : (mulL x.val 1) (uv ((oneParameterExp X t).val * X)) = uv ((x * oneParameterExp X t).val * X) := by
    rw [mulL_apply]
    show (x.val * ((oneParameterExp X t).val * X) * 1 : Matrix _ _ 𝕜) = (x * oneParameterExp X t).val * X
    rw [mul_one, Units.val_mul, Matrix.mul_assoc]
  rw [e] at this
  refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
  show (x * oneParameterExp X u).val = x.val * (oneParameterExp X u).val * 1
  rw [mul_one, Units.val_mul]

theorem hasDerivAt_apply_mul_exq {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (x : GL (Fin n) 𝕜) (X : Matrix (Fin n) (Fin n) 𝕜) (t : ℝ) :
    HasDerivAt (fun t : ℝ => f (x * oneParameterExp X t)) (li X f (x * oneParameterExp X t)) t := by
  obtain ⟨Φ, H⟩ := rep_one hf
  rw [H.lieDeriv_eq_fderiv_of_rep]
  exact H.chain (curve_at x X t)

theorem exq_inv_eq_exq_neg (X : Matrix (Fin n) (Fin n) 𝕜) (t : ℝ) : (oneParameterExp X t)⁻¹ = oneParameterExp (-X) t := by
  have h1 : (oneParameterExp X t).val = NormedSpace.exp ((t : 𝕜) • X) := IsUnit.unit_spec _
  have h2 : (oneParameterExp (-X) t).val = NormedSpace.exp ((t : 𝕜) • -X) := IsUnit.unit_spec _
  have h3 : (oneParameterExp X t).val * (oneParameterExp (-X) t).val = 1 := by
    rw [h1, h2, smul_neg, Matrix.exp_neg]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp _))
  exact inv_eq_of_mul_eq_one_right (Units.ext (by rw [Units.val_mul, h3]; rfl))

theorem continuous_exq_val_apply (X : Matrix (Fin n) (Fin n) 𝕜) (a b : Fin n) : Continuous fun t : ℝ => (oneParameterExp X t).val a b :=
  continuous_iff_continuousAt.mpr fun t => (exp_entry_at X a b t).continuousAt

theorem exists_Bn_mul_exq_on_Icc (g : GL (Fin n) 𝕜) (X : Matrix (Fin n) (Fin n) 𝕜) : ∃ C : ℝ, ∀ t ∈ Set.Icc (-1 : ℝ) 1, HasEntriesBoundedBy C (g * oneParameterExp X t) := by
  have hc : Continuous fun t : ℝ => ∑ a, ∑ b, (‖(g * oneParameterExp X t).val a b‖ + ‖(g * oneParameterExp X t).inv a b‖) := by
    refine continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun b _ => Continuous.add ?_ ?_
    · simp only [Units.val_mul, Matrix.mul_apply]
      exact (continuous_finset_sum _ fun c _ => continuous_const.mul (continuous_exq_val_apply X c b)).norm
    · have e : ∀ t, (g * oneParameterExp X t).inv a b = ∑ c, (oneParameterExp (-X) t).val a c * g⁻¹.val c b := by
        intro t
        have : (g * oneParameterExp X t).inv = ((oneParameterExp X t)⁻¹ * g⁻¹).val := by rw [← _root_.mul_inv_rev]; rfl
        rw [this, exq_inv_eq_exq_neg, Units.val_mul, Matrix.mul_apply]
      simp only [e]
      exact (continuous_finset_sum _ fun c _ => (continuous_exq_val_apply (-X) a c).mul continuous_const).norm
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-1 : ℝ) 1) hc.continuousOn
  refine ⟨C, fun t ht a b => ?_⟩
  have h1 := hC t ht
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)] at h1
  have h : ‖(g * oneParameterExp X t).val a b‖ + ‖(g * oneParameterExp X t).inv a b‖ ≤ ∑ a, ∑ b, (‖(g * oneParameterExp X t).val a b‖ + ‖(g * oneParameterExp X t).inv a b‖) :=
    calc _ ≤ ∑ b', (‖(g * oneParameterExp X t).val a b'‖ + ‖(g * oneParameterExp X t).inv a b'‖) :=
          Finset.single_le_sum (f := fun b' => ‖(g * oneParameterExp X t).val a b'‖ + ‖(g * oneParameterExp X t).inv a b'‖) (fun _ _ => by positivity) (Finset.mem_univ b)
      _ ≤ _ := Finset.single_le_sum (f := fun a' => ∑ b', (‖(g * oneParameterExp X t).val a' b'‖ + ‖(g * oneParameterExp X t).inv a' b'‖)) (fun _ _ => by positivity) (Finset.mem_univ a)
  exact ⟨by linarith [norm_nonneg ((g * oneParameterExp X t).inv a b)], by linarith [norm_nonneg ((g * oneParameterExp X t).val a b)]⟩

theorem ptb (h2 : St_k2) (M : List CharacterEntry) (C : ℝ) : ∃ K : ℝ, ∀ h ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) M, ∀ B : ℝ, (∀ o, IsUnitaryGL o → ‖h o‖ ≤ B) → ∀ z, HasEntriesBoundedBy C z → ‖h z‖ ≤ K * B := by
  obtain ⟨k, hk⟩ := base (𝕜 := 𝕜) (n := n) h2 M 0
  refine ⟨((n * (n * C)) ^ k) ^ n, fun h hh B hB z hz => ?_⟩
  have := hk M (fun i _ => by simp) h hh B hB z C hz 1 (by simp [IsUnitaryGL])
  rwa [one_mul] at this

lemma exists_entryBound_generalLinearGroup (g : GL (Fin n) 𝕜) : ∃ C, HasEntriesBoundedBy C g := by
  refine ⟨∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖), fun a b => ?_⟩
  have h : ‖g.val a b‖ + ‖g.inv a b‖ ≤ ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) :=
    calc ‖g.val a b‖ + ‖g.inv a b‖ ≤ ∑ b', (‖g.val a b'‖ + ‖g.inv a b'‖) :=
          Finset.single_le_sum (f := fun b' => ‖g.val a b'‖ + ‖g.inv a b'‖) (fun _ _ => by positivity) (Finset.mem_univ b)
      _ ≤ _ := Finset.single_le_sum (f := fun a' => ∑ b', (‖g.val a' b'‖ + ‖g.inv a' b'‖)) (fun _ _ => by positivity) (Finset.mem_univ a)
  exact ⟨le_trans (le_add_of_nonneg_right (norm_nonneg _)) h, le_trans (le_add_of_nonneg_left (norm_nonneg _)) h⟩

theorem main : St_k1 → LieDerivativeRules → ChainRuleAlongCurve → InducedSpaceStability → St_k2 → DifferentiationUnderIntegralFamily := by
  intro _ _ _ hk1d h2 𝕜 _ n Y _ _ _ _ ν M N Φ b hΦ hb hP hcont
  have hw : ∀ w y, wordDerivative w (Φ y) ∈ NormalisedPrincipalSeries (n := n) M := fun w y => (hk1d 𝕜 n M _ _ (hΦ y) (hΦ y)).2.2.2.1 w
  have hpt : ∀ C : ℝ, ∃ K : ℝ, ∀ w : List (Fin n × Fin n × Bool), w.length ≤ N → ∀ y z, HasEntriesBoundedBy C z → ‖wordDerivative w (Φ y) z‖ ≤ K * b y := by
    intro C
    obtain ⟨K, hK⟩ := ptb (𝕜 := 𝕜) (n := n) h2 M C
    exact ⟨K, fun w hw' y z hz => hK _ (hw w y) _ (fun o ho => hP y w hw' o ho) z hz⟩
  have hct : ∀ w : List (Fin n × Fin n × Bool), w.length ≤ N → ∀ z, Continuous fun y => wordDerivative w (Φ y) z := by
    intro w hw' z
    obtain ⟨C, hC⟩ := exists_entryBound_generalLinearGroup z
    obtain ⟨K, hK⟩ := ptb (𝕜 := 𝕜) (n := n) h2 M C
    rw [continuous_iff_continuousAt]
    intro y₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hε' : 0 < ε / (|K| + 1) := by positivity
    filter_upwards [hcont y₀ _ hε'] with y hy
    have e : Φ y - Φ y₀ = (-1 : ℂ) • Φ y₀ + Φ y := by rw [neg_one_smul]; abel
    have hm : Φ y - Φ y₀ ∈ NormalisedPrincipalSeries (n := n) M := by rw [e]; exact (hk1d 𝕜 n M _ _ (hΦ y₀) (hΦ y)).1 _
    have hm' : wordDerivative w (Φ y - Φ y₀) ∈ NormalisedPrincipalSeries (n := n) M := (hk1d 𝕜 n M _ _ hm hm).2.2.2.1 w
    have h1 := hK _ hm' _ (fun o ho => hy w hw' o ho) z hC
    have e2 : wordDerivative w (Φ y - Φ y₀) z = wordDerivative w (Φ y) z - wordDerivative w (Φ y₀) z := by
      rw [e, wordDeriv_smul_add₂ (hΦ y₀).1 (hΦ y).1]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [dist_eq_norm, ← e2]
    calc _ ≤ K * (ε / (|K| + 1)) := h1
      _ ≤ |K| * (ε / (|K| + 1)) := mul_le_mul_of_nonneg_right (le_abs_self K) hε'.le
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg K]
  have hint : ∀ w : List (Fin n × Fin n × Bool), w.length ≤ N → ∀ g, Integrable (fun y => wordDerivative w (Φ y) g) ν := by
    intro w hw' g
    obtain ⟨C, hC⟩ := exists_entryBound_generalLinearGroup g
    obtain ⟨K, hK⟩ := hpt C
    exact (hb.const_mul K).mono' (hct w hw' g).aestronglyMeasurable (Filter.Eventually.of_forall fun y => hK w hw' y g hC)
  have key : ∀ w : List (Fin n × Fin n × Bool), w.length ≤ N → wordDerivative w (fun g => ∫ y, Φ y g ∂ν) = fun g => ∫ y, wordDerivative w (Φ y) g ∂ν := by
    intro w
    induction w with
    | nil => intro _; rfl
    | cons p w ih =>
      intro hw'
      have hwl : w.length ≤ N := by simp at hw'; omega
      rw [wdk_cons_eq_fld, ih hwl]
      funext g
      set X : Matrix (Fin n) (Fin n) 𝕜 := single p.1 p.2.1 (if p.2.2 then RCLike.I else 1) with hX
      obtain ⟨C, hC⟩ := exists_Bn_mul_exq_on_Icc g X
      obtain ⟨K, hK⟩ := hpt C
      have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (F := fun (t : ℝ) y => wordDerivative w (Φ y) (g * oneParameterExp X t))
        (F' := fun (t : ℝ) y => wordDerivative (p :: w) (Φ y) (g * oneParameterExp X t)) (x₀ := (0 : ℝ)) (bound := fun y => K * b y)
        (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
        (Filter.Eventually.of_forall fun t => (hct w hwl _).aestronglyMeasurable) (hint w hwl _) (hct (p :: w) hw' _).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y t ht => hK (p :: w) hw' y _ (hC t ⟨ht.1.le, ht.2.le⟩)) (hb.const_mul K)
        (Filter.Eventually.of_forall fun y t _ => hasDerivAt_apply_mul_exq (hw w y).1 g X t)
      have h3 := this.2.deriv
      simp only [oneParameterCurve_zero, mul_one] at h3
      exact h3
  intro w hw' g
  exact ⟨hint w hw' g, congrFun (key w hw') g⟩

end GeneralLinearForms.Proofs₂.JacquetDifferentiationUnderIntegral
