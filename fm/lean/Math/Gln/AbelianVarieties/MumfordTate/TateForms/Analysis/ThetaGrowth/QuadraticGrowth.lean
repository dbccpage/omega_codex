import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.ThetaGrowth.QuasiPeriodicity

open Complex Matrix Metric
noncomputable section
namespace MumfordTateTateForms.LG
variable {𝔉 : Families}

variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g}

theorem extension_apply_coe (f : BaseFunction Φ) (τ : Φ.T) : ext Φ f τ.1 = f τ :=
  Subtype.val_injective.extend_apply f 0 τ

theorem analyticOnNhd_extension_of_eq (hT : IsOpen Φ.T) (f : BaseFunction Φ) (F : Fn n) (hf : ∀ τ : Φ.T, f τ = F τ.1)
    (hF : AnalyticOnNhd ℂ F Φ.T) : AnalyticOnNhd ℂ (ext Φ f) Φ.T := fun x hx =>
  (hF x hx).congr (by
    filter_upwards [hT.mem_nhds hx] with y hy
    exact ((extension_apply_coe f ⟨y, hy⟩).trans (hf ⟨y, hy⟩)).symm)

def QuadraticGrowthSubring (hT : IsOpen Φ.T) : Subring (BaseFunction Φ) where
  carrier := {f | AnalyticOnNhd ℂ (ext Φ f) Φ.T}
  zero_mem' := analyticOnNhd_extension_of_eq hT 0 (fun _ => 0) (fun _ => rfl) analyticOnNhd_const
  one_mem' := analyticOnNhd_extension_of_eq hT 1 (fun _ => 1) (fun _ => rfl) analyticOnNhd_const
  add_mem' {a b} ha hb := analyticOnNhd_extension_of_eq hT _ _ (fun τ => by simp only [Pi.add_apply, extension_apply_coe])
    (AnalyticOnNhd.add ha hb)
  neg_mem' {a} ha := analyticOnNhd_extension_of_eq hT _ _ (fun τ => by simp only [Pi.neg_apply, extension_apply_coe])
    (AnalyticOnNhd.neg ha)
  mul_mem' {a b} ha hb := analyticOnNhd_extension_of_eq hT _ _ (fun τ => by simp only [Pi.mul_apply, extension_apply_coe])
    (AnalyticOnNhd.mul ha hb)

theorem analyticOnNhd_aeval_comp {R : Subring ℂ} (p : MvPolynomial (Fin n) R) {y : (Fin n → ℂ) → Fin n → ℂ}
    {s : Set (Fin n → ℂ)} (hy : AnalyticOnNhd ℂ y s) :
    AnalyticOnNhd ℂ (fun τ => MvPolynomial.aeval (y τ) p) s := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.aeval_C] using analyticOnNhd_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact hp.mul fun x hx => ((ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ).analyticAt _).comp (hy x hx)

theorem analyticOnNhd_of_regular (h : Φ.Fam l) (K) (f : RegK Φ K) : AnalyticOnNhd ℂ (ext Φ f.1) Φ.T := by
  have hT := h.dom.1
  have hy : AnalyticOnNhd ℂ Φ.y Φ.T := h.chart.1
  have polarization_condition : Pol Φ K ≤ QuadraticGrowthSubring hT := by
    refine Subring.closure_le.2 ?_
    rintro f (⟨c, -, rfl⟩ | ⟨i, rfl⟩)
    · exact analyticOnNhd_extension_of_eq hT _ (fun _ => c) (fun _ => rfl) analyticOnNhd_const
    · exact analyticOnNhd_extension_of_eq hT _ (fun τ => Φ.y τ i) (fun _ => rfl) fun x hx =>
        ((ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ).analyticAt _).comp (hy x hx)
  have hreg : RegK Φ K ≤ QuadraticGrowthSubring hT := by
    refine Subring.closure_le.2 ?_
    rintro f (hf | hf)
    · exact polarization_condition hf
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
      rcases hf with rfl | rfl | rfl
      · exact analyticOnNhd_extension_of_eq hT _ Φ.a (fun _ => rfl) h.an.1
      · have h1 : AnalyticOnNhd ℂ (fun y => (Φ.b : ℂ) ^ cc Φ * MvPolynomial.aeval (Φ.y y) Φ.d) Φ.T :=
          analyticOnNhd_const.mul (analyticOnNhd_aeval_comp Φ.d hy)
        refine analyticOnNhd_extension_of_eq hT _ (fun y => ((Φ.b : ℂ) ^ cc Φ * MvPolynomial.aeval (Φ.y y) Φ.d)⁻¹)
          (fun τ => by simp [bd]) ?_
        exact h1.inv fun y hy' => mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 h.toBase.b_dvd.2.1)) (h.dom.2.2 y hy')
      · exact analyticOnNhd_extension_of_eq hT _ (fun _ => (Φ.b : ℂ)⁻¹) (fun _ => rfl) analyticOnNhd_const
  exact hreg f.2

theorem norm_mulVec_le_of_entry_le {a b : ℕ} (Q : Matrix (Fin a) (Fin b) ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hQ : ∀ i j, ‖Q i j‖ ≤ M) (v : Fin b → ℂ) : ‖Q *ᵥ v‖ ≤ b * M * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hM) (norm_nonneg _))).2 fun i => ?_
  calc ‖(Q *ᵥ v) i‖ = ‖∑ j, Q i j * v j‖ := rfl
    _ ≤ ∑ j, ‖Q i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin b, M * ‖v‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]; exact mul_le_mul (hQ i j) (norm_le_pi_norm v j) (norm_nonneg _) hM
    _ = b * M * ‖v‖ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem norm_dotProduct_le_card_mul₂ {a : ℕ} (u v : Fin a → ℂ) : ‖u ⬝ᵥ v‖ ≤ a * ‖u‖ * ‖v‖ := by
  calc ‖u ⬝ᵥ v‖ = ‖∑ j, u j * v j‖ := rfl
    _ ≤ ∑ j, ‖u j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin a, ‖u‖ * ‖v‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm u j) (norm_le_pi_norm v j) (norm_nonneg _) (norm_nonneg _)
    _ = a * ‖u‖ * ‖v‖ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem norm_ofReal_vector_le {k : ℕ} (t : Fin k → ℝ) : ‖(rc t : Fin k → ℂ)‖ ≤ ‖t‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => by simpa [rc] using norm_le_pi_norm t a

theorem continuous_ofReal_vector {k : ℕ} : Continuous (rc : (Fin k → ℝ) → Fin k → ℂ) :=
  continuous_pi fun a => Complex.continuous_ofReal.comp (continuous_apply a)

theorem norm_cexp_le_exp_norm (w : ℂ) : ‖exp w‖ ≤ Real.exp ‖w‖ := by
  rw [Complex.norm_exp]; exact Real.exp_le_exp.2 (Complex.re_le_norm w)

theorem norm_exp_pi_I_int_form_eq_one {k : ℕ} (E : Matrix (Fin k) (Fin k) ℤ) (u : Fin k → ℝ) (m : Fin k → ℤ) :
    ‖exp (Real.pi * I * IntMatrixBilinearForm E (rc u) (zc m))‖ = 1 := by
  rw [Complex.norm_exp]; simp [IntMatrixBilinearForm, rc, zc, Complex.mul_re, Complex.mul_im]

theorem norm_half_smul_le {k : ℕ} (v : Fin k → ℂ) : ‖(1 / 2 : ℂ) • v‖ ≤ ‖v‖ := by
  rw [norm_smul]
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by first | simp | norm_num
  rw [h2]; linarith [norm_nonneg v]

theorem norm_exp_neg_mul_norm_exp_mul_le_exp_add {a q : ℂ} {P M₀ E L : ℝ} (hP : P ≤ M₀) (hP0 : 0 ≤ P) (hM₀ : 0 ≤ M₀)
    (hE : ‖a‖ + ‖q‖ ≤ E) (hL : Real.exp L = M₀ + 1) : ‖exp (-a)‖ * ‖exp q‖ * P ≤ Real.exp (E + L) := by
  rw [Real.exp_add, hL]
  have h1 : ‖exp (-a)‖ * ‖exp q‖ ≤ Real.exp E :=
    calc ‖exp (-a)‖ * ‖exp q‖ ≤ Real.exp ‖-a‖ * Real.exp ‖q‖ :=
          mul_le_mul (norm_cexp_le_exp_norm _) (norm_cexp_le_exp_norm _) (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (‖a‖ + ‖q‖) := by rw [norm_neg, Real.exp_add]
      _ ≤ Real.exp E := Real.exp_le_exp.2 hE
  exact mul_le_mul h1 (by linarith) hP0 (Real.exp_pos _).le

def RealLinearMatrixMap (Q : Matrix (Fin g) (Fin (g + g)) ℂ) : (Fin (g + g) → ℝ) →ₗ[ℝ] (Fin g → ℂ) where
  toFun t := Q *ᵥ rc t
  map_add' s t := by
    show Q *ᵥ rc (s + t) = Q *ᵥ rc s + Q *ᵥ rc t
    rw [show rc (s + t) = rc s + rc t from funext fun i => by simp [rc], Matrix.mulVec_add]
  map_smul' c t := by
    show Q *ᵥ rc (c • t) = c • (Q *ᵥ rc t)
    rw [show rc (c • t) = (c : ℂ) • rc t from funext fun i => by simp [rc], Matrix.mulVec_smul]
    ext i; simp [Complex.real_smul]

theorem realLinearMatrixMap_injective_of_surjective (Q : Matrix (Fin g) (Fin (g + g)) ℂ) (hQ : ∀ w, ∃ x : Fin (g + g) → ℝ, Q *ᵥ rc x = w) :
    Function.Injective (RealLinearMatrixMap Q) := by
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hQ
  rw [Module.finrank_fin_fun, Module.finrank_pi_fintype]
  simp only [Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

theorem psi_grow (h : Φ.Fam l) {z} (hz : z ∈ Φ.T) : ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ AnalyticOnNhd ℂ (Φ.sec z) (closedBall 0 r) ∧
    ∀ ξ ∈ closedBall (0 : Fin n → ℂ) r, Φ.sec z ξ ∈ Φ.T ∧ ∀ i x, (∀ b, ‖Φ.Ψ i x (Φ.sec z ξ) b‖ ≤ Real.exp (C * (1 + ‖x‖ ^ 2 + ‖b‖ ^ 2))) ∧
      ∀ k, ‖pd k (Φ.Ψ i x (Φ.sec z ξ)) 0‖ ≤ Real.exp (C * (1 + ‖x‖ ^ 2)) := by
  classical
  have hT := h.dom.1
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ball (0 : Fin n → ℂ) ε ⊆ {ξ | AnalyticAt ℂ (Φ.sec z) ξ ∧ Φ.sec z ξ ∈ Φ.T} := by
    have h2 : ∀ᶠ ξ in nhds (0 : Fin n → ℂ), Φ.sec z ξ ∈ Φ.T :=
      (h.chart.2 z hz).1.continuousAt.preimage_mem_nhds (by rw [(h.chart.2 z hz).2.1]; exact hT.mem_nhds hz)
    exact Metric.mem_nhds_iff.1 ((h.chart.2 z hz).1.eventually_analyticAt.and h2)
  set S := closedBall (0 : Fin n → ℂ) (ε / 2) with hSdef
  have hr : 0 < ε / 2 := half_pos hε
  have hSa : ∀ ξ ∈ S, AnalyticAt ℂ (Φ.sec z) ξ ∧ Φ.sec z ξ ∈ Φ.T := fun ξ hξ =>
    hball (closedBall_subset_ball (by linarith) hξ)
  have hSc : IsCompact S := isCompact_closedBall _ _
  have hsc : ContinuousOn (Φ.sec z) S := fun ξ hξ => (hSa ξ hξ).1.continuousAt.continuousWithinAt
  have hmaps : Set.MapsTo (Φ.sec z) S Φ.T := fun ξ hξ => (hSa ξ hξ).2
  have hPer : ∀ y (i : Fin g) (j : Fin (g + g)), Φ.P y i j = (2 * Real.pi * I) * Φ.per y (Fin.castAdd g i) j ∧
      Φ.η y i j = (2 * Real.pi * I) * Φ.per y (Fin.natAdd g i) j := by
    intro y i j
    have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hp1 : Φ.per y (Fin.castAdd g i) j = (2 * Real.pi * I)⁻¹ * Φ.P y i j := by
      have h3 := congrFun (Fin.append_left (Φ.P y) (Φ.η y) i) j
      unfold Raw.per; rw [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]; exact congrArg _ h3
    have hp2 : Φ.per y (Fin.natAdd g i) j = (2 * Real.pi * I)⁻¹ * Φ.η y i j := by
      have h3 := congrFun (Fin.append_right (Φ.P y) (Φ.η y) i) j
      unfold Raw.per; rw [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]; exact congrArg _ h3
    rw [hp1, hp2, mul_inv_cancel_left₀ h2, mul_inv_cancel_left₀ h2]
    exact ⟨rfl, rfl⟩
  have hPc : ∀ i j, ContinuousOn (fun ξ => Φ.P (Φ.sec z ξ) i j) S := fun i j =>
    ContinuousOn.congr (continuousOn_const.mul ((h.an.2.1 (Fin.castAdd g i) j).continuousOn.comp hsc hmaps))
      fun ξ _ => (hPer _ i j).1
  have hηc : ∀ i j, ContinuousOn (fun ξ => Φ.η (Φ.sec z ξ) i j) S := fun i j =>
    ContinuousOn.congr (continuousOn_const.mul ((h.an.2.1 (Fin.natAdd g i) j).continuousOn.comp hsc hmaps))
      fun ξ _ => (hPer _ i j).2
  obtain ⟨M, hM0, hPM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ ∈ S, ∀ i j, ‖Φ.P (Φ.sec z ξ) i j‖ ≤ M ∧ ‖Φ.η (Φ.sec z ξ) i j‖ ≤ M := by
    obtain ⟨MP, hMP⟩ := hSc.exists_bound_of_continuousOn
      (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => hPc i j :
        ContinuousOn (fun ξ => (fun i j => Φ.P (Φ.sec z ξ) i j : Fin g → Fin (g + g) → ℂ)) S)
    obtain ⟨Mη, hMη⟩ := hSc.exists_bound_of_continuousOn
      (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => hηc i j :
        ContinuousOn (fun ξ => (fun i j => Φ.η (Φ.sec z ξ) i j : Fin g → Fin (g + g) → ℂ)) S)
    refine ⟨max (max MP Mη) 0, le_max_right _ _, fun ξ hξ i j => ⟨?_, ?_⟩⟩
    · exact ((norm_le_pi_norm (fun j => Φ.P (Φ.sec z ξ) i j) j).trans ((norm_le_pi_norm
        (fun i j => Φ.P (Φ.sec z ξ) i j) i).trans (hMP ξ hξ))).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact ((norm_le_pi_norm (fun j => Φ.η (Φ.sec z ξ) i j) j).trans ((norm_le_pi_norm
        (fun i j => Φ.η (Φ.sec z ξ) i j) i).trans (hMη ξ hξ))).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hsph : ∀ t : Fin (g + g) → ℝ, t ≠ 0 → ‖t‖⁻¹ • t ∈ sphere (0 : Fin (g + g) → ℝ) 1 := fun t ht => by
    rw [mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 ht)]
  have hL : ∀ ξ ∈ S, Function.Injective (RealLinearMatrixMap (Φ.P (Φ.sec z ξ))) := fun ξ hξ => by
    obtain ⟨Θ, -, -, hP, -, -⟩ := h.klein _ (hmaps hξ)
    exact realLinearMatrixMap_injective_of_surjective _ fun w => by
      obtain ⟨x, hx⟩ := Θ.onto w
      exact ⟨x, by rw [← hP]; exact hx⟩
  obtain ⟨A, hA0, hA⟩ : ∃ A : ℝ, 0 ≤ A ∧ ∀ ξ ∈ S, ∀ t : Fin (g + g) → ℝ, ‖t‖ ≤ A * ‖Φ.P (Φ.sec z ξ) *ᵥ rc t‖ := by
    have hFc : ContinuousOn (fun p : (Fin n → ℂ) × (Fin (g + g) → ℝ) => ‖Φ.P (Φ.sec z p.1) *ᵥ rc p.2‖)
        (S ×ˢ sphere 0 1) := by
      refine ContinuousOn.norm (continuousOn_pi.2 fun i => ?_)
      show ContinuousOn (fun p : (Fin n → ℂ) × (Fin (g + g) → ℝ) => ∑ j, Φ.P (Φ.sec z p.1) i j * rc p.2 j) _
      exact continuousOn_finset_sum _ fun j _ => ((hPc i j).comp continuousOn_fst fun p hp => hp.1).mul
        (((continuous_apply j).comp (continuous_ofReal_vector.comp continuous_snd) :
          Continuous (fun p : (Fin n → ℂ) × (Fin (g + g) → ℝ) => rc p.2 j)).continuousOn)
    by_cases hne : (S ×ˢ sphere (0 : Fin (g + g) → ℝ) 1).Nonempty
    · obtain ⟨p, hp, hmin⟩ := (hSc.prod (isCompact_sphere 0 1)).exists_isMinOn hne hFc
      have hp2 : p.2 ≠ 0 := fun h0 => by
        have := hp.2
        rw [h0, mem_sphere, dist_self] at this
        exact zero_ne_one this
      have hpos : 0 < ‖Φ.P (Φ.sec z p.1) *ᵥ rc p.2‖ := norm_pos_iff.2 fun h0 =>
        hp2 (hL p.1 hp.1 (show RealLinearMatrixMap (Φ.P (Φ.sec z p.1)) p.2 = RealLinearMatrixMap (Φ.P (Φ.sec z p.1)) 0 by
          rw [map_zero]; exact h0))
      refine ⟨‖Φ.P (Φ.sec z p.1) *ᵥ rc p.2‖⁻¹, inv_nonneg.2 hpos.le, fun ξ hξ t => ?_⟩
      rcases eq_or_ne t 0 with rfl | ht
      · rw [norm_zero]; exact mul_nonneg (inv_nonneg.2 hpos.le) (norm_nonneg _)
      · have hm : ‖Φ.P (Φ.sec z p.1) *ᵥ rc p.2‖ ≤ ‖Φ.P (Φ.sec z ξ) *ᵥ rc (‖t‖⁻¹ • t)‖ :=
          isMinOn_iff.1 hmin (ξ, ‖t‖⁻¹ • t) (Set.mk_mem_prod hξ (hsph t ht))
        have htpos : 0 < ‖t‖ := norm_pos_iff.2 ht
        have hF : ‖Φ.P (Φ.sec z ξ) *ᵥ rc (‖t‖⁻¹ • t)‖ = ‖t‖⁻¹ * ‖Φ.P (Φ.sec z ξ) *ᵥ rc t‖ := by
          show ‖RealLinearMatrixMap (Φ.P (Φ.sec z ξ)) (‖t‖⁻¹ • t)‖ = ‖t‖⁻¹ * ‖RealLinearMatrixMap (Φ.P (Φ.sec z ξ)) t‖
          rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 htpos.le)]
        rw [hF] at hm
        rw [inv_mul_eq_div, le_div_iff₀ hpos]
        calc ‖t‖ * ‖Φ.P (Φ.sec z p.1) *ᵥ rc p.2‖ ≤ ‖t‖ * (‖t‖⁻¹ * ‖Φ.P (Φ.sec z ξ) *ᵥ rc t‖) :=
              mul_le_mul_of_nonneg_left hm htpos.le
          _ = ‖Φ.P (Φ.sec z ξ) *ᵥ rc t‖ := by rw [← mul_assoc, mul_inv_cancel₀ htpos.ne', one_mul]
    · refine ⟨0, le_rfl, fun ξ hξ t => ?_⟩
      rcases eq_or_ne t 0 with rfl | ht
      · rw [norm_zero, zero_mul]
      · exact (hne ⟨(ξ, ‖t‖⁻¹ • t), Set.mk_mem_prod hξ (hsph t ht)⟩).elim
  have hΨc : ∀ i, ∃ B : ℝ, ∀ ξ ∈ S, ∀ t : Fin (g + g) → ℝ, ‖Φ.Ψ i (rc t) (Φ.sec z ξ) 0‖ ≤ B := by
    intro i
    have hf : ContinuousOn (fun p : (Fin n → ℂ) × (Fin (g + g) → ℝ) =>
          ((Φ.sec z p.1, rc p.2, (0 : Fin g → ℂ)) : (Fin n → ℂ) × Fl g × (Fin g → ℂ))) (S ×ˢ closedBall 0 1) :=
        ContinuousOn.prodMk (hsc.comp continuousOn_fst
          fun p (hp : p ∈ S ×ˢ closedBall (0 : Fin (g + g) → ℝ) 1) => hp.1)
          (ContinuousOn.prodMk (continuous_ofReal_vector.comp continuous_snd).continuousOn continuousOn_const)
    have hmt : Set.MapsTo (fun p : (Fin n → ℂ) × (Fin (g + g) → ℝ) =>
          ((Φ.sec z p.1, rc p.2, (0 : Fin g → ℂ)) : (Fin n → ℂ) × Fl g × (Fin g → ℂ)))
          (S ×ˢ closedBall 0 1) (Φ.T ×ˢ Set.univ) := fun p hp => Set.mk_mem_prod (hmaps hp.1) (Set.mem_univ _)
    have hc := (analyticOnNhd_theta_jointly h i).continuousOn.comp hf hmt
    obtain ⟨B, hB⟩ := (hSc.prod (isCompact_closedBall (0 : Fin (g + g) → ℝ) 1)).exists_bound_of_continuousOn hc
    refine ⟨B, fun ξ hξ t => ?_⟩
    have ht : rc t = rc (fun a => Int.fract (t a)) + zc (fun a => ⌊t a⌋) := funext fun a => by
      show ((t a : ℝ) : ℂ) = ((Int.fract (t a) : ℝ) : ℂ) + ((⌊t a⌋ : ℤ) : ℂ)
      rw [← Complex.ofReal_intCast, ← Complex.ofReal_add, Int.fract_add_floor]
    have hu : (fun a => Int.fract (t a)) ∈ closedBall (0 : Fin (g + g) → ℝ) 1 := by
      rw [mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun a => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]
      exact (Int.fract_lt_one _).le
    obtain ⟨e, he8, -, he⟩ := theta_quasiperiodic_eighth_root_of_unity h i (fun a => ⌊t a⌋)
    rw [ht, he _ (hmaps hξ), norm_mul, norm_mul, norm_eq_one_of_pow_eq_one he8 (by norm_num),
      norm_exp_pi_I_int_form_eq_one, one_mul, one_mul]
    have hb := hB (ξ, fun a => Int.fract (t a)) (Set.mk_mem_prod hξ hu)
    simp only [Function.comp_apply] at hb
    exact hb
  choose B hB using hΨc
  obtain ⟨M₀, hM₀, hBM⟩ : ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ i, ∀ ξ ∈ S, ∀ t, ‖Φ.Ψ i (rc t) (Φ.sec z ξ) 0‖ ≤ M₀ :=
    ⟨∑ i, max (B i) 0, Finset.sum_nonneg fun i _ => le_max_right _ _, fun i ξ hξ t =>
      (hB i ξ hξ t).trans ((le_max_left _ _).trans
        (Finset.single_le_sum (f := fun j => max (B j) 0) (fun j _ => le_max_right _ _) (Finset.mem_univ i)))⟩
  obtain ⟨D, hD, hD0⟩ : ∃ D : ℝ, D = ((g + g : ℕ) : ℝ) * M ∧ 0 ≤ D :=
    ⟨_, rfl, mul_nonneg (Nat.cast_nonneg _) hM0⟩
  obtain ⟨K, hK, hK0⟩ : ∃ K : ℝ, K = (g : ℝ) * (D + 1) ^ 2 * (1 + D * A) ∧ 0 ≤ K :=
    ⟨_, rfl, mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (by nlinarith [mul_nonneg hD0 hA0])⟩
  obtain ⟨L, hL, hL0⟩ : ∃ L : ℝ, Real.exp L = M₀ + 1 ∧ 0 ≤ L :=
    ⟨Real.log (M₀ + 1), Real.exp_log (by linarith), Real.log_nonneg (by linarith)⟩
  have hmain : ∀ ξ ∈ S, ∀ i x b, ‖Φ.Ψ i x (Φ.sec z ξ) b‖ ≤ Real.exp ((K + L + 1) * (1 + ‖x‖ ^ 2 + ‖b‖ ^ 2)) := by
    intro ξ hξ i x b
    obtain ⟨Θ, -, -, hP, -, -⟩ := h.klein _ (hmaps hξ)
    obtain ⟨t, ht⟩ := Θ.onto (Φ.P (Φ.sec z ξ) *ᵥ x + b)
    rw [hP] at ht
    have key : Φ.Ψ i x (Φ.sec z ξ) b = exp (-((Φ.η (Φ.sec z ξ) *ᵥ x) ⬝ᵥ ((1 / 2 : ℂ) • Φ.P (Φ.sec z ξ) *ᵥ x + b))) *
        exp ((Φ.η (Φ.sec z ξ) *ᵥ rc t) ⬝ᵥ ((1 / 2 : ℂ) • Φ.P (Φ.sec z ξ) *ᵥ rc t)) * Φ.Ψ i (rc t) (Φ.sec z ξ) 0 := by
      simp only [Raw.Ψ, add_zero]
      rw [ht, ← mul_assoc, mul_assoc (exp _) (exp _) (exp _), ← Complex.exp_add, add_neg_cancel,
        Complex.exp_zero, mul_one]
    have hu := norm_nonneg x
    have hv := norm_nonneg b
    have hPx : ‖Φ.P (Φ.sec z ξ) *ᵥ x‖ ≤ D * ‖x‖ := by
      rw [hD]; exact norm_mulVec_le_of_entry_le _ hM0 (fun i j => (hPM ξ hξ i j).1) x
    have hηx : ‖Φ.η (Φ.sec z ξ) *ᵥ x‖ ≤ D * ‖x‖ := by
      rw [hD]; exact norm_mulVec_le_of_entry_le _ hM0 (fun i j => (hPM ξ hξ i j).2) x
    have hW : ‖Φ.P (Φ.sec z ξ) *ᵥ rc t‖ ≤ D * ‖x‖ + ‖b‖ := by
      rw [ht]; exact (norm_add_le _ _).trans (by linarith)
    have hηt : ‖Φ.η (Φ.sec z ξ) *ᵥ rc t‖ ≤ D * (A * (D * ‖x‖ + ‖b‖)) := by
      have h1 : ‖Φ.η (Φ.sec z ξ) *ᵥ rc t‖ ≤ D * ‖rc t‖ := by
        rw [hD]; exact norm_mulVec_le_of_entry_le _ hM0 (fun i j => (hPM ξ hξ i j).2) _
      exact h1.trans (mul_le_mul_of_nonneg_left ((norm_ofReal_vector_le t).trans
        ((hA ξ hξ t).trans (mul_le_mul_of_nonneg_left hW hA0))) hD0)
    have hh1 : ‖(1 / 2 : ℂ) • Φ.P (Φ.sec z ξ) *ᵥ x + b‖ ≤ D * ‖x‖ + ‖b‖ :=
      (norm_add_le _ _).trans (add_le_add ((norm_half_smul_le _).trans hPx) le_rfl)
    have hh2 : ‖(1 / 2 : ℂ) • Φ.P (Φ.sec z ξ) *ᵥ rc t‖ ≤ D * ‖x‖ + ‖b‖ := (norm_half_smul_le _).trans hW
    have hAq : ‖(Φ.η (Φ.sec z ξ) *ᵥ x) ⬝ᵥ ((1 / 2 : ℂ) • Φ.P (Φ.sec z ξ) *ᵥ x + b)‖ ≤
        g * (D * ‖x‖) * (D * ‖x‖ + ‖b‖) :=
      (norm_dotProduct_le_card_mul₂ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left hηx (Nat.cast_nonneg _)) hh1
        (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hD0 hu)))
    have hqq : ‖(Φ.η (Φ.sec z ξ) *ᵥ rc t) ⬝ᵥ ((1 / 2 : ℂ) • Φ.P (Φ.sec z ξ) *ᵥ rc t)‖ ≤
        g * (D * (A * (D * ‖x‖ + ‖b‖))) * (D * ‖x‖ + ‖b‖) :=
      (norm_dotProduct_le_card_mul₂ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left hηt (Nat.cast_nonneg _)) hh2
        (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hD0 (mul_nonneg hA0 (add_nonneg (mul_nonneg hD0 hu) hv)))))
    have hW2 : (D * ‖x‖ + ‖b‖) ^ 2 ≤ (D + 1) ^ 2 * (‖x‖ ^ 2 + ‖b‖ ^ 2) := by
      nlinarith [mul_nonneg hD0 (sq_nonneg (‖x‖ - ‖b‖)), sq_nonneg (D * ‖b‖), mul_nonneg hD0 (sq_nonneg ‖x‖),
        mul_nonneg hD0 (sq_nonneg ‖b‖), sq_nonneg ‖x‖, sq_nonneg ‖b‖]
    have hDW : D * ‖x‖ * (D * ‖x‖ + ‖b‖) ≤ (D + 1) ^ 2 * (‖x‖ ^ 2 + ‖b‖ ^ 2) := by
      nlinarith [mul_nonneg hD0 (sq_nonneg (‖x‖ - ‖b‖)), sq_nonneg (D * ‖b‖), mul_nonneg hD0 (sq_nonneg ‖x‖),
        mul_nonneg hD0 (sq_nonneg ‖b‖), sq_nonneg ‖x‖, sq_nonneg ‖b‖]
    have e1 : (g : ℝ) * (D * ‖x‖) * (D * ‖x‖ + ‖b‖) ≤ g * ((D + 1) ^ 2 * (‖x‖ ^ 2 + ‖b‖ ^ 2)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hDW (Nat.cast_nonneg _)
    have e2 : (g : ℝ) * (D * (A * (D * ‖x‖ + ‖b‖))) * (D * ‖x‖ + ‖b‖) ≤
        g * (D * A * ((D + 1) ^ 2 * (‖x‖ ^ 2 + ‖b‖ ^ 2))) :=
      calc (g : ℝ) * (D * (A * (D * ‖x‖ + ‖b‖))) * (D * ‖x‖ + ‖b‖) = g * (D * A * (D * ‖x‖ + ‖b‖) ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW2 (mul_nonneg hD0 hA0)) (Nat.cast_nonneg _)
    have hE : ‖(Φ.η (Φ.sec z ξ) *ᵥ x) ⬝ᵥ ((1 / 2 : ℂ) • Φ.P (Φ.sec z ξ) *ᵥ x + b)‖ +
        ‖(Φ.η (Φ.sec z ξ) *ᵥ rc t) ⬝ᵥ ((1 / 2 : ℂ) • Φ.P (Φ.sec z ξ) *ᵥ rc t)‖ ≤ K * (‖x‖ ^ 2 + ‖b‖ ^ 2) := by
      have hKs : K * (‖x‖ ^ 2 + ‖b‖ ^ 2) = g * ((D + 1) ^ 2 * (‖x‖ ^ 2 + ‖b‖ ^ 2)) +
          g * (D * A * ((D + 1) ^ 2 * (‖x‖ ^ 2 + ‖b‖ ^ 2))) := by rw [hK]; ring
      linarith
    rw [key, norm_mul, norm_mul]
    refine (norm_exp_neg_mul_norm_exp_mul_le_exp_add (hBM i ξ hξ t) (norm_nonneg _) hM₀ hE hL).trans (Real.exp_le_exp.2 ?_)
    nlinarith [mul_nonneg hL0 (sq_nonneg ‖x‖), mul_nonneg hL0 (sq_nonneg ‖b‖), sq_nonneg ‖x‖, sq_nonneg ‖b‖]
  have hder : ∀ ξ ∈ S, ∀ i x k, ‖pd k (Φ.Ψ i x (Φ.sec z ξ)) 0‖ ≤ Real.exp ((K + L + 1) * (1 + ‖x‖ ^ 2 + 1 ^ 2)) := by
    intro ξ hξ i x k
    have hfa : ∀ w, AnalyticAt ℂ (fun w => Φ.Ψ i x (Φ.sec z ξ) w) w := fun w => by
      have hF : AnalyticAt ℂ (fun w : Fin g → ℂ => ((Φ.sec z ξ, x, w) : (Fin n → ℂ) × Fl g × (Fin g → ℂ))) w :=
        analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
      exact AnalyticAt.comp (f := fun w : Fin g → ℂ => ((Φ.sec z ξ, x, w) : (Fin n → ℂ) × Fl g × (Fin g → ℂ)))
        (analyticOnNhd_theta_jointly h i (Φ.sec z ξ, x, w) (Set.mk_mem_prod (hmaps hξ) (Set.mem_univ _))) hF
    set e : Fin g → ℂ := Pi.single k 1 with he
    have hd : HasDerivAt (fun s : ℂ => Φ.Ψ i x (Φ.sec z ξ) (s • e)) (pd k (Φ.Ψ i x (Φ.sec z ξ)) 0) 0 := by
      have h1 : HasDerivAt (fun s : ℂ => s • e) e 0 := by simpa using (hasDerivAt_id (0 : ℂ)).smul_const e
      have h2 : HasFDerivAt (fun w => Φ.Ψ i x (Φ.sec z ξ) w) (fderiv ℂ (fun w => Φ.Ψ i x (Φ.sec z ξ) w) 0)
          ((fun s : ℂ => s • e) 0) := by
        rw [show (fun s : ℂ => s • e) 0 = 0 from zero_smul ℂ e]
        exact (hfa 0).differentiableAt.hasFDerivAt
      exact h2.comp_hasDerivAt 0 h1
    have hdiff : Differentiable ℂ (fun s : ℂ => Φ.Ψ i x (Φ.sec z ξ) (s • e)) :=
      Differentiable.comp (fun w => (hfa w).differentiableAt) (differentiable_id.smul_const e)
    rw [← hd.deriv]
    refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one hdiff.diffContOnCl
      fun s hs => ?_).trans_eq (div_one _)
    rw [mem_sphere, dist_zero_right] at hs
    have hs1 : ‖s • e‖ = 1 := by rw [norm_smul, he, Pi.norm_single, norm_one, mul_one, hs]
    have := hmain ξ hξ i x (s • e)
    rw [hs1] at this
    exact this
  have hC0 : 0 ≤ K + L + 1 := by linarith
  refine ⟨ε / 2, 2 * (K + L + 1), hr, by linarith, fun ξ hξ => (hSa ξ hξ).1,
    fun ξ hξ => ⟨hmaps hξ, fun i x => ⟨fun b => ?_, fun k => ?_⟩⟩⟩
  · refine (hmain ξ hξ i x b).trans (Real.exp_le_exp.2 ?_)
    nlinarith [mul_nonneg hC0 (add_nonneg (add_nonneg zero_le_one (sq_nonneg ‖x‖)) (sq_nonneg ‖b‖))]
  · refine (hder ξ hξ i x k).trans (Real.exp_le_exp.2 ?_)
    linarith only [mul_nonneg hC0 (sq_nonneg ‖x‖)]

end MumfordTateTateForms.LG
