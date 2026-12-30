import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.CompletedLFunction.Lemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConverseCompletedLFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse

variable {m : ℕ} (ν : Measure (GL (Fin m) ℝ))

theorem mp_conj (t : ℝ) (s : ℂ) : conj (mp t s) = mp t (conj s) := by
  simp only [mp, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]

theorem inI_const_mul (c : ℂ) (F : GL (Fin m) ℝ → ℂ) (o t) : inI (fun h => c * F h) o t = c * inI F o t := by
  unfold inI
  split_ifs
  · ring
  · simp

theorem inI_conj (F : GL (Fin m) ℝ → ℂ) (o t) : inI (fun h => conj (F h)) o t = conj (inI F o t) := by
  unfold inI
  split_ifs
  · rw [map_mul, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mp_conj]
    congr 1
    rw [map_sub, map_mul, Complex.conj_natCast, Complex.conj_natCast]
    congr 2
    exact (Complex.conj_ofNat 2).symm
  · simp

theorem in_const (c : ℂ) (F : GL (Fin m) ℝ → ℂ) : UnipotentQuotientIntegral₄ volume ν (fun h => c * F h) = c * UnipotentQuotientIntegral₄ volume ν F := by
  simp only [UnipotentQuotientIntegral₄, inI_const_mul, integral_const_mul]

theorem in_conj (F : GL (Fin m) ℝ → ℂ) : UnipotentQuotientIntegral₄ volume ν (fun h => conj (F h)) = conj (UnipotentQuotientIntegral₄ volume ν F) := by
  simp only [UnipotentQuotientIntegral₄, inI_conj, integral_conj]

theorem exp_cmp (J g : ℂ → ℂ) (r : ℝ) (hr : 0 ≤ r) (hg : ∀ s, ‖g s‖ ≤ ‖s‖ + r) (c : ℂ) (h : ∃ C : ℝ, ∀ s, ‖J s‖ ≤ C * Real.exp (C * ‖s‖)) :
    ∃ C : ℝ, ∀ s, ‖c‖ * ‖J (g s)‖ ≤ C * Real.exp (C * ‖s‖) := by
  obtain ⟨C, hC⟩ := h
  have C0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (hC 0)
    simpa using this
  refine ⟨max (‖c‖ * (C * Real.exp (C * r))) C, fun s => ?_⟩
  calc ‖c‖ * ‖J (g s)‖ ≤ ‖c‖ * (C * Real.exp (C * (‖s‖ + r))) := by
        refine mul_le_mul_of_nonneg_left ((hC _).trans ?_) (norm_nonneg _)
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hg s) C0)) C0
    _ = ‖c‖ * (C * Real.exp (C * r)) * Real.exp (C * ‖s‖) := by rw [mul_add, Real.exp_add]; ring
    _ ≤ _ := by
      refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))) (Real.exp_pos _).le ?_
      exact C0.trans (le_max_right _ _)

def Gd (z : ℂ → ℂ) : Prop := Differentiable ℂ z ∧ ∃ C : ℝ, ∀ s, ‖z s‖ ≤ C * Real.exp (C * ‖s‖)

theorem half (m : ℕ) (s : ℂ) : s - (((m + 1 : ℕ) : ℂ) - m) / 2 = s - 1 / 2 := by push_cast; ring

theorem cutA (hcut : CutoffWhittakerIntegral) (hν : NuK ν) (W' : GL (Fin m) ℝ → ℂ) (s₁ : ℂ) (h1 : Continuous W')
    (h2 : ∀ u h, Uni u → W' (u * h) = ek ((-1 : ℝ) * sup 0 u) * W' h) (h3 : W' 1 ≠ 0) : ∃ ε : ℝ, 0 < ε ∧
    ∀ (w : GL (Fin (m + 1)) ℝ → ℂ) a (c : ℂ), Cta ε a → c ≠ 0 → (∀ h, w (up m.le_succ h) = c * a h) →
      Gd (fun s => ze volume ν m.le_succ w W' s) ∧ ze volume ν m.le_succ w W' s₁ ≠ 0 := by
  obtain ⟨ε, h0, H⟩ := hcut m ν hν W' (s₁ - 1 / 2) h1 h2 h3
  refine ⟨ε, h0, fun w a c ha hc hw => ?_⟩
  obtain ⟨_, d, e, nz⟩ := H a ha
  have key : ∀ s, ze volume ν m.le_succ w W' s = c * UnipotentQuotientIntegral₄ volume ν (fun h => a h * W' h * mp h.val.det (s - 1 / 2)) := fun s => by
    rw [← in_const]
    unfold ze
    congr 1
    funext x
    simp only [archZetaIntegrand, hw, half]
    ring
  simp only [key]
  refine ⟨⟨(differentiable_const c).mul (d.comp (differentiable_id.sub (differentiable_const _))), ?_⟩, mul_ne_zero hc nz⟩
  obtain ⟨C, hC⟩ := exp_cmp _ (fun s => s - 1 / 2) (1 / 2) (by norm_num) (fun s => (norm_sub_le _ _).trans (by norm_num)) c e
  exact ⟨C, fun s => by rw [norm_mul]; exact hC s⟩

theorem cutB (hcut : CutoffWhittakerIntegral) (hν : NuK ν) (V : GL (Fin m) ℝ → ℂ) (s₁ : ℂ) (h1 : Continuous V)
    (h2 : ∀ u h, Uni u → conj (V (u * h)) = ek ((-1 : ℝ) * sup 0 u) * conj (V h)) (h3 : V 1 ≠ 0) : ∃ ε : ℝ, 0 < ε ∧
    ∀ (w : GL (Fin (m + 1)) ℝ → ℂ) a (c : ℂ), Cta ε a → c ≠ 0 → (∀ h, w (up m.le_succ h) = c * conj (a h)) →
      Gd (fun s => ze volume ν m.le_succ w V s) ∧ ze volume ν m.le_succ w V s₁ ≠ 0 := by
  obtain ⟨ε, h0, H⟩ := hcut m ν hν (fun h => conj (V h)) (conj (s₁ - 1 / 2)) (Complex.continuous_conj.comp h1) h2 (by simpa using h3)
  refine ⟨ε, h0, fun w a c ha hc hw => ?_⟩
  obtain ⟨_, d, e, nz⟩ := H a ha
  have key : ∀ s, ze volume ν m.le_succ w V s = c * conj (UnipotentQuotientIntegral₄ volume ν (fun h => a h * conj (V h) * mp h.val.det (conj (s - 1 / 2)))) := fun s => by
    rw [← in_conj, ← in_const]
    unfold ze
    congr 1
    funext x
    simp only [archZetaIntegrand, hw, half, map_mul, mp_conj, Complex.conj_conj]
    ring
  simp only [key]
  refine ⟨⟨(differentiable_const c).mul ?_, ?_⟩, mul_ne_zero hc (by simpa using nz)⟩
  · have d2 : Differentiable ℂ (conj ∘ (fun s => UnipotentQuotientIntegral₄ volume ν (fun h => a h * conj (V h) * mp h.val.det s)) ∘ conj) := fun z => by
      have := (d (conj z)).conj_conj
      rwa [Complex.conj_conj] at this
    exact d2.comp (differentiable_id.sub (differentiable_const (1 / 2 : ℂ)))
  · obtain ⟨C, hC⟩ := exp_cmp _ (fun s => conj (s - 1 / 2)) (1 / 2) (by norm_num)
      (fun s => by rw [RCLike.norm_conj]; exact (norm_sub_le _ _).trans (by norm_num)) c e
    exact ⟨C, fun s => by rw [norm_mul, RCLike.norm_conj]; exact hC s⟩

theorem cutoff_mono₂ {ε ε' : ℝ} (h : ε ≤ ε') {a : GL (Fin m) ℝ → ℂ} (ha : Cta ε a) : Cta ε' a := by
  refine ⟨ha.1, ha.2.1, ha.2.2.1, fun x hx => ?_⟩
  obtain ⟨u, σ, t, a1, a2, a3⟩ := ha.2.2.2 x hx
  exact ⟨u, σ, t, a1, fun i j => (a2 i j).trans h, a3⟩

end GeneralLinearForms.Proofs₂.ConverseCompletedLFunction
