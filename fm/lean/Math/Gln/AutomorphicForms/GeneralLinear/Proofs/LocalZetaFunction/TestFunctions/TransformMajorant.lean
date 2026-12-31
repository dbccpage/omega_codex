import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.TestFunctions.Majorant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalTestFunctionFourierTransform
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.MatrixZetaSizeBound GeneralLinearForms.Proofs₂.MatrixZetaFourierTransform

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem norm_transform_le_majorant (B : AdeleComponentProperties k) (hp : St_psi) (v : Pl k) (κ : ℂ) (L D a N c : (Ad k)ˣ) (b' : (Fin (n * n) → EE k) → ℂ) (hLD : IsIntegralAdele₂ (L * D⁻¹).val)
    (hN : IsIntegralAdele₂ (N ^ 2).val) (haN : ∀ u, ‖pv u (a * N ^ 2).val‖ = 1) (hc : IsModulus₂ {v} c)
    (Φ : Mx n (v.adicCompletion k) → ℂ) (C1 C2 : ℝ) (P : ℕ) (h1 : ∀ w, ‖Φ w‖ ≤ C1) (h2 : ∀ w, Φ w ≠ 0 → ∀ a b, ‖pv v c.val * w a b‖ ≤ 1)
    (hC2 : ∀ u, ‖b' u‖ * (1 + ‖u‖) ^ (P * (n * n)) ≤ C2) (y : Fin (n * n) → Ad k) :
    ‖gluing₂ v Φ (Th' v κ L D a b') y‖ ≤ C1 * (‖κ‖ * C2) * ∏ i, gz P (L * D⁻¹ * N ^ 2 * c) (y i) := by
  have hC1 : 0 ≤ C1 := (norm_nonneg _).trans (h1 0)
  have hC2' : 0 ≤ C2 := le_trans (by positivity) (hC2 0)
  have hg : 0 ≤ ∏ i, gz P (L * D⁻¹ * N ^ 2 * c) (y i) := Finset.prod_nonneg fun i _ => zero_le_decayFunction _ _ _
  unfold gluing₂ Th'
  by_cases hΦ : Φ (mv v y) = 0
  · rw [hΦ, zero_mul, norm_zero]; positivity
  split_ifs with hy
  · rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, (hp k).2.1, mul_one, mul_assoc, mul_assoc]
    refine mul_le_mul (h1 _) ?_ (by positivity) hC1
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine maj _ P y _ C2 (fun i u => ?_) (hC2 _) (norm_nonneg _)
    by_cases hu : u = v
    · subst hu
      have e : pv u ((L * D⁻¹ * N ^ 2 * c).val * y i) = pv u (L * D⁻¹).val * pv u (N ^ 2).val * (pv u c.val * mv u y i.divNat i.modNat) := by
        rw [mv_i]; simp only [Units.val_mul, map_mul]; ring
      rw [e, norm_mul, norm_mul]
      exact mul_le_one₀ (mul_le_one₀ (hLD u) (norm_nonneg _) (hN u)) (norm_nonneg _) (h2 _ hΦ _ _)
    · have e : pv u ((L * D⁻¹ * N ^ 2 * c).val * y i) = pv u c.val * (pv u (N ^ 2).val * pv u ((L * D⁻¹).val * (y i + a.val * MatrixZetaIntegrals.vec 1 i)) +
          -(pv u (L * D⁻¹).val * pv u (a * N ^ 2).val * pv u (MatrixZetaIntegrals.vec 1 i))) := by
        simp only [Units.val_mul, map_mul, map_add]; ring
      rw [e, norm_mul, hc.2.2 u (by simpa using hu), one_mul]
      refine (um B u _ _).trans (max_le ?_ ?_)
      · rw [norm_mul]; exact mul_le_one₀ (hN u) (norm_nonneg _) (hy u hu i)
      · rw [norm_neg, norm_mul, norm_mul, haN u, mul_one]
        exact mul_le_one₀ (hLD u) (norm_nonneg _) (integralAdele_one_entry (k := k) i.divNat i.modNat u)
  · rw [mul_zero, norm_zero]; positivity

theorem adelicFourier_sum₂ [AdeleTopologyProperties k] {m : ℕ} (hh : (muP k (Fin m)).IsAddHaarMeasure) (hpc : Continuous (psi (k := k))) {ι : Type} (X : Finset ι) (c : ι → ℂ)
    (F : ι → (Fin m → Ad k) → ℂ) (hF : ∀ i, Continuous (F i) ∧ HasCompactSupport (F i)) :
    Continuous (fun x => ∑ i ∈ X, c i * F i x) ∧ HasCompactSupport (fun x => ∑ i ∈ X, c i * F i x) ∧
      ∀ y, ft (fun x => ∑ i ∈ X, c i * F i x) y = ∑ i ∈ X, c i * ft (F i) y := by
  refine ⟨continuous_finsetSum _ fun i _ => continuous_const.mul (hF i).1, ?_, fun y => ?_⟩
  · have : (fun x => ∑ i ∈ X, c i * F i x) = ∑ i ∈ X, fun x => c i * F i x := by funext x; rw [Finset.sum_apply]
    rw [this]
    exact Finset.sum_induction _ HasCompactSupport (fun _ _ => HasCompactSupport.add) HasCompactSupport.zero
      fun i _ => (hF i).2.mul_left (f := fun _ => c i)
  · simp only [ft, Finset.sum_mul]
    have hd : Continuous fun x : Fin m → Ad k => conj (psi (x ⬝ᵥ y)) :=
      continuous_conj.comp (hpc.comp (continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const))
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [mul_assoc]; rw [integral_const_mul]
    · intro i _
      exact ((continuous_const.mul (hF i).1).mul hd).integrable_of_hasCompactSupport
        (((hF i).2.mul_left (f := fun _ => c i)).mul_right (f' := fun x => conj (psi (x ⬝ᵥ y))))

theorem localFourier_sum₂ (B : AdeleComponentProperties k) (hp : St_psi) (v : Pl k) [ProperSpace (v.adicCompletion k)] (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure]
    {ι : Type} (X : Finset ι) (c : ι → ℂ) (Ψ : ι → Mx n (v.adicCompletion k) → ℂ) (hΨ : ∀ i, Integrable (Ψ i) (muM μ n n)) (y : Mx n (v.adicCompletion k)) :
    LocalMatrixFourierTransform₂ v μ (fun x => ∑ i ∈ X, c i * Ψ i x) y = ∑ i ∈ X, c i * LocalMatrixFourierTransform₂ v μ (Ψ i) y := by
  simp only [LocalMatrixFourierTransform₂, Finset.sum_mul]
  have hd : Continuous fun x : Mx n (v.adicCompletion k) => conj (psi (ev v (∑ a, ∑ b, x a b * y a b))) :=
    continuous_conj.comp ((hp k).2.2.1.comp ((B.cont.2.2 v).2.comp (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      (continuous_apply_apply a b).mul continuous_const)))
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_assoc]; rw [integral_const_mul]
  · intro i _
    exact ((hΨ i).const_mul (c i)).mul_bdd (c := 1) hd.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [RCLike.norm_conj, (hp k).2.1])

theorem small {K : Type} [NormedField K] {ϖ : K} (h0 : ϖ ≠ 0) (h1 : ‖ϖ‖ < 1) {δ : ℝ} (hδ : 0 < δ) : ∃ s : K, s ≠ 0 ∧ ‖s‖ ≤ 1 ∧ ‖s‖ < δ := by
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hδ h1
  exact ⟨ϖ ^ j, pow_ne_zero _ h0, by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h1.le, by rwa [norm_pow]⟩

end GeneralLinearForms.Proofs₂.LocalTestFunctionFourierTransform
