import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.FinitePlaceLemmas
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.WhittakerCutoff

open NumberField IsDedekindDomain RamanujanSelberg Complex MeasureTheory Matrix Filter
open scoped Classical ENNReal ComplexConjugate
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.FourierCoefficientInvariance

theorem fourierCoeff_mul_of_invariant {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} (c : k) (φ f : G k n → ℂ) (hf : ∀ p (x : Fin p → Ad k) g, f (col p x * g) = f g) (j : ℕ) :
    coF c (fun g => φ g * f g) j = fun g => coF c φ j g * f g := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext g
    show step c _ (coF c (fun g => φ g * f g) j) g = step c _ (coF c φ j) g * f g
    rw [ih]
    unfold step avg
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hf]
    ring

theorem main : AdelicAnalysis.St_psi → ReductionTheory.ReductionTheoryDef3 → AdelicAnalysis.AllIdeleLogNormProperties → ReductionTheory.St_mat → ReductionTheory.St_right → ReductionTheory.St_trans → RecurrencesAndSeparation.CoefficientTranslationLinearity → EisensteinSums.MirabolicCoefficientProperties → St_op := by
  intro hpsi hom hln hmat hright htrans hcoL hcoC k _ _ _ m c μ₁ A φ s op hA hNE hφ hInv hint hev
  obtain ⟨hlc, hlm, hlr⟩ := (hom k m).lnd
  have M := hmat (Ad k) m
  have hl1 : ln (1 : (Ad k)ˣ) = 0 := by
    have := (hln k).mul 1 1
    rw [mul_one] at this; linarith
  have hlu : ∀ y : G k m, Uni y → lnd y = 0 := fun y hy => by
    unfold lnd; rw [(M.z0 y).2.2.2.2.2.2 hy, hl1]
  have hEc : Continuous fun g : G k m => exp (s * lnd g) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hlc))
  obtain ⟨hWc, -, hWe, -⟩ := hcoC k m (-c) φ m hφ hInv 0 (Nat.zero_le _)
  have hco : co (-c) 0 (fun g => φ g * exp (s * lnd g)) = fun g => co (-c) 0 φ g * exp (s * lnd g) :=
    fourierCoeff_mul_of_invariant (-c) φ _ (fun p x g => by rw [hlm, hlu _ (M.col p x x).1.1, zero_add]) _
  have K : ∀ h, (μ₁.sum fun y x => x * (co (-c) 0 φ (h * y⁻¹) * exp (s * lnd (h * y⁻¹)))) = op * (co (-c) 0 φ h * exp (s * lnd h)) := by
    have e1 : act (μ₁.mapDomain (·⁻¹)) (fun g => φ g * exp (s * lnd g)) = act (Finsupp.single 1 op) (fun g => φ g * exp (s * lnd g)) := by
      funext h
      unfold act
      rw [Finsupp.sum_mapDomain_index (by simp) (by intros; ring), Finsupp.sum_single_index (by simp), mul_one]
      exact hev h
    have e2 := congrArg (co (-c) 0) e1
    have hcs : Continuous fun g : G k m => φ g * exp (s * lnd g) := hφ.mul hEc
    rw [hcoL k m (-c) 0 _ (fun g => φ g * exp (s * lnd g)) hcs, hcoL k m (-c) 0 _ (fun g => φ g * exp (s * lnd g)) hcs, hco] at e2
    intro h
    have e3 := congrFun e2 h
    unfold act at e3
    rw [Finsupp.sum_mapDomain_index (by simp) (by intros; ring), Finsupp.sum_single_index (by simp), mul_one] at e3
    exact e3
  have hp0 : psi (0 : Ad k) = 1 := by
    have := (hpsi k).2.2.2.1 0
    rwa [map_zero] at this
  have T : ∀ y, Integrable (fun h => A (h * y) * co (-c) 0 φ h * exp (s * lnd h)) (qm k m 0) →
      Integrable (fun h => A h * co (-c) 0 φ (h * y⁻¹) * exp (s * lnd (h * y⁻¹))) (qm k m 0) ∧
      ∫ h, A (h * y) * co (-c) 0 φ h * exp (s * lnd h) ∂qm k m 0 = ∫ h, A h * co (-c) 0 φ (h * y⁻¹) * exp (s * lnd (h * y⁻¹)) ∂qm k m 0 := by
    intro y hy
    have hGm : Measurable fun h => A h * co (-c) 0 φ (h * y⁻¹) * exp (s * lnd (h * y⁻¹)) :=
      (hA.mul (hWc.comp (continuous_mul_const _)).measurable).mul (hEc.comp (continuous_mul_const _)).measurable
    have e : (fun h => A (h * y) * co (-c) 0 φ h * exp (s * lnd h)) = fun h => (fun h => A h * co (-c) 0 φ (h * y⁻¹) * exp (s * lnd (h * y⁻¹))) (h * y) := by
      funext h; simp only [mul_inv_cancel_right]
    have := htrans _ _ (qm k m 0) (qm k m 0) (fun h => (fun h => A h * co (-c) 0 φ (h * y⁻¹) * exp (s * lnd (h * y⁻¹))) (h * y)) _ 1 one_pos (hGm.comp (measurable_mul_const y)) hGm
      (fun ψ hψ _ => by
        rw [ENNReal.ofReal_one, one_mul]
        exact (hright k m 0 (fun h => ψ (A h * co (-c) 0 φ (h * y⁻¹) * exp (s * lnd (h * y⁻¹)))) (hψ.comp hGm) (fun γ g hγ => by
          show ψ (A (rat γ * g) * co (-c) 0 φ (rat γ * g * y⁻¹) * exp (s * lnd (rat γ * g * y⁻¹))) = _
          have hM := ((hmat k m).map (Ad k) (algebraMap k (Ad k))).2.2.2 γ
          have hu : Uni (rat γ : G k m) := (M.z0 _).1.mpr (hM.2.2.1 0 hγ)
          rw [hNE _ _ hu, mul_assoc (rat γ) g, hWe _ _ ((M.z0 _).2.2.1.mp hu), hlm, hlr, zero_add]
          congr 1
          have : psi (algebraMap k (Ad k) c * sup 0 (rat γ : G k m)) * psi (algebraMap k (Ad k) (-c) * sup 0 (rat γ : G k m)) = 1 := by
            rw [← (hpsi k).1, map_neg, neg_mul, add_neg_cancel, hp0]
          linear_combination (A g * co (-c) 0 φ (g * y⁻¹) * exp (s * lnd (g * y⁻¹))) * this)).1 y)
    rw [e] at hy ⊢
    exact ⟨this.1.mp hy, by rw [this.2]; simp⟩
  unfold zt
  have e1 : (fun h => act μ₁ A h * co (-c) 0 φ h * exp (s * lnd h)) = fun h => ∑ y ∈ μ₁.support, μ₁ y * (A (h * y) * co (-c) 0 φ h * exp (s * lnd h)) := by
    funext h
    unfold act Finsupp.sum
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [e1, integral_finset_sum _ fun y hy => (hint y (Or.inl hy)).const_mul _]
  have e2 : ∀ y ∈ μ₁.support, ∫ h, μ₁ y * (A (h * y) * co (-c) 0 φ h * exp (s * lnd h)) ∂qm k m 0 = ∫ h, μ₁ y * (A h * co (-c) 0 φ (h * y⁻¹) * exp (s * lnd (h * y⁻¹))) ∂qm k m 0 := by
    intro y hy
    rw [integral_const_mul, integral_const_mul, (T y (hint y (Or.inl hy))).2]
  rw [Finset.sum_congr rfl e2, ← integral_finset_sum _ fun y hy => ((T y (hint y (Or.inl hy))).1).const_mul _, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun h => ?_)
  have := K h
  unfold Finsupp.sum at this
  simp only
  calc ∑ y ∈ μ₁.support, μ₁ y * (A h * co (-c) 0 φ (h * y⁻¹) * exp (s * lnd (h * y⁻¹))) = A h * ∑ y ∈ μ₁.support, μ₁ y * (co (-c) 0 φ (h * y⁻¹) * exp (s * lnd (h * y⁻¹))) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    _ = _ := by rw [this]; ring

end GeneralLinearForms.Proofs₂.FourierCoefficientInvariance
