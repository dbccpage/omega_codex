import Gln.ArtinConjecture.GaloisFields.Statements.RelativeTraceFormula.WeylIntegration
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.MatchedMeanOne
open ArtinGalois.AutomorphicAnalyticInputs

def ep {m : ℕ} (θ : Fin m → ℝ) : Fin m → ℂ := fun i => exp (2 * Real.pi * I * θ i)

def nu (m : ℕ) : Measure (Fin m → ℝ) := Measure.pi fun _ => volume.restrict (Set.Ioc (0 : ℝ) 1)

instance (m : ℕ) : IsProbabilityMeasure (nu m) := by
  unfold nu
  have : IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    ⟨by simp [Measure.restrict_apply]⟩
  infer_instance

theorem torusMean_eq {m : ℕ} (F : (Fin m → ℂ) → ℂ) : torusMean F = ∫ θ, F (ep θ) ∂nu m := by
  unfold torusMean nu ep
  rw [volume_pi, Measure.restrict_pi_pi]

theorem norm_torusExp {m : ℕ} (θ : Fin m → ℝ) (i : Fin m) : ‖ep θ i‖ = 1 := by
  unfold ep
  rw [norm_exp]
  simp

theorem circ_int (k : ℤ) : ∫ θ in Set.Ioc (0 : ℝ) 1, exp (2 * Real.pi * I * θ) ^ k = if k = 0 then 1 else 0 := by
  have e : ∀ θ : ℝ, exp (2 * Real.pi * I * θ) ^ k = exp ((2 * Real.pi * I * k) * θ) := by
    intro θ
    rw [← exp_int_mul]
    congr 1; ring
  simp only [e]
  rw [← intervalIntegral.integral_of_le zero_le_one]
  split_ifs with hk
  · subst hk; simp
  · have hc : (2 * Real.pi * I * k : ℂ) ≠ 0 := by
      have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [hpi, I_ne_zero, this]
    rw [integral_exp_mul_complex hc]
    have : exp (2 * Real.pi * I * k * ((1 : ℝ) : ℂ)) = 1 := by
      rw [← exp_int_mul_two_pi_mul_I k]; congr 1; push_cast; ring
    rw [this]; simp

theorem int_prod {m : ℕ} (f : Fin m → ℂ → ℂ) :
    ∫ θ, ∏ i, f i (ep θ i) ∂nu m = ∏ i, ∫ θ in Set.Ioc (0 : ℝ) 1, f i (exp (2 * Real.pi * I * θ)) := by
  unfold nu ep
  exact integral_fintype_prod_eq_prod (μ := fun _ => volume.restrict (Set.Ioc (0 : ℝ) 1))
    (fun i (θ : ℝ) => f i (exp (2 * Real.pi * I * θ)))

theorem int_mono {m : ℕ} (e : Fin m → ℤ) :
    ∫ θ, ∏ i, ep θ i ^ e i ∂nu m = if ∀ i, e i = 0 then 1 else 0 := by
  rw [int_prod (fun i z => z ^ e i)]
  simp only [circ_int]
  rw [Finset.prod_boole]
  simp

theorem integrable_nu {m : ℕ} (F : (Fin m → ℝ) → ℂ) (hF : Continuous F) (C : ℝ) (hC : ∀ θ, ‖F θ‖ ≤ C) :
    Integrable F (nu m) :=
  Integrable.of_bound hF.aestronglyMeasurable C (Eventually.of_forall hC)

theorem continuous_torusExp {m : ℕ} : Continuous (ep (m := m)) := by
  unfold ep; fun_prop

theorem torusExp_ne_zero {m : ℕ} (θ : Fin m → ℝ) (i : Fin m) : ep θ i ≠ 0 := by
  unfold ep; exact exp_ne_zero _

theorem conj_torusExp_zpow {m : ℕ} (θ : Fin m → ℝ) (i : Fin m) (k : ℤ) : conj (ep θ i ^ k) = ep θ i ^ (-k) := by
  have h1 : conj (ep θ i) = (ep θ i)⁻¹ := by
    unfold ep
    rw [← exp_conj, ← exp_neg]
    congr 1
    simp [conj_ofReal, map_ofNat]
  rw [map_zpow₀, h1, inv_zpow']

theorem int_monoSU {n : ℕ} (a : Fin (2 * n + 1) → ℤ) :
    ∫ θ, ∏ j, ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ) j ^ a j ∂nu (2 * n) =
      if ∀ i : Fin (2 * n), a (Fin.castSucc i) = a (Fin.last _) then 1 else 0 := by
  have e : ∀ θ : Fin (2 * n) → ℝ, ∏ j, ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ) j ^ a j =
      ∏ i, ep θ i ^ (a (Fin.castSucc i) - a (Fin.last _)) := by
    intro θ
    rw [Fin.prod_univ_castSucc]
    simp only [ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd, Fin.snoc_castSucc, Fin.snoc_last]
    rw [inv_zpow', ← Finset.prod_zpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← zpow_add₀ (torusExp_ne_zero θ i)]; congr 1
  simp only [e]
  rw [int_mono]
  simp [sub_eq_zero]

end ArtinGaloisProofs.MatchedMeanOne
