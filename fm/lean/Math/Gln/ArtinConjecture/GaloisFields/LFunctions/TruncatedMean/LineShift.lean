import Gln.ArtinConjecture.GaloisFields.LFunctions.TruncatedMean.CoefficientBound
import Gln.ArtinConjecture.GaloisFields.Analysis.ResidueExpansion.Main
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter
open scoped Classical Topology Nat
noncomputable section
namespace ArtinGaloisProofs.MeanCutContour
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.AsaiFamilyMasses

theorem gauss_bd (N : ℕ) (c : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, (1 + |t|) ^ N * Real.exp (-t ^ 2 + c * |t|) ≤ A := by
  refine ⟨N ! * Real.exp (1 + (|c| + 1) ^ 2 / 4), by positivity, fun t => ?_⟩
  have h1 : (1 + |t|) ^ N ≤ N ! * Real.exp (1 + |t|) := by
    have := Real.pow_div_factorial_le_exp (x := 1 + |t|) (by positivity) N
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have h2 : 1 + |t| + (-t ^ 2 + c * |t|) ≤ 1 + (|c| + 1) ^ 2 / 4 := by
    have ht := sq_abs t
    have hc : c * |t| ≤ |c| * |t| := mul_le_mul_of_nonneg_right (le_abs_self c) (abs_nonneg t)
    nlinarith [sq_nonneg (|t| - (|c| + 1) / 2)]
  calc (1 + |t|) ^ N * Real.exp (-t ^ 2 + c * |t|)
      ≤ N ! * Real.exp (1 + |t|) * Real.exp (-t ^ 2 + c * |t|) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = N ! * Real.exp (1 + |t| + (-t ^ 2 + c * |t|)) := by rw [mul_assoc, ← Real.exp_add]
    _ ≤ _ := by gcongr

theorem line_im {m : ℕ} (κ : ℝ) (t : Fin m → ℝ) (a : Fin m) : (line κ t a).im = t a := by
  simp [line]

theorem line_re {m : ℕ} (κ : ℝ) (t : Fin m → ℝ) (a : Fin m) : (line κ t a).re = κ := by
  simp [line]

theorem line_cont {m : ℕ} (κ : ℝ) : Continuous (line (m := m) κ) := by
  unfold line
  exact continuous_pi fun a => continuous_const.add
    ((continuous_ofReal.comp (continuous_apply a)).mul continuous_const)

theorem dom_int {m : ℕ} (A : ℝ) :
    Integrable (fun t : Fin m → ℝ => A * ∏ a, (1 + |t a|) ^ (-2 : ℝ)) := by
  have h : Integrable (fun t : Fin m → ℝ => ∏ a, (1 + |t a|) ^ (-2 : ℝ))
      (Measure.pi fun _ : Fin m => (volume : Measure ℝ)) :=
    Integrable.fintype_prod (f := fun _ (t : ℝ) => (1 + |t|) ^ (-2 : ℝ)) fun _ => ArtinGaloisProofs.MultivariateResidueExpansion.Dat.integrable_one_add_abs_rpow_neg_two₂
  exact h.const_mul A

theorem line_int {m : ℕ} (Ψ : (Fin m → ℂ) → ℂ) {κ A : ℝ} (U : Set (Fin m → ℂ))
    (hsub : ∀ t, line κ t ∈ U) (hd : ContinuousOn Ψ U)
    (hb : ∀ t : Fin m → ℝ, ‖Ψ (line κ t)‖ ≤ A * ∏ a, (1 + |t a|) ^ (-2 : ℝ)) :
    Integrable (fun t : Fin m → ℝ => Ψ (line κ t)) := by
  have hc : Continuous fun t : Fin m → ℝ => Ψ (line κ t) :=
    hd.comp_continuous (line_cont κ) hsub
  exact (dom_int A).mono' hc.aestronglyMeasurable (Eventually.of_forall hb)

theorem shift {m : ℕ} (Ψ : (Fin m → ℂ) → ℂ) {κ' κ A : ℝ} (hk : κ' ≤ κ) (U : Set (Fin m → ℂ)) (hU : IsOpen U)
    (hsub : {u | ∀ a, κ' ≤ (u a).re ∧ (u a).re ≤ κ} ⊆ U) (hd : DifferentiableOn ℂ Ψ U)
    (hb : ∀ u : Fin m → ℂ, (∀ a, κ' ≤ (u a).re ∧ (u a).re ≤ κ) →
      ‖Ψ u‖ ≤ A * ∏ a, (1 + |(u a).im|) ^ (-2 : ℝ)) :
    ∫ t : Fin m → ℝ, Ψ (line κ t) = ∫ t : Fin m → ℝ, Ψ (line κ' t) := by
  have h := (ArtinGalois.AutomorphicHeckeAnalysis.Pl.xRes2_holds : ArtinGalois.AutomorphicHeckeAnalysis.Pl.ResExp2) m 0 (fun _ _ => False) Fin.elim0 κ' κ A Ψ
    (fun a => Fin.elim0 a) hk (fun b => Fin.elim0 b) ⟨U, hU, hsub, hd⟩ hb
  simp only [Finset.univ_eq_empty, Finset.prod_empty, div_one, Finset.prod_const_one] at h
  rw [Fintype.sum_unique] at h
  rw [if_pos (fun a b _ => Fin.elim0 b)] at h
  have hcard : (Finset.univ.filter fun a : Fin m => ((default : Fin m → Option (Fin 0)) a).isSome).card = 0 := by
    refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun a _ h => ?_)
    cases h' : (default : Fin m → Option (Fin 0)) a with
    | none => rw [h'] at h; simp at h
    | some b => exact Fin.elim0 b
  rw [hcard, pow_zero, one_mul] at h
  have hl : ∫ t : Fin m → ℝ, Ψ (line κ t) = ∫ t : Fin m → ℝ, Ψ (fun a => (κ : ℂ) + t a * I) := rfl
  rw [hl, h]
  let e : {a : Fin m // (default : Fin m → Option (Fin 0)) a = none} ≃ Fin m :=
    Equiv.subtypeUnivEquiv fun a => rfl
  have hmp := volume_measurePreserving_piCongrLeft (fun _ : Fin m => ℝ) e
  rw [← hmp.integral_comp']
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [line]
  congr 1

end ArtinGaloisProofs.MeanCutContour
