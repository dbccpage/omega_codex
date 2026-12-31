import Gln.ArtinConjecture.GaloisFields.LFunctions.PoleClearing.FactorPerVariable
set_option autoImplicit false
open Complex Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BlockClearingProof
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.BadPairingLineShift ArtinGalois.BlockClearingSplit

def MonicRescaling (q : ℂ[X]) (c : ℂ) : ℂ[X] := C ((q.leadingCoeff * c ^ q.natDegree)⁻¹) * q.comp (C c * X)

theorem rescaledMonic_monic_and_natDegree {q : ℂ[X]} (hq : q ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    (MonicRescaling q c).Monic ∧ (MonicRescaling q c).natDegree = q.natDegree := by
  have h1 : (C c * X : ℂ[X]).natDegree = 1 := natDegree_C_mul_X c hc
  have hlc : (q.comp (C c * X)).leadingCoeff = q.leadingCoeff * c ^ q.natDegree := by
    rw [leadingCoeff_comp (by rw [h1]; norm_num), leadingCoeff_C_mul_X]
  have hne : q.leadingCoeff * c ^ q.natDegree ≠ 0 :=
    mul_ne_zero (leadingCoeff_ne_zero.2 hq) (pow_ne_zero _ hc)
  constructor
  · unfold MonicRescaling; apply monic_C_mul_of_mul_leadingCoeff_eq_one; rw [hlc]; exact inv_mul_cancel₀ hne
  · unfold MonicRescaling; rw [natDegree_C_mul (inv_ne_zero hne), natDegree_comp, h1, mul_one]

theorem rescaledMonic_eval (q : ℂ[X]) (c x : ℂ) :
    (MonicRescaling q c).eval x = (q.leadingCoeff * c ^ q.natDegree)⁻¹ * q.eval (c * x) := by
  simp [MonicRescaling, eval_comp]

theorem monic_and_natDegree_prod_monicRescaling {m : ℕ} {q : ℂ[X]} (hq : q ≠ 0) (c : Fin m → ℂ) (hc : ∀ j, c j ≠ 0) :
    (∏ j, MonicRescaling q (c j)).Monic ∧ (∏ j, MonicRescaling q (c j)).natDegree = m * q.natDegree := by
  refine ⟨monic_prod_of_monic _ _ fun j _ => (rescaledMonic_monic_and_natDegree hq (hc j)).1, ?_⟩
  rw [natDegree_prod_of_monic _ _ fun j _ => (rescaledMonic_monic_and_natDegree hq (hc j)).1]
  simp [(rescaledMonic_monic_and_natDegree hq (hc _)).2]

theorem eval_bd (q : ℂ[X]) {x : ℂ} {R : ℝ} (hR : 1 ≤ R) (hx : ‖x‖ ≤ R) :
    ‖q.eval x‖ ≤ (∑ i ∈ Finset.range (q.natDegree + 1), ‖q.coeff i‖) * R ^ q.natDegree := by
  rw [eval_eq_sum_range, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ‖x‖ ^ i ≤ R ^ i := pow_le_pow_left₀ (norm_nonneg _) hx i
    _ ≤ R ^ q.natDegree := pow_le_pow_right₀ hR (by simp at hi; omega)

theorem one_add_sub (ζ σ : ℂ) : 1 + ‖ζ - σ‖ ≤ (1 + ‖σ‖) * (1 + ‖ζ‖) := by
  have := norm_sub_le ζ σ
  nlinarith [norm_nonneg ζ, norm_nonneg σ]

theorem exists_cleared_factor {a b : ℝ} (q : ℂ[X]) (Gb : ℂ → ℂ) (γ' Kb Λ Cc : ℝ) (σ : ℂ) (bt : ℂ → ℂ) (hγ : 0 ≤ γ')
    (hGa : AnalyticOnNhd ℂ Gb {v | -γ' ≤ v.re ∧ v.re ≤ 1})
    (hGb : ∀ v : ℂ, -γ' ≤ v.re → v.re ≤ 1 → ‖Gb v‖ ≤ Kb * (Λ * (1 + ‖v‖)) ^ Cc)
    (hGe : ∀ ζ : ℂ, ζ.re = b → Gb (ζ - σ) = q.eval (exp (ζ - σ)) * exp (bt ζ))
    (hreg : -γ' ≤ a - σ.re) (hreg2 : b - σ.re ≤ 1) (hΛ : 1 ≤ Λ) :
    ContinuousOn (fun ζ => (q.leadingCoeff * exp (-σ) ^ q.natDegree)⁻¹ * Gb (ζ - σ)) {ζ | a ≤ ζ.re ∧ ζ.re ≤ b} ∧
    DifferentiableOn ℂ (fun ζ => (q.leadingCoeff * exp (-σ) ^ q.natDegree)⁻¹ * Gb (ζ - σ)) (strip a b) ∧
    (∀ ζ : ℂ, a ≤ ζ.re → ζ.re ≤ b → ‖(q.leadingCoeff * exp (-σ) ^ q.natDegree)⁻¹ * Gb (ζ - σ)‖ ≤
      ‖(q.leadingCoeff * exp (-σ) ^ q.natDegree)⁻¹‖ * Kb * (Λ * (1 + ‖σ‖)) ^ (max Cc 0) * (1 + ‖ζ‖) ^ (max Cc 0)) ∧
    ∀ ζ : ℂ, ζ.re = b → (q.leadingCoeff * exp (-σ) ^ q.natDegree)⁻¹ * Gb (ζ - σ) =
      (MonicRescaling q (exp (-σ))).eval (exp ζ) * exp (bt ζ) := by
  have mem : ∀ ζ : ℂ, a ≤ ζ.re → ζ.re ≤ b → ζ - σ ∈ {v : ℂ | -γ' ≤ v.re ∧ v.re ≤ 1} := fun ζ h1 h2 => by
    simp only [Set.mem_ofPred_eq, Complex.sub_re]; constructor <;> linarith
  have hKb : 0 ≤ Kb := by
    have h0 := hGb 0 (by simp; linarith) (by simp)
    have hp : 0 < (Λ * (1 + ‖(0:ℂ)‖)) ^ Cc := Real.rpow_pos_of_pos (by simp; linarith) _
    by_contra hneg
    have : Kb * (Λ * (1 + ‖(0:ℂ)‖)) ^ Cc < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hp
    linarith [norm_nonneg (Gb 0)]
  refine ⟨fun ζ hζ => ?_, fun ζ hζ => ?_, fun ζ h1 h2 => ?_, fun ζ hζ => ?_⟩
  · exact (continuousAt_const.mul ((hGa _ (mem ζ hζ.1 hζ.2)).continuousAt.comp (f := fun x : ℂ => x - σ)
      (continuous_sub_right σ).continuousAt)).continuousWithinAt
  · have hζ' : a ≤ ζ.re ∧ ζ.re ≤ b := ⟨hζ.1.le, hζ.2.le⟩
    exact (((hGa _ (mem ζ hζ'.1 hζ'.2)).differentiableAt.comp ζ
      (differentiableAt_id.sub_const σ)).const_mul _).differentiableWithinAt
  · rw [norm_mul, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hb := hGb _ (mem ζ h1 h2).1 (mem ζ h1 h2).2
    have hx1 : 1 ≤ Λ * (1 + ‖ζ - σ‖) := by nlinarith [norm_nonneg (ζ - σ)]
    calc ‖Gb (ζ - σ)‖ ≤ Kb * (Λ * (1 + ‖ζ - σ‖)) ^ Cc := hb
      _ ≤ Kb * (Λ * (1 + ‖ζ - σ‖)) ^ (max Cc 0) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (le_max_left _ _)) hKb
      _ ≤ Kb * ((Λ * (1 + ‖σ‖)) * (1 + ‖ζ‖)) ^ (max Cc 0) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) ?_ (le_max_right _ _)) hKb
          have := one_add_sub ζ σ
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this (by linarith)
      _ = Kb * ((Λ * (1 + ‖σ‖)) ^ (max Cc 0) * (1 + ‖ζ‖) ^ (max Cc 0)) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
  · rw [hGe ζ hζ, rescaledMonic_eval, ← Complex.exp_add]
    rw [show -σ + ζ = ζ - σ by ring]; ring

end ArtinGaloisProofs.BlockClearingProof
