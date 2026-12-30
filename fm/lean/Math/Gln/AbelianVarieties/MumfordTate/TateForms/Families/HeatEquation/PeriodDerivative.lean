import Gln.AbelianVarieties.MumfordTate.TateForms.Families.HeatEquation.CommutingDerivatives

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g}

theorem two_mul_pi_mul_I_ne_zero : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]

theorem addCases_const_motive_left {g : ℕ} {X : Type} (A B : Fin g → X) (k : Fin g) :
    Fin.addCases (motive := fun _ => X) A B (Fin.castAdd g k) = A k := Fin.addCases_left k

theorem addCases_const_motive_right {g : ℕ} {X : Type} (A B : Fin g → X) (k : Fin g) :
    Fin.addCases (motive := fun _ => X) A B (Fin.natAdd g k) = B k := Fin.addCases_right k

theorem periodMatrix_mulVec_castAdd (y : Fin n → ℂ) (w : Fin (g + g) → ℂ) (k : Fin g) :
    (Φ.per y *ᵥ w) (Fin.castAdd g k) = (2 * Real.pi * I : ℂ)⁻¹ * (Φ.P y *ᵥ w) k := by
  simp only [Raw.per, mulVec, dotProduct, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  erw [addCases_const_motive_left]
  ring

theorem period_mulVec_natAdd_eq_eta (y : Fin n → ℂ) (w : Fin (g + g) → ℂ) (k : Fin g) :
    (Φ.per y *ᵥ w) (Fin.natAdd g k) = (2 * Real.pi * I : ℂ)⁻¹ * (Φ.η y *ᵥ w) k := by
  simp only [Raw.per, mulVec, dotProduct, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  erw [addCases_const_motive_right]
  ring

theorem exists_period_mulVec_eq_and_eta_mulVec_eq_zero (h : Φ.Fam l) {τ} (hτ : τ ∈ Φ.T) (z : Fin g → ℂ) :
    ∃ x' : Fin (g + g) → ℂ, Φ.P τ *ᵥ x' = z ∧ Φ.η τ *ᵥ x' = 0 := by
  have h2 := two_mul_pi_mul_I_ne_zero
  set v : Fin (g + g) → ℂ := fun a =>
    Fin.addCases (motive := fun _ => ℂ) (fun k => (2 * Real.pi * I : ℂ)⁻¹ * z k) (fun _ => 0) a with hv
  have hu : IsUnit (Φ.per τ).det := isUnit_iff_ne_zero.mpr (per_det h hτ)
  have hm : Φ.per τ *ᵥ ((Φ.per τ)⁻¹ *ᵥ v) = v := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  refine ⟨(Φ.per τ)⁻¹ *ᵥ v, ?_, ?_⟩
  · funext k
    have hvk : v (Fin.castAdd g k) = (2 * Real.pi * I : ℂ)⁻¹ * z k := by
      show Fin.addCases (motive := fun _ => ℂ) (fun k => (2 * Real.pi * I : ℂ)⁻¹ * z k) (fun _ => 0) (Fin.castAdd g k) = _
      erw [addCases_const_motive_left]
    have e := periodMatrix_mulVec_castAdd (Φ := Φ) τ ((Φ.per τ)⁻¹ *ᵥ v) k
    rw [hm, hvk] at e
    have e2 := congrArg (fun u => (2 * Real.pi * I : ℂ) * u) e
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h2, one_mul, one_mul] at e2
    exact e2.symm
  · funext k
    have hvk : v (Fin.natAdd g k) = 0 := by
      show Fin.addCases (motive := fun _ => ℂ) (fun k => (2 * Real.pi * I : ℂ)⁻¹ * z k) (fun _ => 0) (Fin.natAdd g k) = _
      erw [addCases_const_motive_right]
    have e := period_mulVec_natAdd_eq_eta (Φ := Φ) τ ((Φ.per τ)⁻¹ *ᵥ v) k
    rw [hm, hvk] at e
    have e2 := congrArg (fun u => (2 * Real.pi * I : ℂ) * u) e
    rw [← mul_assoc, mul_inv_cancel₀ h2, one_mul, mul_zero] at e2
    exact e2.symm

theorem flatTheta_add_shift (h : Φ.Fam l) (i : Φ.ι) {y} (hy : y ∈ Φ.T) (x x' : Fin (g + g) → ℂ) (w : Fin g → ℂ) :
    Φ.Ψ i (x + x') y w = exp (-(Real.pi * I * IntMatrixBilinearForm Φ.E x x')) *
      (exp (-((Φ.η y *ᵥ x') ⬝ᵥ ((1 / 2 : ℂ) • Φ.P y *ᵥ x' + w))) * Φ.Ψ i x y (Φ.P y *ᵥ x' + w)) := by
  obtain ⟨Θ, -, hE, hP, hη, -⟩ := h.klein y hy
  have hl := Θ.leg x x'
  rw [hE, hP, hη] at hl
  simp only [Raw.Ψ]
  have e1 : Φ.P y *ᵥ (x + x') + w = Φ.P y *ᵥ x + (Φ.P y *ᵥ x' + w) := by rw [mulVec_add, add_assoc]
  rw [e1, ← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add]
  congr 2
  simp only [mulVec_add, smul_add, dotProduct_add, add_dotProduct, dotProduct_smul, smul_eq_mul]
  linear_combination (-1 / 2 : ℂ) * hl

theorem analyticAt_flatTheta_section (h : Φ.Fam l) {τ} (hτ : τ ∈ Φ.T) (i : Φ.ι) (x : Fin (g + g) → ℂ) (w : Fin g → ℂ) :
    AnalyticAt ℂ (fun p : (Fin n → ℂ) × (Fin g → ℂ) => Φ.Ψ i x (Φ.sec τ p.1) p.2) (0, w) := by
  have hs0 : Φ.sec τ 0 = τ := (h.chart.2 τ hτ).2.1
  have hsa : AnalyticAt ℂ (Φ.sec τ) 0 := (h.chart.2 τ hτ).1
  have a1 : AnalyticAt ℂ (fun p : (Fin n → ℂ) × (Fin g → ℂ) => Φ.sec τ p.1) ((0 : Fin n → ℂ), w) :=
    hsa.comp_of_eq (f := fun p : (Fin n → ℂ) × (Fin g → ℂ) => p.1) analyticAt_fst rfl
  have h1 : AnalyticAt ℂ (fun p : (Fin n → ℂ) × (Fin g → ℂ) => (Φ.sec τ p.1, p.2)) ((0 : Fin n → ℂ), w) :=
    a1.prod analyticAt_snd
  have h2 := analyticOnNhd_flatTheta_prod h i x (Φ.sec τ 0, w) (by rw [hs0]; exact ⟨hτ, Set.mem_univ _⟩)
  exact h2.comp_of_eq (f := fun p : (Fin n → ℂ) × (Fin g → ℂ) => (Φ.sec τ p.1, p.2)) h1 rfl

theorem hasDerivAt_periodMatrix_section_mulVec (h : Φ.Fam l) (ν : Fin n) {C : Mx g Φ.Reg}
    (hC : ∀ y ∈ Φ.T, ∀ i j, partialDerivAt ν (fun ξ => Φ.per (Φ.sec y ξ) i j) 0 = ∑ s, (C i s).1 y * Φ.per y s j)
    {τ} (hτ : τ ∈ Φ.T) (x' : Fin (g + g) → ℂ) (a : Fin (g + g)) :
    HasDerivAt (fun t : ℂ => (Φ.per (Φ.sec τ (t • Pi.single ν 1)) *ᵥ x') a)
      (∑ s, (C a s).1 τ * (Φ.per τ *ᵥ x') s) 0 := by
  have hs0 : Φ.sec τ 0 = τ := (h.chart.2 τ hτ).2.1
  have hsa : AnalyticAt ℂ (Φ.sec τ) 0 := (h.chart.2 τ hτ).1
  have hent : ∀ j, HasDerivAt (fun t : ℂ => Φ.per (Φ.sec τ (t • Pi.single ν 1)) a j)
      (∑ s, (C a s).1 τ * Φ.per τ s j) 0 := by
    intro j
    have han : AnalyticAt ℂ (fun ξ => Φ.per (Φ.sec τ ξ) a j) 0 :=
      (h.an.2.1 a j (Φ.sec τ 0) (by rw [hs0]; exact hτ)).comp_of_eq (f := Φ.sec τ) hsa rfl
    rw [← hC τ hτ a j]
    exact hasDerivAt_coord_line_partialDeriv ν han.differentiableAt
  have hsum := HasDerivAt.sum (u := Finset.univ) fun j _ => (hent j).mul_const (x' j)
  convert hsum using 1
  · funext t; simp only [Finset.sum_apply, mulVec, dotProduct]
  · simp only [mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring

end MumfordTateTateForms.LG
