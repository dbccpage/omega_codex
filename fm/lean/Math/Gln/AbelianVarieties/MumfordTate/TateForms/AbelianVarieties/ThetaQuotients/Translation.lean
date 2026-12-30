import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaQuotients.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.ThetaGrowth.QuasiPeriodicity

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
variable {𝔉 : Families}
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}

theorem two_pi_I_smul_periodMatrix_eq (τ : Fin n → ℂ) : ((2 * Real.pi * I : ℂ) • Φ.per τ) =
    Matrix.of fun a => Fin.addCases (motive := fun _ => Fin (g + g) → ℂ) (Φ.P τ) (Φ.η τ) a := by
  rw [Raw.per, smul_smul, mul_inv_cancel₀ two_pi_I_ne_zero, one_smul]

theorem addCases_matrix_apply_left (M N : Matrix (Fin g) (Fin (g + g)) ℂ) (v : Fin (g + g) → ℂ) (k : Fin g) :
    ((Matrix.of fun a => Fin.addCases (motive := fun _ => Fin (g + g) → ℂ) M N a) *ᵥ v) (Fin.castAdd g k) =
      (M *ᵥ v) k := by
  simp only [Matrix.mulVec, Matrix.of_apply]
  congr 1
  funext j
  exact congrFun (Fin.addCases_left (motive := fun _ => Fin (g + g) → ℂ) (left := fun i => M i) (right := fun i => N i) k) j

theorem addCases_matrix_apply_right (M N : Matrix (Fin g) (Fin (g + g)) ℂ) (v : Fin (g + g) → ℂ) (k : Fin g) :
    ((Matrix.of fun a => Fin.addCases (motive := fun _ => Fin (g + g) → ℂ) M N a) *ᵥ v) (Fin.natAdd g k) =
      (N *ᵥ v) k := by
  simp only [Matrix.mulVec, Matrix.of_apply]
  congr 1
  funext j
  exact congrFun (Fin.addCases_right (motive := fun _ => Fin (g + g) → ℂ) (left := fun i => M i) (right := fun i => N i) k) j

theorem exists_continuousLinearMap_dotProduct (v : Fin g → ℂ) : ∃ ℓ : (Fin g → ℂ) →L[ℂ] ℂ, ∀ z, ℓ z = v ⬝ᵥ z :=
  ⟨∑ j, v j • ContinuousLinearMap.proj j, fun z => by simp [dotProduct]⟩

theorem isUnit_det_smul_periodMatrix (h : Φ.Fam l) {τ} (hτ : τ ∈ Φ.T) : IsUnit ((2 * Real.pi * I : ℂ) • Φ.per τ).det := by
  obtain ⟨Θ, -, hE, hP, hη, -⟩ := h.klein τ hτ
  rw [two_pi_I_smul_periodMatrix_eq, isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have hPv : Φ.P τ *ᵥ v = 0 := by
    funext k; rw [← addCases_matrix_apply_left (Φ.P τ) (Φ.η τ) v k, hv]; rfl
  have hηv : Φ.η τ *ᵥ v = 0 := by
    funext k; rw [← addCases_matrix_apply_right (Φ.P τ) (Φ.η τ) v k, hv]; rfl
  have hE0 : ∀ x, IntMatrixBilinearForm Φ.E x v = 0 := by
    intro x
    have hl := Θ.leg x v
    rw [hP, hη, hPv, hηv, hE] at hl
    simp only [zero_dotProduct, dotProduct_zero, sub_zero] at hl
    exact (mul_eq_zero.1 hl.symm).resolve_left two_pi_I_ne_zero
  have hEv : Φ.E.map (Int.cast : ℤ → ℂ) *ᵥ v = 0 := by
    funext i
    have hi := hE0 (Pi.single i 1)
    simpa [IntMatrixBilinearForm, Matrix.mulVec, dotProduct, Pi.single_apply] using hi
  have hU : IsUnit (Φ.E.map (Int.cast : ℤ → ℂ)) := by
    have hU0 := Θ.unit.map (Int.castRingHom ℂ).mapMatrix
    rw [hE] at hU0
    simpa using hU0
  exact hv0 (Matrix.mulVec_injective_iff_isUnit.2 hU (hEv.trans (Matrix.mulVec_zero _).symm))

theorem nu_shift (h : Φ.Fam l) {τ} (hτ : τ ∈ Φ.T) (x δ : Fl g) : (∀ i, AnalyticOnNhd ℂ (Φ.Ψ i x τ) Set.univ) ∧ ∃ c : ℂ, c ≠ 0 ∧ ∀ s,
    nu Φ s (x + ((2 * Real.pi * I : ℂ) • Φ.per τ)⁻¹ *ᵥ δ) τ = c * Sum.elim (fun i => Φ.Ψ i x τ fun k => δ (k.castAdd g))
      (fun k => pd k (Φ.Ψ Φ.o x τ) (fun k => δ (k.castAdd g)) - δ (k.natAdd g) * Φ.Ψ Φ.o x τ fun k => δ (k.castAdd g)) s := by
  obtain ⟨Θ, -, -, -, -, hθ⟩ := h.klein τ hτ
  have han : ∀ i, AnalyticOnNhd ℂ (Φ.θ i τ) Set.univ := fun i => by
    have hi := Θ.an i
    rw [hθ] at hi
    exact hi
  have hanΨ : ∀ i, AnalyticOnNhd ℂ (Φ.Ψ i x τ) Set.univ := by
    intro i z _
    obtain ⟨ℓ, hℓ⟩ := exists_continuousLinearMap_dotProduct (Φ.η τ *ᵥ x)
    have e : Φ.Ψ i x τ = fun z => exp (-((Φ.η τ *ᵥ x) ⬝ᵥ ((1 / 2 : ℂ) • Φ.P τ *ᵥ x) + ℓ z)) *
        Φ.θ i τ (Φ.P τ *ᵥ x + z) := by
      funext z; simp only [Raw.Ψ, dotProduct_add, hℓ]
    rw [e]
    exact ((analyticAt_const.add (ℓ.analyticAt z)).neg.cexp').mul
      ((han i _ (Set.mem_univ _)).comp (analyticAt_const.add analyticAt_id))
  set y := ((2 * Real.pi * I : ℂ) • Φ.per τ)⁻¹ *ᵥ δ with hy
  have hMy : ((2 * Real.pi * I : ℂ) • Φ.per τ) *ᵥ y = δ := by
    rw [hy, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_smul_periodMatrix h hτ), Matrix.one_mulVec]
  rw [two_pi_I_smul_periodMatrix_eq] at hMy
  set u : Fin g → ℂ := fun k => δ (Fin.castAdd g k) with hu0
  set w : Fin g → ℂ := fun k => δ (Fin.natAdd g k) with hw0
  have hu : Φ.P τ *ᵥ y = u := by
    funext k; rw [← addCases_matrix_apply_left (Φ.P τ) (Φ.η τ) y k, hMy]
  have hw : Φ.η τ *ᵥ y = w := by
    funext k; rw [← addCases_matrix_apply_right (Φ.P τ) (Φ.η τ) y k, hMy]
  set c : ℂ := exp ((1 / 2 : ℂ) * ((Φ.η τ *ᵥ x) ⬝ᵥ u) - (1 / 2 : ℂ) * (w ⬝ᵥ (Φ.P τ *ᵥ x)) -
    (1 / 2 : ℂ) * (w ⬝ᵥ u)) with hc
  have key : ∀ i z, Φ.Ψ i (x + y) τ z = c * exp (-(w ⬝ᵥ z)) * Φ.Ψ i x τ (u + z) := by
    intro i z
    simp only [Raw.Ψ, Matrix.mulVec_add, hu, hw]
    rw [show Φ.P τ *ᵥ x + u + z = Φ.P τ *ᵥ x + (u + z) from add_assoc _ _ _, ← mul_assoc]
    congr 1
    rw [hc, ← exp_add, ← exp_add]
    congr 1
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_add, smul_eq_mul]
    ring
  refine ⟨hanΨ, c, exp_ne_zero _, ?_⟩
  rintro (i | k)
  · simp only [nu, Sum.elim_inl]
    rw [key]
    simp
  · simp only [nu, Sum.elim_inr]
    rw [show Φ.Ψ Φ.o (x + y) τ = fun z => c * exp (-(w ⬝ᵥ z)) * Φ.Ψ Φ.o x τ (u + z) from funext (key Φ.o)]
    obtain ⟨ℓ, hℓ⟩ := exists_continuousLinearMap_dotProduct w
    have hF : Differentiable ℂ (Φ.Ψ Φ.o x τ) := fun z => ((hanΨ Φ.o) z (Set.mem_univ _)).differentiableAt
    have h1 : HasFDerivAt (fun z : Fin g → ℂ => exp (-(w ⬝ᵥ z))) (exp (-(w ⬝ᵥ 0)) • -ℓ) 0 := by
      have h0 : HasFDerivAt (fun z : Fin g → ℂ => -(w ⬝ᵥ z)) (-ℓ) 0 := by
        have hl := (ℓ.hasFDerivAt (x := (0 : Fin g → ℂ))).neg
        convert hl using 1
        funext z; simp [hℓ]
      exact h0.cexp
    have h2 : HasFDerivAt (fun z => Φ.Ψ Φ.o x τ (u + z)) (fderiv ℂ (Φ.Ψ Φ.o x τ) u) 0 := by
      have hl := (hF (0 + u)).hasFDerivAt.comp (0 : Fin g → ℂ) ((hasFDerivAt_id (0 : Fin g → ℂ)).add_const u)
      rw [zero_add] at hl
      convert hl using 1
      · funext z; simp [add_comm]
      · simp
    have h3 : HasFDerivAt (fun z => c * exp (-(w ⬝ᵥ z)) * Φ.Ψ Φ.o x τ (u + z))
        ((c * exp (-(w ⬝ᵥ 0))) • fderiv ℂ (Φ.Ψ Φ.o x τ) u +
          Φ.Ψ Φ.o x τ (u + 0) • (c • (exp (-(w ⬝ᵥ 0)) • -ℓ))) 0 :=
      (h1.const_mul c).mul h2
    simp only [pd]
    rw [h3.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply, hℓ,
      dotProduct_single, dotProduct_zero, neg_zero, exp_zero, add_zero, smul_eq_mul, mul_one, hw0]
    ring

end MumfordTateTateForms.LG
