import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SupportCutting.ConjugationBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SupportCuttingStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.LocalZetaFunction GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem kl_of (hB : AdeleComponentProperties k) (t : v.adicCompletion k) (X : GL (Fin n) (v.adicCompletion k)) (r : ℝ) (hr1 : r ≤ 1) (hrt : r ≤ ‖t‖)
    (h : ∀ a b, ‖(X.val - 1) a b‖ ≤ r) (h' : ∀ a b, ‖(X⁻¹.val - 1) a b‖ ≤ r) : X ∈ PrincipalCongruenceSubgroup₉ v n t := by
  refine ⟨(GeneralLinearForms.Proofs₂.AdelicGroupComponents.mem_integralGL_iff_norm_entries_le_one₂ hB v X).2 fun a b => ⟨?_, ?_⟩, fun a b => (h a b).trans hrt⟩
  · have e : X.val a b = (X.val - 1) a b + (1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b := by simp
    rw [e]; exact add_bd _ _ _ ((h a b).trans hr1) (one_bd a b)
  · have e : X.inv a b = (X⁻¹.val - 1) a b + (1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b := by
      rw [Matrix.sub_apply, sub_add_cancel]; rfl
    rw [e]; exact add_bd _ _ _ ((h' a b).trans hr1) (one_bd a b)

theorem kl_inv (hB : AdeleComponentProperties k) (t : v.adicCompletion k) (X : GL (Fin n) (v.adicCompletion k)) (hX : X ∈ PrincipalCongruenceSubgroup₉ v n t) (a b) : ‖(X⁻¹.val - 1) a b‖ ≤ ‖t‖ := by
  have e : X⁻¹.val - 1 = - (X⁻¹.val * (X.val - 1)) := by
    rw [mul_sub, mul_one, ← Units.val_mul, inv_mul_cancel]; simp
  rw [e, Matrix.neg_apply, norm_neg]
  have := mul_bd X⁻¹.val (X.val - 1) 1 ‖t‖ zero_le_one (norm_nonneg _) (fun a b => (((GeneralLinearForms.Proofs₂.AdelicGroupComponents.mem_integralGL_iff_norm_entries_le_one₂ hB v X).1 hX.1) a b).2) hX.2 a b
  simpa using this

theorem conj_kl (hB : AdeleComponentProperties k) (t : v.adicCompletion k) (M : Matrix (Fin n) (Fin n) (v.adicCompletion k)) (hM : M * M = 0) (X : GL (Fin n) (v.adicCompletion k))
    (A δ : ℝ) (hA : 1 ≤ A) (hδ : 0 ≤ δ) (hMb : ∀ a b, ‖M a b‖ ≤ A) (hX : ∀ a b, ‖(X.val - 1) a b‖ ≤ δ) (hX' : ∀ a b, ‖(X⁻¹.val - 1) a b‖ ≤ δ)
    (h1 : A * δ * A ≤ 1) (ht : A * δ * A ≤ ‖t‖) : (un M hM)⁻¹ * X * un M hM ∈ PrincipalCongruenceSubgroup₉ v n t := by
  refine kl_of hB t _ _ h1 ht (conj_bd M hM X A δ hA hδ hMb hX) ?_
  have e : ((un M hM)⁻¹ * X * un M hM)⁻¹ = (un M hM)⁻¹ * X⁻¹ * un M hM := by group
  rw [e]
  exact conj_bd M hM X⁻¹ A δ hA hδ hMb hX'

theorem un_mem_Kl_of_norm_le (hB : AdeleComponentProperties k) (t : v.adicCompletion k) (M : Matrix (Fin n) (Fin n) (v.adicCompletion k)) (hM : M * M = 0) (r : ℝ) (hr1 : r ≤ 1) (hrt : r ≤ ‖t‖)
    (hMb : ∀ a b, ‖M a b‖ ≤ r) : un M hM ∈ PrincipalCongruenceSubgroup₉ v n t := by
  refine kl_of hB t _ r hr1 hrt (fun a b => ?_) (fun a b => ?_)
  · have : (un M hM).val - 1 = M := by show 1 + M - 1 = M; simp
    rw [this]; exact hMb a b
  · have : (un M hM)⁻¹.val - 1 = - M := by show 1 - M - 1 = - M; simp
    rw [this, Matrix.neg_apply, norm_neg]; exact hMb a b

theorem chr_zero {χ : v.adicCompletion k → ℂ} {ρ : ℝ} (h : Chr χ ρ) : χ 0 = 1 := h.one 0 (by simpa using h.pos.le)
theorem chr_neg {χ : v.adicCompletion k → ℂ} {ρ : ℝ} (h : Chr χ ρ) (x) : χ (-x) * χ x = 1 := by rw [← h.add, neg_add_cancel, chr_zero h]

def mm (j : ℕ) (hj : j < n + 1) (χ : v.adicCompletion k → ℂ) (T : Finset (Fin (n + 1) → v.adicCompletion k)) : GL (Fin (n + 1)) (v.adicCompletion k) →₀ ℂ :=
  ∑ z ∈ T, Finsupp.single (Y j z) ((T.card : ℂ)⁻¹ * χ (- z ⟨j, hj⟩))

theorem mm_sum_mul_eq_average (j : ℕ) (hj : j < n + 1) (χ : v.adicCompletion k → ℂ) (T : Finset (Fin (n + 1) → v.adicCompletion k)) (φ : GL (Fin (n + 1)) (v.adicCompletion k) → ℂ) :
    ((mm j hj χ T).sum fun y c => c * φ y) = ∑ z ∈ T, (T.card : ℂ)⁻¹ * χ (- z ⟨j, hj⟩) * φ (Y j z) := by
  unfold mm
  rw [← Finsupp.sum_finset_sum_index (by simp) (by intros; ring)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finsupp.sum_single_index (by simp)]

theorem exists_eq_Y_of_mem_support_mm (j : ℕ) (hj : j < n + 1) (χ : v.adicCompletion k → ℂ) (T : Finset (Fin (n + 1) → v.adicCompletion k)) (y) (hy : y ∈ (mm j hj χ T).support) :
    ∃ z ∈ T, y = Y j z := by
  have := Finsupp.support_finset_sum hy
  obtain ⟨z, hz, h⟩ := Finset.mem_biUnion.1 this
  have := Finsupp.support_single_subset h
  exact ⟨z, hz, by simpa using this⟩

theorem row_ne (g : GL (Fin (n + 1)) (v.adicCompletion k)) : ∃ b, lr g b ≠ 0 := by
  by_contra h
  push Not at h
  have e : (g * g⁻¹).val (Fin.last n) (Fin.last n) = 0 := by
    rw [Units.val_mul, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun c _ => by rw [show g.val (Fin.last n) c = 0 from h c, zero_mul]
  rw [mul_inv_cancel] at e
  simp at e

end GeneralLinearForms.Proofs₂.SupportCuttingStep
