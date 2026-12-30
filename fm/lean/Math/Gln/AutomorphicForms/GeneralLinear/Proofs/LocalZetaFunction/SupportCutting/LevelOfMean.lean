import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SupportCutting.CharacterMean

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SupportCuttingStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.LocalZetaFunction GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem lrY (j : ℕ) (hj0 : 0 < j) (hj : j - 1 < n + 1) (g : GL (Fin (n + 1)) (v.adicCompletion k)) (z b) :
    lr (g * Y j z) b = lr g b + if j ≤ b.val then lr g ⟨j - 1, hj⟩ * z b else 0 := mul_Y j hj0 hj g z _ b

theorem lrLo (j : ℕ) (hj : j < n + 1) (g : GL (Fin (n + 1)) (v.adicCompletion k)) (z b) :
    lr (g * Lo j z) b = lr g b + if b.val < j then lr g ⟨j, hj⟩ * z b else 0 := mul_Lo j hj g z _ b

theorem case1 (j : ℕ) (hj0 : 0 < j) (hj : j < n + 1) (ε₁ A ε' : ℝ) (g : GL (Fin (n + 1)) (v.adicCompletion k)) (z : Fin (n + 1) → v.adicCompletion k)
    (l : Fin (n + 1)) (hl : j ≤ l.val) (hpos : 0 < ‖lr g l‖) (hsm : ∀ i : Fin (n + 1), i.val < j → ‖lr g i‖ ≤ ε' * ‖lr g l‖)
    (hc : ‖lr g ⟨j, hj⟩‖ ≤ ε₁ * ‖lr g l‖) (hε₁ : ε₁ ≤ 1 / 2) (hε' : 0 < ε') (hA : 1 ≤ A) (hεA : ε' * A ≤ ε₁) (hz : ∀ b, ‖z b‖ ≤ A) :
    Nst (j + 1) ε₁ (g * Y j z) := by
  have hj1 : j - 1 < n + 1 := by omega
  have hε0 : 0 < ε₁ := lt_of_lt_of_le (by positivity) hεA
  have hw : ∀ b, ‖lr g ⟨j - 1, hj1⟩ * z b‖ ≤ ε₁ * ‖lr g l‖ := by
    intro b
    rw [norm_mul]
    calc ‖lr g ⟨j - 1, hj1⟩‖ * ‖z b‖ ≤ (ε' * ‖lr g l‖) * A := mul_le_mul (hsm _ (by simp; omega)) (hz b) (norm_nonneg _) (by positivity)
      _ = (ε' * A) * ‖lr g l‖ := by ring
      _ ≤ ε₁ * ‖lr g l‖ := mul_le_mul_of_nonneg_right hεA hpos.le
  have hlj : l.val ≠ j := by
    intro e
    have : l = ⟨j, hj⟩ := Fin.ext e
    rw [← this] at hc
    nlinarith
  have hlow : ‖lr g l‖ ≤ ‖lr (g * Y j z) l‖ := by
    rw [lrY j hj0 hj1, if_pos hl]
    by_contra hcon
    push Not at hcon
    have h1 := sub_bd (lr g l + lr g ⟨j - 1, hj1⟩ * z l) (lr g ⟨j - 1, hj1⟩ * z l) (max ‖lr g l + lr g ⟨j - 1, hj1⟩ * z l‖ (ε₁ * ‖lr g l‖))
      (le_max_left _ _) ((hw l).trans (le_max_right _ _))
    rw [add_sub_cancel_right] at h1
    rcases le_max_iff.1 h1 with h | h
    · linarith
    · nlinarith
  refine ⟨l, by omega, fun i hi => le_trans ?_ (mul_le_mul_of_nonneg_left hlow hε0.le)⟩
  rw [lrY j hj0 hj1]
  by_cases hij : i.val < j
  · rw [if_neg (by omega), add_zero]
    refine (hsm i hij).trans (mul_le_mul_of_nonneg_right ?_ hpos.le)
    nlinarith
  · have : i = ⟨j, hj⟩ := Fin.ext (by simp; omega)
    rw [if_pos (by omega)]
    exact add_bd _ _ _ (by rw [this]; exact hc) (hw i)

theorem case2a (hB : AdeleComponentProperties k) (j : ℕ) (hj : j < n + 1) (t : v.adicCompletion k) (A δ : ℝ) (g : GL (Fin (n + 1)) (v.adicCompletion k)) (z w : Fin (n + 1) → v.adicCompletion k)
    (hA : 1 ≤ A) (hδ : 0 ≤ δ) (hz : ∀ b, ‖z b‖ ≤ A) (hw : ∀ b, ‖w b‖ ≤ δ) (h1 : A * δ * A ≤ 1) (ht : A * δ * A ≤ ‖t‖) (F : GL (Fin (n + 1)) (v.adicCompletion k) → ℂ)
    (hL : HasLevelAlong v (MonoidHom.id _) t F) : F (g * Y j z) = F (g * Lo j w * Y j z) := by
  have hk : (Y j z)⁻¹ * (Lo j w)⁻¹ * Y j z ∈ PrincipalCongruenceSubgroup₉ v (n + 1) t := by
    refine conj_kl hB t (SingleRowTailMatrix j z) (Nz_mul j z z) (Lo j w)⁻¹ A δ hA hδ (Nz_bd j z A (by linarith) hz) (fun a b => ?_) (fun a b => ?_) h1 ht
    · have : (Lo j w)⁻¹.val - 1 = - LowerRowMatrix₂ j w := by show 1 - LowerRowMatrix₂ j w - 1 = - LowerRowMatrix₂ j w; simp
      rw [this, Matrix.neg_apply, norm_neg]; exact Lm_bd j w δ hδ hw a b
    · have : (Lo j w)⁻¹⁻¹.val - 1 = LowerRowMatrix₂ j w := by rw [inv_inv]; show 1 + LowerRowMatrix₂ j w - 1 = LowerRowMatrix₂ j w; simp
      rw [this]; exact Lm_bd j w δ hδ hw a b
  have := hL _ hk (g * Lo j w * Y j z)
  rw [← this]
  congr 1
  simp only [MonoidHom.id_apply]
  group

theorem lev (hB : AdeleComponentProperties k) (j : ℕ) (hj : j < n + 1) (χ : v.adicCompletion k → ℂ) (T : Finset (Fin (n + 1) → v.adicCompletion k)) (t t' : v.adicCompletion k) (A : ℝ)
    (hA : 1 ≤ A) (hT : ∀ z ∈ T, ∀ b, ‖z b‖ ≤ A) (h1 : A * ‖t'‖ * A ≤ 1) (ht : A * ‖t'‖ * A ≤ ‖t‖) (F : GL (Fin (n + 1)) (v.adicCompletion k) → ℂ)
    (hL : HasLevelAlong v (MonoidHom.id _) t F) : HasLevelAlong v (MonoidHom.id _) t' (act (mm j hj χ T) F) := by
  intro κ hκ g
  unfold act
  rw [mm_sum_mul_eq_average j hj χ T (fun y => F (g * (MonoidHom.id _) κ * y)), mm_sum_mul_eq_average j hj χ T (fun y => F (g * y))]
  refine Finset.sum_congr rfl fun z hz => ?_
  congr 1
  have hk : (Y j z)⁻¹ * κ * Y j z ∈ PrincipalCongruenceSubgroup₉ v (n + 1) t :=
    conj_kl hB t (SingleRowTailMatrix j z) (Nz_mul j z z) κ A ‖t'‖ hA (norm_nonneg _) (Nz_bd j z A (by linarith) (hT z hz)) hκ.2 (kl_inv hB t' κ hκ) h1 ht
  rw [← hL _ hk (g * Y j z)]
  congr 1
  simp only [MonoidHom.id_apply]
  group

end GeneralLinearForms.Proofs₂.SupportCuttingStep
