import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliEigenvalues.TestFunctions

open Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology Nat ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.RealCapelliEigenvalues
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.Proofs₂.HaarGroupIntegrability GeneralLinearForms.Proofs₂.L_j35 GeneralLinearForms.Proofs₂.GammaFactorGrowth GeneralLinearForms.Proofs₂.MatrixDerivatives

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

section loc
variable {H : Type} [Group H] (j : GL (Fin n) 𝕜 →* H)

theorem lie_loc (X : Matrix (Fin n) (Fin n) 𝕜) (w : H → ℂ) (g : H) (x : GL (Fin n) 𝕜) :
    lie j X w (g * j x) = lie (MonoidHom.id _) X (fun y => w (g * j y)) x := by
  unfold lie
  simp only [MonoidHom.id_apply, map_mul, mul_assoc]

theorem dE_mul_eq_dE_id (a b : Fin n) (w : H → ℂ) (g : H) (x : GL (Fin n) 𝕜) :
    elementaryLieDerivative j a b w (g * j x) = elementaryLieDerivative (MonoidHom.id _) a b (fun y => w (g * j y)) x := by
  unfold elementaryLieDerivative
  rw [lie_loc, lie_loc]

theorem fold_loc (a : Fin n → Fin n) (c : Fin n → ℂ) (w : H → ℂ) (g : H) (l : List (Fin n)) :
    (fun y => l.foldr (fun b f x => elementaryLieDerivative j (a b) b f x + c b * f x) w (g * j y)) =
      l.foldr (fun b f x => elementaryLieDerivative (MonoidHom.id _) (a b) b f x + c b * f x) (fun y => w (g * j y)) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    funext y
    simp only [List.foldr_cons]
    rw [dE_mul_eq_dE_id, ih]
    rw [← ih]

theorem cap_loc (u : ℂ) (w : H → ℂ) (g : H) (x : GL (Fin n) 𝕜) :
    capelli j u w (g * j x) = capelli (MonoidHom.id _) u (fun y => w (g * j y)) x := by
  unfold capelli
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  have h := congrFun (fold_loc j (fun b => σ b) (fun b => if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) else 0) w g (List.finRange n)) x
  simp only [ite_mul, zero_mul] at h
  exact h

end loc

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

def Tr (μ : Measure 𝕜) (D : (GL (Fin n) 𝕜 → ℂ) → GL (Fin n) 𝕜 → ℂ) (κ κ' : Mx n 𝕜 → ℂ) : Prop :=
  ∀ F, Sm F → GeneralLinearIntegral μ (fun x => κ x.val * D F x) = GeneralLinearIntegral μ fun x => κ' x.val * F x

structure InvariantOperatorWithTranspose (μ : Measure 𝕜) (D : (GL (Fin n) 𝕜 → ℂ) → GL (Fin n) 𝕜 → ℂ) : Prop where
  sm : ∀ F, Sm F → Sm (D F)
  lt : ∀ F y x, D (fun z => F (y * z)) x = D F (y * x)
  rt : ∀ F, Sm F → ∀ y x, D (fun z => F (z * y)) x = D F (x * y)
  tr : ∀ κ, IsSmoothCompactSupportKernel κ → ∃ κ', IsSmoothCompactSupportKernel κ' ∧ Tr μ D κ κ'

theorem key (μ : Measure 𝕜) [μ.IsAddHaarMeasure] {D : (GL (Fin n) 𝕜 → ℂ) → GL (Fin n) 𝕜 → ℂ} (hD : InvariantOperatorWithTranspose μ D)
    {κ₁ κ₁' κ₂ κ₂' : Mx n 𝕜 → ℂ} (h₁ : IsSmoothCompactSupportKernel κ₁) (h₁' : IsSmoothCompactSupportKernel κ₁') (h₂ : IsSmoothCompactSupportKernel κ₂) (t₁ : Tr μ D κ₁ κ₁') (t₂ : Tr μ D κ₂ κ₂')
    (W : GL (Fin n) 𝕜 → ℂ) (hW : Sm W) :
    GeneralLinearIntegral μ (fun x => κ₁ x.val * GeneralLinearIntegral μ fun y => κ₂' y.val * W (x * y)) = GeneralLinearIntegral μ fun x => κ₁' x.val * GeneralLinearIntegral μ fun y => κ₂ y.val * W (x * y) := by
  have e1 : ∀ x, GeneralLinearIntegral μ (fun y => κ₂' y.val * W (x * y)) = GeneralLinearIntegral μ fun y => κ₂ y.val * D W (x * y) := fun x => by
    rw [← t₂ _ (smoothGL_mul_left hW x)]; simp only [hD.lt]
  have e2 : ∀ y, GeneralLinearIntegral μ (fun x => κ₁' x.val * W (x * y)) = GeneralLinearIntegral μ fun x => κ₁ x.val * D W (x * y) := fun y => by
    rw [← t₁ _ (smoothGL_mul_right hW y)]; simp only [hD.rt W hW]
  have c1 : Continuous fun p : GL (Fin n) 𝕜 × GL (Fin n) 𝕜 => D W (p.1 * p.2) := (continuous_of_smoothGL (hD.sm W hW)).comp continuous_mul
  have c2 : Continuous fun p : GL (Fin n) 𝕜 × GL (Fin n) 𝕜 => W (p.1 * p.2) := (continuous_of_smoothGL hW).comp continuous_mul
  simp only [e1]
  rw [fubini_two_kernels μ κ₁ κ₂ h₁.1 h₂.1 _ c1, fubini_two_kernels μ κ₁' κ₂ h₁'.1 h₂.1 _ c2]
  simp only [e2]

theorem lo_cap (hK : CapelliCommutesWithRightTranslation) (hW : CapelliOperatorTranspose) (hP : CapelliOperatorPolynomial) (μ : Measure 𝕜) [hμ : μ.IsAddHaarMeasure] (u : ℂ) :
    InvariantOperatorWithTranspose (n := n) μ (capelli (MonoidHom.id _) u) where
  sm F hF := (hP 𝕜 n F hF).1 u
  lt F y x := (cap_loc (MonoidHom.id _) u F y x).symm
  rt F hF y x := hK 𝕜 n F u x y hF
  tr κ hκ := by
    obtain ⟨κ', h1, h2, h3⟩ := hW 𝕜 μ n κ u hμ hκ.1 hκ.2
    exact ⟨κ', ⟨h1, h2⟩, h3⟩

theorem invariantOperatorWithTranspose_conjCapelli (hK : CapelliCommutesWithRightTranslation) (hW : CapelliOperatorTranspose) (hP : CapelliOperatorPolynomial) (μ : Measure 𝕜) [hμ : μ.IsAddHaarMeasure] (u : ℂ) :
    InvariantOperatorWithTranspose (n := n) μ (fun F x => conj (capelli (MonoidHom.id _) u (fun z => conj (F z)) x)) where
  sm F hF := smoothGL_conj ((hP 𝕜 n _ (smoothGL_conj hF)).1 u)
  lt F y x := by
    exact congrArg conj (cap_loc (MonoidHom.id _) u (fun z => conj (F z)) y x).symm
  rt F hF y x := by
    simp only
    rw [← hK 𝕜 n _ u x y (smoothGL_conj hF)]
  tr κ hκ := by
    obtain ⟨κ', h1, h2, h3⟩ := hW 𝕜 μ n _ u hμ (testFunction_conj hκ).1 (testFunction_conj hκ).2
    refine ⟨_, testFunction_conj ⟨h1, h2⟩, fun F hF => ?_⟩
    have e := congrArg conj (h3 _ (smoothGL_conj hF))
    rw [← groupIntegral_conj, ← groupIntegral_conj] at e
    simpa only [map_mul, conj_conj] using e

end GeneralLinearForms.Proofs₂.RealCapelliEigenvalues
