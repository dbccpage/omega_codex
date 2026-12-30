import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.MellinRecursion.ConjugateCharacter

open Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MellinTransformRecursion
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

variable {𝕜 : Type} [RCLike 𝕜] {l : ℕ}

theorem cc_mul (x y : 𝕜) : cc (x * y) = cc x * cc y := by
  unfold cc
  apply Complex.ext <;> simp [RCLike.mul_re, RCLike.mul_im] <;> ring

theorem complexField_eq_realField_combination {n : ℕ} (a b : Fin n) (f : GL (Fin n) 𝕜 → ℂ) (g : GL (Fin n) 𝕜) :
    elementaryLieDerivative (MonoidHom.id _) a b f g = 1 / (dd 𝕜 : ℂ) * fld (a, b, false) f g + (-I / (dd 𝕜 : ℂ) * fld (a, b, true) f g + 0) := by
  simp only [elementaryLieDerivative, fld, dd, if_true, Bool.false_eq_true, if_false]
  ring

variable [MeasurableSpace 𝕜] (μ : Measure 𝕜)

theorem unitsIntegrable_const_mul {k : 𝕜ˣ → ℂ} (h : IUc μ k) (c : ℂ) : IUc μ (fun t => c * k t) ∧ UnitsIntegral μ (fun t => c * k t) = c * UnitsIntegral μ k := by
  have := unitsIntegral_mul_add μ h (unitsIntegral_zero μ).1 c
  simpa [(unitsIntegral_zero μ).2] using this

structure Gd (l : ℕ) (ε : 𝕜) (σ₀ : ℝ) (𝒢 : Set (GL (Fin (1 + l)) 𝕜 → ℂ)) : Prop where
  sm : ∀ G ∈ 𝒢, SmoothAt (MonoidHom.id _) G
  fl : ∀ G ∈ 𝒢, ∀ p, fld p G ∈ 𝒢
  zr : (fun _ => 0) ∈ 𝒢
  ln : ∀ G ∈ 𝒢, ∀ G' ∈ 𝒢, ∀ a : ℂ, (fun g => a * G g + G' g) ∈ 𝒢
  ty : ∀ G ∈ 𝒢, ∀ y g, Uni y → G (y * g) = ek (ε * sup 0 y) * G g
  ic : ∀ G ∈ 𝒢, ∀ ξ : CharacterEntry, σ₀ < ξ.2.re → IUc μ fun t => G (a1 t) * ch ξ t

variable {μ} {ε : 𝕜} {σ₀ : ℝ} {𝒢 : Set (GL (Fin (1 + l)) 𝕜 → ℂ)} (h𝒢 : Gd μ l ε σ₀ 𝒢)

include h𝒢 in
theorem wdk_mem_of_mem {G : GL (Fin (1 + l)) 𝕜 → ℂ} (hG : G ∈ 𝒢) (w : List (WordLetter (1 + l))) : wordDerivative w G ∈ 𝒢 := by
  induction w with
  | nil => exact hG
  | cons p w ih => exact h𝒢.fl _ ih p

include h𝒢 in
theorem linearCombination_mem_stableSpace {ι : Type} (S : Finset ι) (c : ι → ℂ) (k : ι → GL (Fin (1 + l)) 𝕜 → ℂ) (h : ∀ j ∈ S, k j ∈ 𝒢) :
    (fun g => ∑ j ∈ S, c j * k j g) ∈ 𝒢 := by
  induction S using Finset.induction_on with
  | empty => simpa using h𝒢.zr
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact h𝒢.ln _ (h a (Finset.mem_insert_self a s)) _ (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) (c a)

end GeneralLinearForms.Proofs₂.MellinTransformRecursion
