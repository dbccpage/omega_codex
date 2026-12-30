import Gln.ArtinConjecture.GaloisFields.LFunctions.SpectralDensity.PairFactorContinuation
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter Set NumberField
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a12_s4
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

theorem unif_bound {m : ℕ} {X : Type} (S : Set X) (nr : X → ℝ) (hnr : ∀ x, 0 ≤ nr x) (f : Fin m → X → ℝ)
    (h : ∀ a, ∃ A A' : ℝ, ∀ x ∈ S, f a x ≤ A * (1 + nr x) ^ A') :
    ∃ C N : ℝ, 0 ≤ N ∧ ∀ a, ∀ x ∈ S, f a x ≤ C * (1 + nr x) ^ N := by
  choose A A' hA using h
  refine ⟨∑ a, |A a|, ∑ a, |A' a|, Finset.sum_nonneg fun a _ => abs_nonneg _, fun a x hx => ?_⟩
  have h1 : 1 ≤ 1 + nr x := by linarith [hnr x]
  have e1 : A' a ≤ ∑ b, |A' b| := le_trans (le_abs_self _)
    (Finset.single_le_sum (f := fun b => |A' b|) (fun b _ => abs_nonneg _) (Finset.mem_univ a))
  have e2 : |A a| ≤ ∑ b, |A b| :=
    Finset.single_le_sum (f := fun b => |A b|) (fun b _ => abs_nonneg _) (Finset.mem_univ a)
  have p1 : (1 + nr x) ^ A' a ≤ (1 + nr x) ^ (∑ b, |A' b|) := Real.rpow_le_rpow_of_exponent_le h1 e1
  have p0 : 0 ≤ (1 + nr x) ^ A' a := by positivity
  calc f a x ≤ A a * (1 + nr x) ^ A' a := hA a x hx
    _ ≤ |A a| * (1 + nr x) ^ A' a := mul_le_mul_of_nonneg_right (le_abs_self _) p0
    _ ≤ (∑ b, |A b|) * (1 + nr x) ^ (∑ b, |A' b|) := mul_le_mul e2 p1 p0 (by positivity)

theorem cond_bound (K₁ X Q c y E : ℝ) (hX : 1 ≤ X) (hXQ : X ≤ Q) (hy : 0 ≤ y) (hc1 : 1 ≤ c) (hc2 : c ≤ 2) :
    K₁ * (X * (c + y)) ^ E ≤ |K₁| * (2 * Q) ^ |E| * (1 + y) ^ |E| := by
  have hb : 1 ≤ X * (c + y) := by nlinarith
  have hb2 : X * (c + y) ≤ 2 * Q * (1 + y) := by nlinarith
  have p1 : (X * (c + y)) ^ E ≤ (X * (c + y)) ^ |E| := Real.rpow_le_rpow_of_exponent_le hb (le_abs_self _)
  have p2 : (X * (c + y)) ^ |E| ≤ (2 * Q * (1 + y)) ^ |E| := Real.rpow_le_rpow (by linarith) hb2 (abs_nonneg _)
  rw [Real.mul_rpow (show (0:ℝ) ≤ 2 * Q by linarith) (show (0:ℝ) ≤ 1 + y by linarith)] at p2
  have p0 : 0 ≤ (X * (c + y)) ^ E := by positivity
  calc K₁ * (X * (c + y)) ^ E ≤ |K₁| * (X * (c + y)) ^ E := mul_le_mul_of_nonneg_right (le_abs_self _) p0
    _ ≤ |K₁| * ((2 * Q) ^ |E| * (1 + y) ^ |E|) := mul_le_mul_of_nonneg_left (le_trans p1 p2) (abs_nonneg _)
    _ = _ := by ring

theorem th_pos (R : ℕ) : 0 < th R := by unfold th; positivity
theorem th_le_one (R : ℕ) : th R ≤ 1 := by
  unfold th; rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (R : ℝ)]

theorem norm_off_le {B : Places} (S : Finset B.V) (a : B.P → ℂ) (p : B.P) : ‖off S a p‖ ≤ ‖a p‖ := by
  unfold off; split <;> simp

end ArtinGaloisProofs.a12_s4
