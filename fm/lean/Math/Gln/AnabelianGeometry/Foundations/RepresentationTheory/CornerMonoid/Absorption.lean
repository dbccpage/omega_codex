import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CornerMonoid.CompatibilityStatements

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open TruncatedWittModel

private theorem model_foldl_mul_eq_foldl_one_mul {W : Type} [CommRing W] {p : W} {Sg : Type}
    (M : Model W p Sg) (κ : ℕ) (v : List Sg) (B : Module.End (PowerQuotientRing W p κ) (M.A κ)) :
    v.foldl (fun B d => M.T d κ * B) B = v.foldl (fun B d => M.T d κ * B) 1 * B := by
  induction v generalizing B with
  | nil => simp
  | cons d v ih =>
    simp only [List.foldl_cons, mul_one]
    rw [ih (M.T d κ * B), ih (M.T d κ), mul_assoc]

private theorem model_wordOperator_append {W : Type} [CommRing W] {p : W} {Sg : Type}
    (M : Model W p Sg) (κ : ℕ) (u v : List Sg) :
    M.ModelWordOperator κ (u ++ v) = M.ModelWordOperator κ v * M.ModelWordOperator κ u := by
  unfold Model.ModelWordOperator
  rw [List.foldl_append, model_foldl_mul_eq_foldl_one_mul]

private def WordIterate {Sg : Type} (w : List Sg) : ℕ → List Sg
  | 0 => []
  | n + 1 => WordIterate w n ++ w

private theorem wordIterate_len {Sg : Type} (w : List Sg) (hw : w ≠ []) (n : ℕ) :
    n ≤ (WordIterate w n).length := by
  induction n with
  | zero => simp [WordIterate]
  | succ n ih =>
    have : 1 ≤ w.length := List.length_pos_iff.mpr hw
    simp only [WordIterate, List.length_append]
    omega

private theorem wordIterate_Tw {W : Type} [CommRing W] {p : W} {Sg : Type}
    (M : Model W p Sg) (κ : ℕ) (w : List Sg) (n : ℕ) :
    M.ModelWordOperator κ (WordIterate w n) = M.ModelWordOperator κ w ^ n := by
  induction n with
  | zero => simp [WordIterate, Model.ModelWordOperator]
  | succ n ih => rw [WordIterate, model_wordOperator_append, ih, pow_succ']

theorem idempotentAbsorption_holds : IdempotentAbsorption := by
  intro W _ p Sg M hM κ w hw e he a z ha
  obtain ⟨N, hN⟩ := hM.2.2.1 κ z
  have hL : M.ModelWordOperator κ (WordIterate w N) z ∈ M.L κ := hN _ (wordIterate_len w hw N)
  rw [wordIterate_Tw] at hL
  refine ⟨⟨_, hL⟩, ?_⟩
  rw [he, ha (N + 1) (by omega), pow_succ']
  rfl

end Hzk
end G
end PadicSections
