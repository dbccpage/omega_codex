import Gln.AnabelianGeometry.Foundations.Algebra.RankTwoStablePart.LetterOnIdeal

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial HE KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

def PolyWordOperator (X : Src K) (om : TeichmullerMapData X.k p) (κ : ℕ) (u : List (SiV X)) :
    Module.End (BaseWittLevelRing X om κ) (BaseWittLevelRing X om κ)[X] :=
  u.foldl (fun B d => TVk X om κ d * B) 1

theorem polyWordOperator_eq (X : Src K) (om : TeichmullerMapData X.k p) (κ : ℕ) (u : List (SiV X)) :
    (TargetPolynomialModel X om).ModelWordOperator κ u = PolyWordOperator X om κ u := rfl

theorem foldl_mul_eq_foldl_one_mul (X : Src K) (om : TeichmullerMapData X.k p) (κ : ℕ) (l : List (SiV X)) :
    ∀ B : Module.End (BaseWittLevelRing X om κ) (BaseWittLevelRing X om κ)[X],
      l.foldl (fun B d => TVk X om κ d * B) B = l.foldl (fun B d => TVk X om κ d * B) 1 * B := by
  induction l with
  | nil => intro B; simp
  | cons d l ih =>
    intro B
    simp only [List.foldl_cons]
    rw [ih, ih (TVk X om κ d * 1), mul_one, mul_assoc]

theorem polyWordOperator_append (X : Src K) (om : TeichmullerMapData X.k p) (κ : ℕ) (u v : List (SiV X)) :
    PolyWordOperator X om κ (u ++ v) = PolyWordOperator X om κ v * PolyWordOperator X om κ u := by
  unfold PolyWordOperator
  rw [List.foldl_append, foldl_mul_eq_foldl_one_mul]

theorem polyWordOperator_single (X : Src K) (om : TeichmullerMapData X.k p) (κ : ℕ) (d : SiV X) :
    PolyWordOperator X om κ [d] = TVk X om κ d := by
  simp [PolyWordOperator]

theorem polyWordOperator_rep (X : Src K) (om : TeichmullerMapData X.k p) (κ : ℕ) (d : SiV X) (n : ℕ) :
    PolyWordOperator X om κ (List.replicate n d) = TVk X om κ d ^ n := by
  induction n with
  | zero => simp [PolyWordOperator]
  | succ n ih =>
    rw [List.replicate_succ', polyWordOperator_append, ih, polyWordOperator_single, pow_succ']

theorem polyWordOperator_L (X : Src K) (om : TeichmullerMapData X.k p) (hA : (TargetPolynomialModel X om).IsNonemptyWordModel) (κ : ℕ) (u : List (SiV X)) :
    ∀ x ∈ (TargetPolynomialModel X om).L κ, PolyWordOperator X om κ u x ∈ (TargetPolynomialModel X om).L κ :=
  word_apply_mem_level (TargetPolynomialModel X om) hA.2.1 κ u

theorem polyWordOperator_c (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) (κ : ℕ) (u : List (SiV X))
    (hu : ∀ d ∈ u, (d 2).val = qq X - 1) (Q : (BaseWittLevelRing X om κ)[X]) :
    ∃ Q', PolyWordOperator X om κ u ((Polynomial.X - C (cK X om κ)) ^ (qq X ^ (κ - 1)) * Q) =
      (Polynomial.X - C (cK X om κ)) ^ (qq X ^ (κ - 1)) * Q' := by
  induction u using List.reverseRecOn generalizing Q with
  | nil => exact ⟨Q, rfl⟩
  | append_singleton u d ih =>
    obtain ⟨Q', hQ'⟩ := ih (fun d' hd' => hu d' (List.mem_append_left _ hd')) Q
    rw [polyWordOperator_append, polyWordOperator_single, Module.End.mul_apply, hQ',
      letterOperator_X_sub_C_pow_mul X hX om d (hu d (by simp)) κ Q']
    exact ⟨_, rfl⟩

theorem polyWordOperator_one (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) (κ : ℕ) (u : List (SiV X))
    (hu : ∀ d ∈ u, (d 1).val = qq X - 1) (Q : (BaseWittLevelRing X om κ)[X]) :
    ∃ Q', PolyWordOperator X om κ u ((Polynomial.X - C 1) ^ (qq X ^ (κ - 1)) * Q) =
      (Polynomial.X - C 1) ^ (qq X ^ (κ - 1)) * Q' := by
  induction u using List.reverseRecOn generalizing Q with
  | nil => exact ⟨Q, rfl⟩
  | append_singleton u d ih =>
    obtain ⟨Q', hQ'⟩ := ih (fun d' hd' => hu d' (List.mem_append_left _ hd')) Q
    rw [polyWordOperator_append, polyWordOperator_single, Module.End.mul_apply, hQ',
      letterOperator_X_sub_one_pow_mul X hX om d (hu d (by simp)) κ Q']
    exact ⟨_, rfl⟩

end Hzk
end G
end PadicSections
