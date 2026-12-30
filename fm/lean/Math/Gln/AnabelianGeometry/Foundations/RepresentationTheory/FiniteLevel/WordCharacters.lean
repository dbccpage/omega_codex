import Gln.AnabelianGeometry.Foundations.Statements.DigitWordLemma.WordCharacter

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

section
variable {W : Type} [CommRing W] {pW : W} {Sg : Type}

theorem foldl_eq_wordOperator_mul (M : Model W pW Sg) (κ : ℕ) (u : List Sg) (B : Module.End (PowerQuotientRing W pW κ) (M.A κ)) :
    u.foldl (fun B d => M.T d κ * B) B = M.ModelWordOperator κ u * B := by
  induction u generalizing B with
  | nil => simp [Model.ModelWordOperator]
  | cons d u ih =>
    simp only [List.foldl_cons, Model.ModelWordOperator]
    rw [ih, ih (M.T d κ * 1), mul_one, mul_assoc]

theorem wordOperator_append (M : Model W pW Sg) (κ : ℕ) (u v : List Sg) :
    M.ModelWordOperator κ (u ++ v) = M.ModelWordOperator κ v * M.ModelWordOperator κ u := by
  rw [Model.ModelWordOperator, List.foldl_append, foldl_eq_wordOperator_mul]
  rfl

theorem wordOperator_nil (M : Model W pW Sg) (κ : ℕ) : M.ModelWordOperator κ [] = 1 := rfl

theorem wordOperator_flatten_replicate (M : Model W pW Sg) (κ : ℕ) (w : List Sg) (N : ℕ) :
    M.ModelWordOperator κ (List.replicate N w).flatten = M.ModelWordOperator κ w ^ N := by
  induction N with
  | zero => rfl
  | succ N ih => rw [List.replicate_succ', List.flatten_append, wordOperator_append, ih, pow_succ',
      List.flatten_singleton]

theorem wordOperator_mem_lattice (M : Model W pW Sg) (hL : ∀ d κ, ∀ x ∈ M.L κ, M.T d κ x ∈ M.L κ) (κ : ℕ)
    (u : List Sg) : ∀ x ∈ M.L κ, M.ModelWordOperator κ u x ∈ M.L κ := by
  induction u using List.reverseRecOn with
  | nil => intro x hx; exact hx
  | append_singleton u d ih =>
    intro x hx
    rw [wordOperator_append]
    exact hL d κ _ (ih x hx)

def WordOperatorRestrict (M : Model W pW Sg) (hL : ∀ d κ, ∀ x ∈ M.L κ, M.T d κ x ∈ M.L κ) (κ : ℕ)
    (u : List Sg) : M.L κ →ₗ[PowerQuotientRing W pW κ] M.L κ :=
  (M.ModelWordOperator κ u).restrict (wordOperator_mem_lattice M hL κ u)

theorem wordOperatorRestrict_apply (M : Model W pW Sg) (hL : ∀ d κ, ∀ x ∈ M.L κ, M.T d κ x ∈ M.L κ)
    (κ : ℕ) (u : List Sg) (x : M.L κ) : (WordOperatorRestrict M hL κ u x : M.A κ) = M.ModelWordOperator κ u x := rfl

end

theorem chw_append_eq_mul {W Sg G : Type} [CommRing W] (ch : G → Sg → Wˣ) (g : G) (u v : List Sg) :
    wordCharacterProduct ch g (u ++ v) = wordCharacterProduct ch g u * wordCharacterProduct ch g v := by
  simp [wordCharacterProduct, List.map_append, List.prod_append]

theorem chw_flatten_replicate {W Sg G : Type} [CommRing W] (ch : G → Sg → Wˣ) (g : G) (w : List Sg) (N : ℕ) :
    wordCharacterProduct ch g (List.replicate N w).flatten = wordCharacterProduct ch g w ^ N := by
  induction N with
  | zero => simp [wordCharacterProduct]
  | succ N ih => rw [List.replicate_succ', List.flatten_append, chw_append_eq_mul, ih, pow_succ,
      List.flatten_singleton]

theorem chw_pow_eq_one {W Sg G : Type} [CommRing W] (ch : G → Sg → Wˣ) (g : G) (w : List Sg) (q : ℕ)
    (hq : ∀ d, ch g d ^ q = 1) : wordCharacterProduct ch g w ^ q = 1 := by
  induction w with
  | nil => simp [wordCharacterProduct]
  | cons d w ih =>
    have : wordCharacterProduct ch g (d :: w) = ch g d * wordCharacterProduct ch g w := by simp [wordCharacterProduct]
    rw [this, mul_pow, hq d, ih, one_mul]

end Hzk
end G
end PadicSections
