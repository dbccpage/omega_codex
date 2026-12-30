import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftTrace.Statements

noncomputable section

namespace PadicSections
namespace G
namespace GeoOfTrWp

open TruncatedWittModel

theorem foldl_mul {M : Type} [Monoid M] {S : Type} (T : S → M) (l : List S) (B : M) :
    l.foldl (fun B d => T d * B) B = l.foldl (fun B d => T d * B) 1 * B := by
  induction l generalizing B with
  | nil => simp
  | cons a l ih => simp only [List.foldl_cons, mul_one]; rw [ih (T a * B), ih (T a), mul_assoc]

theorem tw_append {W : Type} [CommRing W] {p : W} {Sg : Type} (X : Model W p Sg) (κ : ℕ)
    (u v : List Sg) : X.ModelWordOperator κ (u ++ v) = X.ModelWordOperator κ v * X.ModelWordOperator κ u := by
  unfold Model.ModelWordOperator
  rw [List.foldl_append, foldl_mul]

theorem wordPow_holds : PadicSections.G.GeoOfTrS.WordPow := by
  intro W _ p Sg X κ u m
  induction m with
  | zero => simp [Model.ModelWordOperator]
  | succ m ih => rw [List.replicate_succ', List.flatten_append, List.flatten_singleton, tw_append, ← ih, pow_succ']

end GeoOfTrWp
end G
end PadicSections
