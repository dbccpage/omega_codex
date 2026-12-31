import Gln.AnabelianGeometry.Foundations.MagnusExpansion.RankThreeNormalFormStatements

namespace PadicSections
namespace MagnusRankThree

open MagnusFiltration

theorem wordCombToFreeAlgebra_eq_linearCombination {X : Type} (s : IntWordComb X) :
    wordCombToFreeAlgebra s = Finsupp.linearCombination ℤ (fun l => (freeAlgebraWord l : FreeAlgebra ℤ X)) s := by
  rw [Finsupp.linearCombination_apply]; rfl

theorem wordCombToFreeAlgebra_add {X : Type} (s s' : IntWordComb X) : wordCombToFreeAlgebra (s + s') = wordCombToFreeAlgebra s + wordCombToFreeAlgebra s' := by
  simp only [wordCombToFreeAlgebra_eq_linearCombination, map_add]

theorem wordCombToFreeAlgebra_sub {X : Type} (s s' : IntWordComb X) : wordCombToFreeAlgebra (s - s') = wordCombToFreeAlgebra s - wordCombToFreeAlgebra s' := by
  simp only [wordCombToFreeAlgebra_eq_linearCombination, map_sub]

theorem wordCombToFreeAlgebra_smul {X : Type} (c : ℤ) (s : IntWordComb X) : wordCombToFreeAlgebra (c • s) = c • wordCombToFreeAlgebra s := by
  simp only [wordCombToFreeAlgebra_eq_linearCombination, map_zsmul]

theorem wordCombToFreeAlgebra_single {X : Type} (l : List X) (c : ℤ) :
    wordCombToFreeAlgebra (Finsupp.single l c) = c • (freeAlgebraWord l : FreeAlgebra ℤ X) := by
  simp only [wordCombToFreeAlgebra_eq_linearCombination, Finsupp.linearCombination_single]

theorem freeAlgebraWord_append {X : Type} (l l' : List X) :
    (freeAlgebraWord (l ++ l') : FreeAlgebra ℤ X) = freeAlgebraWord l * freeAlgebraWord l' := by
  simp [freeAlgebraWord, List.map_append, List.prod_append]

theorem freeAlgebraWord_cons {X : Type} (a : X) (l : List X) :
    (freeAlgebraWord (a :: l) : FreeAlgebra ℤ X) = FreeAlgebra.ι ℤ a * freeAlgebraWord l := by
  simp [freeAlgebraWord]

def letterInversions {g : ℕ} (hg : 1 ≤ g) : List (SL g) → ℕ
  | [] => 0
  | a :: e => (if a = (⟨0, hg⟩, false) then e.countP (fun b => decide (b = (⟨0, hg⟩, true)))
      else 0) + letterInversions hg e

theorem letterInversions_append_lt_append {g : ℕ} (hg : 1 ≤ g) (l1 l2 : List (SL g))
    (h1 : ∀ v, letterInversions hg (l1 ++ v) < letterInversions hg (l2 ++ v))
    (h2 : l1.countP (fun b => decide (b = (⟨0, hg⟩, true))) ≤
      l2.countP (fun b => decide (b = (⟨0, hg⟩, true)))) (u v : List (SL g)) :
    letterInversions hg (u ++ l1 ++ v) < letterInversions hg (u ++ l2 ++ v) := by
  induction u with
  | nil => simpa using h1 v
  | cons c u ih =>
    simp only [List.cons_append, letterInversions]
    split_ifs
    · simp only [List.countP_append] at *
      omega
    · omega

theorem letterInversions_swap_lt {g : ℕ} (hg : 1 ≤ g) (u v : List (SL g)) :
    letterInversions hg (u ++ (⟨0, hg⟩, true) :: (⟨0, hg⟩, false) :: v) <
      letterInversions hg (u ++ (⟨0, hg⟩, false) :: (⟨0, hg⟩, true) :: v) := by
  have := letterInversions_append_lt_append hg [(⟨0, hg⟩, true), (⟨0, hg⟩, false)] [(⟨0, hg⟩, false), (⟨0, hg⟩, true)]
    (fun v => by simp [letterInversions]) (by simp) u v
  simpa using this

theorem letterInversions_pair_lt {g : ℕ} (hg : 1 ≤ g) (a b : SL g) (ha : a.1 ≠ ⟨0, hg⟩) (hb : b.1 ≠ ⟨0, hg⟩)
    (u v : List (SL g)) :
    letterInversions hg (u ++ a :: b :: v) <
      letterInversions hg (u ++ (⟨0, hg⟩, false) :: (⟨0, hg⟩, true) :: v) := by
  have haf : a ≠ (⟨0, hg⟩, false) := fun h => ha (by rw [h])
  have hat : a ≠ (⟨0, hg⟩, true) := fun h => ha (by rw [h])
  have hbf : b ≠ (⟨0, hg⟩, false) := fun h => hb (by rw [h])
  have hbt : b ≠ (⟨0, hg⟩, true) := fun h => hb (by rw [h])
  have := letterInversions_append_lt_append hg [a, b] [(⟨0, hg⟩, false), (⟨0, hg⟩, true)]
    (fun v => by simp [letterInversions, haf, hbf]) (by simp [hat, hbt]) u v
  simpa using this

theorem exists_append_of_not_normal {g : ℕ} (hg : 1 ≤ g) : ∀ e : List (SL g), ¬ SNormal hg e →
    ∃ u v, e = u ++ (⟨0, hg⟩, false) :: (⟨0, hg⟩, true) :: v
  | [] => fun h => absurd trivial h
  | [_] => fun h => absurd trivial h
  | a :: b :: e => fun h => by
    by_cases hab : a = (⟨0, hg⟩, false) ∧ b = (⟨0, hg⟩, true)
    · exact ⟨[], e, by simp [hab.1, hab.2]⟩
    · have h' : ¬ SNormal hg (b :: e) := fun h' => h ⟨hab, h'⟩
      obtain ⟨u, v, huv⟩ := exists_append_of_not_normal hg (b :: e) h'
      exact ⟨a :: u, v, by simp [huv]⟩

end MagnusRankThree
end PadicSections
