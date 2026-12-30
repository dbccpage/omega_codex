import Gln.AnabelianGeometry.Foundations.MagnusRankThree.LinearData.BracketVanishing
import Gln.AnabelianGeometry.Foundations.MagnusRankThree.LinearData.SymbolSubgroup

namespace PadicSections
namespace MagnusRankThree

open PadicSections.MagnusFiltration

theorem wordBracket_add_left {E R : Type} [Ring R] (x : Fin 3 → E) (u v : Fin 3 → R)
    (f : List E →₀ R) : wordBracket x (u + v) f = wordBracket x u f + wordBracket x v f := by
  unfold wordBracket
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem fin_three_eq_sum_smul_single {R : Type} [Semiring R] (u : Fin 3 → R) :
    u = u 0 • Pi.single 0 1 + u 1 • Pi.single 1 1 + u 2 • Pi.single 2 1 := by
  funext i
  fin_cases i <;> simp

theorem wordCombModP_apply_eq_zero_of_length_ne {E : Type} (p : ℕ) (f : IntWordComb E) (n : ℕ) (hf : M3Homog n f) (l : List E)
    (hl : l.length ≠ n) : wordCombModP p f l = 0 := by
  unfold wordCombModP
  rw [Finsupp.mapRange_apply]
  have : f l = 0 := by
    by_contra h
    exact hl (hf l (Finsupp.mem_support_iff.2 h))
  rw [this]
  simp

theorem wordCombModP_apply_replicate {g : ℕ} (hg : 1 ≤ g) (p : ℕ) (f : IntWordComb (SL g)) (hf : f ∈ rankThreeSymbolSubgroup g hg)
    (n : ℕ) (hn : 2 ≤ n) (hh : M3Homog n f) (a : SL g) (k : ℕ) :
    wordCombModP p f (List.replicate k a) = 0 := by
  by_cases hk : k = n
  · subst hk
    have h3 := ((mem_rankThreeSymbolSubgroup_iff hg f).1 hf).2 k hn
    have e := congrArg (fun F : Multiset (SL g) →₀ ℤ => F (List.replicate k a : Multiset (SL g))) h3
    simp only [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.coe_zero, Pi.zero_apply] at e
    rw [Finsupp.sum, Finset.sum_eq_single (List.replicate k a)] at e
    · rw [Finsupp.single_apply, if_pos rfl, Finsupp.filter_apply, if_pos (by simp)] at e
      unfold wordCombModP
      rw [Finsupp.mapRange_apply, e]
      simp
    · intro b _ hb
      rw [Finsupp.single_apply, if_neg]
      intro hbe
      exact hb (List.perm_replicate.1 (Multiset.coe_eq_coe.1 hbe))
    · intro hnot
      rw [Finsupp.notMem_support_iff.1 hnot]
      simp
  · exact wordCombModP_apply_eq_zero_of_length_ne p f n hh _ (by simp [hk])

section
variable {E R : Type} [DecidableEq E] [Ring R]

theorem letter_commutator_apply_pair (y : E) (c : List E →₀ R) (a b : E) :
    (c.mapDomain (fun l => y :: l) - c.mapDomain (fun l => l ++ [y])) [a, b] =
      (if a = y then c [b] else 0) - (if b = y then c [a] else 0) := by
  rw [Finsupp.sub_apply, mapDomain_cons_apply_cons]
  congr 1
  exact mapDomain_concat_apply_concat y c b [a]

theorem eq_single_add_single_of_length_one (x y : E) (hxy : x ≠ y) (c : List E →₀ R)
    (hom : ∀ l : List E, l.length ≠ 1 → c l = 0)
    (hA : ∀ m : List E, (∃ a ∈ m, a ≠ x ∧ a ≠ y) → c m = 0) :
    c = Finsupp.single [x] (c [x]) + Finsupp.single [y] (c [y]) := by
  ext l
  rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
  match l with
  | [] => rw [hom [] (by simp)]; simp
  | [e] =>
    by_cases hex : e = x
    · subst hex; simp [hxy, Ne.symm hxy]
    · by_cases hey : e = y
      · subst hey; simp [hxy, Ne.symm hxy]
      · rw [hA [e] ⟨e, by simp, hex, hey⟩]
        simp [Ne.symm hex, Ne.symm hey]
  | a :: b :: t => rw [hom _ (by simp)]; simp

omit [DecidableEq E] in
theorem letter_commutator_of_length_one (x y : E) (α β : R) :
    (Finsupp.single [x] α + Finsupp.single [y] β).mapDomain (fun l => y :: l) -
      (Finsupp.single [x] α + Finsupp.single [y] β).mapDomain (fun l => l ++ [y]) =
    α • (Finsupp.mapDomain (fun l => y :: l) (Finsupp.single [x] (1 : R)) -
      Finsupp.mapDomain (fun l => l ++ [y]) (Finsupp.single [x] (1 : R))) := by
  simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single, smul_sub, Finsupp.smul_single,
    smul_eq_mul, mul_one]
  simp only [List.cons_append, List.nil_append]
  abel

end

end MagnusRankThree
end PadicSections
