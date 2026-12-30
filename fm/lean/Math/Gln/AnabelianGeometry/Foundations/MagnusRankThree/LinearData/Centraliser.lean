import Gln.AnabelianGeometry.Foundations.MagnusRankThree.LinearData.SymbolSubgroup
import Gln.ForMathlib.Compatibility.MemLp

namespace PadicSections
namespace MagnusRankThree

open PadicSections.MagnusFiltration

def LinearLetterCoeff {E R : Type} [DecidableEq E] [CommRing R] (x : Fin 3 → E) (u : Fin 3 → R) (c : E) : R :=
  ∑ k, if x k = c then u k else 0

theorem mapDomain_cons_apply₂ {E R : Type} [DecidableEq E] [AddCommMonoid R] (f : List E →₀ R) (a c : E)
    (s : List E) : f.mapDomain (fun l => a :: l) (c :: s) = if c = a then f s else 0 := by
  split_ifs with h
  · subst h; exact Finsupp.mapDomain_apply_of_injective (fun l l' e => (List.cons.inj e).2) f s
  · apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨l, hl⟩
    exact h (List.cons.inj hl).1.symm

theorem mapDomain_concat_apply {E R : Type} [DecidableEq E] [AddCommMonoid R] (f : List E →₀ R) (a b : E)
    (t : List E) : f.mapDomain (fun l => l ++ [a]) (t ++ [b]) = if b = a then f t else 0 := by
  split_ifs with h
  · subst h; exact Finsupp.mapDomain_apply_of_injective (fun l l' e => (List.append_inj' e rfl).1) f t
  · apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨l, hl⟩
    exact h (List.cons.inj (List.append_inj' hl rfl).2).1.symm

theorem wordBracket_apply_cons {E R : Type} [DecidableEq E] [CommRing R] (x : Fin 3 → E) (u : Fin 3 → R)
    (f : List E →₀ R) (c b : E) (s t : List E) (h : c :: s = t ++ [b]) :
    wordBracket x u f (c :: s) = LinearLetterCoeff x u c * f s - f t * LinearLetterCoeff x u b := by
  unfold wordBracket LinearLetterCoeff
  rw [Finsupp.finsetSum_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finsupp.smul_apply, Finsupp.sub_apply, mapDomain_cons_apply₂, h, mapDomain_concat_apply, smul_eq_mul]
  simp only [@eq_comm _ (x k)]
  split_ifs <;> ring

theorem linearLetterCoeff_pow_mul_apply_append {E K : Type} [DecidableEq E] [Field K] (x : Fin 3 → E) (u : Fin 3 → K)
    (h : List E →₀ K) (hz : wordBracket x u h = 0) (a0 : E) :
    ∀ (m r : List E), LinearLetterCoeff x u a0 ^ m.length * h (m ++ r) =
      (m.map (LinearLetterCoeff x u)).prod * h (r ++ List.replicate m.length a0) := by
  intro m
  induction m with
  | nil => intro r; simp
  | cons c m ih =>
    intro r
    have e := wordBracket_apply_cons x u h c a0 (m ++ r ++ [a0]) (c :: (m ++ r)) (by simp)
    rw [hz, Finsupp.zero_apply, List.append_assoc] at e
    have ih' := ih (r ++ [a0])
    have hr : r ++ [a0] ++ List.replicate m.length a0 = r ++ List.replicate (m.length + 1) a0 := by
      simp [List.replicate_succ]
    rw [hr] at ih'
    rw [List.length_cons, List.map_cons, List.prod_cons, pow_succ, List.cons_append]
    linear_combination (LinearLetterCoeff x u a0 ^ m.length) * e + (LinearLetterCoeff x u c) * ih'

end MagnusRankThree
end PadicSections
