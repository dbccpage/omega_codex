import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.FrobeniusRankSpecialisation.GenericFunctionRank
import Gln.AnabelianGeometry.Foundations.Curves.PoleNumbers.PoleOrderDivisors

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

section
variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

theorem poleEx_zero_one (hF : IsFunField k F) (c : HPlace k F) : PoleEx c 0 (1 : F) := by
  refine ⟨?_, fun h => one_ne_zero (PoleOrderDivisor.riemannRochSpace_neg_one hF c (by simpa using h))⟩
  have := PoleOrderDivisor.one_mem_zero hF (k := k) (F := F)
  simpa using this

theorem exactPole_sub_const (hF : IsFunField k F) {c : HPlace k F} {d : ℕ} (hd : 1 ≤ d) {f : F}
    (hf : PoleEx c d f) (w : k) : PoleEx c d (f - algebraMap k F w) := by
  rw [sub_eq_add_neg]
  refine PoleOrderAtPlace.poleEx_add hf ?_
  have h1 : (1 : F) ∈ LSp (PoleOrderAtPlace.PlaceMultipleDivisor₄ c 0) := by
    have := PoleOrderDivisor.one_mem_zero hF (k := k) (F := F); simpa using this
  have h2 := PoleOrderAtPlace.mono c (show (0 : ℤ) ≤ (d : ℤ) - 1 by omega) h1
  have h3 := Submodule.smul_mem _ (-w) h2
  rwa [Algebra.smul_def, mul_one, map_neg] at h3

theorem exactPole_multiset_prod (hF : IsFunField k F) {c : HPlace k F} {d : ℕ} (s : Multiset F)
    (hs : ∀ x ∈ s, PoleEx c d x) : PoleEx c (Multiset.card s * d) s.prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using poleEx_zero_one hF c
  | cons a s ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, add_mul, one_mul, add_comm]
    exact PoleOrderDivisor.poleEx_mul hF (hs a (Multiset.mem_cons_self a s))
      (ih fun x hx => hs x (Multiset.mem_cons_of_mem hx))

theorem exactPole_pow (hF : IsFunField k F) {c : HPlace k F} {d : ℕ} {f : F} (hf : PoleEx c d f) (e : ℕ) :
    PoleEx c (d * e) (f ^ e) := by
  induction e with
  | zero => simpa using poleEx_zero_one hF c
  | succ e ih => rw [pow_succ, mul_add, mul_one]; exact PoleOrderDivisor.poleEx_mul hF ih hf

end

end HR
end G
end PadicSections
