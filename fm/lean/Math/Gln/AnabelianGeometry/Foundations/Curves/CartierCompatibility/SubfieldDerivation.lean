import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierCompatibility.FirstClause

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem derivation_iterate_mul_leibniz₂ {A : Type} [CommRing A] (d : Derivation ℤ A A) (n : ℕ) (a b : A) :
    d^[n] (a * b) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, n.choose ij.1 • (d^[ij.1] a * d^[ij.2] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_antidiagonal_choose_succ_nsmul (M := A) (fun i j => d^[i] a * d^[j] b) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, Derivation.leibniz,
      smul_eq_mul, smul_add, Finset.sum_add_distrib]
    congr 1
    all_goals
      refine Finset.sum_congr rfl fun ⟨i, j⟩ hij => ?_
      have hs := n.choose_symm_of_eq_add (Finset.HasAntidiagonal.mem_antidiagonal.1 hij).symm
      try rw [hs]
      try ring

def SubfieldDerivationOfFunction {R : Type} [Field R] (S : Subfield R) (δ : R → R) (hd : DerOn S δ) :
    Derivation ℤ S S :=
  Derivation.mk' (AddMonoidHom.toIntLinearMap
    { toFun := fun x => ⟨δ x, (hd x x.2 x x.2).1⟩
      map_zero' := by
        apply Subtype.ext
        have := (hd 0 S.zero_mem 0 S.zero_mem).2.1
        simp only [add_zero] at this
        show δ 0 = 0
        linear_combination -this
      map_add' := fun x y => Subtype.ext (hd x x.2 y y.2).2.1 })
    (fun x y => Subtype.ext (by
      show δ (x * y) = x * δ y + y * δ x
      exact (hd x x.2 y y.2).2.2))

theorem coe_subfieldDerivation_iterate {R : Type} [Field R] (S : Subfield R) (δ : R → R) (hd : DerOn S δ)
    (n : ℕ) (x : S) : (((SubfieldDerivationOfFunction S δ hd)^[n] x : S) : R) = δ^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    rfl

end PadicSections.G.Mv
