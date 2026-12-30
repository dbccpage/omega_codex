import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.Statements
import Gln.AnabelianGeometry.Foundations.Ordinarity.CharacterValues.DivisorsOfFunctions

universe u

namespace PadicSections
namespace O
open PadicSections.B

noncomputable section

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem pow_symm_apply_eq_iterate (s : ConstantPreservingAut₃ k F) (n : ℕ) (x : F) :
    (ConstantPreservingAutPowers.pow s n).σ.symm x = (⇑s.σ.symm)^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ← ih]
    rfl

theorem place_push_pow_inv_succ (s : ConstantPreservingAut₃ k F) (n : ℕ) (V : HPlace k F) :
    HPlace.push (ConstantPreservingAutPowers.pow s n).inv (HPlace.push s.inv V) =
      HPlace.push (ConstantPreservingAutPowers.pow s (n + 1)).inv V := by
  apply Subtype.ext
  ext x
  simp [HPlace.push, ConstantPreservingAut₃.inv, ConstantPreservingAutPowers.pow, ConstantPreservingAutPowers.mul, ValuationSubring.mem_comap]

theorem place_push_pow_zero_inv (s : ConstantPreservingAut₃ k F) (V : HPlace k F) :
    HPlace.push (ConstantPreservingAutPowers.pow s 0).inv V = V := by
  apply Subtype.ext
  ext x
  simp [HPlace.push, ConstantPreservingAut₃.inv, ConstantPreservingAutPowers.pow, ConstantPreservingAutPowers.one, ValuationSubring.mem_comap]

theorem hDiv_push_push_of_place_push (s t u : ConstantPreservingAut₃ k F) (h : ∀ V, HPlace.push s (HPlace.push t V) = HPlace.push u V)
    (D : HDiv k F) : HDiv.push s (HDiv.push t D) = HDiv.push u D := by
  simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  rw [← Finsupp.mapDomain_comp]
  congr 1
  funext V
  exact h V

end

theorem isDivOf_powFn_sub_push_inv {q : ℕ} {k F : Type u} [Field k] [Field F] [Algebra k F]
    (m : FrobeniusModel q k F) (D : HDiv k F) (a : F)
    (hD : IsDivOf k F a (D - m.Q • HDiv.push m.pi.inv D)) (n : ℕ) :
    IsDivOf k F (m.powFn a n) (D - (m.Q ^ n) • HDiv.push (ConstantPreservingAutPowers.pow m.pi n).inv D) := by
  induction n with
  | zero =>
    have h0 : HDiv.push (ConstantPreservingAutPowers.pow m.pi 0).inv D = D := by
      simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
      conv_rhs => rw [← Finsupp.mapDomain_id (v := D)]
      congr 1
    rw [h0, pow_zero, one_smul, sub_self]
    intro V t ht
    simp [FrobeniusModel.powFn]
  | succ n ih =>
    have hj : IsDivOf k F ((⇑m.pi.σ.symm)^[n] a)
        (HDiv.push (ConstantPreservingAutPowers.pow m.pi n).inv (D - m.Q • HDiv.push m.pi.inv D)) := by
      rw [← pow_symm_apply_eq_iterate]
      exact isDivOf_map_push (ConstantPreservingAutPowers.pow m.pi n).inv hD
    have hm := isDivOf_mul_add₁₇ ih (isDivOf_pow_nsmul₁₀ hj (m.Q ^ n))
    have hcomp := hDiv_push_push_of_place_push _ _ _ (place_push_pow_inv_succ m.pi n) D
    have e : m.powFn a (n + 1) = m.powFn a n * (⇑m.pi.σ.symm)^[n] a ^ m.Q ^ n :=
      Finset.prod_range_succ _ _
    rw [e]
    convert hm using 1
    rw [map_sub, map_nsmul, hcomp, smul_sub, smul_smul, ← pow_succ]
    abel

theorem powFunctionDivisor_holds (q : ℕ) : PowFunctionDivisor.{u} q := by
  intro k F _ _ _ _ _ _ _ _ _ _ _ _ m _ D a i hi ha hD
  refine ⟨?_, ?_⟩
  · unfold FrobeniusModel.powFn
    rw [Finset.prod_ne_zero_iff]
    intro j _
    apply pow_ne_zero
    rw [← pow_symm_apply_eq_iterate]
    simpa using ha
  · have hQ : (m.pow i hi).Q = m.Q ^ i := by
      show q ^ (m.s * i) = (q ^ m.s) ^ i
      rw [pow_mul]
    rw [hQ]
    exact isDivOf_powFn_sub_push_inv m D a hD i

end O
end PadicSections
