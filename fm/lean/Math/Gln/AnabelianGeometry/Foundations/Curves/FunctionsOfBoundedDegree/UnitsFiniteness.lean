import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionsOfBoundedDegree.SimpleDivisor
import Gln.AnabelianGeometry.Foundations.Curves.MasonInequality.UnitEquationFiniteness
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.OrderAtAffinePlaces

noncomputable section

namespace PadicSections
namespace G
namespace ConstantOfValuation

open B Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem const_of_val (hL0 : Module.finrank k (LSp (0 : HDiv k F)) = 1) (u : F)
    (h : ∀ V : HPlace k F, V.1.valuation u ≤ 1) : ∃ c : k, u = algebraMap k F c := by
  have mem : ∀ x : F, (∀ V : HPlace k F, V.1.valuation x ≤ 1) → x ∈ LSp (0 : HDiv k F) :=
    fun x hx => Submodule.subset_span (fun V t _ => by simpa using hx V)
  have h1 : (⟨1, mem 1 (fun V => by simp)⟩ : LSp (0 : HDiv k F)) ≠ 0 := by
    intro h0
    have := congrArg Subtype.val h0
    simp at this
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ h1).1 hL0 ⟨u, mem u h⟩
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simp [Algebra.smul_def] at this
  exact this.symm

theorem part2 (hk : IsAlgClosed k) (hF : IsFunField k F) (Y : Set (HPlace k F)) (hY : Y.Finite)
    (P : HPlace k F) (hP : P ∉ Y) (N : ℕ) (a : k) :
    {f : F | (∀ V, V ∉ Y → f ∈ V.1) ∧ UltralimitFunctionField.functionDegree₂ k F f ≤ N ∧
      (∀ V, V ∉ Y → f⁻¹ ∈ V.1) ∧ P.1.valuation (f - algebraMap k F a) < 1}.Finite := by
  have := hk
  obtain ⟨⟨g, hg⟩, -, -, hL0, -, -, -⟩ := V.CBaseT_base k F hF
  set S := {f : F | (∀ V, V ∉ Y → f ∈ V.1) ∧ UltralimitFunctionField.functionDegree₂ k F f ≤ N ∧
      (∀ V, V ∉ Y → f⁻¹ ∈ V.1) ∧ P.1.valuation (f - algebraMap k F a) < 1} with hS
  haveI : Finite Y := hY.to_subtype
  let φ : F → ((V : Y) → (V : HPlace k F).1.ValueGroup) := fun f V => (V : HPlace k F).1.valuation f
  have hT : (Set.univ.pi fun V : Y => {b | ∃ x : F, x ≠ 0 ∧ UltralimitFunctionField.functionDegree₂ k F x ≤ N ∧
      (V : HPlace k F).1.valuation x = b}).Finite :=
    Set.Finite.pi (fun V => GenusZeroPrimeToP.finite_valuations_of_degree_le hF hg (V : HPlace k F) N)
  have himg : (φ '' (S \ {0})).Finite := hT.subset (by
    rintro _ ⟨f, ⟨hf, hf0⟩, rfl⟩
    intro V _
    exact ⟨f, hf0, hf.2.1, rfl⟩)
  have hinj : Set.InjOn φ (S \ {0}) := by
    rintro f ⟨hf, hf0⟩ f' ⟨hf', hf0'⟩ heq
    have hf0 : f ≠ 0 := hf0
    have hf0' : f' ≠ 0 := hf0'
    have hval : ∀ V : HPlace k F, V.1.valuation f = V.1.valuation f' := by
      intro V
      by_cases hV : V ∈ Y
      · exact congrFun heq ⟨V, hV⟩
      · rw [K.HyperellipticPrincipalDivisors.val_eq_one V (hf.1 V hV) (hf.2.2.1 V hV) hf0,
          K.HyperellipticPrincipalDivisors.val_eq_one V (hf'.1 V hV) (hf'.2.2.1 V hV) hf0']
    obtain ⟨c, hc⟩ := const_of_val hL0 (f * f'⁻¹) (fun V => by
      rw [map_mul, map_inv₀, hval V, mul_inv_cancel₀ (by simpa using hf0')])
    have hfc : f = algebraMap k F c * f' := by
      rw [← hc, mul_assoc, inv_mul_cancel₀ hf0', mul_one]
    have h1 := hf.2.2.2
    have h2 := hf'.2.2.2
    have hcle : P.1.valuation (algebraMap k F c) ≤ 1 := (P.1.valuation_le_one_iff _).2 (P.2.1 c)
    have h3 : P.1.valuation (algebraMap k F c * (f' - algebraMap k F a)) < 1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' hcle) h2
    have h4 : P.1.valuation (algebraMap k F ((c - 1) * a)) < 1 := by
      have e : algebraMap k F ((c - 1) * a) =
          (f - algebraMap k F a) - algebraMap k F c * (f' - algebraMap k F a) := by
        rw [hfc]; simp only [map_mul, map_sub, map_one]; ring
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 h3)
    have h5 := K.HyperellipticPrincipalDivisors.const_eq_zero P h4
    rcases mul_eq_zero.1 h5 with h6 | h6
    · have : c = 1 := sub_eq_zero.1 h6
      rw [hfc, this, map_one, one_mul]
    · subst h6
      have hv1 := K.HyperellipticPrincipalDivisors.val_eq_one P (hf.1 P hP) (hf.2.2.1 P hP) hf0
      rw [map_zero, sub_zero, hv1] at h1
      exact absurd h1 (lt_irrefl _)
  have hfin : (S \ {0}).Finite := Set.Finite.of_finite_image himg hinj
  refine ((Set.finite_singleton (0 : F)).union hfin).subset ?_
  intro f hf
  by_cases h0 : f = 0
  · exact Or.inl h0
  · exact Or.inr ⟨hf, h0⟩

end ConstantOfValuation
end G
end PadicSections
