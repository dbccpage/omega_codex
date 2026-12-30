import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.HyperellipticExamples.RationalFunctionFieldGenus

namespace AbsoluteGrothendieck.NodalDataConverse.In
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]

def in_u (c : k) : RatFunc k := RatFunc.X - algebraMap k (RatFunc k) c
def ratFuncFinitePlace (c : k) : Place k (RatFunc k) := (in_exists_zero c).choose

theorem ord_ratFuncFinitePlace_pos (c : k) : 0 < ord (ratFuncFinitePlace c) (in_u c) := (in_exists_zero c).choose_spec

theorem isUniformizer_ratFuncFinitePlace (c : k) : IsUnif (ratFuncFinitePlace c) (in_u c) := isUnif_of_ord _ (in_zero (ord_ratFuncFinitePlace_pos c)).1

theorem inv_not_mem_ratFuncFinitePlace (c : k) : (in_u c)⁻¹ ∉ (ratFuncFinitePlace c).1 := by
  have h := ord_ratFuncFinitePlace_pos c
  rw [mem_iff_ord, ord_inv]
  omega

theorem eq_ratFuncFinitePlace_of_inv_not_mem {c : k} {V : Place k (RatFunc k)} (h : (in_u c)⁻¹ ∉ V.1) : V = ratFuncFinitePlace c := by
  rw [mem_iff_ord, ord_inv] at h
  by_contra hne
  have h2 : ord V (in_u c) ≤ 0 := (in_zero (ord_ratFuncFinitePlace_pos c)).2 V hne
  omega

theorem ratFuncFinitePlace_injective : Function.Injective (ratFuncFinitePlace : k → Place k (RatFunc k)) := by
  intro c c' e
  by_contra hne
  have h := (isUniformizer_ratFuncFinitePlace c).2.1
  have h' := (isUniformizer_ratFuncFinitePlace c').2.1
  rw [← e] at h'
  have h1 := Valuation.map_sub_lt _ h' h
  have h0 : c - c' ≠ 0 := sub_ne_zero.2 hne
  rw [in_u, in_u, sub_sub_sub_cancel_left, ← map_sub] at h1
  have h2 := ((ratFuncFinitePlace c).1.valuation_le_one_iff _).2 ((ratFuncFinitePlace c).2.1 (c - c')⁻¹)
  have h3 := mul_lt_one_of_lt_of_le h1 h2
  rw [← map_mul, ← map_mul, mul_inv_cancel₀ h0, map_one, map_one] at h3
  exact lt_irrefl _ h3

theorem mem_ratFuncFinitePlace_iff_map_mem {c : k} (ψ : RatFunc k ≃+* RatFunc k) (f : k → k)
    (h1 : ∀ s : k, ψ (algebraMap k (RatFunc k) s) = algebraMap k (RatFunc k) (f s)) (h2 : ψ (in_u c) = in_u c)
    (z : RatFunc k) : z ∈ (ratFuncFinitePlace c).1 ↔ ψ z ∈ (ratFuncFinitePlace c).1 := by
  have h3 : (in_u c)⁻¹ ∉ (ratFuncFinitePlace c).1.comap (ψ : RatFunc k →+* RatFunc k) := by
    rw [ValuationSubring.mem_comap, map_inv₀]
    change (ψ (in_u c))⁻¹ ∉ _
    rw [h2]
    exact inv_not_mem_ratFuncFinitePlace c
  let W : Place k (RatFunc k) := ⟨(ratFuncFinitePlace c).1.comap (ψ : RatFunc k →+* RatFunc k), fun s => by
    rw [ValuationSubring.mem_comap]
    change ψ _ ∈ _
    rw [h1]
    exact (ratFuncFinitePlace c).2.1 _, fun e => h3 (by rw [e]; trivial)⟩
  have h4 : W = ratFuncFinitePlace c := eq_ratFuncFinitePlace_of_inv_not_mem h3
  conv_lhs => rw [← h4]
  exact ValuationSubring.mem_comap

end
end AbsoluteGrothendieck.NodalDataConverse.In
