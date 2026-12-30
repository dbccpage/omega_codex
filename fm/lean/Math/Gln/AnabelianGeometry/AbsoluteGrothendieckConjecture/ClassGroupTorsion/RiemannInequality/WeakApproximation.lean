import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.RiemannInequality.RegularFunctionsConstant

namespace AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg LL dm Dv IsRiemannGenus)
open scoped IntermediateField 
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]


theorem mul_eq_zero_or_add_le_ord_mul₂ {V : Place k F} {x y : F} {A B : ℤ} (hx : x = 0 ∨ A ≤ ord V x)
    (hy : y = 0 ∨ B ≤ ord V y) : x * y = 0 ∨ A + B ≤ ord V (x * y) := by
  rcases hx with hx | hx
  · left
    rw [hx, zero_mul]
  rcases hy with hy | hy
  · left
    rw [hy, mul_zero]
  by_cases hx0 : x = 0
  · left
    rw [hx0, zero_mul]
  by_cases hy0 : y = 0
  · left
    rw [hy0, mul_zero]
  right
  rw [ord_mul V hx0 hy0]
  omega

theorem exists_near_one_at_place_near_zero_elsewhere (S : Finset (Place k F)) (V : Place k F) (M : ℕ) :
    ∃ e : F, (e - 1 = 0 ∨ (M : ℤ) ≤ ord V (e - 1)) ∧
      ∀ W ∈ S, W ≠ V → e = 0 ∨ (M : ℤ) ≤ ord W e := by
  classical
  obtain ⟨z, hzV, hzW⟩ := approx_exists_z V.1 V.2.2 (fun a b ha hb => cutex_arch V a b ha hb)
    ((S.erase V).image (fun W => W.1)) (by
      intro W hW
      obtain ⟨W', hW', rfl⟩ := Finset.mem_image.mp hW
      refine ⟨W'.2.2, fun a b ha hb => cutex_arch W' a b ha hb, fun h => ?_⟩
      exact (Finset.ne_of_mem_erase hW') (Subtype.ext h))
  have hz0 : z ≠ 0 := approx_ne_zero_of_one_lt V.1 hzV
  have hu0 : z⁻¹ ≠ 0 := inv_ne_zero hz0
  have huV : 1 ≤ ord V z⁻¹ := by
    have : V.1.valuation z⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ hzV
    exact ((val_lt_one_iff V z⁻¹).mp this).resolve_left hu0
  have huW : ∀ W ∈ S, W ≠ V → ord W z⁻¹ ≤ -1 := by
    intro W hW hWV
    have h1 := hzW W.1 (Finset.mem_image.mpr ⟨W, Finset.mem_erase.mpr ⟨hWV, hW⟩, rfl⟩)
    have h2 := ((val_lt_one_iff W z).mp h1).resolve_left hz0
    rw [ord_inv]
    omega
  obtain ⟨w, hw⟩ : ∃ w : F, w = z⁻¹ ^ (M + 1) := ⟨_, rfl⟩
  have hw0 : w ≠ 0 := by rw [hw]; exact pow_ne_zero _ hu0
  have hwV : (M : ℤ) + 1 ≤ ord V w := by
    rw [hw, ord_pow]
    push_cast
    nlinarith
  obtain ⟨h1w, hV1w⟩ := ord_add_of_lt V (one_ne_zero)
    (Or.inr (by rw [ord_one]; omega) : w = 0 ∨ ord V (1 : F) < ord V w)
  refine ⟨(1 + w)⁻¹, Or.inr ?_, fun W hW hWV => Or.inr ?_⟩
  · have e1 : (1 + w)⁻¹ - 1 = (-w) * (1 + w)⁻¹ := by
      field_simp
      ring
    rw [e1, ord_mul V (neg_ne_zero.mpr hw0) (inv_ne_zero h1w), ord_neg, ord_inv, hV1w, ord_one]
    omega
  · have hwW : ord W w ≤ -((M : ℤ) + 1) := by
      rw [hw, ord_pow]
      have := huW W hW hWV
      push_cast
      nlinarith
    obtain ⟨h2, h3⟩ := ord_add_of_lt W hw0
      (Or.inr (by rw [ord_one]; omega) : (1 : F) = 0 ∨ ord W w < ord W (1 : F))
    rw [ord_inv, add_comm, h3]
    omega

theorem weak_approximation_ord_sub_eq (S : Finset (Place k F)) (a : Place k F → F) (n : Place k F → ℤ) :
    ∃ f : F, ∀ V ∈ S, f - a V ≠ 0 ∧ ord V (f - a V) = n V := by
  classical
  choose h hh0 hhn using fun V : Place k F => exists_ord_eq V (n V)
  obtain ⟨g, hg⟩ : ∃ g : Place k F → F, ∀ V, g V = a V + h V := ⟨_, fun _ => rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ V ∈ S, ∀ U ∈ S, n V + 1 - ord V (g U) ≤ (M : ℤ) := by
    refine ⟨∑ V ∈ S, ∑ U ∈ S, (n V + 1 - ord V (g U)).natAbs, fun V hV U hU => ?_⟩
    have h1 : (n V + 1 - ord V (g U)).natAbs ≤ ∑ U ∈ S, (n V + 1 - ord V (g U)).natAbs :=
      Finset.single_le_sum (f := fun U => (n V + 1 - ord V (g U)).natAbs) (fun _ _ => Nat.zero_le _) hU
    have h2 : ∑ U ∈ S, (n V + 1 - ord V (g U)).natAbs ≤
        ∑ V ∈ S, ∑ U ∈ S, (n V + 1 - ord V (g U)).natAbs :=
      Finset.single_le_sum (f := fun V => ∑ U ∈ S, (n V + 1 - ord V (g U)).natAbs)
        (fun _ _ => Nat.zero_le _) hV
    have h3 : n V + 1 - ord V (g U) ≤ ((n V + 1 - ord V (g U)).natAbs : ℤ) := Int.le_natAbs
    omega
  choose e he using fun V : Place k F => exists_near_one_at_place_near_zero_elsewhere S V M
  refine ⟨∑ U ∈ S, e U * g U, fun V hV => ?_⟩
  have hsplit : ∑ U ∈ S, e U * g U - g V = (e V - 1) * g V + ∑ U ∈ S.erase V, e U * g U := by
    rw [← Finset.add_sum_erase S _ hV]
    ring
  have norms_le_uniformBound : ∑ U ∈ S, e U * g U - g V = 0 ∨ n V + 1 ≤ ord V (∑ U ∈ S, e U * g U - g V) := by
    rw [hsplit]
    refine ord_add_ge V ?_ (ord_sum_ge V _ _ fun U hU => ?_)
    · rcases mul_eq_zero_or_add_le_ord_mul₂ (V := V) (he V).1 (Or.inr le_rfl : g V = 0 ∨ ord V (g V) ≤ ord V (g V))
        with h0 | h0
      · exact Or.inl h0
      · right
        have := hM V hV V hV
        omega
    · have hUS := Finset.mem_of_mem_erase hU
      have hUV := Finset.ne_of_mem_erase hU
      rcases mul_eq_zero_or_add_le_ord_mul₂ (V := V) ((he U).2 V hV (Ne.symm hUV))
        (Or.inr le_rfl : g U = 0 ∨ ord V (g U) ≤ ord V (g U)) with h0 | h0
      · exact Or.inl h0
      · right
        have := hM V hV U hUS
        omega
  have e2 : ∑ U ∈ S, e U * g U - a V = h V + (∑ U ∈ S, e U * g U - g V) := by
    rw [hg V]
    ring
  rw [e2]
  have hlt : ∑ U ∈ S, e U * g U - g V = 0 ∨ ord V (h V) < ord V (∑ U ∈ S, e U * g U - g V) := by
    rcases norms_le_uniformBound with hb | hb
    · exact Or.inl hb
    · right
      rw [hhn V]
      omega
  have := ord_add_of_lt V (hh0 V) hlt
  exact ⟨this.1, by rw [this.2, hhn V]⟩


end
end AbsoluteGrothendieck.ClassGroupPTorsion.C
