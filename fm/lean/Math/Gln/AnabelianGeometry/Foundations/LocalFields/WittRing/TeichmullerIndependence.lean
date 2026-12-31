import Gln.AnabelianGeometry.Foundations.Assembly.KummerReduction.Statements

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime]

theorem teichmuller_om_one {k : Type} [Field k] (om : TeichmullerMapData k p) : om.om 1 = 1 := by
  obtain ⟨n, hn, h⟩ := om.root 1 one_ne_zero
  have hp : 1 < p ^ n := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
  have h0 : om.om 1 ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at h; exact zero_ne_one h
  have h2 : om.om 1 * om.om 1 = om.om 1 * 1 := by rw [← om.mul, one_mul, mul_one]
  exact mul_left_cancel₀ h0 h2

theorem teichmullerMap_map_pow₂ {k : Type} [Field k] (om : TeichmullerMapData k p) (x : AlgebraicClosure k) (l : ℕ) :
    om.om (x ^ l) = om.om x ^ l := by
  induction l with
  | zero => simp [teichmuller_om_one]
  | succ l ih => rw [pow_succ, om.mul, ih, pow_succ]

theorem teichmullerMap_injective {k : Type} [Field k] (om : TeichmullerMapData k p) {x y : AlgebraicClosure k}
    (h : om.om x = om.om y) : x = y :=
  om.sep x y (by rw [h, sub_self, norm_zero]; exact one_pos)

theorem exists_natCard_eq_prime_pow (k : Type) [Field k] [Finite k] [CharP k p] :
    ∃ n : ℕ, 1 ≤ n ∧ Nat.card k = p ^ n := by
  have : Fintype k := Fintype.ofFinite k
  obtain ⟨n, -, hn⟩ := FiniteField.card k p
  exact ⟨n, n.2, by rw [Nat.card_eq_fintype_card, hn]⟩

theorem exists_isPrimitiveRoot_card_sub_one (k : Type) [Field k] [Finite k] :
    ∃ θ : AlgebraicClosure k, IsPrimitiveRoot θ (Nat.card k - 1) := by
  have : Fintype k := Fintype.ofFinite k
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := kˣ)
  have ho : orderOf g = Nat.card k - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units]
  have h1 : IsPrimitiveRoot (g : k) (Nat.card k - 1) := by
    rw [← ho]
    exact IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.orderOf g)
  exact ⟨_, h1.map_of_injective (algebraMap k (AlgebraicClosure k)).injective⟩

theorem isPrimitiveRoot_teichmullerMap {k : Type} [Field k] (om : TeichmullerMapData k p) {θ : AlgebraicClosure k} {N : ℕ}
    (hθ : IsPrimitiveRoot θ N) : IsPrimitiveRoot (om.om θ) N :=
  ⟨by rw [← teichmullerMap_map_pow₂, hθ.pow_eq_one, teichmuller_om_one], fun l hl =>
    hθ.dvd_of_pow_eq_one l (teichmullerMap_injective om (by rw [teichmullerMap_map_pow₂, hl, teichmuller_om_one]))⟩

theorem two_le_natCard_finiteField (k : Type) [Field k] [Finite k] : 2 ≤ Nat.card k := Finite.one_lt_card

theorem wittRing_eq_closure_teichmuller_primitiveRoot (k : Type) [Field k] [Finite k] (om : TeichmullerMapData k p) {θ : AlgebraicClosure k}
    (hθ : IsPrimitiveRoot θ (Nat.card k - 1)) :
    TeichmullerWittSubring k om (Nat.card k) =
      Subring.closure ((fun x : ℤ_[p] => ((x : ℚ_[p]) : PadicAlgCl p)) '' Set.univ ∪ {om.om θ}) := by
  have hq := two_le_natCard_finiteField k
  apply le_antisymm
  · rw [TeichmullerWittSubring, Subring.closure_le]
    rintro x (hx | ⟨y, hy, rfl⟩)
    · exact Subring.subset_closure (Or.inl hx)
    · by_cases y0 : y = 0
      · subst y0; rw [om.zero]; exact zero_mem _
      have hy' : y ^ Nat.card k = y := hy
      have h1 : y ^ (Nat.card k - 1) = 1 := by
        apply mul_right_cancel₀ y0
        rw [← pow_succ, show Nat.card k - 1 + 1 = Nat.card k by omega, hy', one_mul]
      have : NeZero (Nat.card k - 1) := ⟨by omega⟩
      obtain ⟨i, -, hi⟩ := hθ.eq_pow_of_pow_eq_one h1
      rw [← hi, teichmullerMap_map_pow₂]
      exact Subring.pow_mem _ (Subring.subset_closure (Set.mem_union_right _ (Set.mem_singleton _))) _
  · rw [Subring.closure_le]
    rintro x (hx | hx)
    · exact Subring.subset_closure (Or.inl hx)
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      refine Subring.subset_closure (Or.inr ⟨θ, ?_, rfl⟩)
      show θ ^ Nat.card k = θ
      rw [show Nat.card k = Nat.card k - 1 + 1 by omega, pow_succ, hθ.pow_eq_one, one_mul]

theorem wittRing_eq_of_teichmullerMapData (k : Type) [Field k] [Finite k] (om om' : TeichmullerMapData k p) :
    TeichmullerWittSubring k om (Nat.card k) = TeichmullerWittSubring k om' (Nat.card k) := by
  have hq := two_le_natCard_finiteField k
  have : NeZero (Nat.card k - 1) := ⟨by omega⟩
  obtain ⟨θ, hθ⟩ := exists_isPrimitiveRoot_card_sub_one k
  rw [wittRing_eq_closure_teichmuller_primitiveRoot k om hθ, wittRing_eq_closure_teichmuller_primitiveRoot k om' hθ]
  have key : ∀ ζ ζ' : PadicAlgCl p, IsPrimitiveRoot ζ (Nat.card k - 1) →
      IsPrimitiveRoot ζ' (Nat.card k - 1) →
      Subring.closure ((fun x : ℤ_[p] => ((x : ℚ_[p]) : PadicAlgCl p)) '' Set.univ ∪ {ζ'}) ≤
      Subring.closure ((fun x : ℤ_[p] => ((x : ℚ_[p]) : PadicAlgCl p)) '' Set.univ ∪ {ζ}) := by
    intro ζ ζ' h h'
    rw [Subring.closure_le]
    rintro x (hx | hx)
    · exact Subring.subset_closure (Or.inl hx)
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      obtain ⟨i, -, hi⟩ := h.eq_pow_of_pow_eq_one h'.pow_eq_one
      rw [← hi]
      exact Subring.pow_mem _ (Subring.subset_closure (Set.mem_union_right _ (Set.mem_singleton _))) _
  exact le_antisymm (key _ _ (isPrimitiveRoot_teichmullerMap om' hθ) (isPrimitiveRoot_teichmullerMap om hθ))
    (key _ _ (isPrimitiveRoot_teichmullerMap om hθ) (isPrimitiveRoot_teichmullerMap om' hθ))

end Hzk
end G
end PadicSections
