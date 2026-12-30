import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VirtualCharacters.Decomposition.IrreducibleSum
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VirtualCharacters.Decomposition.Orthonormality

namespace AbsoluteGrothendieck.VirtualCharacterLemmas.IrreducibleDecomposition₃
noncomputable section

open scoped ComplexConjugate

theorem ip_intCombination_left {G ι : Type} [Fintype G] (s : Finset ι) (c : ι → ℤ) (f : ι → G → ℂ)
    (η : G → ℂ) :
    ip (fun g => ∑ i ∈ s, (c i : ℂ) * f i g) η = ∑ i ∈ s, (c i : ℂ) * ip (f i) η := by
  simp only [ip, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => by ring

theorem ip_intCombination_right {G ι : Type} [Fintype G] (s : Finset ι) (c : ι → ℤ) (f : ι → G → ℂ)
    (θ : G → ℂ) :
    ip θ (fun g => ∑ i ∈ s, (c i : ℂ) * f i g) = ∑ i ∈ s, (c i : ℂ) * ip θ (f i) := by
  simp only [ip, map_sum, map_mul, map_intCast, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => by ring

theorem virtual_constituents_of_inv_eq_conj (hC : CharacterInvEqConj) : VirtualCharacterConstituents := by
  intro G _ _ θ hθ
  classical
  obtain ⟨θ1, θ2, h1, h2, hθ⟩ := hθ
  obtain ⟨s1, hs1, e1⟩ := dec_main G θ1 h1
  obtain ⟨s2, hs2, e2⟩ := dec_main G θ2 h2
  let m : (G → ℂ) → ℤ := fun ξ => (s1.count ξ : ℤ) - s2.count ξ
  let T := (s1 + s2).toFinset
  let s := T.filter (fun ξ => m ξ ≠ 0)
  have hirrT : ∀ ξ ∈ T, Irr ξ := by
    intro ξ hξ
    rcases Multiset.mem_add.1 (Multiset.mem_toFinset.1 hξ) with h | h
    exacts [hs1 _ h, hs2 _ h]
  have sub1 : s1.toFinset ⊆ T := fun ξ h => by
    simp only [T, Multiset.mem_toFinset, Multiset.mem_add] at h ⊢
    exact Or.inl h
  have sub2 : s2.toFinset ⊆ T := fun ξ h => by
    simp only [T, Multiset.mem_toFinset, Multiset.mem_add] at h ⊢
    exact Or.inr h
  have hsumT : ∀ g, θ g = ∑ ξ ∈ T, (m ξ : ℂ) * ξ g := by
    intro g
    rw [hθ, e1, e2, Finset.sum_multiset_count_of_subset s1 T sub1,
      Finset.sum_multiset_count_of_subset s2 T sub2]
    simp only [Pi.sub_apply, Finset.sum_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    simp only [m]
    push_cast
    ring
  have hsum : ∀ g, θ g = ∑ ξ ∈ s, (m ξ : ℂ) * ξ g := by
    intro g
    rw [hsumT g, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    split_ifs with h
    · rfl
    · have h' : m ξ = 0 := not_not.1 h
      simp [h']
  have hθfun : θ = fun g => ∑ ξ ∈ s, (m ξ : ℂ) * ξ g := funext hsum
  have hirr : ∀ ξ ∈ s, Irr ξ := fun ξ h => hirrT ξ (Finset.mem_filter.1 h).1
  have hip : ∀ η, Irr η → ip θ η = if η ∈ s then (m η : ℂ) else 0 := by
    intro η hη
    rw [hθfun, ip_intCombination_left]
    rw [← Finset.sum_ite_eq' s η (fun ξ => (m ξ : ℂ))]
    refine Finset.sum_congr rfl fun ξ hξ => ?_
    rw [irreducible_orthonormal_of_inv_eq_conj hC G ξ η (hirr ξ hξ) hη]
    split_ifs <;> simp
  refine ⟨s, m, fun ξ h => ⟨hirr ξ h, (Finset.mem_filter.1 h).2⟩, hsum,
    fun ξ h => by rw [hip ξ (hirr ξ h), if_pos h],
    fun η hη hn => by rw [hip η hη, if_neg hn], ?_⟩
  have hθθ : ip θ θ = ∑ ξ ∈ s, (m ξ : ℂ) * (m ξ : ℂ) := by
    have e : ip θ θ = ip θ (fun g => ∑ ξ ∈ s, (m ξ : ℂ) * ξ g) := by rw [← hθfun]
    rw [e, ip_intCombination_right]
    refine Finset.sum_congr rfl fun ξ hξ => ?_
    rw [hip ξ (hirr ξ hξ), if_pos hξ]
  have hsq : ((∑ g, ‖θ g‖ ^ 2 : ℝ) : ℂ) = ∑ g, θ g * conj (θ g) := by
    push_cast
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hc2 : ∑ g, θ g * conj (θ g) = (Fintype.card G : ℂ) * ip θ θ := by
    simp only [ip]
    field_simp
  apply Complex.ofReal_injective
  rw [hsq, hc2, hθθ]
  push_cast
  simp only [sq]

end
end AbsoluteGrothendieck.VirtualCharacterLemmas.IrreducibleDecomposition₃
