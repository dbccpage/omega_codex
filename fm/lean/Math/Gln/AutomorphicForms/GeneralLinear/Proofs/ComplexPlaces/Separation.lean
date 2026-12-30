import Gln.AutomorphicForms.GeneralLinear.ComplexPlaces.SeparatingRootCounts

namespace GeneralLinearForms.Proofs₂.ComplexPlaceSeparation

theorem aux {g : ℂ} (hg : g ≠ 0) (h : ¬ IsOfFinOrder g) {k l : ℕ} (hkl : k < l) : g ^ k ≠ g ^ l := by
  intro e
  apply h
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨l - k, Nat.sub_pos_of_lt hkl, ?_⟩
  have e2 : g ^ k * g ^ (l - k) = g ^ k * 1 := by
    rw [← pow_add, Nat.add_sub_cancel' hkl.le, mul_one, e]
  exact mul_left_cancel₀ (pow_ne_zero k hg) e2

theorem main : GeneralLinearForms.ComplexPlaces.TwistsSeparatePlaces := by
  intro I V f c C K hK h1 h2 h3 u0 hu0 z0 hz0
  classical
  set B : Set ℕ := ⋃ u ∈ {u | u ∈ V ∧ u ≠ u0}, ⋃ s ∈ {z | z ≠ 0 ∧ C u z ≠ 0},
    {k : ℕ | (c u0 ^ f u / c u ^ f u0) ^ k = s ^ f u0 / z0 ^ f u} with hB
  have hBf : B.Finite := by
    refine Set.Finite.biUnion (V.finite_toSet.subset fun u hu => hu.1) fun u hu => ?_
    refine Set.Finite.biUnion (h1 u hu.1).2.2 fun s _ => ?_
    refine Set.Subsingleton.finite fun k hk l hl => ?_
    have hn := h2 u0 hu0 u hu.1 (Ne.symm hu.2)
    have hg : c u0 ^ f u / c u ^ f u0 ≠ 0 :=
      div_ne_zero (pow_ne_zero _ (h1 u0 hu0).2.1) (pow_ne_zero _ (h1 u hu.1).2.1)
    have hkl : (c u0 ^ f u / c u ^ f u0) ^ k = (c u0 ^ f u / c u ^ f u0) ^ l := hk.trans hl.symm
    rcases lt_trichotomy k l with h | h | h
    · exact absurd hkl (aux hg hn h)
    · exact h
    · exact absurd hkl.symm (aux hg hn h)
  obtain ⟨k, hkK, hkB⟩ := (hK.sdiff hBf).nonempty
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (z0 * c u0 ^ k) (h1 u0 hu0).1
  have hc0 : c u0 ≠ 0 := (h1 u0 hu0).2.1
  have hzne : z ≠ 0 := by
    rintro rfl
    rw [zero_pow (h1 u0 hu0).1.ne'] at hz
    exact mul_ne_zero hz0 (pow_ne_zero k hc0) hz.symm
  have hs := h3 k hkK z hzne
  rw [Finset.sum_eq_single_of_mem u0 hu0] at hs
  · rwa [hz, mul_div_cancel_right₀ _ (pow_ne_zero k hc0)] at hs
  · intro u hu hne
    by_contra hC
    have hcu : c u ≠ 0 := (h1 u hu).2.1
    apply hkB
    simp only [hB, Set.mem_iUnion]
    refine ⟨u, ⟨hu, hne⟩, z ^ f u / c u ^ k, ⟨div_ne_zero (pow_ne_zero _ hzne) (pow_ne_zero _ hcu), hC⟩, ?_⟩
    show (c u0 ^ f u / c u ^ f u0) ^ k = (z ^ f u / c u ^ k) ^ f u0 / z0 ^ f u
    have e : (z ^ f u) ^ f u0 = z0 ^ f u * (c u0 ^ k) ^ f u := by
      rw [← mul_pow, ← hz, ← pow_mul, ← pow_mul, mul_comm]
    rw [div_pow, div_pow, e]
    field_simp
    ring

end GeneralLinearForms.Proofs₂.ComplexPlaceSeparation
