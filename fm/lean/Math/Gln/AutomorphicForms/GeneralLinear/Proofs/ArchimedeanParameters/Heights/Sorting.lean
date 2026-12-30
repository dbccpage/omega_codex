import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.Uniqueness

open Filter Complex
open scoped Topology Classical ComplexConjugate

namespace GeneralLinearForms.Proofs₂.Sorting₂
open GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittaker

theorem dd2 : dd ℂ = 2 := Complex.finrank_real_complex

theorem gz (s : ℂ) : (Gammaℂ s)⁻¹ = 0 ↔ ∃ m : ℕ, s = -m := by
  rw [inv_eq_zero, Complex.Gammaℂ_def, mul_eq_zero, Complex.Gamma_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exfalso
      rcases mul_eq_zero.1 h with h | h
      · norm_num at h
      · have : (2 * (Real.pi : ℂ)) ≠ 0 := by
          simp [Real.pi_ne_zero]
        exact (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (x := 2 * (Real.pi : ℂ)) (y := -s)
          (by intro t; rw [t, Complex.cpow_zero] at h; exact one_ne_zero h)).2 this h
    · exact h
  · exact Or.inr

theorem lt_iff (x y : CharacterEntry) : IsLinkedBelow ℂ x y ↔ ∃ m : ℕ, x.2 - y.2 + 1 + ((x.1 - y.1).natAbs : ℂ) / 2 = -m := by
  unfold IsLinkedBelow iL wt
  simp only [dd2, show (2 : ℕ) ≠ 1 by norm_num, if_false, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, add_zero]
  exact gz _

theorem rA_eq_snd_add_half_fst (x : CharacterEntry) : rA ℂ x = x.2 + (x.1 : ℂ) / 2 := by unfold rA; rw [dd2]; push_cast; ring
theorem rB_eq_snd_sub_half_fst (x : CharacterEntry) : rB ℂ x = x.2 - (x.1 : ℂ) / 2 := by unfold rB; rw [dd2]; push_cast; ring

theorem main : UnlinkedRearrangementSymmetries := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro L Φ ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · have e : (rA ℂ ∘ fun x : CharacterEntry => -x) = (fun z : ℂ => -z) ∘ rA ℂ := by
        funext x; simp only [Function.comp, rA_eq_snd_add_half_fst, Prod.snd_neg, Prod.fst_neg]; push_cast; ring
      rw [← Multiset.map_coe, Multiset.map_map, Multiset.map_map, e, ← Multiset.map_map, ← Multiset.map_map, h1]
    · have e : (rB ℂ ∘ fun x : CharacterEntry => -x) = (fun z : ℂ => -z) ∘ rB ℂ := by
        funext x; simp only [Function.comp, rB_eq_snd_sub_half_fst, Prod.snd_neg, Prod.fst_neg]; push_cast; ring
      rw [← Multiset.map_coe, Multiset.map_map, Multiset.map_map, e, ← Multiset.map_map, ← Multiset.map_map, h2]
    · intro x hx y hy
      obtain ⟨x', hx', rfl⟩ := Multiset.mem_map.1 hx
      obtain ⟨y', hy', rfl⟩ := Multiset.mem_map.1 hy
      have := h3 y' hy' x' hx'
      unfold IsLinkedBelow at this ⊢
      rwa [show -x' - -y' = y' - x' by abel]
  · rintro L Φ y ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · have e : (rA ℂ ∘ fun x : CharacterEntry => x + y) = (fun z : ℂ => z + rA ℂ y) ∘ rA ℂ := by
        funext x; simp only [Function.comp, rA_eq_snd_add_half_fst, Prod.snd_add, Prod.fst_add]; push_cast; ring
      rw [← Multiset.map_coe, Multiset.map_map, Multiset.map_map, e, ← Multiset.map_map, ← Multiset.map_map, h1]
    · have e : (rB ℂ ∘ fun x : CharacterEntry => x + y) = (fun z : ℂ => z + rB ℂ y) ∘ rB ℂ := by
        funext x; simp only [Function.comp, rB_eq_snd_sub_half_fst, Prod.snd_add, Prod.fst_add]; push_cast; ring
      rw [← Multiset.map_coe, Multiset.map_map, Multiset.map_map, e, ← Multiset.map_map, ← Multiset.map_map, h2]
    · intro a ha b hb
      obtain ⟨a', ha', rfl⟩ := Multiset.mem_map.1 ha
      obtain ⟨b', hb', rfl⟩ := Multiset.mem_map.1 hb
      have := h3 a' ha' b' hb'
      unfold IsLinkedBelow at this ⊢
      rwa [show a' + y - (b' + y) = a' - b' by abel]
  · rintro L Φ ⟨h1, h2, h3⟩ hm
    have inv : ((fun z : ℂ => -conj z) ∘ fun z : ℂ => -conj z) = id := by
      funext z; simp
    have hm' : ((L : Multiset CharacterEntry).map (rB ℂ)).map (fun z => -conj z) = (L : Multiset CharacterEntry).map (rA ℂ) := by
      rw [← hm, Multiset.map_map, inv, Multiset.map_id]
    refine ⟨?_, ?_, ?_⟩
    · have e : (rA ℂ ∘ fun x : CharacterEntry => (x.1, -conj x.2)) = (fun z : ℂ => -conj z) ∘ rB ℂ := by
        funext x; simp only [Function.comp, rA_eq_snd_add_half_fst, rB_eq_snd_sub_half_fst, map_sub, map_div₀, map_intCast]
        rw [show (starRingEnd ℂ) (2 : ℂ) = 2 from Complex.conj_ofNat 2]; ring
      rw [Multiset.map_map, e, ← Multiset.map_map, h2, hm']
    · have e : (rB ℂ ∘ fun x : CharacterEntry => (x.1, -conj x.2)) = (fun z : ℂ => -conj z) ∘ rA ℂ := by
        funext x; simp only [Function.comp, rA_eq_snd_add_half_fst, rB_eq_snd_sub_half_fst, map_add, map_div₀, map_intCast]
        rw [show (starRingEnd ℂ) (2 : ℂ) = 2 from Complex.conj_ofNat 2]; ring
      rw [Multiset.map_map, e, ← Multiset.map_map, h1, hm]
    · intro a ha b hb
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ha
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hb
      intro hl
      apply h3 y hy x hx
      rw [lt_iff] at hl ⊢
      obtain ⟨m, hm₁⟩ := hl
      refine ⟨m, ?_⟩
      simp only at hm₁
      have c1 := congrArg (starRingEnd ℂ) hm₁
      simp only [map_add, map_sub, map_neg, map_div₀, map_one, Complex.conj_conj, Complex.conj_natCast] at c1
      rw [show (starRingEnd ℂ) (2 : ℂ) = 2 from Complex.conj_ofNat 2] at c1
      have n1 : (y.1 - x.1).natAbs = (x.1 - y.1).natAbs := by rw [← Int.natAbs_neg]; congr 1; ring
      rw [n1]
      linear_combination c1
  · intro x
    refine ⟨by simp, by simp, ?_⟩
    intro a ha b hb
    rw [Multiset.mem_singleton] at ha hb
    subst ha; subst hb
    rw [lt_iff]
    rintro ⟨m, hm⟩
    simp only [sub_self, Int.natAbs_zero, Nat.cast_zero, zero_div, add_zero, zero_add] at hm
    have := congrArg Complex.re hm
    simp only [Complex.one_re, Complex.neg_re, Complex.natCast_re] at this
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith

end GeneralLinearForms.Proofs₂.Sorting₂
