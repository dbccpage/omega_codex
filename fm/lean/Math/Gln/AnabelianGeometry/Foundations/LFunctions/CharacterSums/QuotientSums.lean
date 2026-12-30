import Gln.AnabelianGeometry.Foundations.LFunctions.GaussSums.PrimitiveAdditiveCharacter
noncomputable section
open Classical
namespace PadicSections.G.QuotientSums
open FunctionFieldLFunctionRoots FunctionFieldLFunctionRoots₂

theorem finsum_mul_eq_of_character_orthogonality {Q Ω : Type} [CommGroup Q] [Field Ω] (T m : Q → Ω) (W : Set Q) (h0 : ∀ u, T u ≠ 0) (hm0 : ∀ u, m u ≠ 0)
    (h1 : ∀ u, ∀ w ∈ W, ∀ w' ∈ W, T (u * w * w') * T u = T (u * w) * T (u * w')) (h2 : ∀ u, ∀ w ∈ W, m (u * w) = m u)
    (h3 : ∀ u, m u ≠ 1 → ∃ w ∈ W, T (u * w) ≠ T u) (C : Ω) (hC : C ≠ 0) : ∑ᶠ u, T u * m u * C = (∑ᶠ u, T u) * C := by
  cases fintypeOrInfinite Q
  swap
  · rw [finsum_of_infinite_support, finsum_of_infinite_support, zero_mul]
    · exact Set.infinite_univ.mono fun u _ => h0 u
    · exact Set.infinite_univ.mono fun u _ => mul_ne_zero (mul_ne_zero (h0 u) (hm0 u)) hC
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← Finset.sum_mul]
  congr 1
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  set L : Q → W → Ω := fun u w => T (u * w) / T u with hL
  have hLw : ∀ u, ∀ w ∈ W, L (u * w) = L u := fun u w hw => by
    funext w'
    simp only [hL]
    rw [div_eq_div_iff (h0 _) (h0 _), h1 u w hw w' w'.2, mul_comm]
  rw [← Finset.sum_fiberwise_of_maps_to (g := L) (t := Finset.univ.image L) (fun u hu => Finset.mem_image_of_mem _ hu)]
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases hy : ∃ w, y w ≠ 1
  · obtain ⟨w, hw⟩ := hy
    rw [Finset.sum_filter]
    have e := Equiv.sum_comp (Equiv.mulRight w.1) fun u => if L u = y then T u * m u - T u else 0
    have e2 : ∀ u, (if L (Equiv.mulRight w.1 u) = y then T (Equiv.mulRight w.1 u) * m (Equiv.mulRight w.1 u) - T (Equiv.mulRight w.1 u) else 0) =
        y w * if L u = y then T u * m u - T u else 0 := fun u => by
      simp only [Equiv.coe_mulRight, hLw u w w.2, h2 u w w.2]
      split_ifs with h
      · subst h
        have := h0 u
        simp only [hL]; field_simp
      · simp
    simp only [e2, ← Finset.mul_sum] at e
    by_contra hn
    exact hw (mul_right_cancel₀ hn (e.trans (one_mul _).symm))
  · push Not at hy
    refine Finset.sum_eq_zero fun u hu => ?_
    have hu := (Finset.mem_filter.1 hu).2
    by_cases h : m u = 1
    · simp [h]
    · obtain ⟨w, hw, hn⟩ := h3 u h
      have := hy ⟨w, hw⟩
      rw [← hu] at this
      exact absurd ((div_eq_one_iff_eq (h0 u)).1 this) hn

theorem finsum_quotient_mul_eq_of_orthogonality {G Ω : Type} [CommGroup G] [Field Ω] (N : Subgroup G) (T m : G → Ω) (W : Set G) (h0 : ∀ u, T u ≠ 0) (hm0 : ∀ u, m u ≠ 0)
    (hT : ∀ u, ∀ n ∈ N, T (u * n) = T u) (hm : ∀ u, ∀ n ∈ N, m (u * n) = m u)
    (h1 : ∀ u, ∀ w ∈ W, ∀ w' ∈ W, T (u * w * w') * T u = T (u * w) * T (u * w')) (h2 : ∀ u, ∀ w ∈ W, m (u * w) = m u)
    (h3 : ∀ u, m u ≠ 1 → ∃ w ∈ W, T (u * w) ≠ T u) (C : Ω) (hC : C ≠ 0) :
    ∑ᶠ u : G ⧸ N, T u.out * m u.out * C = (∑ᶠ u : G ⧸ N, T u.out) * C := by
  have eT : ∀ u : G, T (u : G ⧸ N).out = T u := fun u => by
    obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N u
    rw [hn, hT u n n.2]
  have em : ∀ u : G, m (u : G ⧸ N).out = m u := fun u => by
    obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N u
    rw [hn, hm u n n.2]
  refine finsum_mul_eq_of_character_orthogonality (fun u : G ⧸ N => T u.out) (fun u => m u.out) ((↑) '' W) (fun _ => h0 _) (fun _ => hm0 _) ?_ ?_ ?_ C hC
  · rintro u _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective u
    simp only [← QuotientGroup.mk_mul, eT]
    exact h1 u w hw w' hw'
  · rintro u _ ⟨w, hw, rfl⟩
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective u
    simp only [← QuotientGroup.mk_mul, em]
    exact h2 u w hw
  · intro u hu
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective u
    simp only [em] at hu
    obtain ⟨w, hw, hn⟩ := h3 u hu
    refine ⟨w, ⟨w, hw, rfl⟩, ?_⟩
    simp only [← QuotientGroup.mk_mul, eT]
    exact hn
end PadicSections.G.QuotientSums
