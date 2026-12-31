import Mathlib
noncomputable section
namespace PadicSections.G.SectionDatumSenTheory
open Polynomial

theorem pow_sub_pow_eq_prod_roots {F M : Type} [Field F] [IsAlgClosed F] [Field M] [Algebra F M] (N : ℕ) (hN : 0 < N)
    (w q : M) (hq : q ≠ 0) :
    w ^ N - q ^ N = (((X ^ N - 1 : F[X]).roots).map (fun ζ => w - algebraMap F M ζ * q)).prod := by
  have hs : (X ^ N - 1 : F[X]).Splits := IsAlgClosed.splits _
  have hm : (X ^ N - 1 : F[X]).Monic := by simpa using monic_X_pow_sub_C (1 : F) hN.ne'
  have hcard : Multiset.card (X ^ N - 1 : F[X]).roots = N := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hs]
    simpa using natDegree_X_pow_sub_C (n := N) (r := (1 : F))
  have he := congrArg (aeval (w / q)) (Polynomial.Splits.eq_prod_roots_of_monic hs hm)
  rw [map_multiset_prod, Multiset.map_map] at he
  simp only [Function.comp_def, map_sub, aeval_X, aeval_C, map_pow, map_one] at he
  have : (((X ^ N - 1 : F[X]).roots).map (fun ζ => w - algebraMap F M ζ * q)) =
      (((X ^ N - 1 : F[X]).roots).map (fun ζ => q * (w / q - algebraMap F M ζ))) := by
    congr 1; funext ζ; field_simp
  rw [this, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hcard, ← he]
  rw [div_pow, mul_sub, mul_div_cancel₀ _ (pow_ne_zero N hq), mul_one]

theorem pow_card_le_multiset_prod₄ (s : Multiset ℝ) (μ : ℝ) (hμ : 0 ≤ μ) (h : ∀ x ∈ s, μ ≤ x) :
    μ ^ Multiset.card s ≤ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, Multiset.prod_cons, pow_succ, mul_comm]
    have ha := h a (Multiset.mem_cons_self a s)
    have hs := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    exact mul_le_mul ha hs (pow_nonneg hμ _) (hμ.trans ha)

theorem exists_min_pow_le_abv_pow_sub_pow {F M : Type} [Field F] [IsAlgClosed F] [Field M] [Algebra F M]
    (v : AbsoluteValue M ℝ) (hv : IsNonarchimedean v) (N : ℕ) (hN : 0 < N) :
    ∃ c : ℝ, 0 < c ∧ ∀ w q : M, v q = 1 → ∃ ζ ∈ (X ^ N - 1 : F[X]).roots,
      (min (v (w - algebraMap F M ζ * q)) c) ^ N ≤ v (w ^ N - q ^ N) := by
  classical
  set R := (X ^ N - 1 : F[X]).roots with hR
  have hs : (X ^ N - 1 : F[X]).Splits := IsAlgClosed.splits _
  have hcard : Multiset.card R = N := by
    rw [hR, ← Polynomial.Splits.natDegree_eq_card_roots hs]
    simpa using natDegree_X_pow_sub_C (n := N) (r := (1 : F))
  set P := (R.toFinset ×ˢ R.toFinset).filter (fun p : F × F => p.1 ≠ p.2) with hP
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ p ∈ P, c ≤ v (algebraMap F M (p.1 - p.2)) := by
    by_cases hne : P.Nonempty
    · obtain ⟨p0, hp0, hmin⟩ := P.exists_min_image (fun p => v (algebraMap F M (p.1 - p.2))) hne
      refine ⟨_, ?_, hmin⟩
      have : p0.1 ≠ p0.2 := (Finset.mem_filter.mp hp0).2
      apply v.pos
      rw [map_sub]; exact sub_ne_zero.mpr fun h => this ((algebraMap F M).injective h)
    · exact ⟨1, one_pos, fun p hp => absurd ⟨p, hp⟩ hne⟩
  refine ⟨c, hc0, fun w q hq => ?_⟩
  have hq0 : q ≠ 0 := by intro h; rw [h, AbsoluteValue.map_zero] at hq; exact zero_ne_one hq
  have hRne : R.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty]; intro h; rw [h] at hcard; simp at hcard; omega
  set g : F → ℝ := fun ζ => v (w - algebraMap F M ζ * q) with hg
  obtain ⟨ζ0, hζ0, hmin⟩ := R.toFinset.exists_min_image g hRne
  refine ⟨ζ0, Multiset.mem_toFinset.mp hζ0, ?_⟩
  rw [pow_sub_pow_eq_prod_roots (F := F) N hN w q hq0, map_multiset_prod, Multiset.map_map]
  have := pow_card_le_multiset_prod₄ (R.map (v ∘ fun ζ => w - algebraMap F M ζ * q)) (min (g ζ0) c)
    (le_min (v.nonneg _) hc0.le) ?_
  · rwa [Multiset.card_map, hcard] at this
  intro x hx
  obtain ⟨ζ, hζ, rfl⟩ := Multiset.mem_map.mp hx
  by_cases he : ζ = ζ0
  · rw [he]; exact min_le_left _ _
  · refine (min_le_right _ _).trans ?_
    have hp : (ζ0, ζ) ∈ P := by
      rw [hP, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hζ0, Multiset.mem_toFinset.mpr hζ⟩, Ne.symm he⟩
    have h1 := hc _ hp
    have h2 : algebraMap F M (ζ0 - ζ) * q = (w - algebraMap F M ζ * q) - (w - algebraMap F M ζ0 * q) := by
      rw [map_sub]; ring
    have h3 : v (algebraMap F M (ζ0 - ζ)) = v ((w - algebraMap F M ζ * q) - (w - algebraMap F M ζ0 * q)) := by
      rw [← h2, AbsoluteValue.map_mul, hq, mul_one]
    have h4 : v ((w - algebraMap F M ζ * q) - (w - algebraMap F M ζ0 * q)) ≤ g ζ := by
      rw [sub_eq_add_neg]
      refine (hv _ _).trans (max_le le_rfl ?_)
      rw [AbsoluteValue.map_neg]; exact hmin ζ (Multiset.mem_toFinset.mpr hζ)
    simp only [Function.comp]
    exact h1.trans (h3 ▸ h4)

end PadicSections.G.SectionDatumSenTheory
