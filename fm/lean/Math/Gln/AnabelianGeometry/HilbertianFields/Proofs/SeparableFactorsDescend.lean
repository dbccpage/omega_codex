import Mathlib
set_option autoImplicit false

namespace HilbertianFields.HilbertianProofs.PrimaryExtension
open Polynomial

theorem mem_lifts_of_monic_dvd_separable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] {f : F[X]}
    (h : ∀ x : Ω, IsSeparable F x → x ∈ (⊥ : IntermediateField F Ω)) (hs : f.Separable) {g : Polynomial Ω} (hm : g.Monic)
    (hd : g ∣ f.map (algebraMap F Ω)) : g ∈ lifts (algebraMap F Ω) := by
  classical
  have h1 : g.map (algebraMap Ω (AlgebraicClosure Ω)) ∈
      liftsRing (algebraMap (separableClosure F (AlgebraicClosure Ω)) (AlgebraicClosure Ω)) := by
    have hm' := hm.map (algebraMap Ω (AlgebraicClosure Ω))
    rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm' (IsAlgClosed.card_roots_eq_natDegree)]
    refine Subring.multiset_prod_mem _ _ fun q hq => ?_
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hq
    have hr : aeval a f = 0 := by
      obtain ⟨u, hu⟩ := hd
      have e : aeval a (f.map (algebraMap F Ω)) = 0 := by
        rw [hu, map_mul, aeval_def a g, ← eval_map, (isRoot_of_mem_roots ha).eq_zero, zero_mul]
      rwa [aeval_map_algebraMap] at e
    have sa : IsSeparable F a := hs.of_dvd (minpoly.dvd F a hr)
    exact ⟨X - C ⟨a, mem_separableClosure_iff.2 sa⟩, by simp⟩
  rw [← lifts_iff_liftsRing, lifts_iff_coeff_lifts] at h1
  refine (lifts_iff_coeff_lifts _).2 fun n => ?_
  obtain ⟨⟨y, hy⟩, e⟩ := h1 n
  rw [coeff_map] at e
  have e' : y = algebraMap Ω (AlgebraicClosure Ω) (g.coeff n) := e
  have s1 : IsSeparable F (algebraMap Ω (AlgebraicClosure Ω) (g.coeff n)) := e' ▸ mem_separableClosure_iff.1 hy
  have s2 : IsSeparable F (g.coeff n) := by
    unfold IsSeparable at s1 ⊢
    rwa [minpoly.algebraMap_eq (algebraMap Ω (AlgebraicClosure Ω)).injective] at s1
  exact IntermediateField.mem_bot.1 (h _ s2)

theorem irreducible_map_of_separably_closed_in {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (f : F[X])
    (h : ∀ x : Ω, IsSeparable F x → x ∈ (⊥ : IntermediateField F Ω)) (hi : Irreducible f) (hs : f.Separable) :
    Irreducible (f.map (algebraMap F Ω)) := by
  classical
  have nu : ¬ IsUnit (f.map (algebraMap F Ω)) := fun u => hi.not_isUnit ((isUnit_map _).1 u)
  have n0 : f.map (algebraMap F Ω) ≠ 0 := map_ne_zero hi.ne_zero
  obtain ⟨g, gm, gi, gd⟩ := exists_monic_irreducible_factor _ nu
  obtain ⟨g₀, e⟩ := (mem_lifts _).1 (mem_lifts_of_monic_dvd_separable h hs gm gd)
  have d0 : g₀ ∣ f := by rwa [← e, map_dvd_map'] at gd
  have u0 : ¬ IsUnit g₀ := fun u => gi.not_isUnit (e ▸ (isUnit_map _).2 u)
  have a0 : Associated f g₀ := (hi.dvd_iff.1 d0).resolve_left u0
  have a1 : Associated (f.map (algebraMap F Ω)) g := e ▸ a0.map (mapRingHom (algebraMap F Ω))
  exact a1.symm.irreducible gi

end HilbertianFields.HilbertianProofs.PrimaryExtension
