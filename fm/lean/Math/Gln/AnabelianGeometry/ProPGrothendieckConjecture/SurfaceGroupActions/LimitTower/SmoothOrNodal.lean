import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.Statement

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open ProPGrothendieck.SurfaceActionLimitTower.A Polynomial
theorem exists_place_value_eq_of_transcendental {k Ω C : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] [NormedField C] (ι : k →+* C) {t : Ω} (ht : Transcendental k t) (c : k) :
    ∃ V : ValuationSubring Ω, IsPlaceTrivialOnConstants k V ∧ t ∈ V ∧ vl ι t V = ι c := by
  set u := t - algebraMap k Ω c with hu
  have h1 : Transcendental k u := fun h => ht (by simpa [hu] using h.add (isAlgebraic_algebraMap c))
  have h0 : u ≠ 0 := fun h => h1 (h ▸ isAlgebraic_zero)
  let A : Subring Ω := (aeval (R := k) u).range.toSubring
  obtain ⟨V, hA, hV⟩ := Ideal.image_subset_nonunits_valuationSubring (A := A) (Ideal.span {⟨u, X, aeval_X u⟩}) fun h => by
    obtain ⟨⟨_, P, rfl⟩, e⟩ := (Ideal.span_singleton_eq_top.1 h).exists_left_inv
    have e' : aeval u P * u = 1 := congrArg Subtype.val e
    have h2 : P * X = 1 := transcendental_iff_injective.1 h1 (by simpa using e')
    simpa using congrArg (eval 0) h2
  have hk : ∀ a : k, algebraMap k Ω a ∈ V := fun a => hA ⟨Polynomial.C a, aeval_C u a⟩
  have hv : V.valuation u < 1 := V.mem_nonunits_iff.1 (hV ⟨_, Ideal.subset_span rfl, rfl⟩)
  have hn : ∀ z : Ω, z ≠ 0 → V.valuation z < 1 → z⁻¹ ∉ V := fun z z0 hz m => by
    have := mul_lt_one_of_lt_of_le hz ((V.valuation_le_one_iff _).2 m)
    rw [← map_mul, mul_inv_cancel₀ z0, map_one] at this
    exact lt_irrefl _ this
  refine ⟨V, ⟨fun h => hn u h0 hv (h ▸ trivial), fun x hx => ?_⟩, ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := minpoly.mem_range_of_degree_eq_one k _ (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hx.isIntegral))
    exact hk a
  · simpa [hu] using add_mem ((V.valuation_le_one_iff _).1 hv.le) (hk c)
  · have h : ∃ c : k, V.valuation (t - algebraMap k Ω c) < 1 := ⟨c, hv⟩
    rw [vl, dif_pos h]
    refine congrArg ι (by_contra fun hc => hn (algebraMap k Ω (h.choose - c)) (by simpa [sub_eq_zero] using hc) ?_ (map_inv₀ (algebraMap k Ω) _ ▸ hk _))
    have := V.valuation.map_sub_lt hv h.choose_spec
    rwa [hu, sub_sub_sub_cancel_left, ← map_sub] at this

theorem end_of : limitTowerSmoothCase → allNodalCase → allTowerConclusion := by
  intro hS hN p _ k _ _ _ Q _ _ _ _ _ _ g a b F0 E _ _ _ _ _ _ _ _ j π κ h1 h2 h3 h4 h5 h6 h7 h8 h9 _ ι t _ σ G _ _ r κ' h R B ρ F
    e1 e2 e3 e4 e5 e6 ho hf
  by_contra hc
  have c1 := not_not.1 (mt (hS p k Q a b F0 E j π κ h1 h2 h3 h4 h5 h6 h7 h8 h9 ι t σ G r κ' h R B ρ F e1 e2 e3 e4 e5 e6) hc)
  have c2 := not_not.1 (mt (hN p k Q a b F0 E j π κ h1 h2 h3 h4 h5 h6 h7 h8 h9 ι t σ G r κ' h R B ρ F e1 e2 e3 e4 e5 e6) (not_not.2 hf))
  have c3 := ((c1.union c2).union (Set.countable_iUnion fun l => (B l).countable_toSet)).preimage_of_injOn ι.injective.injOn
  have : Uncountable (PadicAlgCl p) := Cardinal.aleph0_lt_mk_iff.1
    (Cardinal.aleph0_lt_continuum.trans_le (continuum_le_cardinal_of_module ℚ_[p] _))
  refine Set.not_countable_univ (c3.mono fun c _ => ?_)
  obtain ⟨V, v1, v2, v3⟩ := exists_place_value_eq_of_transcendental ι e2 c
  refine or_iff_not_imp_right.2 fun hB => ?_
  have hV : V ∈ ⋂ l, PlacesOffFiniteSet ι t (B l) := Set.mem_iInter.2 fun l => ⟨v1, v2, fun m => hB (Set.mem_iUnion.2 ⟨l, v3 ▸ m⟩)⟩
  exact (ho hV).imp (fun m => ⟨V, ⟨m, hV⟩, v3⟩) fun m => ⟨V, ⟨m, hV⟩, v3⟩
end ProPGrothendieck.SurfaceActionLimitTower.C
