import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.GeometricGroup.OpenSubgroupCurve
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.TripodAutomorphisms.SixMaps

noncomputable section
namespace ProPGrothendieck.Birational₂
open IntermediateField ProPGrothendieck.HyperbolicCurves ProPGrothendieck.CurvesBelowTowersStatements
theorem transcendental_and_not_mem_iff_valuation_of_tp {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {F : IntermediateField K Ω} {C : Set (ValuationSubring F)} {t : Ω} (a : F = K⟮t⟯) (h : IsThreePointSet t (a ▸ C)) :
    Transcendental K t ∧ ∀ V, IsPlaceTrivialOnConstants K V → (V.comap (algebraMap F Ω) ∉ C ↔ V.valuation (t * (1 - t)) = 1) := by subst a; exact h
theorem mem_subfield_closure_iff_mem_adjoin (w0 : W0) (X : Bd) (w y : X.T) : y ∈ Subfield.closure ({z : X.T | IsAlgebraic ℤ z} ∪ {w}) ↔ y.1 ∈ X.kb⟮w.1⟯ := by
  have a := (w0 X).2.1
  have : algebraMap X.T X.Ω '' {z : X.T | IsAlgebraic ℤ z} = Set.range (algebraMap X.kb X.Ω) := Set.ext fun x =>
    ⟨fun ⟨z, m, e⟩ => ⟨⟨_, (a _).1.1 ((isAlgebraic_int_ringHom_apply_iff (algebraMap X.T X.Ω) z).2 m)⟩, e⟩, fun ⟨z, e⟩ =>
      ⟨⟨_, (a _).2 ((a _).1.2 z.2)⟩, (isAlgebraic_int_ringHom_apply_iff (algebraMap X.T X.Ω) _).1 ((a _).1.2 z.2), e⟩⟩
  have e := (algebraMap X.T X.Ω).map_field_closure ({z : X.T | IsAlgebraic ℤ z} ∪ {w})
  rw [Set.image_union, Set.image_singleton, this, ← adjoin_toSubfield] at e
  exact ⟨fun m => e.le ⟨y, m, rfl⟩, fun m => let ⟨v, o, q⟩ := e.ge m; (Subtype.ext q : v = y) ▸ o⟩
theorem mem_of_fixed_by_geometricGroup (w0 : W0) (X : Bd) (y : X.T) (h : ∀ u : X.D, u.1 y = y) : y.1 ∈ GeometricFunctionField X.F := by
  have : CharZero X.kb := charZero_of_injective_algebraMap (algebraMap X.L _).injective
  have := isAlgebraic_constant_extension (L := X.F)
  have := isGalois_of_isAlgClosed_of_charZero (GeometricFunctionField X.F)
  obtain ⟨ρ, -, -, r0, -⟩ := klR (L := X.F) (C := X.C) (M := GeometricFunctionField X.F) isAlgebraic_algebraicClosure_iff_base (geometricFunctionFieldInclusion X.F) fun _ => rfl
  obtain ⟨x, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := GeometricFunctionField X.F) y.1).2 fun s => by
    have m : s ∈ Ge (GeometricFunctionField X.F) := (mem_Ge_iff_fixes_algebraic _ _).2 fun x a => s.commutes (algebraMap X.kb _ ⟨x, mem_algebraicClosure_iff.2 ((isAlgebraic_algebraicClosure_iff_base x).1 a)⟩)
    obtain ⟨u, q⟩ := exists_geometricGroup_restrict_eq w0 X (ρ ⟨s, m⟩)
    exact (r0 ⟨s, m⟩ _).symm.trans ((q y).symm.trans (congrArg Subtype.val (h u)))
  exact e ▸ x.2
theorem geometricIsoIsFieldIso_of_grothendieckOverSubPadicTowers (w0 : W0) (z2 : Z2) (wb : GrothendieckOverSubPadicTowers) : GeometricIsoIsFieldIso := by
  intro X Y z U V a b hU hV
  obtain ⟨θ, hθ⟩ := exists_ringEquiv_equivariant_geometricGroup w0 z2 wb X Y z U V a b hU hV
  refine ⟨θ, fun θ' => ⟨fun h => RingEquiv.ext fun x => θ.symm_apply_eq.1 (z2 X (θ'.trans θ.symm) a ⟨∅, fun g _ f y => θ.symm_apply_eq.2 ?_⟩ x), fun e => e ▸ hθ⟩, fun t s ea eb ta tb => ?_⟩
  · exact (h ⟨g, (mem_geometricGroup_iff_fixes_constants₂ _ _).2 f⟩ y).trans ((congrArg _ (θ.apply_symm_apply _).symm).trans (hθ ⟨g, (mem_geometricGroup_iff_fixes_constants₂ _ _).2 f⟩ _).symm)
  obtain ⟨t1, t2⟩ := transcendental_and_not_mem_iff_valuation_of_tp ea ta
  obtain ⟨s1, s2⟩ := transcendental_and_not_mem_iff_valuation_of_tp eb tb
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharZero Y.kb := charZero_of_injective_algebraMap (algebraMap Y.L _).injective
  have := isAlgebraic_constant_extension (L := Y.F)
  have gs : Y.kb⟮s.1⟯ = GeometricFunctionField Y.F := adjoin_algebraicClosure_eq eb.symm
  have G : ∀ w : X.T, X.L⟮w.1⟯ = X.F → Y.kb⟮(θ w).1⟯ = GeometricFunctionField Y.F := fun w e => by
    refine le_antisymm (adjoin_simple_le_iff.2 (mem_of_fixed_by_geometricGroup w0 Y _ (z.surjective.forall.2 fun u => ?_))) (gs.ge.trans (adjoin_simple_le_iff.2 ?_))
    · exact (hθ u w).symm.trans (congrArg θ (u.1.commutes ⟨w.1, e.le (mem_adjoin_simple_self _ _)⟩))
    · have m := (mem_subfield_closure_iff_mem_adjoin w0 X w _).2 ((adjoin_algebraicClosure_eq e).ge (mem_of_fixed_by_geometricGroup w0 X (θ.symm s) fun u => θ.injective (by
        rw [hθ, θ.apply_symm_apply]; exact (z u).1.commutes ⟨s.1, eb.ge (mem_adjoin_simple_self _ _)⟩)))
      have q := (θ.toRingHom.map_field_closure _).le ⟨_, m, θ.apply_symm_apply s⟩
      refine (mem_subfield_closure_iff_mem_adjoin w0 Y _ _).1 (Subfield.closure_mono ?_ q)
      rintro _ ⟨x, o | rfl, rfl⟩
      exacts [.inl ((isAlgebraic_int_ringHom_apply_iff θ.toRingHom x).2 o), .inr rfl]
  have tr : ∀ w : X.T, Transcendental X.L w.1 → Transcendental Y.kb (θ w).1 := fun w h o => h (mem_algebraicClosure_iff.1 (((w0 X).2.1 _).1.1
    ((isAlgebraic_int_ringHom_apply_iff (algebraMap X.T X.Ω) w).2 ((isAlgebraic_int_ringHom_apply_iff θ.toRingHom w).1 ((isAlgebraic_int_ringHom_apply_iff (algebraMap Y.T Y.Ω) _).1 (((w0 Y).2.1 _).1.2 (mem_algebraicClosure_iff.2 ((isAlgebraic_algebraicClosure_iff_base _).1 o))))))))
  obtain ⟨ρ, -, -, r0, -⟩ := klR (L := Y.F) (C := Y.C) (M := GeometricFunctionField Y.F) isAlgebraic_algebraicClosure_iff_base (geometricFunctionFieldInclusion Y.F) fun _ => rfl
  have six := mem_anharmonic_orbit_of_valuation_eq_one 2 (mt (isAlgebraic_algebraicClosure_iff_base _).1 s1) gs (G t ea.symm) fun V v o => by
    have v' : IsPlaceTrivialOnConstants Y.L V := ⟨v.1, fun x m => v.2 x ((isAlgebraic_algebraicClosure_iff_base x).2 m)⟩
    have W : ∀ w : X.T, Transcendental X.L w.1 → X.L⟮w.1⟯ = X.F → (∀ V : ValuationSubring X.Ω, V.valuation (t * (1 - t)) = 1 → V.valuation w = 1) → 1 ≤ V.valuation (θ w) :=
      fun w w1 w2 w3 => not_lt.1 fun l => by
      obtain ⟨r, e⟩ := IsAlgClosed.exists_pow_nat_eq w.1 two_pos
      have m : r ∈ X.T := (mem_towerField_iff_forall_fixed X r).2 (((exists_inertia_moving_root_of_coordinate 2 w1 w2).2 r e).2 X.C fun V v o => w3 V ((t2 V v).1 o))
      have e' : θ ⟨r, m⟩ ^ 2 = θ w := by rw [← map_pow]; exact congrArg θ (Subtype.ext e)
      obtain ⟨σ, σ1, σ2⟩ := ((exists_inertia_moving_root_of_coordinate 2 (tr w w1) (G w w2)).2 (θ ⟨r, m⟩).1 (congrArg Subtype.val e')).1 V v l
      exact σ2 ((r0 σ _).symm.trans ((mem_towerField_iff_forall_fixed Y _).1 (θ ⟨r, m⟩).2 (ρ σ) (Subgroup.mem_sInf.2 fun U k => k.2.2.2 V v' ((s2 V v').2 o) _ fun x i => r0 σ x ▸ σ1 x i)))
    have w1 := W t t1 ea.symm fun V v => (valuation_mul_one_sub_eq_one_iff.1 v).1
    have w2 := W t⁻¹ (transcendental_inv_and_one_sub t1).2.1 (adjoin_inv_and_one_sub_eq ea.symm).1 fun V v => (map_inv₀ V.valuation t.1).trans (by rw [(valuation_mul_one_sub_eq_one_iff.1 v).1, inv_one])
    have w3 := W (1 - t) (transcendental_inv_and_one_sub t1).2.2 (adjoin_inv_and_one_sub_eq ea.symm).2 fun V v => (valuation_mul_one_sub_eq_one_iff.1 v).2
    rw [map_inv₀, IntermediateField.coe_inv, map_inv₀, one_le_inv₀ (zero_lt_one.trans_le w1)] at w2
    rw [map_sub, map_one] at w3
    exact valuation_mul_one_sub_eq_one_iff.2 ⟨w2.antisymm w1, (V.valuation.map_sub_le (map_one _).le w2).antisymm w3⟩
  exact six.imp Subtype.ext (.imp Subtype.ext (.imp Subtype.ext (.imp Subtype.ext (.imp Subtype.ext Subtype.ext))))
end ProPGrothendieck.Birational₂
