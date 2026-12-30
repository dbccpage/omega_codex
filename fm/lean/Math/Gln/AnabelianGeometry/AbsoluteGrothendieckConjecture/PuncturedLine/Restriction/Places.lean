import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Restriction.KummerCharacters

namespace AbsoluteGrothendieck.PuncturedLineGroup.IsRestrictionAlongEmbedding
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia AbsoluteGrothendieck.LocalLinesDensityOne.In AbsoluteGrothendieck.GenusZeroProLGluing Polynomial
noncomputable section
set_option synthInstance.maxHeartbeats 200000

variable {K : Type} [Field K] [CharZero K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]

theorem exists_place_at_point {a : Ω} (ha : IsAlgebraic K a) : ∃ O : ValuationSubring Ω, IsPlaceOverPoint K O a := by
  obtain ⟨b, rfl⟩ := ge_alg_mem ha
  obtain ⟨V, hV⟩ := FunctionFieldAdelesRiemannRoch.in_exists_zero (k := AA K Ω) b
  obtain ⟨O, hO⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.exists_valuationSubring_comap_eq₂ (M := RatFunc (AA K Ω)) (Ω := Ω) V.1
  have hm : ∀ f : RatFunc (AA K Ω), algebraMap (RatFunc (AA K Ω)) Ω f ∈ O ↔
      f ∈ O.comap (algebraMap (RatFunc (AA K Ω)) Ω) := fun f => Iff.rfl
  refine ⟨O, ha, constant_mem_of_comap_eq_place hm hO, ?_⟩
  rw [← algebraMap_xm_eq_X_sub, ValuationSubring.mem_nonunits_iff, FunctionFieldAdelesRiemannRoch.valuation_lt_one_iff_inv_not_mem₃ O ((_root_.map_ne_zero _).2 (xm_ne_zero _)), ← map_inv₀,
    hm, hO, FunctionFieldAdelesRiemannRoch.mem_iff_ord, FunctionFieldAdelesRiemannRoch.ord_inv]
  have : 0 < FunctionFieldAdelesRiemannRoch.ord V (xm b) := hV
  omega

theorem exists_geometric_conj_of_comap_eq {O O' : ValuationSubring Ω}
    (h : O.comap (algebraMap (RatFunc (AA K Ω)) Ω) = O'.comap (algebraMap (RatFunc (AA K Ω)) Ω)) :
    ∃ g ∈ Geo K Ω, ∀ z : Ω, z ∈ O ↔ g z ∈ O' := by
  have := ge_gal (K := K) (Ω := Ω)
  obtain ⟨g, hg⟩ := FunctionFieldAdelesRiemannRoch.valuationSubring_conj_of_isGalois (L := RatFunc (AA K Ω)) O O' fun x => by
    rw [← ValuationSubring.mem_comap, ← ValuationSubring.mem_comap, h]
  exact ⟨iota K Ω g, ge_iota_geo g, hg⟩

theorem exists_geometric_conj_places_at_point {O O' : ValuationSubring Ω} {a : Ω} (h : IsPlaceOverPoint K O a) (h' : IsPlaceOverPoint K O' a) :
    ∃ g ∈ Geo K Ω, ∀ z : Ω, z ∈ O ↔ g z ∈ O' := by
  obtain ⟨a1, ha1, hne, hpos, -⟩ := ge_at h
  obtain ⟨a2, ha2, hne', hpos', -⟩ := ge_at h'
  obtain rfl : a1 = a2 := (algebraMap (AA K Ω) Ω).injective (ha1.trans ha2.symm)
  exact exists_geometric_conj_of_comap_eq (congrArg Subtype.val (place_eq_of_ord_xm_pos hpos hpos'))

theorem exists_geometric_conj_places_at_infinity {O O' : ValuationSubring Ω} (h : AtI K O) (h' : AtI K O') :
    ∃ g ∈ Geo K Ω, ∀ z : Ω, z ∈ O ↔ g z ∈ O' := exists_geometric_conj_of_comap_eq (congrArg Subtype.val (placeAtInfty_eq h h'))

omit [CharZero K] [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] in
theorem inertia_conj_geometric {O O' : ValuationSubring Ω} {g γ : Ω ≃ₐ[RatFunc K] Ω} (hg : g ∈ Geo K Ω)
    (h : ∀ z : Ω, z ∈ O ↔ g z ∈ O') (hγ : Ine K O γ) : Ine K O' (g * γ * g⁻¹) := by
  refine ⟨(Geo K Ω).mul_mem ((Geo K Ω).mul_mem hg hγ.1) ((Geo K Ω).inv_mem hg), fun z => ?_⟩
  have e1 := h (g⁻¹ z)
  rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at e1
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← e1, hγ.2, h]

theorem place_at_infinity_or_at_point {O : ValuationSubring Ω} (hK : ∀ c : K, algebraMap K Ω c ∈ O) (hO : O ≠ ⊤) :
    AtI K O ∨ ∃ a : Ω, IsPlaceOverPoint K O a := by
  by_cases hX : algebraMap (RatFunc K) Ω RatFunc.X ∈ O
  swap
  · exact Or.inl ⟨hK, hX⟩
  have hne : O.comap (algebraMap (RatFunc (AA K Ω)) Ω) ≠ ⊤ := fun htop => hO (by
    have := IsAlgClosure.isAlgebraic (R := RatFunc (AA K Ω)) (K := Ω)
    refine top_unique fun z _ => ?_
    exact ge_int_mem (K := RatFunc (AA K Ω)) (fun f => by rw [← ValuationSubring.mem_comap, htop]; trivial)
      (Algebra.IsIntegral.isIntegral z))
  have h0 : 0 ≤ FunctionFieldAdelesRiemannRoch.ord (pl O hK hne) (RatFunc.X : RatFunc (AA K Ω)) := by
    rw [← FunctionFieldAdelesRiemannRoch.mem_iff_ord]
    show algebraMap (RatFunc (AA K Ω)) Ω RatFunc.X ∈ O
    rw [ge_phi_X]; exact hX
  obtain ⟨c, hc⟩ := FunctionFieldAdelesRiemannRoch.in_value _ h0
  have hinv := ((FunctionFieldAdelesRiemannRoch.in_one_le_iff _ (xm_ne_zero c)).1 hc).2
  refine Or.inr ⟨algebraMap (AA K Ω) Ω c, mem_algebraicClosure_iff.1 c.2, hK, ?_⟩
  rw [← algebraMap_xm_eq_X_sub, ValuationSubring.mem_nonunits_iff, FunctionFieldAdelesRiemannRoch.valuation_lt_one_iff_inv_not_mem₃ O ((_root_.map_ne_zero _).2 (xm_ne_zero _)), ← map_inv₀]
  exact hinv

theorem exists_ratFunc_of_geometric_fixed {z : Ω} (h : ∀ γ ∈ Geo K Ω, γ z = z) : ∃ f : RatFunc (AA K Ω), algebraMap (RatFunc (AA K Ω)) Ω f = z := by
  have := ge_gal (K := K) (Ω := Ω)
  exact (InfiniteGalois.mem_range_algebraMap_iff_fixed z).2 fun σ => h _ (ge_iota_geo σ)

theorem mem_closed_subgroup_of_fixes_fixedField (H : Subgroup (Ω ≃ₐ[RatFunc K] Ω)) (hH : IsClosed (H : Set (Ω ≃ₐ[RatFunc K] Ω)))
    {δ : Ω ≃ₐ[RatFunc K] Ω} (h : ∀ z : Ω, (∀ γ ∈ H, γ z = z) → δ z = z) : δ ∈ H := by
  have := isGalois_ratFunc_closure (K := K) (Ω := Ω)
  have e := InfiniteGalois.fixingSubgroup_fixedField (k := RatFunc K) (K := Ω) ⟨H, hH⟩
  have e' : (IntermediateField.fixedField H).fixingSubgroup = H := e
  rw [← e', IntermediateField.mem_fixingSubgroup_iff]
  exact fun z hz => h z ((IntermediateField.mem_fixedField_iff H z).1 hz)

end
end AbsoluteGrothendieck.PuncturedLineGroup.IsRestrictionAlongEmbedding
