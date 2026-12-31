import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineQuotient.CanonicalGenerators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.UnramifiedProPExtension.ValuationRings
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineQuotient.InertiaClosure

namespace AbsoluteGrothendieck.LocalLinesDensityOne.In
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia AbsoluteGrothendieck.CurveSurfaceGroup AbsoluteGrothendieck.ResiduesAndForms.C.Res
noncomputable section
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] [CharZero K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]

omit [CharZero K] in
theorem not_mem_placeAtInfty_X {O : ValuationSubring Ω} (h : AtI K O) :
    (RatFunc.X : RatFunc (AA K Ω)) ∉ (pl O h.1 (comap_ne_top_of_place_at_infinity h)).1 := by
  show ¬ (RatFunc.X ∈ O.comap _)
  rw [ValuationSubring.mem_comap, ge_phi_X]; exact h.2

theorem ord_placeAtInfty_X_neg {O : ValuationSubring Ω} (h : AtI K O) :
    FunctionFieldAdelesRiemannRoch.ord (pl O h.1 (comap_ne_top_of_place_at_infinity h)) (RatFunc.X : RatFunc (AA K Ω)) < 0 := by
  have := not_mem_placeAtInfty_X h
  rw [FunctionFieldAdelesRiemannRoch.mem_iff_ord] at this; omega

theorem isUnif_placeAtInfty_inv_X {O : ValuationSubring Ω} (h : AtI K O) :
    IsUnif (pl O h.1 (comap_ne_top_of_place_at_infinity h)) (RatFunc.X : RatFunc (AA K Ω))⁻¹ := by
  apply FunctionFieldAdelesRiemannRoch.isUnif_of_ord
  rw [FunctionFieldAdelesRiemannRoch.ord_inv, (FunctionFieldAdelesRiemannRoch.in_pole (ord_placeAtInfty_X_neg h)).1, neg_neg]

theorem placeAtInfty_eq {O O' : ValuationSubring Ω} (h : AtI K O) (h' : AtI K O') :
    pl O h.1 (comap_ne_top_of_place_at_infinity h) = pl O' h'.1 (comap_ne_top_of_place_at_infinity h') := by
  by_contra hne
  have := (FunctionFieldAdelesRiemannRoch.in_pole (ord_placeAtInfty_X_neg h)).2 _ (Ne.symm hne)
  have := ord_placeAtInfty_X_neg h'
  omega

omit [CharZero K] in
theorem constant_mem_of_comap_eq_place {O : ValuationSubring Ω} (hO : ∀ f : RatFunc (AA K Ω), algebraMap (RatFunc (AA K Ω)) Ω f ∈ O ↔
    f ∈ O.comap (algebraMap (RatFunc (AA K Ω)) Ω)) {V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place (AA K Ω) (RatFunc (AA K Ω))}
    (hV : O.comap (algebraMap (RatFunc (AA K Ω)) Ω) = V.1) (c : K) : algebraMap K Ω c ∈ O := by
  have e : algebraMap K Ω c = algebraMap (RatFunc (AA K Ω)) Ω
      (algebraMap (AA K Ω) (RatFunc (AA K Ω)) (algebraMap K (AA K Ω) c)) := by
    rw [← IsScalarTower.algebraMap_apply (AA K Ω) (RatFunc (AA K Ω)) Ω,
      ← IsScalarTower.algebraMap_apply K (AA K Ω) Ω]
  rw [e, hO, hV]; exact V.2.1 _

theorem exists_place_over_point₂ (b : K) : ∃ O : ValuationSubring Ω, IsPlaceOverPoint K O (algebraMap K Ω b) := by
  obtain ⟨V, hV⟩ := FunctionFieldAdelesRiemannRoch.in_exists_zero (k := AA K Ω) (algebraMap K (AA K Ω) b)
  obtain ⟨O, hO⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.exists_valuationSubring_comap_eq₂ (M := RatFunc (AA K Ω)) (Ω := Ω) V.1
  have hm : ∀ f : RatFunc (AA K Ω), algebraMap (RatFunc (AA K Ω)) Ω f ∈ O ↔
      f ∈ O.comap (algebraMap (RatFunc (AA K Ω)) Ω) := fun f => Iff.rfl
  refine ⟨O, isAlgebraic_algebraMap b, constant_mem_of_comap_eq_place hm hO, ?_⟩
  have e : algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω b =
      algebraMap (RatFunc (AA K Ω)) Ω (xm (algebraMap K (AA K Ω) b)) := by
    rw [algebraMap_xm_eq_X_sub, ← IsScalarTower.algebraMap_apply K (AA K Ω) Ω]
  rw [e, ValuationSubring.mem_nonunits_iff, FunctionFieldAdelesRiemannRoch.valuation_lt_one_iff_inv_not_mem₃ O ((map_ne_zero _).2 (xm_ne_zero _)), ← map_inv₀, hm, hO,
    FunctionFieldAdelesRiemannRoch.mem_iff_ord, FunctionFieldAdelesRiemannRoch.ord_inv]
  have : 0 < FunctionFieldAdelesRiemannRoch.ord V (xm (algebraMap K (AA K Ω) b)) := hV
  omega

theorem exists_place_over_infty : ∃ O : ValuationSubring Ω, AtI K O := by
  obtain ⟨V, hV⟩ := FunctionFieldAdelesRiemannRoch.in_exists_pole (k := AA K Ω) FunctionFieldAdelesRiemannRoch.in_X_trans RatFunc.adjoin_X
  obtain ⟨O, hO⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.exists_valuationSubring_comap_eq₂ (M := RatFunc (AA K Ω)) (Ω := Ω) V.1
  have hm : ∀ f : RatFunc (AA K Ω), algebraMap (RatFunc (AA K Ω)) Ω f ∈ O ↔
      f ∈ O.comap (algebraMap (RatFunc (AA K Ω)) Ω) := fun f => Iff.rfl
  refine ⟨O, constant_mem_of_comap_eq_place hm hO, ?_⟩
  show tt K Ω ∉ O
  rw [← ge_phi_X, hm, hO, FunctionFieldAdelesRiemannRoch.mem_iff_ord]; omega

theorem exists_decomposition_infty_eq_on_algebraic {O : ValuationSubring Ω} (h : AtI K O) (τ : Ω ≃ₐ[RatFunc K] Ω) :
    ∃ δ : Ω ≃ₐ[RatFunc K] Ω, (∀ z : Ω, z ∈ O ↔ δ z ∈ O) ∧ ∀ z : Ω, IsAlgebraic K z → δ z = τ z := by
  let O' : ValuationSubring Ω := O.comap (τ : Ω →+* Ω)
  have hO' : ∀ z, z ∈ O' ↔ τ z ∈ O := fun z => Iff.rfl
  have h' : AtI K O' := ⟨fun c => by rw [hO', cl_K]; exact h.1 c, by rw [hO', AlgEquiv.commutes]; exact h.2⟩
  have heq := congrArg Subtype.val (placeAtInfty_eq h h')
  have := ge_gal (K := K) (Ω := Ω)
  obtain ⟨g, hg⟩ := FunctionFieldAdelesRiemannRoch.valuationSubring_conj_of_isGalois (L := RatFunc (AA K Ω)) O O' fun x => by
    rw [← ValuationSubring.mem_comap, ← ValuationSubring.mem_comap]
    exact Iff.of_eq (congrArg (x ∈ ·) heq)
  refine ⟨τ * iota K Ω g, fun z => ?_, fun z hz => ?_⟩
  · rw [AlgEquiv.mul_apply, ge_iota_apply, ← hO', ← hg]
  · rw [AlgEquiv.mul_apply, ge_iota_geo g z hz]

end
end AbsoluteGrothendieck.LocalLinesDensityOne.In
