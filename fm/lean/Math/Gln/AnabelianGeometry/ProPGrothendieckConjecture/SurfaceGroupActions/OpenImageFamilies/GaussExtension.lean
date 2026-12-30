import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.FiniteBranchPoints
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.Prolongation

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence Polynomial
open ProPGrothendieck.NodalCurveReduction (CoordinatisedFunctionField IsResidueMap₂ Fa)
open scoped Pointwise Matrix Classical
theorem liesOverGaussPoint_inv {k L : Type} [Field k] [Field L] [Algebra k L] {O : ValuationSubring k} {x : L} {R : ValuationSubring L} (h : LiesOverGaussPoint O x R) : LiesOverGaussPoint O x⁻¹ R := by
  refine ⟨h.1, fun a ha => ?_⟩
  have h1 : R.valuation x = 1 := by simpa using h.2 0 O.zero_mem
  have h0 : x ≠ 0 := fun e => by simp [e] at h1
  by_cases h2 : O.valuation a < 1
  · rw [Valuation.map_sub_eq_of_lt_left, map_inv₀, h1, inv_one]
    rw [map_inv₀, h1, inv_one]
    exact (valuation_map_lt_one_iff_of_mem_iff₂ h.1 a).2 h2
  · have h3 := (valuation_map_eq_one_iff h.1 a).2 (le_antisymm ((O.valuation_le_one_iff a).2 ha) (not_lt.1 h2))
    rw [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, not_or, not_not] at h2
    have h4 := (_root_.map_ne_zero (algebraMap k L)).2 h2.1
    have e : x⁻¹ - algebraMap k L a = -(x⁻¹ * algebraMap k L a * (x - algebraMap k L a⁻¹)) := by
      rw [map_inv₀]; field_simp; ring
    rw [e, Valuation.map_neg, map_mul, map_mul, map_inv₀, h1, h3, h.2 _ h2.2]; simp
theorem transcendental_of_liesOverGaussPoint {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] {O : ValuationSubring k} {x : L} {R : ValuationSubring L} (h : LiesOverGaussPoint O x R) :
    Transcendental k x := fun ha => by
  obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one k x (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible ha.isIntegral))
  have h1 := h.2 c ((h.1 c).1 ((R.valuation_le_one_iff _).1 (by simpa using (h.2 0 O.zero_mem).le)))
  simp at h1
theorem gaussPointExtension_of_towerLevelFields : ProPGrothendieck.SurfaceActionWeightCriterion.G0 → ProPGrothendieck.SurfaceActionWeightCriterion.V0 → ProPGrothendieck.SurfaceActionWeightCriterion.TowerLevelFields → ProPGrothendieck.SurfaceActionWeightCriterion.GaussPointExtension := by
  intro ⟨_, g0, g1, _⟩ v0 lv p _ Y k _ _ _ T hF k₀ _ _ _ O π x hπ hx
  refine ⟨fun ht => ?_, fun R hR => ⟨transcendental_of_liesOverGaussPoint hR, liesOverGaussPoint_inv hR, fun d hd => T.inj ?_, fun N R' h => ?_⟩⟩
  · obtain ⟨M, i, -, rfl, -⟩ := lv p Y k T hF x hx ht ⊤
    obtain ⟨Φ⟩ := g0 k k₀ O π hπ M Unit (fun _ => 0) (fun _ => 1) fun _ => one_ne_zero
    obtain ⟨v, -⟩ := (g1 k k₀ O π hπ M Unit _ _ Φ fun _ => one_ne_zero).1 ()
    obtain ⟨R, h⟩ := NodalCurveReduction.exists_valuationSubring_prolongation (i : M.F →+* T.KK) (Φ.R v)
    exact ⟨R, (gs_map_iff h i.commutes O M.x).2 ((ga_zero_one_iff_gs O M _).1 (Φ.ga v))⟩
  · ext z
    obtain ⟨N, hN⟩ := exists_openNormalSubgroup_fixes T.lin.2 z
    obtain ⟨M, i, hi, rfl, -⟩ := lv p Y k T hF x hx (transcendental_of_liesOverGaussPoint hR) N.toOpenSubgroup
    obtain ⟨Φ⟩ := g0 k k₀ O π hπ M Unit (fun _ => 0) (fun _ => 1) fun _ => one_ne_zero
    have hm : ∀ w, (∃ f, i f = w) ↔ ∀ c ∈ N, T.af c w = w := fun w => (AlgHom.mem_fieldRange.symm.trans (SetLike.ext_iff.1 hi w)).trans (tower_mem_fixedField_iff T N.toSubgroup w)
    obtain ⟨v, ⟨-, hv⟩, -⟩ := Φ.all () (R.comap i) ((ga_zero_one_iff_gs O M _).2 ((gs_map_iff (e := (i : M.F →+* T.KK)) (fun _ => Iff.rfl) i.commutes O M.x).1 hR))
    have h1 : ∀ f, ∃ g, i g = T.af d (i f) := fun f => (hm _).2 fun c hc => by
      have := (hm _).1 ⟨f, rfl⟩ _ (N.isNormal'.conj_mem' c hc d)
      rw [← RingAut.mul_apply, ← map_mul, show c * d = d * (d⁻¹ * c * d) by group, map_mul, RingAut.mul_apply, this]
    choose g hg using h1
    have hj : Function.Injective i := i.toRingHom.injective
    have h2 : ∀ u, T.af d (i (algebraMap (RatFunc k) M.F u)) = i (algebraMap (RatFunc k) M.F u) := fun u => by
      have h3 : ∀ q : k[X], T.af d (i (algebraMap (RatFunc k) M.F (algebraMap _ _ q))) = i (algebraMap (RatFunc k) M.F (algebraMap _ _ q)) := fun q => by
        induction q using Polynomial.induction_on with
        | C a => rw [RatFunc.algebraMap_C, NodalCurveReduction.algebraMap_ratFunc_C_eq_const₂, i.commutes, T.lin.1]
        | add q q' h h' => simp only [map_add, h, h']
        | monomial n a h => rw [pow_succ, ← mul_assoc, map_mul, map_mul, map_mul, map_mul, h, RatFunc.algebraMap_X]; exact congrArg _ ((tower_mem_fixedField_top_iff T _).1 hx d)
      rw [← u.num_div_denom]
      simp only [map_div₀, h3]
    let γ : M.F →ₐ[RatFunc k] M.F :=
      { toFun := g, map_one' := hj (by simp [hg]), map_zero' := hj (by simp [hg]), map_mul' := fun a b => hj (by simp [hg]), map_add' := fun a b => hj (by simp [hg])
        commutes' := fun u => hj (by rw [hg, h2]) }
    have h4 := (v0 k k₀ O π hπ M Unit _ _ Φ (fun _ => one_ne_zero) v).1 (AlgEquiv.ofBijective γ (Algebra.IsAlgebraic.algHom_bijective γ)) fun f hf => by
      rw [hv] at hf ⊢
      refine (valuation_map_lt_one_iff_of_mem_iff₂ (e := (i : M.F →+* T.KK)) (V := R) (fun _ => Iff.rfl) _).1 ?_
      have := hd _ hf
      rwa [RingHom.coe_coe, ← hg, ← map_sub] at this
    obtain ⟨f, rfl⟩ := (hm z).2 hN
    rw [← hg, map_one]
    exact congrArg i (congrArg (· f) h4)
  · have key : ∀ E F : IntermediateField k T.KK, E ≤ F → IsGalois E T.KK → (∀ z ∈ F, z ∈ R' ↔ z ∈ R) →
        ∃ γ : T.KK ≃+* T.KK, (∀ z ∈ F, γ z = z) ∧ ∀ z, γ z ∈ R' ↔ z ∈ R := fun E F hle hG h => by
      let _ : Algebra E F := (inclusion hle).toRingHom.toAlgebra
      have : IsScalarTower E F T.KK := IsScalarTower.of_algebraMap_eq fun _ => rfl
      have : IsGalois F T.KK := IsGalois.tower_top_of_isGalois E _ _
      obtain ⟨γ, hγ⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := F) R R' (SetLike.ext fun z : F => (h z z.2).symm)
      exact ⟨γ.toRingEquiv, fun z hz => γ.commutes ⟨z, hz⟩, hγ⟩
    obtain ⟨γ, hf, hγ⟩ := key _ _ (tower_fixedField_top_le T N) (tower_isGalois_fixedField_top T) h
    obtain ⟨d, hd, e⟩ := exists_mem_closed_subgroup_eq_of_fixes T.lin.2 N.toSubgroup N.isClosed γ fun z hz => hf z ((tower_mem_fixedField_iff T _ z).2 hz)
    exact ⟨d, hd, fun z => by rw [e]; exact hγ z⟩
end ProPGrothendieck.SurfaceActionWeightCriterion
