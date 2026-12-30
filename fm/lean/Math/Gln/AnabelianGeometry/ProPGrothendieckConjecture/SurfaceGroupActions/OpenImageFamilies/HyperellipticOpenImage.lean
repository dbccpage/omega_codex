import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.GaussPoint
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.HyperellipticExamples.EveryGenusOccurs

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence Polynomial
open ProPGrothendieck.NodalCurveReduction (CoordinatisedFunctionField IsResidueMap₂ Fa)
open scoped Pointwise Matrix Classical
theorem eo_inv_insert_zero {k L : Type} [Field k] [Field L] [Algebra k L] {x : L} {B : Finset k} (h : IsUnramifiedOutside₄ x B) : IsUnramifiedOutside₄ x⁻¹ (insert 0 (B.image (·⁻¹))) := by
  refine ⟨fun a => h.1 (IsAlgebraic.inv_iff.1 a), fun P a ha h1 z hz => ?_⟩
  have a0 : a ≠ 0 := fun e => ha (by simp [e])
  have aB : a⁻¹ ∉ B := fun e => ha (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨_, e, inv_inv a⟩))
  have x0 : x ≠ 0 := fun e => h.1 (e ▸ isAlgebraic_zero)
  have A0 : algebraMap k L a ≠ 0 := by simpa using a0
  have va : P.1.valuation (algebraMap k L a) = 1 := by
    have h1 := (P.1.valuation_le_one_iff _).2 (P.2.1 a)
    have h2 := (P.1.valuation_le_one_iff _).2 (P.2.1 a⁻¹)
    rw [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa using a0))] at h2
    exact le_antisymm h1 h2
  have vx : P.1.valuation x = 1 := by
    have := Valuation.map_add_eq_of_lt_right P.1.valuation (va ▸ h1 : _ < P.1.valuation (algebraMap k L a))
    rwa [sub_add_cancel, va, map_inv₀, inv_eq_one] at this
  have e : P.1.valuation (x - algebraMap k L a⁻¹) = P.1.valuation (x⁻¹ - algebraMap k L a) := by
    have : x - algebraMap k L a⁻¹ = -(x⁻¹ - algebraMap k L a) * x * (algebraMap k L a)⁻¹ := by
      rw [map_inv₀]; field_simp; ring
    rw [this, map_mul, map_mul, map_inv₀, va, vx, Valuation.map_neg]; simp
  rw [← e] at h1 ⊢
  exact h.2 P _ aB h1 z hz

theorem eo_X_of_not_isSquare {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] {q : k[X]} {y : F} {B : Finset k} (hB : ∀ a ∉ B, q.eval a ≠ 0)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) q)) (hQ : ∀ r : RatFunc k, r ^ 2 ≠ algebraMap k[X] (RatFunc k) q)
    (htop : (RatFunc k)⟮y⟯ = ⊤) : IsUnramifiedOutside₄ (algebraMap (RatFunc k) F RatFunc.X) B := by
  refine ⟨(transcendental_algebraMap_iff (algebraMap (RatFunc k) F).injective).2 RatFunc.transcendental_X, fun P a ha h1 => ?_⟩
  obtain ⟨V, hV⟩ := (FunctionFieldAdelesRiemannRoch.fund (k := k) (F := RatFunc k) F).1 P
  have t0 : (RatFunc.X - algebraMap k (RatFunc k) a) ≠ 0 := fun e => RatFunc.transcendental_X (K := k) (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap a)
  rw [IsScalarTower.algebraMap_apply k (RatFunc k) F, ← map_sub] at h1 ⊢
  have s0 := (_root_.map_ne_zero (algebraMap (RatFunc k) F)).2 t0
  have h2 := (FunctionFieldAdelesRiemannRoch.in_one_le_iff P s0).1 (((FunctionFieldAdelesRiemannRoch.val_lt_one_iff P _).1 h1).resolve_left s0)
  rw [← map_inv₀, ← ValuationSubring.mem_comap, ← ValuationSubring.mem_comap, hV] at h2
  have h3 : 0 < FunctionFieldAdelesRiemannRoch.ord V (RatFunc.X - algebraMap k (RatFunc k) a) := (FunctionFieldAdelesRiemannRoch.in_one_le_iff V t0).2 h2
  have h4 := (FunctionFieldAdelesRiemannRoch.in_ord_aeval_unit V h3 (hB a ha)).2
  rw [FunctionFieldAdelesRiemannRoch.in_aeval_X] at h4
  exact (FunctionFieldAdelesRiemannRoch.isUnif_of_ord P (FunctionFieldAdelesRiemannRoch.in_unram hy hQ htop hV (FunctionFieldAdelesRiemannRoch.isUnif_of_ord V (FunctionFieldAdelesRiemannRoch.in_zero h3).1) 0 (by simpa using h4))).2.2

theorem hyperellipticCurveExists_holds : HyperellipticCurveExists := by
  intro k _ _ _ g B hB _
  obtain ⟨q, hq⟩ : ∃ q : k[X], q = ∏ b ∈ B, (X - C b) := ⟨_, rfl⟩
  have hd : q.natDegree = 2 * g + 1 := by rw [hq, natDegree_finsetProd_X_sub_C_eq_card, hB]
  have hsep : q.Separable := hq ▸ separable_prod_X_sub_C_iff'.2 fun _ _ _ _ e => e
  have hirr := FunctionFieldAdelesRiemannRoch.in_irred hd
  have hQ := FunctionFieldAdelesRiemannRoch.in_no_sqrt hd
  have := Fact.mk hirr
  let F := AdjoinRoot (X ^ 2 - C (algebraMap k[X] (RatFunc k) q))
  have : FiniteDimensional (RatFunc k) F := (AdjoinRoot.powerBasis hirr.ne_zero).finite
  have hy := FunctionFieldAdelesRiemannRoch.in_root_sq (algebraMap k[X] (RatFunc k) q)
  have ht := FunctionFieldAdelesRiemannRoch.in_root_top (algebraMap k[X] (RatFunc k) q)
  have eo : IsUnramifiedOutside₄ (algebraMap (RatFunc k) F RatFunc.X) B := eo_X_of_not_isSquare (fun a ha => by
    rw [hq, eval_prod]; exact Finset.prod_ne_zero_iff.2 fun b hb => by simpa [sub_eq_zero] using fun e : a = b => ha (e ▸ hb)) hy hQ ht
  have ex : k⟮algebraMap (RatFunc k) F RatFunc.X⟯ = (⊥ : IntermediateField (RatFunc k) F).restrictScalars k := by
    have := adjoin_map k {(RatFunc.X : RatFunc k)} (IsScalarTower.toAlgHom k (RatFunc k) F)
    rw [RatFunc.adjoin_X, Set.image_singleton] at this
    refine this.symm.trans (IntermediateField.ext fun z => ?_)
    simp [mem_bot]
  refine ⟨F, inferInstance, inferInstance, algebraMap (RatFunc k) F RatFunc.X, AdjoinRoot.root _, ⟨_, this, inferInstance, FunctionFieldAdelesRiemannRoch.in_main hsep hd hy ht⟩,
    FunctionFieldAdelesRiemannRoch.in_y_ne hy hQ, ?_, ?_, ?_, eo, eo_inv_insert_zero eo, fun σ u hσ => ?_⟩
  · rw [hy.trans (congrArg (fun r => algebraMap (RatFunc k) F (algebraMap k[X] _ r)) hq), map_prod, map_prod]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [map_sub, map_sub, RatFunc.algebraMap_X, IsScalarTower.algebraMap_apply k (RatFunc k) F, RatFunc.algebraMap_C]; rfl
  · refine eq_top_iff.2 fun z _ => ?_
    have hz : z ∈ (RatFunc k)⟮AdjoinRoot.root (X ^ 2 - C (algebraMap k[X] (RatFunc k) q))⟯ := ht ▸ mem_top
    refine adjoin_induction _ (p := fun z _ => z ∈ k⟮algebraMap (RatFunc k) F RatFunc.X, AdjoinRoot.root _⟯) (fun w hw => subset_adjoin _ _ (Or.inr hw)) (fun r => ?_)
      (fun _ _ _ _ => add_mem) (fun _ _ => inv_mem) (fun _ _ _ _ => mul_mem) hz
    refine adjoin.mono k {algebraMap (RatFunc k) F RatFunc.X} _ (by simp) ?_
    rw [ex]; exact ⟨r, rfl⟩
  · rw [ex]; exact (finrank_bot' (F := RatFunc k) (E := F)).trans (FunctionFieldAdelesRiemannRoch.in_finrank hy hQ ht)
  · let s : RatFunc k ≃+* RatFunc k := IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv σ)
    have hs : ∀ f : k[X], s (algebraMap k[X] _ f) = algebraMap k[X] _ (f.map σ) := fun f => IsFractionRing.ringEquivOfRingEquiv_algebraMap _ f
    have sq : q.map (σ : k →+* k) = q := by
      rw [hq, Polynomial.map_prod]; exact Finset.prod_congr rfl fun b hb => by simp [hσ b hb]
    have as : Associated ((X ^ 2 - C (algebraMap k[X] (RatFunc k) q)).map (s : RatFunc k →+* RatFunc k)) (X ^ 2 - C (algebraMap k[X] (RatFunc k) q)) := Associated.of_eq (by simp [hs, sq])
    let θ : F ≃+* F := AdjoinRoot.mapRingEquiv s _ _ as
    have h1 : ∀ r, θ (algebraMap (RatFunc k) F r) = algebraMap (RatFunc k) F (s r) := fun r => AdjoinRoot.map_of _ _ _ as.symm.dvd r
    have h2 : θ (AdjoinRoot.root _) = AdjoinRoot.root _ := AdjoinRoot.map_root _ _ _ as.symm.dvd
    have h3 : ∀ a, θ (algebraMap k F a) = algebraMap (RatFunc k) F (algebraMap k _ (σ a)) := fun a => by
      rw [IsScalarTower.algebraMap_apply k (RatFunc k) F, h1, IsScalarTower.algebraMap_apply k k[X] (RatFunc k), hs, IsScalarTower.algebraMap_apply k k[X] (RatFunc k)]; simp
    have h4 : θ (algebraMap (RatFunc k) F RatFunc.X) = algebraMap (RatFunc k) F RatFunc.X := by
      rw [h1, ← RatFunc.algebraMap_X, hs, map_X]
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨θ, fun a => by rw [h3, ← IsScalarTower.algebraMap_apply], h4, by simpa using h2⟩
    · obtain ⟨φ, b, hφ⟩ := FunctionFieldAdelesRiemannRoch.in_phi hy hQ ht
      refine ⟨θ.trans (RingEquiv.ofBijective φ b), fun a => ?_, ?_, ?_⟩
      · change φ (θ _) = _
        rw [h3, φ.commutes, ← IsScalarTower.algebraMap_apply]
      · change φ (θ _) = _
        rw [h4, φ.commutes]
      · change φ (θ _) = _
        rw [h2, hφ]; simp
end ProPGrothendieck.SurfaceActionWeightCriterion
