import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.CurveFamilies
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.FiniteBranchPoints
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.Prolongation

noncomputable section
namespace ProPGrothendieck.CurveFamilyReduction
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion Polynomial IntermediateField
open ProPGrothendieck.NodalCurveReduction (CoordinatisedFunctionField IsResidueMap₂ Fa DiscTree₂ IsTreeOfFinset)
open scoped Classical
section
variable {L κ : Type} [Field L] [Field κ] {R : ValuationSubring L} {r : L → κ}
theorem exists_residue_allPlacesRational (R : ValuationSubring L) : ∃ r : L → IsLocalRing.ResidueField R, IsResidueMap₂ R r := by
  refine ⟨fun z => if h : z ∈ R then IsLocalRing.residue R ⟨z, h⟩ else 0, fun a ha b hb => ?_, fun a ha b hb => ?_, fun a ha => ?_, fun y => ?_⟩
  · rw [dif_pos ha, dif_pos hb, dif_pos (add_mem ha hb), ← map_add]; rfl
  · rw [dif_pos ha, dif_pos hb, dif_pos (mul_mem ha hb), ← map_mul]; rfl
  · rw [dif_pos ha, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  · obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
    exact ⟨a, a.2, dif_pos a.2⟩
theorem residue_inv_and_ne_zero (hr : IsResidueMap₂ R r) {z : L} (h : z ∈ R) (h' : z⁻¹ ∈ R) : r z⁻¹ = (r z)⁻¹ ∧ (z ≠ 0 → r z ≠ 0) := by
  by_cases h0 : z = 0
  · simp [h0, hr.zero]
  · have := hr.mul _ h _ h'
    rw [mul_inv_cancel₀ h0, hr.one] at this
    exact ⟨eq_inv_of_mul_eq_one_right this.symm, fun _ => left_ne_zero_of_mul_eq_one this.symm⟩
theorem exists_composite_valuationSubring₂ (hr : IsResidueMap₂ R r) (P : ValuationSubring κ) : ∃ W : ValuationSubring L, ∀ z, z ∈ W ↔ z ∈ R ∧ r z ∈ P := by
  have key : ∀ z, z ∈ (P.toSubring.comap hr.hom).map R.subtype ↔ z ∈ R ∧ r z ∈ P := fun z =>
    ⟨fun ⟨a, h, e⟩ => e ▸ ⟨a.2, h⟩, fun ⟨h, h'⟩ => ⟨⟨z, h⟩, h', rfl⟩⟩
  have k2 : ∀ z, z ∈ R → z⁻¹ ∉ R → r z ∈ P := fun z h h' => by
    rw [(hr.ker z h).2 ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ R z).2 (.inr h'))]; exact zero_mem _
  refine ⟨⟨_, fun z => ?_⟩, key⟩
  change z ∈ (P.toSubring.comap hr.hom).map R.subtype ∨ z⁻¹ ∈ (P.toSubring.comap hr.hom).map R.subtype
  rw [key, key]
  by_cases h : z ∈ R
  · by_cases h' : z⁻¹ ∈ R
    · rw [(residue_inv_and_ne_zero hr h h').1]
      exact (P.mem_or_inv_mem _).imp (⟨h, ·⟩) (⟨h', ·⟩)
    · exact .inl ⟨h, k2 z h h'⟩
  · have h' := (R.mem_or_inv_mem z).resolve_left h
    exact .inr ⟨h', k2 _ h' (by rwa [inv_inv])⟩
theorem exists_residue_valuationSubring_of_le (hr : IsResidueMap₂ R r) {W : ValuationSubring L} (hW : W ≤ R) : ∃ P : ValuationSubring κ, ∀ z, z ∈ W ↔ z ∈ R ∧ r z ∈ P := by
  have key : ∀ z, z ∈ W ↔ z ∈ R ∧ r z ∈ (W.toSubring.comap R.subtype).map hr.hom := fun z => by
    refine ⟨fun h => ⟨hW h, ⟨z, hW h⟩, h, rfl⟩, fun ⟨h, a, ha, e⟩ => ?_⟩
    have h1 := (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 ((hr.eq_iff h a.2).1 e.symm)
    have h2 : z - a ∈ W := h1.elim (fun e => e ▸ zero_mem _) fun h => (W.mem_or_inv_mem _).resolve_right fun h' => h (hW h')
    simpa using add_mem h2 (show (a : L) ∈ W from ha)
  refine ⟨⟨_, fun y => ?_⟩, key⟩
  obtain ⟨z, h, rfl⟩ := hr.sur y
  refine (W.mem_or_inv_mem z).imp (fun h' => ((key _).1 h').2) fun h' => ?_
  rw [← (residue_inv_and_ne_zero hr h (hW h')).1]
  exact ((key _).1 h').2
theorem composite_valuation_lt_one_of_residue (hr : IsResidueMap₂ R r) {W : ValuationSubring L} {P : ValuationSubring κ} (hW : ∀ z, z ∈ W ↔ z ∈ R ∧ r z ∈ P) {z : L} (hz : z ∈ R)
    (h : P.valuation (r z) < 1) : W.valuation z < 1 := by
  rw [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂] at h ⊢
  refine or_iff_not_imp_left.2 fun h0 h1 => ?_
  obtain ⟨h2, h3⟩ := (hW _).1 h1
  obtain ⟨h4, h5⟩ := residue_inv_and_ne_zero hr hz h2
  exact h.elim (h5 h0) fun h => h (h4 ▸ h3)
theorem mem_of_isIntegral_of_range_le {F : Type} [Field F] {e : F →+* L} (he : e.IsIntegral) (h : ∀ z, e z ∈ R) (y : L) : y ∈ R := by
  let _ := e.toAlgebra
  refine (R.mem_or_inv_mem y).elim id fun h' => ?_
  let A : Subalgebra F L := { R.toSubring with algebraMap_mem' := h }
  have := A.inv_mem_of_algebraic (x := ⟨y⁻¹, h'⟩) (IsIntegral.isAlgebraic (he _))
  rwa [inv_inv] at this
theorem exists_integral_residueField_hom {F k : Type} [Field F] [Field k] {e : F →+* L} {U : ValuationSubring F} {π : F → k} (hπ : IsResidueMap₂ U π) (hr : IsResidueMap₂ R r) (h : ∀ z, e z ∈ R ↔ z ∈ U)
    (he : e.IsIntegral) : ∃ ψ : k →+* κ, ψ.IsIntegral ∧ ∀ a ∈ U, ψ (π a) = r (e a) := by
  obtain ⟨ψ, hψ⟩ := exists_residueField_hom_of_mem_iff hπ hr h
  refine ⟨ψ, fun y => ?_, hψ⟩
  obtain ⟨z, hz, rfl⟩ := hr.sur y
  obtain ⟨q, hq, e0⟩ := he z
  obtain ⟨_, ⟨n, rfl⟩, a0, hm⟩ := NodalCurveReduction.exists_div_mem_of_finite U q.finite_range_coeff ⟨_, rfl⟩ (leadingCoeff_ne_zero.2 hq.ne_zero)
  obtain ⟨A, hA⟩ := IsResidueMap₂.lift_poly (O := U) (q * C (q.coeff n)⁻¹) fun i => by
    rw [coeff_mul_C, ← div_eq_mul_inv]; exact hm _ ⟨i, rfl⟩
  let g : U →+* R := (e.comp U.subtype).codRestrict R fun a => (h a).2 a.2
  have e1 : A.eval₂ g ⟨z, hz⟩ = 0 := Subtype.ext (by
    change R.subtype _ = 0
    rw [hom_eval₂, show R.subtype.comp g = e.comp (algebraMap U F) from rfl, ← eval₂_map, hA, eval₂_mul]
    exact mul_eq_zero_of_left e0 _)
  let _ := ψ.toAlgebra
  refine IsAlgebraic.isIntegral (K := k) ⟨A.map hπ.hom, fun e2 => ?_, ?_⟩
  · have h1 := congrArg (coeff · n) hA
    have h2 := congrArg (coeff · n) e2
    simp only [coeff_map, coeff_mul_C, mul_inv_cancel₀ a0, coeff_zero] at h1 h2
    rw [show A.coeff n = 1 from Subtype.ext h1, map_one] at h2
    exact one_ne_zero h2
  · have h1 := congrArg hr.hom e1
    rw [hom_eval₂, map_zero] at h1
    rw [aeval_def, eval₂_map, show (algebraMap k κ).comp hπ.hom = hr.hom.comp g from RingHom.ext fun a => hψ a a.2]
    exact h1
end
theorem towerLevelDirections_of_g0 : G0 → TowerLevelDirections := by
  intro _ p _ Y k _ _ _ T hF k₀ _ _ _ O π x hπ hx 𝒯 B _ _ N M i Φ hi hM
  subst hM
  have hm : ∀ w, (∃ f, i f = w) ↔ ∀ c ∈ N, T.af c w = w := fun w => (hi ▸ tower_mem_fixedField_iff T N.toSubgroup w :)
  let _ : Algebra M.F T.KK := (i : M.F →+* T.KK).toAlgebra
  have hG : IsGalois M.F T.KK := ProfiniteSurfaceGroupLocal.CompactGroupGalois.isGalois_of_isOpen_stabiliser T.lin.2 fun z hz => (hm z).2 fun c _ => hz c
  have hI : (i : M.F →+* T.KK).IsIntegral := fun z => (Algebra.IsIntegral.isIntegral (R := M.F) z :)
  have hg : ∀ j R S, (∀ f, (i : M.F →+* T.KK) f ∈ R ↔ f ∈ S) → (LiesOverDiscGaussPoint O 𝒯 (i M.x) j R ↔ NodalCurveReduction.IsGaussValuation₂ O M (𝒯.c j) (𝒯.ρ j) S) := fun j R S h => by
    have := gs_map_iff h i.commutes O ((M.x - M.κ (𝒯.c j)) / M.κ (𝒯.ρ j))
    rw [map_div₀, map_sub, RingHom.coe_coe, i.commutes, i.commutes] at this
    exact this
  refine ⟨fun ⟨v, P⟩ => ?_, fun j R W hR hW => ?_⟩
  · obtain ⟨R, hR⟩ := NodalCurveReduction.exists_valuationSubring_prolongation (i : M.F →+* T.KK) (Φ.R v)
    obtain ⟨r, hr⟩ := exists_residue_allPlacesRational R
    obtain ⟨ψ, hψ⟩ := exists_residueField_hom_of_mem_iff (Φ.rs v) hr hR
    obtain ⟨P', hP⟩ := NodalCurveReduction.exists_valuationSubring_prolongation ψ P.1
    obtain ⟨W, hW⟩ := exists_composite_valuationSubring₂ hr P'
    have h1 : ∀ f, i f ∈ W ↔ f ∈ Φ.R v ∧ Φ.r v f ∈ P.1 := fun f =>
      (hW _).trans ((and_congr_left' (hR f)).trans (and_congr_right fun h => by rw [← hP, hψ f h]; rfl))
    refine ⟨R, W, (hg _ _ _ hR).2 (Φ.ga v), ⟨lt_of_le_of_ne (fun z h => ((hW z).1 h).1) fun e => P.2.2 (top_unique fun y _ => ?_), fun a ha => ?_⟩, fun f => ⟨hR f, h1 f⟩⟩
    · obtain ⟨f, hf, rfl⟩ := (Φ.rs v).sur y
      exact ((h1 f).1 (e ▸ (hR f).2 hf)).2
    · rw [← i.commutes, h1, Φ.cs v a ha]
      exact ⟨((Φ.ga v).1 a).2 ha, P.2.1 _⟩
  · obtain ⟨v, ⟨hj, hv⟩, -⟩ := Φ.all j (R.comap i) ((hg j R _ fun _ => Iff.rfl).1 hR)
    have h0 : ∀ f, (i : M.F →+* T.KK) f ∈ R ↔ f ∈ Φ.R v := fun f => hv ▸ Iff.rfl
    obtain ⟨r, hr⟩ := exists_residue_allPlacesRational R
    obtain ⟨ψ, hJ, hψ⟩ := exists_integral_residueField_hom (Φ.rs v) hr h0 hI
    obtain ⟨P', hP⟩ := exists_residue_valuationSubring_of_le hr hW.1.le
    have h1 : ∀ a ∈ O, ψ ((Φ.F v).κ (π a)) = r (algebraMap k _ a) := fun a ha => by
      rw [← Φ.cs v a ha, hψ _ (((Φ.ga v).1 a).2 ha), RingHom.coe_coe, i.commutes]
    let P : (Φ.F v).FunctionFieldPlace := ⟨P'.comap ψ, fun c => by
      obtain ⟨a, ha, rfl⟩ := hπ.sur c
      exact (h1 a ha ▸ ((hP _).1 (hW.2 a ha)).2 : ψ _ ∈ P'), fun e => hW.1.not_ge fun z hz =>
        (hP z).2 ⟨hz, mem_of_isIntegral_of_range_le hJ (fun y => (e.ge (ValuationSubring.mem_top y) : y ∈ P'.comap ψ)) _⟩⟩
    refine ⟨⟨⟨v, P⟩, hj, fun f => ⟨h0 f, ?_⟩⟩, fun z hz => ?_, fun W' h => ?_⟩
    · exact (hP _).trans ((and_congr_left' (h0 f)).trans (and_congr_right fun h => by
        change _ ↔ ψ _ ∈ P'
        rw [hψ f h]; rfl))
    · obtain ⟨s, hs⟩ := exists_residue_allPlacesRational P'
      obtain ⟨φ, hK, hφ⟩ := exists_integral_residueField_hom (NodalCurveReduction.isResidueMap_place_ev P) hs (fun _ => Iff.rfl) hJ
      obtain ⟨c, hc⟩ := (IsAlgClosed.ringHom_bijective_of_isIntegral φ hK).2 (s (r z))
      obtain ⟨a, ha, rfl⟩ := hπ.sur c
      have h2 := (hP _).1 (hW.2 a ha)
      have h3 := (hP _).1 hz
      refine ⟨a, ha, composite_valuation_lt_one_of_residue hr hP (sub_mem h3.1 h2.1) ?_⟩
      rw [hr.sub h3.1 h2.1, ← hs.eq_iff h3.2 h2.2, ← hc, ← h1 a ha, ← hφ _ (P.2.1 _), NodalCurveReduction.place_ev_const]
    · obtain ⟨γ, hγ⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := M.F) W W' (SetLike.ext fun f => (h f).symm)
      obtain ⟨d, hd, e⟩ := exists_mem_closed_subgroup_eq_of_fixes T.lin.2 N.toSubgroup N.isClosed γ.toRingEquiv fun z hz => by
        obtain ⟨f, rfl⟩ := (hm z).2 hz
        exact γ.commutes f
      exact ⟨d, hd, fun z => by rw [e]; exact hγ z⟩
end ProPGrothendieck.CurveFamilyReduction
