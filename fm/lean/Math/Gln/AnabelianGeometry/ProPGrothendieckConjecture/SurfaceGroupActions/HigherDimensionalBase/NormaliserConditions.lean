import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.NormaliserEquivalence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.PointOperator

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.M
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
section
variable {p : ℕ} [Fact p.Prime] {K Ω : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [Field Ω] [Algebra K Ω] [Algebra (Qb p) Ω]
theorem exists_equiv_algebraicClosure (h : ∀ c : ℚ_[p], algebraMap K Ω (algebraMap _ _ c) = algebraMap (Qb p) Ω (algebraMap _ _ c)) : ∃ ε : Qb p ≃+* algebraicClosure K Ω, ∀ a, (ε a : Ω) = algebraMap _ _ a := by
  let _ : Algebra ℚ_[p] Ω := ((algebraMap K Ω).comp (algebraMap ℚ_[p] K)).toAlgebra
  have : IsScalarTower ℚ_[p] K Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower ℚ_[p] (Qb p) Ω := IsScalarTower.of_algebraMap_eq h
  refine ⟨.ofBijective ((algebraMap (Qb p) Ω).codRestrict _ fun a => mem_algebraicClosure_iff.2 (((Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) a).algebraMap).tower_top K))
    ⟨RingHom.injective _, fun x => ?_⟩, fun _ => rfl⟩
  have a : IsIntegral (Qb p) x.1 := (((mem_algebraicClosure_iff.1 x.2).restrictScalars ℚ_[p]).tower_top (Qb p)).isIntegral
  obtain ⟨c, k⟩ := minpoly.mem_range_of_degree_eq_one (Qb p) x.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible a))
  exact ⟨c, Subtype.ext k⟩
end
theorem second_homology_condition_iff_and_orbit_condition_iff : ForallActionWithSubgroupConditions fun _ _ _ Z _ _ _ h s => (h ↔ ∀ e, Z.H2 e) ∧ (s ↔ Z.HasOpenImage₂) := by
  intro p _ Y Z B K Ω _ _ _ _ _ _ _ F R m π hc pe de
  obtain ⟨ε, cc⟩ := exists_equiv_algebraicClosure hc
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap (Qb p) Ω).injective
  have ch : ∀ e, cyclotomicCharacter Ω p (π e).toRingEquiv = padicCyclotomicChar (Z.pr e) := fun e => CurvesBelowTowersStatements.chi_eq p (algebraMap (Qb p) Ω) (Z.pr e).toRingEquiv _ fun c => (pe e c).symm
  have ge : ∀ e, π e ∈ ProPGrothendieck.Ge F ↔ Z.pr e = 1 := fun e => by
    rw [ProPGrothendieck.Ge, mem_fixingSubgroup_iff]
    refine ⟨fun k => AlgEquiv.ext fun a => (algebraMap (Qb p) Ω).injective ((pe e a).symm.trans (k _ (cc a ▸ mem_algebraicClosure_iff.1 (ε a).2))), fun k x l => ?_⟩
    obtain ⟨a, u⟩ := ε.surjective ⟨x, mem_algebraicClosure_iff.2 l⟩
    obtain rfl : algebraMap _ _ a = x := (cc a).symm.trans (congrArg Subtype.val u)
    exact (pe e a).trans (by rw [k]; rfl)
  refine ⟨forall_congr' fun e => ?_, exists_congr fun N => forall₂_congr fun u v => ?_⟩
  · simp only [conj_iff_eq_action, forall_eq, Ac.H2, h2_action_iff_forall_om_comp_eq_mul, ch]
  · refine ⟨fun H a b => ?_, fun H a b => ?_⟩
    · obtain ⟨e, c, x, y, z⟩ := H (fun l m c d => a ⟨l, c⟩ ⟨m, d⟩) fun l c => b ⟨l, c⟩
      obtain rfl := conj_iff_eq_action.1 y
      exact ⟨e, (ge e).1 x, fun l => z l.1 l.2⟩
    · obtain ⟨e, k, l⟩ := H (fun l m => a _ _ l.2 m.2) fun l => b _ l.2
      exact ⟨e, Z.κ e, (ge e).2 k, fun q => (Z.inn e q).1, fun n o => l ⟨n, o⟩⟩
theorem first_condition_iff_isPotentiallyCurveAction : ForallActionWithSubgroupConditions fun _ _ _ Z A o _ _ _ => o ↔ IsPotentiallyCurveAction Z A := by
  intro p _ Y Z B K Ω _ _ _ _ _ _ _ F R m π hc pe de
  obtain ⟨c, cc⟩ := exists_equiv_algebraicClosure hc
  have cs : ∀ y, algebraMap (Qb p) Ω (c.symm y) = y := fun y => by rw [← cc, c.apply_symm_apply]
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  let _ : Algebra ℚ_[p] Ω := ((algebraMap K Ω).comp (algebraMap ℚ_[p] K)).toAlgebra
  have : IsScalarTower ℚ_[p] K Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  constructor
  · rintro ⟨k, hk, C⟩
    let c' : algebraicClosure K Ω ≃ₐ[ℚ_[p]] Qb p := { c.symm with commutes' := fun r => (algebraMap (Qb p) Ω).injective ((cs _).trans (hc r)) }
    have : FiniteDimensional ℚ_[p] (k.restrictScalars ℚ_[p]) := Module.Finite.trans (R := ℚ_[p]) K k
    have : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
    have : FaithfulSMul k (algebraicClosure K Ω) := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
    have : Module.IsTorsionFree k (algebraicClosure K Ω) := FaithfulSMul.to_isTorsionFree _ _
    have : IsAlgClosure k (algebraicClosure K Ω) := ⟨IsAlgClosure.isAlgClosed K, inferInstance⟩
    let k' := (k.restrictScalars ℚ_[p]).map c'.toAlgHom
    refine ⟨k', (equivMap _ _).toLinearEquiv.finiteDimensional,
      weightCriterion_cb_holds p Y.Q k _ k' (Qb p) ((c.symm.toRingHom.comp (algebraMap k _)).codRestrict k' fun a => ⟨a, a.2, rfl⟩) c.symm _ _ (fun _ => rfl) ?_ C⟩
    rintro σ σ' d h ⟨e, he, h1, h2⟩
    refine ⟨e, (de e).2 he, fun y => ?_, conj_iff_eq_action.2 h2⟩
    rw [← cs (σ y), h y, h1, ← pe, cs]
  · rintro ⟨k, hk, C⟩
    obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ_[p] k
    have hc : ∀ a : k, c a ∈ K⟮c α⟯ := fun a => by
      have : ℚ_[p]⟮α⟯ ≤ (K⟮c α⟯.toSubfield.comap (c.toRingHom.comp (algebraMap k _))).toIntermediateField fun r => by
          have : c (algebraMap ℚ_[p] k r) = algebraMap K _ (algebraMap ℚ_[p] K r) := Subtype.ext ((cc _).trans (hc r).symm)
          show c (algebraMap ℚ_[p] k r) ∈ K⟮c α⟯
          rw [this]
          exact IntermediateField.algebraMap_mem _ _ := adjoin_simple_le_iff.2 (mem_adjoin_simple_self K _)
      exact this (hα ▸ mem_top)
    have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
    have : IsAlgClosure k (Qb p) := ⟨inferInstance, inferInstance⟩
    refine ⟨K⟮c α⟯, adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _),
      weightCriterion_cb_holds p Y.Q k _ K⟮c α⟯ _ ((c.toRingHom.comp (algebraMap k _)).codRestrict _ hc) c _ _ (fun _ => rfl) ?_ C⟩
    rintro σ σ' d h ⟨e, a1, a2, a3⟩
    refine ⟨e, (de e).1 a1, funext fun y => (algebraMap (Qb p) Ω).injective ?_, conj_iff_eq_action.1 a3⟩
    rw [← pe, ← cc, ← cc, ← a2]
    exact congrArg _ (h y)
theorem second_condition_iff_weight_condition : ForallActionWithSubgroupConditions fun _ _ _ Z A _ w _ _ => w ↔ Z.HasWeightsZeroOne₂ A := by
  intro p _ Y Z B K Ω _ _ _ _ _ _ _ F R I π hc pe de
  obtain ⟨ε, cc⟩ := exists_equiv_algebraicClosure hc
  replace de := fun e => (de e).symm
  have cs : ∀ y, algebraMap (Qb p) Ω (ε.symm y) = y := fun y => by rw [← cc, ε.apply_symm_apply]
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap (Qb p) Ω).injective
  have ch : ∀ e, cyclotomicCharacter Ω p (π e).toRingEquiv = padicCyclotomicChar (Z.pr e) := fun e => CurvesBelowTowersStatements.chi_eq p (algebraMap (Qb p) Ω) (Z.pr e).toRingEquiv _ fun c => (pe e c).symm
  have cy : ∀ e a, (ε (Z.pr e a) : Ω) = π e (ε a) := fun e a => by rw [cc, cc, pe]
  have hn : ∀ (c : algebraicClosure K Ω) a, c = algebraMap (Qb p) Ω a → spectralNorm K _ c = ‖a‖ := fun c a k => by
    obtain rfl : c = ε a := Subtype.ext (k.trans (cc a).symm)
    rw [← SurfaceGroupOuterActions.C.norm_eq_spectralNorm_of_embedding ε.symm.toRingHom (fun x => ε.symm_apply_eq.2 (Subtype.ext ((hc x).trans (cc _).symm)))]; simp
  let A := MulSemiringAction.toRingAut (padicAbsGaloisGroup p) ℂ_[p]
  have A1 : ∀ s (a : Qb p), A s a = (s a : Qb p) := padicAbsGalois_smul_coe
  have A2 : ∀ s a, A s (algebraMap ℚ_[p] _ a) = algebraMap ℚ_[p] _ a := padicAbsGalois_smul_algebraMap
  have A3 : ∀ s, Continuous (A s) := galoisExtendCompletion_continuous
  have A4 : ∀ s t x, A s (A t x) = A (s * t) x := fun s t x => by rw [map_mul]; rfl
  have A5 : ∀ s x, s • x = A s x := fun _ _ => rfl
  constructor
  · rintro ⟨ι, hι, H⟩ O l hl
    obtain ⟨s, hs⟩ := exists_galois_eq_of_norm_eq (ι.comp (ε).toRingHom) fun a => (hι _).trans (hn _ a (cc a))
    replace hs : ∀ a, ι (ε a) = (s a : Qb p) := hs
    obtain ⟨U, hU⟩ := exists_openSubgroup_kappa_mapsTo Z O
    have := H O (MonoidHom.mk' (fun u => .ofAdd (A s (l u))) fun u v => by
      rw [← ofAdd_add, ← map_add]; congr 2; simpa using (hl.2.2.2 u u.2 v v.2).2)
      (continuous_ofAdd.comp ((A3 s).comp (continuousOn_iff_continuous_domRestrict.1 hl.2.1)))
    obtain ⟨m, hm, e⟩ : ∃ m ∈ Z.WeightHomSpan₂ B O 0 ⊔ Z.WeightHomSpan₂ B O 1, ∀ u : O, A s (m u) = A s (l u) := by
      refine Submodule.span_induction (p := fun ψ _ => ∃ m ∈ Z.WeightHomSpan₂ B O 0 ⊔ Z.WeightHomSpan₂ B O 1, ∀ u : O, A s (m u) = ψ u) ?_ ⟨0, zero_mem _, by simp⟩ ?_ ?_ this
      · rintro ψ ⟨c, a, w, T, hw, k⟩
        obtain ⟨m, hm, e⟩ := exists_zc_one_extend O (fun u => A s⁻¹ (ψ u)) ((A3 _).comp c) fun u v => by rw [a, map_add]
        have : m ∈ Z.WeightHomSpan₂ B O w := by
          refine Submodule.subset_span ⟨hm, U ⊓ T, fun x hx hT u hu => ⟨hU x hT.1 u hu, ?_⟩⟩
          have := k x hT.2 ((de x).1 hx) (A (s * Z.pr x * s⁻¹)) (Isometry.of_dist_eq (dist_padicAbsGalois_smul _))
            (fun a b h => by
              obtain ⟨a, rfl⟩ := (ε).surjective a
              obtain rfl : b = _ := Subtype.ext (h.trans (cy x a).symm)
              rw [hs, hs, A1]; simp) ⟨u, hu⟩ ⟨_, hU x hT.1 u hu⟩ (Z.inn x u).1
          rw [e ⟨_, hU x hT.1 u hu⟩, e ⟨u, hu⟩, this, ch, map_mul, map_pow, A2, A5, A4, A4]
          simp only [mul_assoc, inv_mul_cancel_left]; rfl
        refine ⟨m, ?_, fun u => by rw [e, A4]; simp⟩
        interval_cases w
        exacts [Submodule.mem_sup_left this, Submodule.mem_sup_right this]
      · rintro _ _ - - ⟨m, hm, e⟩ ⟨n, hn, f⟩
        exact ⟨m + n, add_mem hm hn, fun u => by simp [e, f]⟩
      · rintro a _ - ⟨m, hm, e⟩
        exact ⟨A s⁻¹ a • m, Submodule.smul_mem _ _ hm, fun u => by rw [Pi.smul_apply, smul_eq_mul, map_mul, A4, e]; simp⟩
    have z : ∀ u ∈ O, (l - m) u = 0 := fun u hu => sub_eq_zero.2 ((A s).injective (e ⟨u, hu⟩)).symm
    rw [← sub_add_cancel l m]
    refine add_mem (Submodule.mem_sup_left (Submodule.subset_span ⟨⟨continuousOn_const, continuousOn_const.congr z, rfl, fun a ha b hb => ⟨by simp, ?_⟩⟩,
      U, fun x _ hx u hu => ⟨hU x hx u hu, ?_⟩⟩)) hm
    · rw [z a ha, z b hb, z _ (mul_mem ha hb)]; simp
    · rw [z u hu, z _ (hU x hx u hu), A5]; simp
  · intro H
    refine ⟨(algebraMap (Qb p) ℂ_[p]).comp (ε).symm.toRingHom, fun c => (PadicComplex.norm_extends _ _).trans (hn c _ (cs c).symm).symm, fun O φ c => ?_⟩
    obtain ⟨l, hl, e⟩ := exists_zc_one_extend O (fun u => (φ u).toAdd) (continuous_toAdd.comp c) fun u v => by simp
    rw [← funext e]
    refine (Submodule.mem_comap (f := LinearMap.funLeft ℂ_[p] ℂ_[p] (Subtype.val : O → Y.Q)) (x := l)).1 ?_
    refine SetLike.le_def.1 ?_ (H O l hl)
    suffices h : ∀ w ≤ 1, Z.WeightHomSpan₂ B O w ≤ _ from sup_le (h 0 zero_le_one) (h 1 le_rfl)
    refine fun w hw => Submodule.span_le.2 fun m ⟨hm, U, hU⟩ => Submodule.subset_span ⟨continuousOn_iff_continuous_domRestrict.1 hm.2.1,
      fun u v => by simpa using (hm.2.2.2 u u.2 v v.2).2, w, U, hw, fun x hx k σ hσ hh u v huv => ?_⟩
    have : ⇑σ = (Z.pr x • ·) := UniformSpace.Completion.ext hσ.continuous (galoisExtendCompletion_continuous _) fun a => by
      have := hh _ _ (cy x a)
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.symm_apply_apply] at this
      exact this.symm.trans (padicAbsGalois_smul_coe _ a).symm
    have e : v = Z.κ x u := Z.con.2.1 (huv.trans (Z.inn x u).1.symm)
    rw [this, ch]
    exact (congrArg m e).trans (hU x ((de x).2 k) hx u u.2).2
theorem actionPropertyDictionary_holds : ActionPropertyDictionary := ⟨fun p _ Y Z A K Ω _ _ _ _ _ _ _ F R m π a b c => ⟨first_condition_iff_isPotentiallyCurveAction p Y Z A K Ω F R m π a b c, second_condition_iff_weight_condition p Y Z A K Ω F R m π a b c,
  (second_homology_condition_iff_and_orbit_condition_iff p Y Z A K Ω F R m π a b c).1, (second_homology_condition_iff_and_orbit_condition_iff p Y Z A K Ω F R m π a b c).2, hasNoFiniteCyclicOrbit_iff_normaliser_condition_top Z⟩, normaliser_condition_iff⟩
end ProPGrothendieck.SurfaceActionLimitTower.M
