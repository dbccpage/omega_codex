import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GoodReduction.FixedDirection
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.ValuationExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.ProcyclicUnderAutomorphisms

noncomputable section
namespace ProPGrothendieck.CurveFamilyReduction
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.NodalCurveReduction (CoordinatisedFunctionField IsResidueMap₂ Fa DiscTree₂ IsTreeOfFinset LiesOverFixingCoordinate MapsPlace MapsDirection IsAnnulusDirection)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Classical
theorem noFiniteOrbitClass_of_towerLevel : G0 → SurfaceActionWeightCriterion.TowerLevelFields → SurfaceActionWeightCriterion.GaussPointExtension → TowerLevelUnramified → TowerLevelDirections → NoFiniteOrbitClass := by
  intro g lv _ unr dir p _ Y k _ _ _ T hF k₀ _ _ _ O π x hπ hx 𝒯 B hT hE E _ _ _ σ τ κ hσ hτ hκ j R W d hR hW hd
  by_contra d1
  have ρ0 : ∀ j, 𝒯.ρ j ≠ 0 := fun j => (hT.ne j).1
  have sg : NodalCurveReduction.PreservesTreeAndInducesResidue O π 𝒯 (RingEquiv.refl k) (RingEquiv.refl k₀) := sg_refl_of_ine_of_fx hπ hT (σ := RingEquiv.refl k) (fun f _ => by simp) fun j => ⟨rfl, rfl⟩
  let S : Subgroup Y.Q :=
    { carrier := {s | PreservesValuationSubring₃ (T.af s) W}
      one_mem' := fun z => by simp
      mul_mem' := fun {a b} ha hb z => by rw [map_mul, RingAut.mul_apply, ha, hb]
      inv_mem' := fun {a} ha z => by rw [← ha, ← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, RingAut.one_apply] }
  have kR : ∀ s ∈ S, PreservesValuationSubring₃ (T.af s) R := fun s hs z => by
    have := tower_isGalois_fixedField_top T
    have e : W.valuation (T.af s z) = W.valuation z :=
      FinitelyGeneratedFields.valuation_map_eq_of_stabilizes₂ W (AlgEquiv.ofRingEquiv (R := fx k T.af ⊤) (f := T.af s) fun a => (tower_mem_fixedField_top_iff T _).1 a.2 s) hs z
    have a : ∀ u v, W.valuation u ≤ W.valuation v → v ∈ R → u ∈ R := fun u v h m => by
      obtain ⟨c, rfl⟩ := (W.valuation_le_iff u v).1 h
      exact mul_mem (hW.1.le c.2) m
    exact ⟨a _ _ e.ge, a _ _ e.le⟩
  have lev : ∀ N : OpenNormalSubgroup Y.Q, ∃ (M : CoordinatisedFunctionField k) (i : M.F →ₐ[k] T.KK) (Φ : Fa O π M 𝒯.c 𝒯.ρ) (δ : Φ.GaussFamilyDirection) (θ : Y.Q →* RingAut M.F), i.fieldRange = fx k T.af N.toOpenSubgroup ∧ i M.x = x ∧
      M.IsEtaleOutside B ∧ Φ.i δ.1 = j ∧ LiesOverDirection Φ i R W δ ∧ ∀ s, LiesOverFixingCoordinate (RingEquiv.refl k) (θ s) ∧ (s ∈ S → MapsDirection (θ s) δ δ) ∧ ∀ P, MapsPlace (θ s) P P → s ∈ N := fun N => by
    obtain ⟨M, i, hi, ix, -, -, -, et⟩ := lv p Y k T hF x hx hE.1 N.toOpenSubgroup
    obtain ⟨Φ⟩ := g.2.1 k k₀ O π hπ M 𝒯.I 𝒯.c 𝒯.ρ ρ0
    obtain ⟨δ, dj, ab⟩ := ((dir p Y k T hF k₀ O π x hπ hx 𝒯 B hT hE _ M i Φ hi ix).2 j R W hR hW).1
    have hm : ∀ w, w ∈ (i : M.F →+* T.KK).range ↔ ∀ c ∈ N, T.af c w = w := fun w => (hi ▸ tower_mem_fixedField_iff T N.toSubgroup w :)
    have h1 : ∀ s w, w ∈ (i : M.F →+* T.KK).range → T.af s w ∈ (i : M.F →+* T.KK).range := fun s w h => (hm _).2 fun c hc => by
      rw [← RingAut.mul_apply, ← map_mul, show c * s = s * (s⁻¹ * c * s) by group, map_mul, RingAut.mul_apply, (hm _).1 h _ (N.isNormal'.conj_mem' c hc s)]
    choose θ hθ using fun s => exists_ringAut_restrict_of_range_stable₂ (i : M.F →+* T.KK) (T.af s) fun w => ⟨fun h => by simpa using h1 s⁻¹ _ h, h1 s w⟩
    replace hθ : ∀ s f, i (θ s f) = T.af s (i f) := hθ
    have hj : Function.Injective i := i.toRingHom.injective
    exact ⟨M, i, Φ, δ, MonoidHom.mk' θ fun a b => RingEquiv.ext fun f => hj (by rw [RingAut.mul_apply, hθ, hθ, hθ, map_mul, RingAut.mul_apply]), hi, ix, et B hE, dj, ab, fun s =>
      ⟨⟨fun a => hj ((hθ s _).trans (by rw [i.commutes, T.lin.1]; exact (i.commutes a).symm)), hj ((hθ s _).trans (by rw [ix, (tower_mem_fixedField_top_iff T x).1 hx]))⟩,
        fun hs => md_self_of_kp ab (hθ s) (kR s hs) hs, fun P => (unr p Y k T hF _ M i hi P).2 s _ (hθ s)⟩⟩
  obtain ⟨y, yS, hy⟩ := procyclic_of_isClosed_of_cyclic_images S (by
    have : (S : Set Y.Q) = ⋂ z, (fun s => T.af s z) ⁻¹' {w | w ∈ W ↔ z ∈ W} := Set.ext fun s => by simp only [Set.mem_iInter]; rfl
    rw [this]
    exact isClosed_iInter fun z => ⟨isLocallyConstant_orbit_map₂ T.lin.2 z {w | w ∈ W ↔ z ∈ W}ᶜ⟩) fun N => by
    obtain ⟨M, i, Φ, δ, θ, -, -, -, -, -, h⟩ := lev N
    choose ψ o hψ using fun s : S => NodalCurveReduction.exists_vertexField_equiv_of_mv hπ sg (h s).1 ((h s).2.1 s.2).1
    let χ : S →* RingAut (Φ.F δ.1).F := MonoidHom.mk' ψ fun a b => RingEquiv.ext fun z => by
      obtain ⟨f, hf, rfl⟩ := (Φ.rs δ.1).sur z
      rw [RingAut.mul_apply, hψ _ f hf, hψ _ f hf, hψ _ _ ((((h b).2.1 b.2).1.2 f).2 hf), Subgroup.coe_mul, map_mul, RingAut.mul_apply]
    obtain ⟨y, hy⟩ := exists_cyclic_generator_of_fixes_place δ.2 χ o fun s => (NodalCurveReduction.md_iff_mp ((h s).2.1 s.2).1 (hψ s)).1 ((h s).2.1 s.2)
    refine ⟨y, y.2, fun s hs => (hy ⟨s, hs⟩).imp fun n e => ?_⟩
    let t : S := ⟨s, hs⟩⁻¹ * y ^ n
    have e1 : ψ t = (1 : RingAut _) := show χ _ = 1 by rw [map_mul, e, map_inv, inv_mul_cancel]
    have e2 := (le_V0 g k k₀ O π hπ M _ _ _ Φ ρ0 δ.1).1 (AlgEquiv.ofRingEquiv (f := θ t) (NodalCurveReduction.map_algebraMap_of_isSemilinearCoordEquiv_refl ⟨(h t).1.1, (h t).1.2⟩))
      ((Ine.rs (Φ.rs δ.1) ((h t).2.1 t.2).1.2).2 fun f hf => by rw [← hψ t f hf, e1]; rfl)
    have := NodalCurveReduction.infinite_places₂ (M := M)
    exact (h t).2.2 (Classical.arbitrary _) fun f => by rw [show θ t f = f from congrArg (· f) e2]
  have y1 : y ≠ 1 := by
    rintro rfl
    exact d1 (Subgroup.topologicalClosure_minimal _ (t := ⊥) (by simp) isClosed_singleton (hy d hd))
  obtain ⟨z, hz⟩ : ∃ z, T.af d z ≠ z := not_forall.1 fun h => d1 (T.inj (by rw [map_one]; exact RingEquiv.ext h))
  obtain ⟨N, hN⟩ := exists_openNormalSubgroup_fixes T.lin.2 z
  obtain ⟨M', i', Φ', δ', θ', -, ix', et', dj', ab', h'⟩ := lev N
  have an : IsAnnulusDirection π 𝒯 (Φ'.dw δ') := by_contra fun a => by
    obtain ⟨P, m⟩ := exists_fixed_place_of_fixed_direction_off_annuli g hπ hT et' (h' d).1 ((h' d).2.1 hd) a
    exact hz (hN d ((h' d).2.2 P m))
  obtain ⟨M, i, Φ, δ, -, hi, ix, -, dj, ab, -⟩ := lev ⟨⊤, inferInstanceAs (⊤ : Subgroup Y.Q).Normal⟩
  have xp : CoordinatisedFunctionField.xp δ'.2 = CoordinatisedFunctionField.xp δ.2 := Option.ext fun ξ => by
    rw [direction_eq_some_iff_inv_not_mem hπ ab', direction_eq_some_iff_inv_not_mem hπ ab, ix, ix', dj, dj']
  obtain ⟨l, -, an⟩ : IsAnnulusDirection π 𝒯 (Φ.dw δ) := by
    unfold Fa.dw at an ⊢
    rwa [← xp, dj, ← dj']
  have sp : ∀ ε : Φ.GaussFamilyDirection, ∃ f, ((f ∈ Φ.R ε.1 ∧ Φ.r ε.1 f ∈ ε.2.1) ↔ i f ∈ W) → ∀ f, (f ∈ Φ.R ε.1 ∧ Φ.r ε.1 f ∈ ε.2.1) ↔ i f ∈ W := fun ε => by
    by_cases h : ∀ f, (f ∈ Φ.R ε.1 ∧ Φ.r ε.1 f ∈ ε.2.1) ↔ i f ∈ W
    · exact ⟨0, fun _ => h⟩
    · exact (not_forall.1 h).imp fun f a b => absurd b a
  choose sp hsp using sp
  have fin := ((((finite_directions_over_point Φ (CoordinatisedFunctionField.xp δ.2)).image fun ε => i (sp ε)).union (Set.finite_range fun j => algebraMap k T.KK (𝒯.c j))).union (Set.finite_range fun j => algebraMap k T.KK (𝒯.ρ j))).insert x
  let U : OpenSubgroup E :=
    { carrier := {e | ∀ z ∈ fin.toFinset, τ e z = z}
      one_mem' := fun z _ => by simp
      mul_mem' := fun {a b} ha hb z m => by rw [map_mul, RingAut.mul_apply, hb z m, ha z m]
      inv_mem' := fun {a} ha z m => by conv_lhs => rw [← ha z m, ← RingAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, RingAut.one_apply]
      isOpen' := by
        have := isOpen_biInter_finset (s := fin.toFinset) fun z _ => hτ z
        convert this using 1
        ext e
        simp only [Set.mem_iInter]; rfl }
  obtain ⟨e, eU, he⟩ := hκ y y1 U
  replace eU := fun z m => eU z (fin.mem_toFinset.2 m)
  obtain ⟨kO, o1, o2, -⟩ := hσ e
  have hm : ∀ w, w ∈ (i : M.F →+* T.KK).range ↔ ∀ c, T.af c w = w := fun w => (SetLike.ext_iff.1 hi w).trans (tower_mem_fixedField_top_iff T w)
  obtain ⟨θ, hθ⟩ := exists_ringAut_restrict_of_range_stable₂ (i : M.F →+* T.KK) (τ e) fun w => by
    rw [hm, hm, (κ e).surjective.forall]
    simp only [← o2, EmbeddingLike.apply_eq_iff_eq]
  replace hθ : ∀ f, i (θ f) = τ e (i f) := hθ
  have hj : Function.Injective i := i.toRingHom.injective
  have ov : LiesOverFixingCoordinate (σ e) θ := ⟨fun a => hj (by rw [hθ, i.commutes, i.commutes, o1]), hj (by rw [hθ, ix, eU x (.inl rfl)])⟩
  obtain ⟨σ', hσ'⟩ := NodalCurveReduction.exists_residueField_equiv_of_mem_iff (σ e) hπ hπ kO
  have s : NodalCurveReduction.PreservesTreeAndInducesResidue O π 𝒯 (σ e) σ' := ⟨kO, fun a ha => (hσ' a ha).symm, fun j => ⟨(algebraMap k T.KK).injective (by rw [← o1, eU _ (.inr (.inl (.inr ⟨j, rfl⟩)))]),
    (algebraMap k T.KK).injective (by rw [← o1, eU _ (.inr (.inr ⟨j, rfl⟩))])⟩, sg.2.2.2⟩
  obtain ⟨ε, md, -⟩ := NodalCurveReduction.existsUnique_direction_md hπ s ov Φ δ
  obtain ⟨c1, c2, -⟩ := NodalCurveReduction.xp_dw_ch_eq_of_md hπ s ov md
  have c3 : CoordinatisedFunctionField.xp ε.2 = CoordinatisedFunctionField.xp δ.2 := by
    rw [an, ← s.rd, Option.map_none, ← an] at c2
    unfold Fa.dw at c2
    rw [c1] at c2 ⊢
    generalize CoordinatisedFunctionField.xp δ.2 = ξ at c2 ⊢
    rcases ξ with _ | ξ
    · rfl
    · exact congrArg (Option.map Prod.snd) c2
  have c4 : ∀ f, (θ f ∈ Φ.R ε.1 ∧ Φ.r ε.1 (θ f) ∈ ε.2.1) ↔ i f ∈ W := fun f => by
    rw [(ab f).2, md.1.2]
    exact and_congr_right fun hf => md.2 f hf
  have c5 := hsp ε (by rw [← c4, hj ((hθ _).trans (eU _ (.inr (.inl (.inl ⟨ε, c3, rfl⟩)))))])
  obtain ⟨q, -, hq⟩ := ((dir p Y k T hF k₀ O π x hπ hx 𝒯 B hT hE _ M i Φ hi ix).2 j R W hR hW).2.2 (W.comap (τ e : T.KK →+* T.KK)) fun f => by
    rw [← c4, c5, hθ]; rfl
  replace hq : ∀ z, τ e (T.af q z) ∈ W ↔ z ∈ W := hq
  have c6 : κ e (q * y * q⁻¹) ∈ S := fun w => by
    obtain ⟨w, rfl⟩ := ((τ e).surjective.comp (T.af q).surjective) w
    simp only [Function.comp]
    rw [← o2, ← RingAut.mul_apply (T.af _), ← map_mul, inv_mul_cancel_right, map_mul, RingAut.mul_apply, hq, hq]
    exact yS w
  have c7 := ProcyclicUniformWeights.UniformWeights₂.conj_mem_cyc_conj_of_mem₂ (κ e q)⁻¹ (hy _ c6)
  refine he (κ e q)⁻¹ ?_
  convert c7 using 1
  simp only [map_mul, map_inv]
  group
end ProPGrothendieck.CurveFamilyReduction
