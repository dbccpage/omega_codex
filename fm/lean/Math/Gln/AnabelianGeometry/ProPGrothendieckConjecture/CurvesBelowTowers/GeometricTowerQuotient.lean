import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.StableSubfieldDescent

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField CurvesBelowTowersStatements
theorem exists_ringAut_restrict_fixing_base {F E Ω : Type} [Field F] [Field E] [Field Ω] [Algebra F E] [Normal F E] (e : E →+* Ω) (t : Ω →+* Ω)
    (h : ∀ c, t (e (algebraMap F E c)) = e (algebraMap F E c)) :
    ∃ τ : RingAut E, (∀ c, τ (algebraMap F E c) = algebraMap F E c) ∧ ∀ z, e (τ z) = t (e z) := by
  let _ : Algebra E Ω := e.toAlgebra
  let _ : Algebra F Ω := (e.comp (algebraMap F E)).toAlgebra
  have : IsScalarTower F E Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let φ : Ω →ₐ[F] Ω := { t with commutes' := h }
  exact ⟨(φ.restrictNormal' E).toRingEquiv, (φ.restrictNormal' E).commutes, φ.restrictNormal_commutes E⟩

variable {K Ω Q : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
  [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
  {M : IntermediateField K Ω} (T : BranchedGaloisCover (algebraicClosure K Ω) Q) (e : T.KK →ₐ[algebraicClosure K Ω] Ω)

omit [IsAlgClosed Ω] in
theorem exists_deck_eq_geometricGroup_action (he : (fx (algebraicClosure K Ω) T.af ⊤).map e = GeometricFunctionField M) (t : Ge M) : ∃ d, ∀ z, e (T.af d z) = t.1 (e z) := by
  have hg := tower_isGalois_fixedField_top T
  have h1 : ∀ z ∈ fx (algebraicClosure K Ω) T.af ⊤, t.1 (e z) = e z := fun z hz => geometricGroup_fixes_constantExtension M t (he ▸ ⟨z, hz, rfl⟩)
  have h2 := ((towerGaloisCorrespondence_holds _ Q T).2.1 ⊤ isOpen_univ).2.2
  obtain ⟨τ, a1, a2⟩ := exists_ringAut_restrict_fixing_base (F := fx (algebraicClosure K Ω) T.af ⊤) e.toRingHom (t.1 : Ω →+* Ω) fun c => h1 c.1 c.2
  obtain ⟨d, -, rfl⟩ := h2 τ fun z hz => a1 ⟨z, hz⟩
  exact ⟨d, a2⟩

omit [IsAlgClosed Ω] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] in
theorem deck_eq_of_embedded_action_eq {d d' : Q} (h : ∀ z, e (T.af d z) = e (T.af d' z)) : d = d' :=
  T.inj (RingEquiv.ext fun z => e.injective (h z))

omit [IsAlgClosed Ω] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] in
theorem isIntegral_tower_embedding (hc : Cv M ∅) (he : (fx (algebraicClosure K Ω) T.af ⊤).map e = GeometricFunctionField M) : e.toRingHom.IsIntegral := fun x => by
  have h1 : IsIntegral M x := (hc.2.2.2.1.isAlgebraic x).isIntegral
  have h2 : ∀ m : M, m.1 ∈ e.fieldRange := fun m => by
    have : m.1 ∈ GeometricFunctionField M := subset_adjoin _ _ m.2
    rw [← he] at this
    obtain ⟨z, -, hz⟩ := this
    exact ⟨z, hz⟩
  let _ : Algebra T.KK Ω := e.toRingHom.toAlgebra
  let φ : M →+* T.KK := (AlgEquiv.ofInjectiveField e).symm.toRingEquiv.toRingHom.comp
    ((algebraMap M Ω).codRestrict e.fieldRange h2)
  refine IsIntegral.map_of_comp_eq (R := M) (S := Ω) (T := T.KK) (U := Ω) φ (RingHom.id Ω) (RingHom.ext fun m => ?_) h1
  exact congrArg Subtype.val ((AlgEquiv.ofInjectiveField e).apply_symm_apply ⟨m.1, h2 m⟩)

theorem exists_continuous_hom_representing_tower (hc : Cv M ∅) (he : (fx (algebraicClosure K Ω) T.af ⊤).map e = GeometricFunctionField M) :
    ∃ i : Ge M →* Q, Continuous i ∧ Rep M i T e := by
  choose f hf using exists_deck_eq_geometricGroup_action T e he
  have := hc.2.2.2.1
  let i : Ge M →* Q := MonoidHom.mk' f fun s t => deck_eq_of_embedded_action_eq T e fun z => by
    rw [map_mul, RingAut.mul_apply, hf, hf, hf]; rfl
  refine ⟨i, ?_, fun x => ⟨?_, fun hx => ?_⟩, hf⟩
  · refine continuous_of_isLocallyConstant_action T.inj T.lin.2 i fun z => (IsLocallyConstant.iff_exists_open _).2 fun s =>
      ⟨{t | (s.1⁻¹ * t.1) ∈ MulAction.stabilizer (Ω ≃ₐ[M] Ω) (e z)}, ?_, by simp, fun t ht => e.injective ?_⟩
    · exact (stabilizer_isOpen_of_isIntegral (K := M) (e z)).preimage (f := fun t : Ge M => s.1⁻¹ * t.1) (by fun_prop)
    · have ht' : s.1⁻¹ (t.1 (e z)) = e z := ht
      refine (hf t z).trans (Eq.trans ?_ (hf s z).symm)
      rw [← congrArg s.1 ht', ← AlgEquiv.mul_apply, mul_inv_cancel]; rfl
  · rintro ⟨z, rfl⟩ s hs
    have hs' : f s = 1 := hs
    rw [← hf, hs', map_one]; rfl
  · let _ : Algebra T.KK Ω := e.toRingHom.toAlgebra
    have : Algebra.IsIntegral T.KK Ω := ⟨isIntegral_tower_embedding T e hc he⟩
    have : IsAlgClosure T.KK Ω := ⟨inferInstance, inferInstance⟩
    have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap (algebraicClosure K Ω) T.KK).injective
    have : IsGalois T.KK Ω := inferInstance
    refine (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := T.KK) x).2 fun γ => ?_
    have h1 : ∀ z, γ (e z) = e z := γ.commutes
    have h2 : ∀ y ∈ GeometricFunctionField M, γ y = y := fun y hy => by
      rw [← he] at hy
      obtain ⟨z, -, rfl⟩ := hy
      exact h1 z
    let s : Ω ≃ₐ[M] Ω := { γ.toRingEquiv with commutes' := fun m => h2 _ (subset_adjoin _ _ m.2) }
    have hs : s ∈ Ge M := (FinitelyGeneratedFields.mem_geometricGroup_iff_fixes_algebraic M s).2 fun y hy => h2 y ((GeometricFunctionField M).algebraMap_mem ⟨y, mem_algebraicClosure_iff.2 hy⟩)
    refine hx ⟨s, hs⟩ (deck_eq_of_embedded_action_eq T e fun z => ?_)
    rw [map_one]
    exact (hf _ z).trans (h1 z)

omit [IsAlgClosed Ω] [T2Space Q] in
theorem maxProPUnramifiedKernel_le_ker [TotallyDisconnectedSpace Q] {p : ℕ} [Fact p.Prime] (hp : ProP p Q) (hc : Cv M ∅)
    (he : (fx (algebraicClosure K Ω) T.af ⊤).map e = GeometricFunctionField M) {i : Ge M →* Q} (h1 : Continuous i) (h2 : Function.Surjective i)
    (hr : Rep M i T e) (hu : ∀ (O : Place (algebraicClosure K Ω) T.KK) (d : Q), ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d O O → d = 1) :
    MaxProPUnramifiedKernel M ∅ p ≤ i.ker := fun s hs => by
  have hin : ∀ V, IsPlaceTrivialOnConstants K V → ∀ t : Ge M, (∀ x ∈ V, V.valuation (t.1 x - x) < 1) → i t = 1 := fun V hV t ht => by
    have a1 : ∀ x ∈ V, t.1 x ∈ V := fun x hx => by
      have := V.add_mem _ _ ((V.valuation_le_one_iff _).1 (ht x hx).le) hx
      rwa [sub_add_cancel] at this
    have a2 : ∀ x, t.1 x ∈ V → x ∈ V := fun x hx => by
      by_contra hn
      have x0 : x ≠ 0 := fun h => hn (h ▸ V.zero_mem)
      have b1 : x⁻¹ ∈ V := (V.mem_or_inv_mem x).resolve_left hn
      have b2 : V.valuation x⁻¹ < 1 := by
        rw [map_inv₀]
        exact inv_lt_one_of_one_lt₀ (lt_of_not_ge fun h => hn ((V.valuation_le_one_iff _).1 h))
      have b3 := V.valuation.map_add_lt (ht _ b1) b2
      rw [sub_add_cancel, map_inv₀, map_inv₀] at b3
      have b4 : V.valuation (t.1 x) ≠ 0 := by simpa using x0
      exact absurd ((inv_lt_one₀ (zero_lt_iff.2 b4)).1 b3) (not_lt.2 ((V.valuation_le_one_iff _).2 hx))
    refine hu ⟨V.comap e.toRingHom, fun c => ?_, fun h => hV.1 (eq_top_iff.2 fun x _ => ?_)⟩ _ fun z => ?_
    · show e _ ∈ V
      rw [e.commutes]
      exact hV.2 _ (mem_algebraicClosure_iff.1 c.2)
    · have a3 : ∀ z, e.toRingHom z ∈ V := fun z => (h ▸ trivial : z ∈ V.comap e.toRingHom)
      let _ : Algebra T.KK Ω := e.toRingHom.toAlgebra
      have a4 : IsIntegral V x := IsIntegral.map_of_comp_eq (R := T.KK) (S := Ω) (T := V) (U := Ω)
        (e.toRingHom.codRestrict V a3) (RingHom.id Ω) (RingHom.ext fun _ => rfl) (isIntegral_tower_embedding T e hc he x)
      obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 a4
      exact y.2
    · show e z ∈ V ↔ e _ ∈ V
      rw [hr.2]
      exact ⟨a1 _, a2 _⟩
  by_contra hn
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := {i s}ᶜ) isOpen_compl_singleton
    (fun h => hn (Eq.symm h))
  have hN' : N.toSubgroup.Normal := N.isNormal'
  have : s ∈ N.toSubgroup.comap i := by
    refine Subgroup.mem_sInf.1 hs _ ⟨hN'.comap i, N.isOpen'.preimage h1, ?_, fun V hV _ t ht => ?_⟩
    · rw [Subgroup.index_comap_of_surjective _ h2]
      exact hp _ N.isOpen' hN'
    · show i t ∈ N.toSubgroup
      rw [hin V hV t ht]; exact one_mem _
  exact hN this rfl

omit [IsAlgClosed Ω] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] in
theorem ker_map_normal_of_Rep {i : Ge M →* Q} (hr : Rep M i T e) (hk : ∀ (s : Ω ≃ₐ[M] Ω) z, s (e z) ∈ Set.range e) :
    (i.ker.map (Ge M).subtype).Normal := ⟨by
  rintro _ ⟨t, ht, rfl⟩ s
  refine ⟨⟨_, (FinitelyGeneratedFields.geometricGroup_normal M).conj_mem _ t.2 s⟩, deck_eq_of_embedded_action_eq T e fun z => ?_, rfl⟩
  rw [hr.2, map_one]
  show s (t.1 (s⁻¹ (e z))) = e z
  rw [(hr.1 _).1 (hk s⁻¹ z) t ht, ← AlgEquiv.mul_apply, mul_inv_cancel]; rfl⟩
end ProPGrothendieck
