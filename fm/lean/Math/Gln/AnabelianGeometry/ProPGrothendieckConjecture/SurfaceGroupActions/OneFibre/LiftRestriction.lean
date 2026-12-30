import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.CompleteCurveTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.Kernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.TowerTheorems
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.TowerMapDescent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Descent.StableField

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionThirdCase
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion
section
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
theorem apply_eq_of_fixesMaxProPUnramifiedOutside (hι : Nonempty (k →+* Qb p)) {Y : ClosedProPSurfaceGroup p} (T : BranchedGaloisCover k Y.Q) (hT : T.IsFreeOnPlacesWithGenus Y.g) {M : Type} [Field M] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M]
    [Algebra k M] [IsScalarTower k (RatFunc k) M] (j : M →ₐ[k] T.KK) (hr : j.fieldRange = fx k T.af ⊤) : ∃ ι : T.KK →+* AlgebraicClosure M, (∀ m, ι (j m) = algebraMap M _ m) ∧
      ∀ w, w ∈ Set.range ι ↔ ∀ γ : ClassGroupPTorsion.GaM M, ClassGroupPTorsion.FixesMaxProPUnramifiedOutside p (∅ : Finset (Place k M)) γ → γ w = w := by
  have hF : ProfiniteSurfaceGroupLocal.Fix T.af j := fun z => ⟨fun h => hr.ge ((tower_mem_fixedField_top_iff T z).2 h), fun h => (tower_mem_fixedField_top_iff T z).1 (hr.le h)⟩
  obtain ⟨ι, ρ, hc, hs, hj, h1, -, h3, h4⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.absoluteGalois_surjective_onto_group k M Y.Q Y.Q T.KK T.af _ (MonoidHom.id Y.Q) T.lin hF
    continuous_id Function.surjective_id fun f hf => T.inj (hf.trans (map_one T.af).symm)
  have he : ∀ γ z, ι (T.af (ρ γ) z) = γ (ι z) := fun γ z => by
    obtain ⟨f, hf⟩ := h1 γ
    rw [h3 γ f hf]
    exact hf z
  let R : TowerInAlgebraicClosure₂ T := ⟨M, j, ι, ρ, hr, fun z => (hF z).symm, hj, hc, hs, he, fun w => ⟨by
    rintro ⟨z, rfl⟩ γ hγ
    rw [← he, hγ, map_one]
    rfl, fun h => h4 w fun γ hγ => h γ (h3 γ 1 fun z => by
      rw [map_one, hγ]
      rfl)⟩⟩
  obtain ⟨g1, g2⟩ := ((rep_of p k Y.Q T).2 R (sg_tp_generators Y).2.1).2 _ hT
  have hk : ∀ γ, R.π γ = 1 ↔ ClassGroupPTorsion.FixesMaxProPUnramifiedOutside p (∅ : Finset (Place k R.M)) γ := fun γ => ⟨fun h => (CurveSurfaceGroup.fixesMaxProPUnramifiedOutside_iff₂ _ γ).2
    ((genus_eq_iff_ker_le_unramifiedKernel hι ⟨R.iR, R.iD, R.iS, g1⟩ (presentation_of_isProPSurfaceGroup Y.sf) R.π R.cont R.surj fun δ hδ => g2 δ ((CurveSurfaceGroup.fixesMaxProPUnramifiedOutside_iff₂ _ δ).2 hδ)).1 rfl γ h), g2 γ⟩
  exact ⟨ι, hj, fun w => (R.img w).trans (forall_congr' fun γ => imp_congr_left (hk γ))⟩
theorem exists_surjective_hom_of_two_full_towers (hι : Nonempty (k →+* Qb p)) {Y Y' : ClosedProPSurfaceGroup p} (T : BranchedGaloisCover k Y.Q) (U : BranchedGaloisCover k Y'.Q) (hT : T.IsFreeOnPlacesWithGenus Y.g) (hU : U.IsFreeOnPlacesWithGenus Y'.g) (j : fx k T.af ⊤ →ₐ[k] U.KK)
    (hr : j.fieldRange = fx k U.af ⊤) : ∃ Θ : U.KK →+* T.KK, Function.Surjective Θ ∧ ∀ m, Θ (j m) = m := by
  obtain ⟨_, _, _, -⟩ := hT.1
  obtain ⟨ι, h1, h2⟩ := apply_eq_of_fixesMaxProPUnramifiedOutside hι T hT (fx k T.af ⊤).val (fieldRange_val _)
  obtain ⟨ι', h3, h4⟩ := apply_eq_of_fixesMaxProPUnramifiedOutside hι U hU j hr
  obtain ⟨Θ, h⟩ := th_fac ι' ι fun z => (h2 _).2 ((h4 _).1 ⟨z, rfl⟩)
  refine ⟨Θ, fun z => ?_, fun m => ι.injective ((h _).trans ((h3 m).trans (h1 m).symm))⟩
  obtain ⟨w, hw⟩ := (h4 _).2 ((h2 _).1 ⟨z, rfl⟩)
  exact ⟨w, ι.injective ((h w).trans hw)⟩
theorem exists_full_tower_of_curve (hι : Nonempty (k →+* Qb p)) (M : Type) [Field M] [Algebra k M] (g : ℕ) (hp : p ≠ 2) (hg : 2 ≤ g) (h : IsFunctionFieldOfGenus k M g) :
    ∃ (Y : ClosedProPSurfaceGroup p) (T : BranchedGaloisCover k Y.Q), T.IsFreeOnPlacesWithGenus Y.g ∧ Nonempty (M ≃ₐ[k] fx k T.af ⊤) := by
  obtain ⟨_, _, _, h⟩ := h
  subst h
  obtain ⟨-, ⟨Q, _, _, _, _, _, _, π, hπ⟩, h3⟩ := CurveSurfaceGroup.curveGroupExists_holds p k M (AlgebraicClosure M) ∅
  obtain ⟨a, b, x, h⟩ := pk p k M (AlgebraicClosure M) Q π ∅ hι hπ
  change Fin 0 → Q at x
  obtain ⟨T, hT⟩ := exists_full_tower_of_unramified_quotient₂ (k := k) π hπ.1 hπ.2.1 fun V O δ h =>
    (hπ.2.2 δ).2 fun N _ _ _ hN => hN V O δ (Finset.notMem_empty V) h
  refine ⟨{ Q := Q, g := _, a := a, b := b, odd := hp, pro := fun U => ?_, sf := ⟨hg, (ClosedSurfaceTowers.Cv.rel_nil_eq_prod_commutators a b x).symm.trans h.1, fun P _ _ hP α β hr => ?_⟩ }, T, hT⟩
  · have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
    have : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    obtain ⟨n, hn⟩ := (h3 Q π hπ).1 U.toSubgroup.normalCore
      (Subgroup.isOpen_of_isClosed_of_finiteIndex _ (U.toSubgroup.normalCore_isClosed U.isClosed)) inferInstance
    obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 (hn ▸ Subgroup.index_dvd_of_le U.toSubgroup.normalCore_le)
    exact ⟨m, hm⟩
  · obtain ⟨t, ⟨h0, ha, hb, -⟩, hu⟩ := h.2 P hP α β Fin.elim0 ((ClosedSurfaceTowers.Cv.rel_nil_eq_prod_commutators α β _).trans hr)
    exact ⟨t, ⟨h0, funext ha, funext hb⟩, fun s ⟨k0, ka, kb⟩ => hu s ⟨k0, congrFun ka, congrFun kb, fun c => Fin.elim0 c⟩⟩
variable {k₀ : Type} [Field k₀] [CharZero k₀] [IsAlgClosed k₀] (hι : Nonempty (k →+* Qb p)) {Y : ClosedProPSurfaceGroup p} (T : BranchedGaloisCover k Y.Q) (hT : T.IsFreeOnPlacesWithGenus Y.g) (ι : k₀ →+* k)
include hι hT
theorem adjoin_eq_top_of_algebraically_closed_subfield {M : Type} [Field M] [Algebra k₀ M] (J : M →+* fx k T.af ⊤) (hJ : Cx ι J) {n : ℕ} (hn : IsFunctionFieldOfGenus k₀ M n) (E : Subfield T.KK) (hE : ∀ z, IsAlgebraic E z → z ∈ E)
    (h : ∀ m, (J m).1 ∈ E) : adjoin k (E : Set T.KK) = ⊤ := by
  obtain rfl : Y.g = n := ((gn_holds₂ k _ _ n (constantExtension_genus k₀ k ι _ _ J hJ n hn)).1 (RingEquiv.refl k) (RingEquiv.refl _) (fun _ => rfl) _).1 hT.1
  obtain ⟨Y', T', h1, ⟨μ⟩⟩ := exists_full_tower_of_curve (hι.map (·.comp ι)) M _ Y.odd Y.sf.1 hn
  obtain ⟨U, I, hI⟩ := bcx_holds k₀ k _ ι T'
  obtain ⟨-, -, -, g1, g2⟩ := glu_holds₂ k₀ k _ ι T' T' U U I I hI hI
  obtain ⟨j, ⟨j1, j2⟩, -⟩ := constantExtension_map k₀ k ι _ _ I (kex_holds k₀ k _ ι T' U I hI) ι _ _ J hJ rfl ((fx k₀ T'.af ⊤).val.comp μ.toAlgHom).toRingHom (RingEquiv.refl _) (RingEquiv.refl _)
    ((fx k₀ T'.af ⊤).val.comp μ.toAlgHom).commutes fun _ => rfl
  replace j1 : ∀ z, j (J z) = I (μ z) := j1
  let j' : fx k T.af ⊤ →ₐ[k] U.KK := { j with commutes' := j2 }
  obtain ⟨Θ, s, e⟩ := exists_surjective_hom_of_two_full_towers hι T U hT ((g2 _).1 h1) j' (by
    rw [AlgHom.fieldRange_eq_map, ← hJ.gen, adjoin_map, g1 ⊤ isOpen_univ]
    congr 1
    ext w
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
      exact ⟨_, (μ m).2, (j1 m).symm⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, ⟨μ.symm ⟨y, hy⟩, rfl⟩, (j1 _).trans (by rw [μ.apply_symm_apply])⟩)
  let Θ' : U.KK →ₐ[k] T.KK := { Θ with commutes' := fun c => (congrArg Θ (j2 c).symm).trans (e _) }
  obtain ⟨y, hy, -, ha⟩ := (finiteOrbitsTranscendenceOne_holds k₀ _ T'.KK T'.af T'.lin).2.2 _ h1.1
  let f : k₀⟮y⟯ →+* E := ((Θ.comp I).comp (algebraMap k₀⟮y⟯ T'.KK)).codRestrict E fun w => by
    obtain ⟨m, hm⟩ := μ.surjective ⟨w.1, adjoin_simple_le_iff.2 hy w.2⟩
    have := e (J m)
    rw [show j' (J m) = I w.1 from (j1 m).trans (by rw [hm])] at this
    exact this.symm ▸ h m
  refine top_unique (((AlgHom.fieldRange_eq_top (f := Θ')).2 s).ge.trans ?_)
  rw [AlgHom.fieldRange_eq_map, ← hI.gen, adjoin_map]
  refine adjoin.mono _ _ _ ?_
  rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
  exact hE _ ((ha.isAlgebraic z).ringHom_of_comp_eq f (Θ.comp I) f.injective rfl)
theorem lift_mem_range_subtower (T₀ : BranchedGaloisCover k₀ Y.Q) {J : T₀.KK →+* T.KK} (hJ : T₀.Ext ι T J) (s₀ : k₀ ≃+* k₀) (s : k ≃+* k) {τ : RingAut T.KK} {κ : MulAut Y.Q} (h : ∀ a, ι (s₀ a) = s (ι a))
    (hτ : T.LiesOverWithActionFixing s τ κ ∅) (z : T₀.KK) : τ (J z) ∈ Set.range J := by
  obtain ⟨g1, g2, -⟩ := glu_holds₂ k₀ k _ ι T₀ T₀ T T J J hJ hJ
  refine g2 _ fun σ ρ hρ e => ?_
  have h1 : ∀ a, σ (ι a) = ι a := fun a => (algebraMap k T.KK).injective (by rw [← hρ.1, ← hJ.cst, e])
  let σ' := (s.trans σ.symm).trans s.symm
  have h2 : ∀ a, ι (RingEquiv.refl k₀ a) = σ' (ι a) := fun a => (s.symm_apply_eq.2 (σ.symm_apply_eq.2 (by
    show s (ι a) = σ (s (ι a))
    rw [← h, h1]))).symm
  obtain ⟨r, ⟨r1, r2⟩, -⟩ := g1 (RingHom.id _) (RingEquiv.refl k₀) σ' (fun _ => rfl) h2
  replace r1 : ∀ z, r (J z) = J z := r1
  have r3 : ∀ d w, r (T.af d w) = T.af d (r w) := fun d => DFunLike.congr_fun ((g1 (T₀.af d) (RingEquiv.refl k₀) σ' (T₀.lin.1 d) h2).unique (y₁ := r.comp (T.af d)) (y₂ := (T.af d : T.KK →+* T.KK).comp r)
    ⟨fun w => (congrArg r (hJ.eqv d w).symm).trans (r1 _), fun c => (congrArg r (T.lin.1 d c)).trans (r2 c)⟩
    ⟨fun w => (congrArg (T.af d) (r1 w)).trans (hJ.eqv d w).symm, fun c => (congrArg (T.af d) (r2 c)).trans (T.lin.1 d _)⟩)
  let θ : T.KK →ₐ[k] T.KK := { ((τ.trans ρ).trans τ.symm).toRingHom.comp r with
    commutes' := fun c => τ.symm_apply_eq.2 (by
      show ρ (τ (r _)) = _
      rw [r2, hτ.1, hρ.1, hτ.1]
      simp [σ']) }
  have := SurfaceActionLimitTower.C.allEquivariantEmbeddingUnique_holds₂ p k Y.Q _ _ Y.Q (sg_tp_generators Y) hι T T ⊤ (Subgroup.subtype ⊤) θ (AlgHom.id _ _) hT isOpen_univ (by simp) fun v w =>
    ⟨τ.symm_apply_eq.2 (by
      show ρ (τ (r (T.af v w))) = τ (T.af v (τ.symm (ρ (τ (r w)))))
      rw [r3, hτ.2.1, hτ.2.1, hρ.2.1, τ.apply_symm_apply]
      rfl), rfl⟩
  have e1 : ρ (τ (r (J z))) = τ (J z) := τ.symm_apply_eq.1 (DFunLike.congr_fun this (J z))
  rwa [r1] at e1
theorem exists_lift_restrict_to_subtower (T₀ : BranchedGaloisCover k₀ Y.Q) {J : T₀.KK →+* T.KK} (hJ : T₀.Ext ι T J) (s₀ : k₀ ≃+* k₀) (s : k ≃+* k) (τ : RingAut T.KK) (κ : MulAut Y.Q) (h : ∀ a, ι (s₀ a) = s (ι a))
    (hτ : T.LiesOverWithActionFixing s τ κ ∅) : ∃ τ₀, T₀.LiesOverWithActionFixing s₀ τ₀ κ ∅ ∧ ∀ z, J (τ₀ z) = τ (J z) := by
  obtain ⟨t, ht⟩ := th_res τ J fun z => ⟨fun ⟨w, hw⟩ => by
    have := lift_mem_range_subtower hι T hT ι T₀ hJ s₀.symm s.symm (τ := τ.symm) (κ := κ.symm) (fun a => by rw [s.eq_symm_apply, ← h, s₀.apply_symm_apply])
      ⟨fun c => τ.symm_apply_eq.2 (by rw [hτ.1, s.apply_symm_apply]), fun d y => τ.symm_apply_eq.2 (by rw [hτ.2.1, τ.apply_symm_apply, κ.apply_symm_apply]), by simp⟩ w
    rwa [hw, τ.symm_apply_apply] at this, fun ⟨w, hw⟩ => hw ▸ lift_mem_range_subtower hι T hT ι T₀ hJ s₀ s h hτ w⟩
  exact ⟨t, ⟨fun c => J.injective (by rw [ht, hJ.cst, hJ.cst, hτ.1, h]), fun d z => J.injective (by rw [ht, hJ.eqv, hJ.eqv, hτ.2.1, ht]), by simp⟩, ht⟩
end
end ProPGrothendieck.OpenSubgroupCriterionThirdCase
