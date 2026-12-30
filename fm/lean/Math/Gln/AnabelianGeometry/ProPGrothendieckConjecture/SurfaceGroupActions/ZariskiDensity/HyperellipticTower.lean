import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.Main

noncomputable section
namespace ProPGrothendieck.SurfaceZariskiDensity
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.SurfaceActionWeightCriterion Polynomial
open scoped Pointwise Matrix Classical
theorem exists_algHom_of_sq_eq_aeval {k M N : Type} [Field k] [Field M] [Field N] [Algebra k M] [Algebra k N] {x y : M} {x' y' : N} (t : Transcendental k x) (t' : Transcendental k x') (f : k[X])
    (e : y ^ 2 = aeval x f) (e' : y' ^ 2 = aeval x' f) (tp : k⟮x, y⟯ = ⊤) (rk : Module.finrank k⟮x⟯ M = 2) : ∃ φ : M →ₐ[k] N, φ x = x' ∧ φ y = y' := by
  let ψ : k⟮x⟯ →ₐ[k] N := k⟮x'⟯.val.comp ((RatFunc.algEquivOfTranscendental x t).symm.trans (RatFunc.algEquivOfTranscendental x' t')).toAlgHom
  have ψx : ψ (AdjoinSimple.gen k x) = x' := by
    rw [show AdjoinSimple.gen k x = RatFunc.algEquivOfTranscendental x t RatFunc.X from Subtype.ext (RatFunc.algEquivOfTranscendental_X x t).symm]
    simp [ψ]
  let _ := ψ.toRingHom.toAlgebra
  have : IsScalarTower k k⟮x⟯ N := .of_algebraMap_eq fun c => (ψ.commutes c).symm
  have : FiniteDimensional k⟮x⟯ M := Module.finite_of_finrank_eq_succ rk
  have i : IsIntegral k⟮x⟯ y := .of_finite _ _
  have top : k⟮x⟯⟮y⟯ = ⊤ := restrictScalars_injective k (by rw [adjoin_simple_adjoin_simple, tp]; rfl)
  have m : minpoly k⟮x⟯ y = X ^ 2 - C (aeval (AdjoinSimple.gen k x) f) := (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic i) (monic_X_pow_sub_C _ two_ne_zero)
    (minpoly.dvd _ _ (by rw [map_sub, aeval_X_pow, aeval_C, ← aeval_algebraMap_apply, e]; exact sub_self _))
    (by rw [natDegree_X_pow_sub_C, ← adjoin.finrank i, top, finrank_top', rk])).symm
  let pb := (adjoin.powerBasis i).map ((equivOfEq top).trans topEquiv)
  have g : pb.gen = y := rfl
  have hy : aeval y' (minpoly k⟮x⟯ pb.gen) = 0 := by
    rw [g, m, map_sub, aeval_X_pow, aeval_C, ← aeval_algebraMap_apply, e']
    exact sub_eq_zero.2 (congrArg (aeval · f) ψx.symm)
  exact ⟨(pb.lift y' hy).restrictScalars k, ((pb.lift _ hy).commutes (AdjoinSimple.gen k x)).trans ψx, pb.lift_gen _ hy⟩
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
theorem exists_tower_algEquiv_of_two_le_genus {p : ℕ} [Fact p.Prime] (η : Nonempty (k →+* Qb p)) (M : Type) [Field M] [Algebra k M] {g : ℕ} (hp : p ≠ 2) (hg : 2 ≤ g) (gn : IsFunctionFieldOfGenus k M g) :
    ∃ (Y : ClosedProPSurfaceGroup p) (T : BranchedGaloisCover k Y.Q), Y.g = g ∧ T.IsFreeOnPlacesWithGenus g ∧ Nonempty (M ≃ₐ[k] fx k T.af ⊤) := by
  obtain ⟨_, _, _, rfl⟩ := gn
  obtain ⟨-, ⟨Q, _, _, _, _, _, _, π, hπ⟩, h3⟩ := CurveSurfaceGroup.curveGroupExists_holds p k M (AlgebraicClosure M) ∅
  obtain ⟨a, b, x, h⟩ := pk p k M (AlgebraicClosure M) Q π ∅ η hπ
  change Fin 0 → Q at x
  obtain ⟨T, hT⟩ := exists_full_tower_of_unramified_quotient₂ (k := k) π hπ.1 hπ.2.1 fun V O δ h =>
    (hπ.2.2 δ).2 fun N _ _ _ hN => hN V O δ (Finset.notMem_empty V) h
  refine ⟨{ Q := Q, g := _, a := a, b := b, odd := hp, pro := fun U => ?_, sf := ⟨hg, (ClosedSurfaceTowers.Cv.rel_nil_eq_prod_commutators a b x).symm.trans h.1, fun P _ _ hP α β hr => ?_⟩ }, T, rfl, hT⟩
  · have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
    have : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    obtain ⟨n, hn⟩ := (h3 Q π hπ).1 U.toSubgroup.normalCore
      (Subgroup.isOpen_of_isClosed_of_finiteIndex _ (U.toSubgroup.normalCore_isClosed U.isClosed)) inferInstance
    obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 (hn ▸ Subgroup.index_dvd_of_le U.toSubgroup.normalCore_le)
    exact ⟨m, hm⟩
  · obtain ⟨t, ⟨h0, ha, hb, -⟩, hu⟩ := h.2 P hP α β Fin.elim0 ((ClosedSurfaceTowers.Cv.rel_nil_eq_prod_commutators α β _).trans hr)
    exact ⟨t, ⟨h0, funext ha, funext hb⟩, fun s ⟨k0, ka, kb⟩ => hu s ⟨k0, congrFun ka, congrFun kb, fun c => Fin.elim0 c⟩⟩
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p}
theorem actsOnSecondHomologyBy_cyclotomicCharacter_of_Ov (η : Nonempty (k →+* Qb p)) (T : BranchedGaloisCover k Y.Q) (hF : T.IsFreeOnPlacesWithGenus Y.g) {ζ : ℕ → k} (hζ : CurveSurfaceGroup.Eps p ζ) {σ : k ≃+* k} {τ κ} (ov : T.LiesOverWithActionFixing σ τ κ ∅) :
    NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp Y.a) (tp Y.b) κ (cyclotomicCharacter k p σ : ℤ_[p]ˣ) := by
  obtain ⟨h1, h2, -⟩ := ov
  have : NeZero (p : k) := ⟨by exact_mod_cast (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨⟨R⟩, hR⟩ := rep_of p k Y.Q T
  obtain ⟨hg, hk⟩ := (hR R fun N hN _ => Y.pro ⟨N, hN⟩).2 _ hF
  replace hk := fun γ h => hk γ ((CurveSurfaceGroup.fixesMaxProPUnramifiedOutside_iff₂ ∅ γ).2 h)
  have hG : CurveSurfaceGroup.Grp p (∅ : Finset (Place k R.M)) R.π := ⟨R.cont, R.surj, fun γ =>
    ⟨(genus_eq_iff_ker_le_unramifiedKernel η ⟨R.iR, R.iD, R.iS, hg⟩ (presentation_of_isProPSurfaceGroup Y.sf) R.π R.cont R.surj hk).1 rfl γ, hk γ⟩⟩
  obtain ⟨Ψ, hΨ⟩ := exists_algebraicClosure_equiv_of_towerField_equiv R R τ
  obtain ⟨a, ha⟩ := exists_ringEquiv_restrict_of_range_stable R.j.toRingHom τ fun w => ((R.fix _).trans ⟨fun h d => τ.injective (by rw [h2, h]), fun h d => by
    obtain ⟨d, rfl⟩ := κ.surjective d
    rw [← h2, h]⟩).trans (R.fix w).symm
  replace ha : ∀ m, R.j (a m) = τ (R.j m) := ha
  refine actsOnSecondHomologyBy_of_semilinear (presentation_of_isProPSurfaceGroup Y.sf).1 R.π hG hζ
    σ _ (fun m => cyclotomicCharacter.spec p σ _ (hζ m).1.pow_eq_one) a Ψ (fun c => R.j.injective ?_) (fun z => ?_) _ fun γ γ' h => T.inj (RingEquiv.ext fun z => ?_)
  · show R.j _ = R.j _
    rw [ha, R.j.commutes, R.j.commutes, h1]
  · rw [← R.ovr, ← R.ovr, hΨ, ha]
  · obtain ⟨z, rfl⟩ := τ.surjective z
    apply R.ι.injective
    rw [← h2, R.eqv, ← hΨ, ← hΨ, h, R.eqv]
theorem tower_isAlgebraic_and_exists_lift_of_Ov (T : BranchedGaloisCover k Y.Q) (L : Type) [Field L] [Algebra L k] [Algebra.IsAlgebraic L k] (B : Finset T.KK) (hB : adjoin k B = fx k T.af ⊤) :
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E) (_ : T2Space E) (j : Y.Q →* E) (π : E →* (k ≃ₐ[L] k)) (κ : E →* MulAut Y.Q) (Φ : E →* RingAut T.KK),
      Continuous j ∧ Function.Injective j ∧ Continuous π ∧ π.ker = j.range ∧ (∀ e q, j (κ e q) = e * j q * e⁻¹) ∧ (∀ e, T.LiesOverWithActionFixing (π e) (Φ e) (κ e) B) ∧
      (∀ S : Subfield T.KK, (B : Set T.KK) ⊆ S → (∀ c, algebraMap k T.KK (algebraMap L k c) ∈ S) → Algebra.IsAlgebraic S T.KK) ∧
      ∀ (s : k ≃ₐ[L] k) τ c, T.LiesOverWithActionFixing s τ c B → ∃ e, π e = s ∧ κ e = c := by
  have := isTorsionFree_of_field_algebra L k
  have : IsAlgClosure L k := ⟨inferInstance, inferInstance⟩
  let _ : Algebra L T.KK := ((algebraMap k T.KK).comp (algebraMap L k)).toAlgebra
  have : IsScalarTower L k T.KK := .of_algebraMap_eq fun _ => rfl
  let F := adjoin L (B : Set T.KK)
  have aM : ∀ z ∈ fx k T.af ⊤, z ∈ algebraicClosure F T.KK := fun z hz => by
    rw [← hB] at hz
    induction hz using adjoin_induction with
    | mem x h => exact (algebraicClosure F T.KK).algebraMap_mem ⟨x, subset_adjoin _ _ h⟩
    | algebraMap x => exact mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic (R := L) x).algebraMap.tower_top F)
    | add _ _ _ _ a b => exact add_mem a b
    | inv _ _ a => exact inv_mem a
    | mul _ _ _ _ a b => exact mul_mem a b
  have : Algebra.IsAlgebraic F T.KK := by
    have := tower_isGalois_fixedField_top T
    exact isAlgebraic_of_mem_algebraicClosure (fx k T.af ⊤) fun z => aM z z.2
  obtain ⟨E, _, _, _, _, _, _, Φ, hi, ho, hΦ⟩ := exists_profinite_galoisGroup_ringAut F T.KK
  have hm : ∀ τ : RingAut T.KK, (∃ e, Φ e = τ) ↔ (∀ c : L, τ (algebraMap L _ c) = algebraMap L _ c) ∧ ∀ z ∈ B, τ z = z := fun τ => by
    rw [hΦ]
    refine ⟨fun h => ⟨fun c => h (algebraMap _ F c), fun z hz => h ⟨z, subset_adjoin _ _ hz⟩⟩, fun h ⟨c, hc⟩ => ?_⟩
    show τ c = c
    induction hc using adjoin_induction with
    | mem x k => exact h.2 x k
    | algebraMap x => exact h.1 x
    | add _ _ _ _ a b => rw [map_add, a, b]
    | inv _ _ a => rw [map_inv₀, a]
    | mul _ _ _ _ a b => rw [map_mul, a, b]
  have h1 := fun e => (hm (Φ e)).1 ⟨e, rfl⟩
  have ai := (algebraMap k T.KK).injective
  have : ∀ e, ∃ s : (k ≃ₐ[L] k), ∀ c, Φ e (algebraMap k _ c) = algebraMap k _ (s c) := fun e =>
    ⟨((AlgEquiv.ofRingEquiv (R := L) (f := Φ e) (h1 e).1).restrictNormal k), fun c =>
      (AlgEquiv.restrictNormal_commutes (AlgEquiv.ofRingEquiv (R := L) (f := Φ e) (h1 e).1) k c).symm⟩
  choose π0 hπ using this
  let π : E →* (k ≃ₐ[L] k) := MonoidHom.mk' π0 fun a b => AlgEquiv.ext fun c => ai (by rw [AlgEquiv.mul_apply, ← hπ, ← hπ, ← hπ, map_mul, RingAut.mul_apply])
  have kM : ∀ e, ∀ z ∈ fx k T.af ⊤, Φ e z ∈ fx k T.af ⊤ := fun e z hz => by
    rw [← hB] at hz ⊢
    induction hz using adjoin_induction with
    | mem x h => rw [(h1 e).2 x h]; exact subset_adjoin _ _ h
    | algebraMap x => rw [hπ]; exact IntermediateField.algebraMap_mem _ _
    | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
    | inv _ _ a => rw [map_inv₀]; exact inv_mem a
    | mul _ _ _ _ a b => rw [map_mul]; exact mul_mem a b
  choose κ0 hκ using fun e => exists_mulAut_of_preserves_fixedField T.inj T.lin.2 (Φ e) fun z => by
    rw [← tower_mem_fixedField_top_iff, ← tower_mem_fixedField_top_iff]
    exact ⟨fun h => by simpa [← RingAut.mul_apply, ← map_mul] using kM e⁻¹ _ h, kM e z⟩
  have hκ' : ∀ e d, T.af (κ0 e d) = Φ e * T.af d * (Φ e)⁻¹ := fun e d => by
    rw [eq_mul_inv_iff_mul_eq]; exact RingEquiv.ext fun z => (hκ e d z).symm
  let κ : E →* MulAut Y.Q := MonoidHom.mk' κ0 fun a b => MulEquiv.ext fun d => T.inj (by
    rw [MulAut.mul_apply, hκ', hκ', hκ', map_mul]; group)
  choose j0 hj using fun q => (hm (T.af q)).2 ⟨fun c => T.lin.1 q _, fun z hz => (tower_mem_fixedField_top_iff T z).1 (hB ▸ subset_adjoin _ _ hz) q⟩
  let j : Y.Q →* E := MonoidHom.mk' j0 fun a b => hi (by rw [map_mul, hj, hj, hj, map_mul])
  have πj : ∀ q, π (j q) = 1 := fun q => AlgEquiv.ext fun c => ai ((hπ _ c).symm.trans (by rw [show Φ (j q) = _ from hj q]; exact T.lin.1 q c))
  refine ⟨E, _, _, inferInstance, inferInstance, inferInstance, j, π, κ, Φ, continuous_of_isLocallyConstant_action hi ho j0 fun z => by simpa only [hj] using isLocallyConstant_orbit_map₂ T.lin.2 z, fun a b h => T.inj (by rw [← hj, ← hj]; exact congrArg Φ h),
    CurveSurfaceGroup.continuous_algEquiv_of_eventually_eq _ fun e c => Filter.mem_of_superset (((isLocallyConstant_orbit_map₂ ho (algebraMap k _ c)).isOpen_fiber _).mem_nhds (show _ = Φ e _ from rfl)) fun y hy => ai ((hπ y c).symm.trans (hy.trans (hπ e c))),
    le_antisymm (fun e he => ?_) ?_, fun e q => hi (by
      rw [map_mul, map_mul, map_inv]
      show Φ (j0 (κ0 e q)) = Φ e * Φ (j0 q) * _
      rw [hj, hj, hκ']), fun e => ⟨hπ e, hκ e, (h1 e).2⟩, fun S a b => ⟨fun z => (Algebra.IsAlgebraic.isAlgebraic (R := F) z).ringHom_of_comp_eq
      ((algebraMap F T.KK).codRestrict S fun w => (adjoin_le_iff (T := S.toIntermediateField b)).2 a w.2) (RingHom.id _) (RingHom.injective _) rfl⟩, fun s τ c ov => ?_⟩
  · obtain ⟨d, -, hd⟩ := exists_mem_closed_subgroup_eq_of_fixes T.lin.2 ⊤ isClosed_univ (Φ e) fun z hz => by
      rw [← tower_mem_fixedField_iff, ← hB] at hz
      induction hz using adjoin_induction with
      | mem x k => exact (h1 e).2 x k
      | algebraMap x => rw [hπ, show π0 e = 1 from he]; rfl
      | add _ _ _ _ a b => rw [map_add, a, b]
      | inv _ _ a => rw [map_inv₀, a]
      | mul _ _ _ _ a b => rw [map_mul, a, b]
    exact ⟨d, hi ((hj d).trans hd)⟩
  · rintro _ ⟨q, rfl⟩
    exact πj q
  · obtain ⟨e, rfl⟩ := (hm τ).2 ⟨fun a => (ov.1 _).trans (congrArg _ (s.commutes a)), ov.2.2⟩
    refine ⟨e, AlgEquiv.ext fun a => ai ((hπ e a).symm.trans (ov.1 a)), MulEquiv.ext fun d => T.inj (RingEquiv.ext fun z => ?_)⟩
    obtain ⟨z, rfl⟩ := (Φ e).surjective z
    exact (hκ e d z).symm.trans (ov.2.1 d z)
theorem hyperellipticTower_branchedGaloisCover (η : Nonempty (k →+* Qb p)) (T : BranchedGaloisCover k Y.Q) (auxiliaryFullCondition : T.IsFreeOnPlacesWithGenus Y.g) (B : Finset k) (hB : B.card = 2 * Y.g + 1) (h0 : 0 ∉ B) {x' y' : T.KK} (tx : Transcendental k x')
    (e' : y' ^ 2 = ∏ b ∈ B, (x' - algebraMap _ _ b)) (xy : k⟮x', y'⟯ = fx k T.af ⊤) : y' ≠ 0 ∧ relfinrank k⟮x'⟯ (fx k T.af ⊤) = 2 ∧ IsUnramifiedOutside₄ x' B ∧ IsUnramifiedOutside₄ x'⁻¹ (insert 0 (B.image (·⁻¹))) ∧
      ∀ (σ : k ≃+* k) (u : ℤˣ), (∀ b ∈ B, σ b = b) → ∃ τ κ, T.LiesOverWithActionFixing σ τ κ ∅ ∧ τ x' = x' ∧ τ y' = (u : ℤ) • y' := by
  have eo := openImage_eo_holds
  have ke := openImage_ke_holds
  obtain ⟨M, _, _, x, y, -, y0, e, tp, rk, e1, e2, th⟩ := openImage_hq_holds k Y.g B hB h0
  obtain ⟨φ, rfl, rfl⟩ := exists_algHom_of_sq_eq_aeval e1.1 tx (∏ b ∈ B, (Polynomial.X - C b)) (by simpa using e) (by simpa using e') tp rk
  let μ : M ≃ₐ[k] fx k T.af ⊤ := φ.equivFieldRange.trans (equivOfEq (by rw [AlgHom.fieldRange_eq_map, ← tp, adjoin_map, Set.image_pair, xy]))
  let i : M →ₐ[k] T.KK := (fx k T.af ⊤).val.comp μ.toAlgHom
  have hi : (⊤ : IntermediateField k M).map i = fx k T.af ⊤ := by
    ext z
    exact ⟨fun ⟨w, _, h⟩ => h ▸ (μ w).2, fun h => ⟨μ.symm ⟨z, h⟩, trivial, congrArg Subtype.val (μ.apply_symm_apply _)⟩⟩
  change i y ≠ 0 ∧ relfinrank k⟮i x⟯ _ = 2 ∧ IsUnramifiedOutside₄ (i x) B ∧ IsUnramifiedOutside₄ (i x)⁻¹ _ ∧ ∀ (σ : k ≃+* k) (u : ℤˣ), _ → ∃ τ κ, T.LiesOverWithActionFixing σ τ κ ∅ ∧ τ (i x) = i x ∧ τ (i y) = (u : ℤ) • i y
  clear_value μ
  refine ⟨by simpa using y0, ?_, eo p Y _ T auxiliaryFullCondition _ _ (eo_map_algEquiv μ e1), ?_, fun σ u h => ?_⟩
  · rw [← hi, ← Set.image_singleton, ← adjoin_map, relfinrank_map_map, relfinrank_top_right, rk]
  · rw [← map_inv₀]; exact eo p Y _ T auxiliaryFullCondition _ _ (eo_map_algEquiv μ e2)
  · obtain ⟨θ, t1, t2, t3⟩ := th σ u h
    obtain ⟨τ, κ, ov, hτ⟩ := ke p Y _ T auxiliaryFullCondition η σ ((μ.symm.toRingEquiv.trans θ).trans μ.toRingEquiv) fun a => by simp [t1]
    exact ⟨τ, κ, ov, by simpa [t2, i] using hτ (μ x), by simpa [t3, i, -zsmul_eq_mul] using hτ (μ y)⟩
end ProPGrothendieck.SurfaceZariskiDensity
