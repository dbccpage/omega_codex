import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveActionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.RestrictedGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.ProfiniteExtensionGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.GeometricPart
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.TowerTheorems

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionFalseCase
open AbsoluteGrothendieck IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
theorem exists_tower_group_extension {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {K k : Type} [Field K] [Field k] [CharZero k] [IsAlgClosed k] [Algebra K k] [Algebra.IsAlgebraic K k]
    (L : IntermediateField K k) (T : BranchedGaloisCover k Y.Q) (B : Finset T.KK) (hB : adjoin k B = fx k T.af ⊤) (hl : ∀ s : k ≃ₐ[L] k, ∃ τ κ, T.LiesOverWithActionFixing s τ κ B) :
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E) (_ : T2Space E) (j : Y.Q →* E) (π : E →* (k ≃ₐ[L] k))
      (κ : E →* MulAut Y.Q), Continuous j ∧ Function.Injective j ∧ Continuous π ∧ Function.Surjective π ∧ π.ker = j.range ∧ (∀ e q, j (κ e q) = e * j q * e⁻¹) ∧
      ∀ e, ∃ τ, T.LiesOverWithActionFixing (π e) τ (κ e) B := by
  have : IsAlgClosure L k := ⟨inferInstance, inferInstance⟩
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
  have hm : ∀ τ : RingAut T.KK, (∃ e, Φ e = τ) ↔ (∀ c : L, τ (algebraMap k _ c) = algebraMap k _ c) ∧ ∀ z ∈ B, τ z = z := fun τ => by
    rw [hΦ]
    refine ⟨fun h => ⟨fun c => h (algebraMap _ F c), fun z hz => h ⟨z, subset_adjoin _ _ hz⟩⟩, fun h ⟨c, hc⟩ => ?_⟩
    obtain ⟨_, a⟩ := OpenSubgroupCriterionThirdCase.exists_finset_fixing_of_mem_adjoin _ hc
    exact a τ.toRingHom (fun x _ => h.1 x) h.2
  have h1 := fun e => (hm (Φ e)).1 ⟨e, rfl⟩
  have ai := (algebraMap k T.KK).injective
  have : ∀ e, ∃ s : k ≃ₐ[L] k, ∀ c, Φ e (algebraMap k _ c) = algebraMap k _ (s c) := fun e =>
    ⟨(AlgEquiv.ofRingEquiv (R := L) (f := Φ e) (h1 e).1).restrictNormal k, fun c =>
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
  refine ⟨E, _, _, inferInstance, inferInstance, inferInstance, j, π, κ, continuous_of_isLocallyConstant_action hi ho j0 fun z => by simpa only [hj] using isLocallyConstant_orbit_map₂ T.lin.2 z,
    fun a b h => T.inj (by rw [← hj, ← hj]; exact congrArg Φ h), CurveSurfaceGroup.continuous_algEquiv_of_eventually_eq _ fun e c =>
      Filter.mem_of_superset (((isLocallyConstant_orbit_map₂ ho (algebraMap k _ c)).isOpen_fiber _).mem_nhds (show _ = Φ e _ from rfl)) fun y hy => ai (((hπ y c).symm.trans hy).trans (hπ e c)),
    fun s => ?_, le_antisymm (fun e he => ?_) ?_, fun e q => hi ?_, fun e => ⟨Φ e, hπ e, hκ e, (h1 e).2⟩⟩
  · obtain ⟨τ, -, h2, -, h3⟩ := hl s
    obtain ⟨e, rfl⟩ := (hm τ).2 ⟨fun c => (h2 _).trans (congrArg _ (s.commutes c)), h3⟩
    exact ⟨e, AlgEquiv.ext fun c => ai ((hπ e c).symm.trans (h2 c))⟩
  · obtain ⟨d, -, hd⟩ := exists_mem_closed_subgroup_eq_of_fixes T.lin.2 ⊤ isClosed_univ (Φ e) fun z hz => by
      rw [← tower_mem_fixedField_iff, ← hB] at hz
      obtain ⟨_, a⟩ := OpenSubgroupCriterionThirdCase.exists_finset_fixing_of_mem_adjoin _ hz
      exact a (Φ e).toRingHom (fun x _ => (hπ e x).trans (by rw [show π0 e = 1 from he]; rfl)) (h1 e).2
    exact ⟨d, hi ((hj d).trans hd)⟩
  · rintro _ ⟨q, rfl⟩
    exact AlgEquiv.ext fun c => ai ((hπ _ c).symm.trans (by rw [show Φ (j q) = _ from hj q]; exact T.lin.1 q c))
  · rw [map_mul, map_mul, map_inv]
    show Φ (j0 (κ0 e q)) = Φ e * Φ (j0 q) * _
    rw [hj, hj, hκ']
theorem tc_of_md : OpenSubgroupCriterionThirdCase.CurveModelExists → CurveFromTower := by
  classical
  rintro md p _ Y K k _ _ _ _ _ _ ρ em ⟨T, B, C, fl, hB, hC⟩
  obtain ⟨D, hD⟩ := md p Y k T fl em B fun z m => hB ▸ subset_adjoin _ _ m
  let L := adjoin K ((C ∪ D : Finset k) : Set k)
  have fx : ∀ (s : k ≃ₐ[L] k), ∀ a ∈ C ∪ D, s a = a := fun s a m => s.commutes ⟨a, subset_adjoin _ _ m⟩
  refine ⟨L, finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, ?_⟩
  obtain ⟨E, _, _, _, _, _, j, π, κ, jc, ji, pc, ps, pk, inn, ov⟩ := exists_tower_group_extension L T B hB fun s => hD s.toRingEquiv fun a m => fx s a (by simp [m])
  obtain ⟨Ω, _, _, _, M, θ, i, cv, ic, is, ik, ie⟩ := SurfaceActionLimitTower.C.allTowerFiniteness_holds p k Y.Q (tp Y.a) (tp Y.b) L E j π κ ⟨Y.odd, fun N h _ => Y.pro ⟨N, h⟩, surfaceSystem_top_of_isProPSurfaceGroup Y.sf⟩ Y.sf em
    jc ji pc ps pk inn T fl fun e => (ov e).imp fun _ o => ⟨o.1, o.2.1, by simp⟩
  obtain ⟨h, hh, h1, h2, h3⟩ := exists_geometric_surjective_hom jc ji pk ic is ik ie
  refine ⟨Ω, _, _, inferInstance, M, θ, h, cv, h1, h2, h3, ?_⟩
  rintro s σ c a ⟨κ', rfl, r⟩
  obtain rfl : σ = π (i s) := AlgEquiv.ext fun y => θ.injective ((a y).trans (ie s y).symm)
  obtain ⟨τ, o⟩ := hC _ _ r fun z m => fx _ z (by simp [m])
  obtain ⟨τ', o'⟩ := ov (i s)
  obtain ⟨q, e⟩ := OpenSubgroupCriterionThirdCase.exists_eq_mul_conj_of_eqOn_generators (σ := π (i s)) (τ := τ) (τ' := τ') hB.symm ⟨o.1, o.2.1, by simp⟩ ⟨o'.1, o'.2.1, by simp⟩ fun z m => (o.2.2 z m).trans (o'.2.2 z m).symm
  refine ⟨κ' q, fun u v b => ?_⟩
  have : h v = κ (i s) (h u) := ji (by simp [inn, hh, b])
  simp [this, e]
end ProPGrothendieck.OpenSubgroupCriterionFalseCase
