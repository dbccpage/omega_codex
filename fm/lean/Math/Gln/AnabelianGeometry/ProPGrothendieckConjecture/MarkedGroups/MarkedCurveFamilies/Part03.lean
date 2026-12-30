import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.OuterCentraliserDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.TowerTheorems
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Reduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.Main

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
open ProPGrothendieck.TowerLevels₃ (ProPLevel)
theorem on_act {p : ℕ} [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) {k F E : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra F k] [Algebra.IsAlgebraic F k]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] (j : Y.Q →* E) (π : E →* (k ≃ₐ[F] k)) (κ : E →* MulAut Y.Q)
    (hk : Nonempty (k →+* PadicAlgCl p)) (jc : Continuous j) (ji : Function.Injective j) (πc : Continuous π) (πk : π.ker = j.range) (hκ : ∀ e q, j (κ e q) = e * j q * e⁻¹)
    (T : BranchedGaloisCover k Y.Q) (hT : T.IsFreeOnPlacesWithGenus Y.g) (h : ∀ e, ∃ τ, T.LiesOverWithActionFixing (π e) τ (κ e) ∅) (B : Finset T.KK) : ∃ U : OpenSubgroup E, ∀ e ∈ U, ∃ τ, T.LiesOverWithActionFixing (π e) τ (κ e) B := by
  have : CharZero F := (algebraMap F k).charZero
  have : IsAlgClosure F k := ⟨inferInstance, inferInstance⟩
  have : IsGalois F k := {}
  obtain ⟨M, hM⟩ : ∃ M : IntermediateField F k, M.fixingSubgroup = π.range := ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨π.range, (isCompact_range πc).isClosed⟩⟩
  have hs : ∀ s, s ∈ π.range ↔ ∀ x ∈ M, s x = x := fun s => hM ▸ IntermediateField.mem_fixingSubgroup_iff _ _
  let π' : E →* (k ≃ₐ[M] k) := .mk' (fun e => .ofRingEquiv (f := (π e).toRingEquiv) fun x => (hs _).1 ⟨e, rfl⟩ x x.2) fun a b => AlgEquiv.ext fun x =>
    AlgEquiv.ext_iff.1 (map_mul π a b) x
  have su : Function.Surjective π' := fun s =>
    let ⟨e, u⟩ := (hs (s.restrictScalars F)).2 fun x u => s.commutes ⟨x, u⟩
    ⟨e, AlgEquiv.ext fun x => DFunLike.congr_fun u x⟩
  have ct : Continuous π' := by
    refine continuous_of_continuousAt_one _ fun U hU => ?_
    rw [map_one, mem_nhds_one_galois_iff_exists_finset] at hU
    obtain ⟨S, hS⟩ := hU
    have : {t : k ≃ₐ[F] k | ∀ x ∈ S, t x = x} ∈ nhds (π 1) := by rw [map_one, mem_nhds_one_galois_iff_exists_finset]; exact ⟨S, fun _ h => h⟩
    exact Filter.mem_of_superset (πc.continuousAt this) fun e h => hS _ h
  have kr : π'.ker = j.range := πk ▸ SetLike.ext fun e => AlgEquiv.ext_iff.trans (AlgEquiv.ext_iff (f := π e) (g := 1)).symm
  obtain ⟨Φ, f1, -, f3⟩ := SurfaceActionLimitTower.C.allTowerAction_holds p k Y.Q (tp Y.a) (tp Y.b) M E j π' κ (sg_tp_generators Y) Y.sf hk jc ji ct su kr hκ T hT h
  obtain ⟨U, hU⟩ := OpenSubgroupCriterionThirdCase.exists_openSubgroup_mem_iff_fixes_finite Φ f3 B.finite_toSet
  exact ⟨U, fun e he => ⟨Φ e, (f1 e).1, (f1 e).2.1, (hU e).1 he⟩⟩
theorem on_holds : LevelActionContinuous := by
  intro p _ k Q _ _ _ _ _ _ _ _ _ hp hk F E _ _ _ _ _ _ _ _ j π κ sp ex J l R E₁ _ _ _ _ _ _ j₁ κ₁ m₁ ko lv fl
  obtain ⟨T, B₀, C, hT, -, hC⟩ := fl
  obtain ⟨jc, ji, hκ, mc, ms, jR, -, lv⟩ := lv
  obtain ⟨-, -, πc, -, πk, -⟩ := ex
  have : CompactSpace R := isCompact_iff_compactSpace.1 R.isClosed.isCompact
  obtain ⟨π₁, h1⟩ : ∃ π₁ : E₁ →* (k ≃ₐ[F] k), ∀ e : R, π₁ (m₁ e) = π e :=
    ⟨m₁.liftOfSurjective ms ⟨π.comp R.toSubgroup.subtype, fun e he => πk.ge ((lv e).2.2.1 he)⟩, fun u => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ u⟩
  have c1 : Continuous π₁ := (mc.isClosedMap.isQuotientMap mc ms).continuous_iff.2 ((πc.comp continuous_subtype_val).congr fun e => (h1 e).symm)
  have k1 : ∀ y, π₁ y = 1 ↔ y ∈ j₁.range := fun y => ⟨fun hy => by
    obtain ⟨e, rfl⟩ := ms y
    obtain ⟨q, a⟩ := πk.le ((h1 e).symm.trans hy)
    exact ⟨_, ((lv e).2.1 ⟨q, (jR q).1 (a ▸ e.2)⟩ a.symm).symm⟩, by
    rintro ⟨y, rfl⟩
    obtain ⟨u, rfl⟩ := l.sur y
    rw [← (lv ⟨j u, (jR _).2 u.2⟩).2.1 u rfl, h1]
    exact πk.ge ⟨u, rfl⟩⟩
  let H : Subgroup E₁ := (fixingSubgroup (k ≃ₐ[F] k) (C : Set k)).comap π₁
  have hH : ∀ y, y ∈ H ↔ ∀ z ∈ C, π₁ y z = z := fun y => _root_.mem_fixingSubgroup_iff _
  have oH : IsOpen (H : Set E₁) := Subgroup.isOpen_of_mem_nhds _ (g := 1) (by
    have : {t : k ≃ₐ[F] k | ∀ x ∈ C, t x = x} ∈ nhds (π₁ 1) := by rw [map_one, mem_nhds_one_galois_iff_exists_finset]; exact ⟨C, fun _ h => h⟩
    exact Filter.mem_of_superset (c1.continuousAt this) fun e h => (hH e).2 h)
  have : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen oH).isCompact
  let j₂ : l.Y.Q →* H := j₁.codRestrict H fun q => (hH _).2 fun z _ => by rw [(k1 _).2 ⟨q, rfl⟩]; rfl
  refine ⟨T, hT, fun B => ?_⟩
  obtain ⟨U, hU⟩ := on_act l.Y j₂ (π₁.comp H.subtype) (κ₁.comp H.subtype) hk (jc.subtype_mk _) (fun a b h => ji (congrArg Subtype.val h)) (c1.comp continuous_subtype_val)
    (SetLike.ext fun y : H => (k1 y.1).trans ⟨fun ⟨q, a⟩ => ⟨q, Subtype.ext a⟩, fun ⟨q, a⟩ => ⟨q, congrArg Subtype.val a⟩⟩) (fun e q => Subtype.ext (hκ _ _)) T hT (fun ⟨y, hy⟩ => by
      obtain ⟨e, rfl⟩ := ms y
      obtain ⟨τ, a, b, -⟩ := hC (π₁ (m₁ e)).toRingEquiv e trivial ((hH _).1 hy) fun z => by rw [h1]; rfl
      exact ⟨τ, a, b, by simp⟩) B
  refine ⟨⟨((U.toSubgroup.map H.subtype).comap m₁).map R.toSubgroup.subtype, R.isOpen.isOpenMap_subtype_val _ ((oH.isOpenMap_subtype_val _ U.isOpen).preimage mc)⟩, ?_⟩
  rintro _ ⟨e, ⟨y, hy, he⟩, rfl⟩
  obtain ⟨τ, a⟩ := hU y hy
  refine ⟨τ, _, ?_, (lv e).1⟩
  change T.LiesOverWithActionFixing (π₁ y.1) τ (κ₁ y.1) B at a
  rw [show y.1 = m₁ e from he, h1] at a
  exact a
end ProPGrothendieck.MarkedSurfaceGroups
