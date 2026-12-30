import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Levels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ConstantBaseChange

noncomputable section
namespace ProPGrothendieck.TowerLevels₃
open AbsoluteGrothendieck IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck.L0 (Qb)
variable {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]

theorem exists_curve_fixedField_of_isOpen {F : IntermediateField K Ω} {D} (cv : Cv F D) (H : Subgroup (Ω ≃ₐ[F] Ω)) (o : IsOpen (H : Set (Ω ≃ₐ[F] Ω))) :
    ∃ (A : Type) (_ : Field A) (_ : Algebra K A) (_ : Algebra A Ω) (_ : IsScalarTower K A Ω) (_ : FiniteDimensional K A) (M : IntermediateField A Ω) (D₁ : _), Cv M D₁ ∧
      (∀ U : ValuationSubring Ω, U.comap (algebraMap M Ω) ∈ D₁ ↔ U.comap (algebraMap F Ω) ∈ D) ∧ (∀ x ∈ F, x ∈ M) ∧ ∀ s, s ∈ H ↔ ∀ x ∈ M, s x = x := by
  obtain ⟨f, d, -, _, c⟩ := cv
  have := isGalois_of_isAlgClosed_of_charZero F
  have h := InfiniteGalois.fixingSubgroup_fixedField (k := F) (K := Ω) ⟨H, H.isClosed_of_isOpen o⟩
  obtain ⟨N, h⟩ : ∃ N : IntermediateField F Ω, N.fixingSubgroup = H := ⟨_, h⟩
  subst h
  have := (InfiniteGalois.isOpen_iff_finite N).1 o
  have : Algebra.EssFiniteType K F := essFiniteType_iff.2 f
  have g : (N.restrictScalars K).FG := essFiniteType_iff.1 (.comp K F N)
  have le : F ≤ N.restrictScalars K := fun x m => N.algebraMap_mem ⟨x, m⟩
  have hs : ∀ s, s ∈ N.fixingSubgroup ↔ ∀ x ∈ N.restrictScalars K, s x = x := fun s => IntermediateField.mem_fixingSubgroup_iff _ _
  generalize N.fixingSubgroup = H at hs
  generalize N.restrictScalars K = L at g le hs
  have t : Algebra.trdeg K Ω = 1 := (klT (L := F)).symm.trans d
  obtain ⟨A, lA, fA, a⟩ : ∃ A ≤ L, FiniteDimensional K A ∧ ∀ x ∈ L, IsAlgebraic K x → x ∈ A := by
    obtain ⟨S, rfl⟩ := g
    exact ⟨_, inf_le_left, finiteDimensional_adjoin_inf_algebraicClosure t S, fun x u v => ⟨u, mem_algebraicClosure_iff.2 v⟩⟩
  obtain ⟨M, rfl⟩ : ∃ M : IntermediateField A Ω, M.restrictScalars K = L := ⟨extendScalars lA, rfl⟩
  have al : Algebra.IsAlgebraic (M.restrictScalars K) Ω := ⟨fun x => (Algebra.IsAlgebraic.isAlgebraic (R := F) x).tower_top_of_subalgebra_le le⟩
  have : Algebra.IsAlgebraic M Ω := al
  have : Algebra.EssFiniteType K M := essFiniteType_iff.2 g
  refine ⟨A, _, _, _, inferInstance, fA, M, {W | W.comap (inclusion le : F →+* M.restrictScalars K) ∈ D}, ⟨essFiniteType_iff.1 (.of_comp K A M), ?_,
    bot_unique fun x u => ⟨⟨x, a _ x.2 ((isAlgebraic_iff.1 (mem_algebraicClosure_iff.1 u)).restrictScalars K)⟩, rfl⟩, ‹_›, klF le g c⟩, fun _ => .rfl, le, hs⟩
  rw [klT, ← t, ← trdeg_add_eq K A, trdeg_eq_zero (R := K), zero_add]

theorem isTorsionFree_of_field_extension (k κ : Type) [Field k] [Field κ] [Algebra k κ] : Module.IsTorsionFree k κ := inferInstance

theorem curve_fibre_of_finite_base_extension {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (A : Type) [Field A] [Algebra K A] [Algebra A Ω] [IsScalarTower K A Ω] [FiniteDimensional K A]
    (R : (Ω → Ω) → (Q → Q) → Prop) (k : IntermediateField K (algebraicClosure K Ω)) [FiniteDimensional K k]
    (h : SurfaceActionLimitTower.IsCompleteCurveOuterAction p fun (σ : algebraicClosure K Ω ≃ₐ[k] algebraicClosure K Ω) c => ∃ s, (∀ y, (σ y : Ω) = s y) ∧ R s c) :
    ∃ k' : IntermediateField A (algebraicClosure A Ω), FiniteDimensional A k' ∧
      SurfaceActionLimitTower.IsCompleteCurveOuterAction p fun (σ : algebraicClosure A Ω ≃ₐ[k'] algebraicClosure A Ω) c => ∃ s, (∀ y, (σ y : Ω) = s y) ∧ R s c := by
  classical
  have e : (algebraicClosure K Ω).toSubring = (algebraicClosure A Ω).toSubring := SetLike.ext fun x =>
    (mem_algebraicClosure_iff (F := K)).trans (.trans ⟨(·.tower_top A), (·.restrictScalars K)⟩ (mem_algebraicClosure_iff (F := A)).symm)
  let ι : algebraicClosure K Ω ≃+* algebraicClosure A Ω := RingEquiv.subringCongr e
  have hι : ∀ y, (ι y : Ω) = y := fun _ => rfl
  obtain ⟨S, hS⟩ := intermediateField_fg_of_finiteDimensional k
  have m : ∀ x ∈ k, ι x ∈ adjoin A (S.image ι : Set (algebraicClosure A Ω)) := by
    intro x u
    rw [← hS] at u
    induction u using adjoin_induction with
    | mem x u => exact subset_adjoin _ _ (by simpa using u)
    | algebraMap c =>
      have : ι (algebraMap K _ c) = algebraMap A _ (algebraMap K A c) := Subtype.ext (IsScalarTower.algebraMap_apply K A Ω c)
      rw [this]; exact IntermediateField.algebraMap_mem _ _
    | add x y _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
    | inv x _ h1 => rw [map_inv₀]; exact inv_mem h1
    | mul x y _ _ h1 h2 => rw [map_mul]; exact mul_mem h1 h2
  have := (algebraicClosure.isAlgClosure K Ω).isAlgClosed
  have := isTorsionFree_of_field_extension k (algebraicClosure K Ω)
  have : IsAlgClosure k (algebraicClosure K Ω) := ⟨inferInstance, inferInstance⟩
  have : CharZero k := algebraRat.charZero _
  refine ⟨_, finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, curveChangeOfConstants_holds p Q k _ _ _
    ((ι.toRingHom.comp (algebraMap k _)).codRestrict (adjoin A (S.image ι : Set (algebraicClosure A Ω))) fun x => m x x.2) ι _ _ (fun _ => rfl) ?_ h⟩
  rintro σ σ' c u ⟨s, v, r⟩
  exact ⟨s, fun y => (hι _).symm.trans ((congrArg Subtype.val (u y)).trans (v _)), r⟩

theorem curveTower_B1 : SurfaceActionLimitTower.OneFibreCurveCriterion → FamilyTower → B1 := by
  intro fu gt p _ K Ω _ _ _ _ _ _ _ F D V cv of
  have : CharZero K := RingHom.charZero (algebraMap K Ω)
  have sp : IsSubPadic p F := by
    let _ : Algebra ℚ_[p] F := ((algebraMap K F).comp (algebraMap ℚ_[p] K)).toAlgebra
    have : IsScalarTower ℚ_[p] K F := .of_algebraMap_eq fun _ => rfl
    have : Algebra.EssFiniteType K F := essFiniteType_iff.2 cv.1
    have : Algebra.EssFiniteType ℚ_[p] F := .comp _ K _
    exact ⟨F, _, _, fg_top _ _, ⟨.id _⟩⟩
  refine ⟨sp, ?_⟩
  rintro Y E _ _ _ _ _ j π κ ⟨jc, ji, πc, πo, πk, hκ⟩ ce ⟨k, _, cu⟩
  have := cv.2.2.2.1
  obtain ⟨A, _, _, _, _, _, M, D₁, cm, hD, le, hs⟩ := exists_curve_fixedField_of_isOpen cv _ πo
  have := cm.2.2.2.1
  let π' : E →* (Ω ≃ₐ[M] Ω) := .mk' (fun e => .ofRingEquiv (f := (π e).toRingEquiv) fun x => (hs _).1 ⟨e, rfl⟩ x x.2) fun a b => AlgEquiv.ext fun x =>
    AlgEquiv.ext_iff.1 (map_mul π a b) x
  have hπ : ∀ e x, π' e x = π e x := fun _ _ => rfl
  have up : ∀ s : Ω ≃ₐ[M] Ω, ∃ t ∈ π.range, ∀ x, t x = s x := fun s =>
    ⟨.ofRingEquiv (f := s.toRingEquiv) fun x => s.commutes ⟨x, le _ x.2⟩, (hs _).2 fun x u => s.commutes ⟨x, u⟩, fun _ => rfl⟩
  have su : Function.Surjective π' := fun s => let ⟨_, ⟨e, rfl⟩, u⟩ := up s; ⟨e, AlgEquiv.ext u⟩
  have ct : Continuous π' := by
    refine continuous_of_continuousAt_one _ fun U hU => ?_
    rw [map_one, mem_nhds_one_galois_iff_exists_finset] at hU
    obtain ⟨S, hS⟩ := hU
    have : {t : Ω ≃ₐ[F] Ω | ∀ x ∈ S, t x = x} ∈ nhds (π 1) := by rw [map_one, mem_nhds_one_galois_iff_exists_finset]; exact ⟨S, fun _ h => h⟩
    exact Filter.mem_of_superset (πc.continuousAt this) fun e h => hS _ h
  have kr : π'.ker = j.range := πk ▸ SetLike.ext fun e => AlgEquiv.ext_iff.trans (AlgEquiv.ext_iff (f := π e) (g := 1)).symm
  have pl : ∀ U : ValuationSubring Ω, IsPlaceTrivialOnConstants A U ↔ IsPlaceTrivialOnConstants K U := fun U => and_congr_right fun _ => forall_congr' fun x => imp_congr_left ⟨(·.restrictScalars K), (·.tower_top A)⟩
  obtain ⟨k', _, cu'⟩ := curve_fibre_of_finite_base_extension (p := p) A (fun s c => ∃ e, s = π e ∧ (∀ y, π e y ∈ V ↔ y ∈ V) ∧ c = κ e) k (by
    obtain ⟨Ω', _, _, _, M', θ, h, a, b, c, d, r⟩ := cu
    exact ⟨Ω', _, _, ‹_›, M', θ, h, a, b, c, d, fun s σ c u ⟨_, v, e, w, x, y⟩ => r s σ c u ⟨e, ⟨x, w ▸ v⟩, y⟩⟩)
  let _ : Algebra ℚ_[p] A := ((algebraMap K A).comp (algebraMap ℚ_[p] K)).toAlgebra
  have : IsScalarTower ℚ_[p] K A := .of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional ℚ_[p] A := Module.Finite.trans K A
  have gc : SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π' := by
    let _ := spectralNorm.normedField ℚ_[p] A
    let _ := spectralNorm.normedAlgebra ℚ_[p] A
    refine fu p A Ω Y.Q E M D₁ Y.g Y.a Y.b j π' Y.odd cm Y.sf Y.pro jc ji ct su kr ?_ ⟨V, ⟨(pl V).2 of.1, mt (hD V).1 of.2⟩, k', ‹_›, ?_⟩
    · intro U hU s h
      obtain ⟨t, m, u⟩ := up s
      obtain ⟨e, rfl, z⟩ := ce t ⟨U, ⟨(pl U).1 hU.1, mt (hD U).2 hU.2⟩, fun y v => u y ▸ h y v⟩ m
      refine ⟨e, AlgEquiv.ext u, fun q => ?_⟩
      have := hκ e q
      rw [z, MulAut.one_apply] at this
      exact mul_inv_eq_iff_eq_mul.1 this.symm
    · obtain ⟨Ω', _, _, _, M', θ, h, a, b, c, d, r⟩ := cu'
      exact ⟨Ω', _, _, ‹_›, M', θ, h, a, b, c, d, fun s σ c u ⟨e, x, v, y⟩ => r s σ c u ⟨_, v, e, rfl, x, funext fun q => ji ((y q).trans (hκ e q).symm)⟩⟩
  exact gt p Y Ω M E j π' κ (emb p Ω F sp).1 ⟨jc, ji, ct, by rw [π'.range_eq_top.2 su]; exact isOpen_univ, kr, hκ⟩ gc
end ProPGrothendieck.TowerLevels₃
