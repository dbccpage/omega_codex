import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.BoundedFunctions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PullbackOfForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PrincipalDivisors

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionLimitTower.J AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped Pointwise IntermediateField

theorem exists_coordinate_eq_of_transcendental {k F : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F] {n : ℕ} (hg : IsFunctionFieldOfGenus k F n) (t : F) (ht : Transcendental k t) :
    ∃ (_ : Algebra (RatFunc k) F) (_ : FiniteDimensional (RatFunc k) F) (_ : IsScalarTower k (RatFunc k) F), gen k F = n ∧ algebraMap (RatFunc k) F RatFunc.X = t := by
  obtain ⟨i1, i2, i3, rfl⟩ := hg
  have fd := (poleDivisorDegree_holds₂ (k := k) t ht).1
  let e := RatFunc.algEquivOfTranscendental t ht
  let φ : RatFunc k →ₐ[k] F := k⟮t⟯.val.comp e.toAlgHom
  let j1 : Algebra (RatFunc k) F := φ.toRingHom.toAlgebra
  have j2 : @FiniteDimensional (RatFunc k) F _ _ j1.toModule :=
    RingHom.Finite.comp (g := algebraMap k⟮t⟯ F) (f := e.toAlgHom.toRingHom) (RingHom.finite_algebraMap.2 fd) (RingHom.Finite.of_surjective _ e.surjective)
  have j3 : @IsScalarTower k (RatFunc k) F _ j1.toSMul _ := @IsScalarTower.of_algebraMap_eq k (RatFunc k) F _ _ _ _ j1 _ fun c => (φ.commutes c).symm
  refine ⟨j1, j2, j3, le_antisymm ?_ ?_, RatFunc.algEquivOfTranscendental_X t ht⟩
  · exact (@same k _ _ _ F _ j1 j2 _ j3 F _ _ _ i1 i2 _ i3 _).1
  · exact (@same k _ _ _ F _ i1 i2 _ i3 F _ _ _ j1 j2 _ j3 _).1

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem isGalois_of_transcendental_mem {p : ℕ} [Fact p.Prime] (X : ClosedCurveField p) (M : IntermediateField (Qb p) X.Ω) (t : X.Ω) (ht : Transcendental (Qb p) t) (hM : t ∈ M) : IsGalois M X.Ω := by
  have alg : Algebra.IsAlgebraic M X.Ω := by
    have h1 := trdeg_add_eq (Qb p) M (A := X.Ω)
    rw [X.dim] at h1
    have : Algebra.Transcendental (Qb p) M := ⟨⟨⟨t, hM⟩, fun h => ht (h.algHom M.val)⟩⟩
    have h2 : 0 < Algebra.trdeg (Qb p) M := trdeg_pos _ _
    rw [← trdeg_eq_zero_iff]
    by_contra h3
    have h4 := add_le_add (Cardinal.one_le_iff_ne_zero.2 h2.ne') (Cardinal.one_le_iff_ne_zero.2 h3)
    rw [h1] at h4
    norm_num at h4
  have : IsAlgClosure M X.Ω := ⟨inferInstance, alg⟩
  infer_instance

theorem exists_fixedField_of_isOpen_ker {M Ω G : Type} [Field M] [Field Ω] [Algebra M Ω] [IsGalois M Ω] [Group G] (R : (Ω ≃ₐ[M] Ω) →* G) (T : Set Ω) (hT : T.Finite)
    (h : ∀ σ, (∀ z ∈ T, σ z = z) → R σ = 1) : ∃ (L : IntermediateField M Ω) (ρ : R.range →* (L ≃ₐ[M] L)), FiniteDimensional M L ∧ (∀ z, z ∈ L ↔ ∀ σ, R σ = 1 → σ z = z) ∧
      (∀ σ, (∀ z ∈ L, σ z = z) → R σ = 1) ∧ (∀ σ (γ : R.range), R σ = γ → ∀ z : L, (ρ γ z : Ω) = σ z) ∧ Module.finrank M L = Nat.card R.range := by
  have op : IsOpen (R.ker : Set (Ω ≃ₐ[M] Ω)) := by
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
    have : ∀ᶠ σ : Ω ≃ₐ[M] Ω in nhds 1, ∀ z ∈ T, σ z = z :=
      (Filter.eventually_all_finite hT).2 fun z _ => (stabilizer_isOpen_of_isIntegral (K := M) z).mem_nhds (Subgroup.one_mem _)
    exact this.mono fun σ a => h σ a
  let K : ClosedSubgroup (Ω ≃ₐ[M] Ω) := ⟨R.ker, Subgroup.isClosed_of_isOpen _ op⟩
  have kn : K.Normal := R.normal_ker
  have ff : (IntermediateField.fixedField K.1).fixingSubgroup = R.ker := InfiniteGalois.fixingSubgroup_fixedField K
  have fd : FiniteDimensional M (IntermediateField.fixedField K.1) := (InfiniteGalois.isOpen_iff_finite _).1 (by rw [ff]; exact op)
  have ga : IsGalois M (IntermediateField.fixedField K.1) := (InfiniteGalois.normal_iff_isGalois _).1 (by rw [ff]; exact R.normal_ker)
  let e := (QuotientGroup.quotientKerEquivRange R).symm.trans (InfiniteGalois.normalAutEquivQuotient K)
  refine ⟨IntermediateField.fixedField K.1, e.toMonoidHom, fd, fun z => IntermediateField.mem_fixedField_iff _ _, fun σ a => ?_, fun σ γ a z => ?_, ?_⟩
  · rw [← MonoidHom.mem_ker, ← ff]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 a
  · have : (QuotientGroup.quotientKerEquivRange R).symm γ = (σ : _ ⧸ R.ker) := (MulEquiv.symm_apply_eq _).2 (Subtype.ext a.symm)
    have b : e γ = InfiniteGalois.normalAutEquivQuotient K σ := congrArg (InfiniteGalois.normalAutEquivQuotient K) this
    show (e γ z : Ω) = _
    rw [b, InfiniteGalois.normalAutEquivQuotient_apply]
    exact AlgEquiv.restrictNormal_commutes σ _ z
  · rw [← IsGalois.card_aut_eq_finrank]
    exact (Nat.card_congr e.toEquiv).symm

theorem vertexFunctionFields_holds : VertexFunctionFields := by
  intro p _ _ Q G _ _ _ _ _ _ _ g h r x _ hL S v
  obtain ⟨tm, hg⟩ := S.curveCondition v
  have gal := isGalois_of_transcendental_mem S.X (S.M v) S.t S.tr tm
  obtain ⟨j1, j2, j3, hg, hx⟩ := exists_coordinate_eq_of_transcendental hg ⟨S.t, tm⟩ fun h => S.tr (h.algHom (S.M v).val)
  have : IsScalarTower ℚ_[p] (S.M v) S.X.Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have fx : ∀ σ : S.X.Ω ≃ₐ[S.M v] S.X.Ω, σ.restrictScalars ℚ_[p] ∈ S.X.PointwiseFixingSubgroup (S.M v) := fun σ => mem_Fx_iff_forall_apply_eq.2 fun z hz => σ.commutes ⟨z, hz⟩
  have lf : ∀ s ∈ S.X.PointwiseFixingSubgroup (S.M v), ∃ σ : S.X.Ω ≃ₐ[S.M v] S.X.Ω, σ.restrictScalars ℚ_[p] = s := fun s hs =>
    ⟨AlgEquiv.ofRingEquiv (f := s.toRingEquiv) fun z => mem_Fx_iff_forall_apply_eq.1 hs z z.2, rfl⟩
  let R0 : (S.X.Ω ≃ₐ[S.M v] S.X.Ω) →* Q := MonoidHom.mk' (fun σ => S.π v (σ.restrictScalars ℚ_[p])) fun σ τ => S.mul _ _ (fx σ) _ (fx τ)
  obtain ⟨T, hT, hπ⟩ := S.con v ⟨r.ker, hL.2.1⟩
  obtain ⟨L, ρ, fd, l1, l2, l3, l4⟩ := exists_fixedField_of_isOpen_ker (r.comp R0) T hT fun σ a => hπ (σ.restrictScalars ℚ_[p]) (mem_Fx_iff_forall_apply_eq.2 fun z hz => hz.elim (a z) fun hz => σ.commutes ⟨z, hz⟩)
  have l5 : ∀ z, z ∈ L ↔ ∀ s ∈ S.J r.ker v, s z = z := fun z => by
    rw [l1]
    refine ⟨fun a s hs => ?_, fun a σ hσ => a (σ.restrictScalars ℚ_[p]) ⟨fx σ, hσ⟩⟩
    obtain ⟨σ, rfl⟩ := lf s hs.1
    exact a σ hs.2
  refine ⟨⟨⟨S.M v⟩, (S.M v).val, congrArg Subtype.val hx, Subtype.range_coe, hg⟩, fun s => ⟨fun hs => ?_, fun hs => mem_Fx_iff_forall_apply_eq.2 fun z hz => hz s hs⟩, fun V hV hm s hs e => ?_, ?_, ?_⟩
  · have hs' : s ∈ S.X.PointwiseFixingSubgroup (S.M v) := mem_Fx_iff_forall_apply_eq.2 fun z hz => mem_Fx_iff_forall_apply_eq.1 hs z fun s' h' => mem_Fx_iff_forall_apply_eq.1 h'.1 z hz
    obtain ⟨σ, rfl⟩ := lf s hs'
    exact ⟨hs', l2 σ fun z hz => mem_Fx_iff_forall_apply_eq.1 hs z ((l5 z).1 hz)⟩
  · exact (S.ker v ⟨s, hs⟩).2 fun N _ _ _ a => a V hV (fun b hb s' h' e' => hm ⟨b, hb, s', h', e'⟩) ⟨s, hs⟩ e
  · rintro V ⟨b, rfl, s, hs, rfl⟩
    exact smul_mem_PP_of_mem_Fx_insert_Cs (mem_Fx_insert_Cs_iff.2 ⟨mem_Fx_iff_forall_apply_eq.1 hs _ tm, fun a => mem_Fx_iff_forall_apply_eq.1 hs _ ((S.M _).algebraMap_mem a)⟩) (S.marking₂ b).1
  · let k1 : Algebra (RatFunc (Qb p)) L := ((algebraMap (S.M v) L).comp (algebraMap (RatFunc (Qb p)) (S.M v))).toAlgebra
    have k0 : IsScalarTower (RatFunc (Qb p)) (S.M v) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have k2 : FiniteDimensional (RatFunc (Qb p)) L := Module.Finite.trans (S.M v) L
    have k3 : IsScalarTower (Qb p) (RatFunc (Qb p)) L := IsScalarTower.of_algebraMap_eq fun c => by
      rw [IsScalarTower.algebraMap_apply (RatFunc (Qb p)) (S.M v) L, ← IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) (S.M v)]
      rfl
    have rg : ∀ z, z ∈ (L.val.restrictScalars (Qb p)).range ↔ z ∈ L := fun z => ⟨fun ⟨y, e⟩ => e ▸ y.2, fun a => ⟨⟨z, a⟩, rfl⟩⟩
    refine ⟨⟨L⟩, L.val.restrictScalars (Qb p), (r.comp R0).range, (AlgEquiv.restrictScalarsHom (RatFunc (Qb p))).comp ρ, congrArg Subtype.val hx, fun z => (rg z).trans (l5 z), fun γ => ?_,
      fun s hs γ e z => ?_, ?_⟩
    · refine ⟨fun ⟨σ, e⟩ => ⟨_, fx σ, e⟩, fun ⟨s, hs, e⟩ => ?_⟩
      obtain ⟨σ, rfl⟩ := lf s hs
      exact ⟨σ, e⟩
    · obtain ⟨σ, rfl⟩ := lf s hs
      exact l3 σ γ e z
    · have le : S.M v ≤ (L.val.restrictScalars (Qb p)).fieldRange := fun z hz => (rg z).2 (L.algebraMap_mem ⟨z, hz⟩)
      have : IntermediateField.extendScalars le = L := IntermediateField.ext fun z => rg z
      exact (IntermediateField.relfinrank_eq_finrank_of_le le).trans (by rw [this]; exact l4)

theorem vertexFunctionFields_of_embeddedPlaces : EmbeddedFunctionFieldPlaces → VertexFunctionFields := fun _ => vertexFunctionFields_holds
end ProPGrothendieck.NodalCurveReduction
