import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.CuspMatching.CurveStabilizer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.PadicCurves.FixedFields

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology IntermediateField
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {X : ClosedCurveField p}
theorem im_gt (n : ℕ) : ∀ B : Subgroup (padicAbsGaloisGroup p), Birational₂.IsSubnormalUpToFiniteIndex n B → HyperbolicCurves.IsGaloisTowerOverSubPadic p n (fixedField B) := by
  induction n with
  | zero =>
    rintro _ rfl
    rw [InfiniteGalois.fixedField_bot]
    exact ⟨ℚ_[p], _, _, fg_top_iff.2 inferInstance, ⟨(botEquiv ℚ_[p] (Qb p)).toRingHom⟩⟩
  | succ n ih =>
  rintro B ⟨c, D, le, st, sd⟩
  let r : D →* (Qb p ≃ₐ[fixedField D] Qb p) := .mk' (fun g => .ofRingEquiv (f := g.1.toRingEquiv) fun x => x.2 g) fun _ _ => rfl
  obtain ⟨a, b⟩ := Birational₂.isGalois_fixedField_map_of_normal r (B.subgroupOf D) (eq_bot_iff.2 fun x m => ⟨⟨x, fun g => m ⟨_, g, rfl⟩⟩, rfl⟩)
  refine Birational₂.gt_of_surjective (L := fixedField ((B.subgroupOf D).map r)) ((algebraMap _ (Qb p)).codRestrict (fixedField B) fun x g => x.2 ⟨_, ⟨g, le g.2⟩, g.2, rfl⟩)
    (fun x => ⟨⟨x, by rintro ⟨_, g, m, rfl⟩; exact x.2 ⟨g, m⟩⟩, rfl⟩) (st.elim (fun o => ?_) fun o => ⟨_, _, _, b o, ih D sd⟩)
  have := a o
  exact (galois_tower_basic_holds p _ _ _ (galois_tower_basic_holds p n _ (fixedField D) (ih D sd)).1).2.1 (fg_top_iff.2 inferInstance)
theorem im_gen (D : CurveWithCusps X) {U : Subgroup X.Au} (d : D.J ≤ U) (h : HyperbolicCurves.HoldsNearIdentity₃ X (· ∈ U)) : ∃ S : Set X.Ω, S.Finite ∧ D.J = X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃) ∧ (∃ t ∈ S, Transcendental (Qb p) t) ∧ X.PointwiseFixingSubgroup S ≤ U := by
  obtain ⟨S, f, j, t, t1, t2⟩ := D.lv
  obtain ⟨T, g, h⟩ := h
  have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem (trdeg_ambient_eq_one (K := ℚ_[p])) (adjoin ℚ_[p] S) (subset_adjoin _ _ t1) fun a => t2 (a.tower_top _)).2
  have l : X.PointwiseFixingSubgroup S ≤ (restrictScalarsToAut (adjoin ℚ_[p] S)).range := fun s m => ⟨.ofRingEquiv (f := s.toRingEquiv) fun x => ringHom_eq_on_adjoin (f := (s : X.Ω →+* X.Ω)) (g := .id _) s.commutes (mem_Fx_iff_forall_apply_eq.1 m) x x.2, rfl⟩
  generalize adjoin ℚ_[p] S = F at *
  have := isGalois_of_isAlgClosed_of_charZero F
  have o : IsOpen (U.comap (restrictScalarsToAut F) : Set (X.Ω ≃ₐ[F] X.Ω)) := Subgroup.isOpen_of_mem_nhds _ (((eventually_all_finite g).2 fun y _ => RestrictedRamification.eventually_algEquiv_apply_eq₃ 1 y).mono fun u e => h (restrictScalarsToAut F u) (mem_Fx_iff_forall_apply_eq.2 e))
  have u : (fixedField (U.comap (restrictScalarsToAut F))).fixingSubgroup = U.comap (restrictScalarsToAut F) := InfiniteGalois.fixingSubgroup_fixedField ⟨_, Subgroup.isClosed_of_isOpen _ o⟩
  have := (InfiniteGalois.isOpen_iff_finite _).1 (u.symm ▸ o)
  obtain ⟨R, r⟩ := essFiniteType_iff.1 (inferInstance : Algebra.EssFiniteType F (fixedField (U.comap (restrictScalarsToAut F))))
  refine ⟨S ∪ R, f.union R.finite_toSet, le_antisymm (fun s m => mem_Fx_iff_forall_apply_eq.2 fun x a => ?_) ((Fx_le_Fx_of_subset (by grind)).trans j.ge), ⟨t, .inl t1, t2⟩, fun s m => ?_⟩
  · obtain ⟨s, rfl⟩ := l (Fx_le_Fx_of_subset Set.subset_union_left (j.le m))
    rcases a with (a | a) | a
    exacts [mem_Fx_iff_forall_apply_eq.1 (j.le m) x (.inl a), r.le (subset_adjoin _ _ a) ⟨s, d m⟩, mem_Fx_iff_forall_apply_eq.1 (j.le m) x (.inr a)]
  obtain ⟨s, rfl⟩ := l (Fx_le_Fx_of_subset Set.subset_union_left m)
  exact u.le fun x => ringHom_eq_on_adjoin (f := (s : X.Ω →+* X.Ω)) (g := .id _) s.commutes (fun z a => mem_Fx_iff_forall_apply_eq.1 m z (.inr a)) x (r.ge x.2)
theorem exists_hasInfiniteOuterImage (p2 : p ≠ 2) {K : Type} [Field K] [Algebra ℚ_[p] K] [Algebra K X.Ω] [IsScalarTower ℚ_[p] K X.Ω] [Algebra.IsAlgebraic ℚ_[p] K] (T : Finset X.Ω) [Algebra.IsAlgebraic (adjoin K (T : Set X.Ω)) X.Ω] {B : Subgroup (padicAbsGaloisGroup p)}
    (hB : ∀ g, X.res (restrictScalarsToAut (adjoin K (T : Set X.Ω)) g) ∈ B) (na : ∃ x y, x * y * x⁻¹ * y⁻¹ ∉ NuS (adjoin K (T : Set X.Ω)) ∅ {p}) (iu : HasInfiniteOuterImage₂ {p} (adjoin K (T : Set X.Ω)) ∅) {D : CurveWithCusps X} (j : D.J = X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃)) :
    ∃ (Y : ClosedProPSurfaceGroup p) (_ : NodalCurveWithGroup p Y.Q Y.g) (A : HyperbolicCurves.Cu X Y.Q), IsProPGroupOfCompletion A D ∧ HasInfiniteOuterImage₃ A B := by
  obtain ⟨t, t1, t2⟩ := sc_tr (trdeg_ambient_eq_one (K := K)) T
  have cv := isCurve_adjoin_of_transcendental X.dim T (Set.empty_subset _) t1 fun a => t2 (isAlgebraic_iff_mem_Cs.2 (isAlgebraic_Qb_iff_mem_Cs.1 a))
  have := cv.2.2.2.1
  obtain ⟨ψ, -, -, e, nu⟩ := sc_two (K := Qb p) (F := K) p (Set.empty_subset (T : Set X.Ω)) fun x => isAlgebraic_iff_mem_Cs.trans isAlgebraic_Qb_iff_mem_Cs.symm
  rw [← range_adjoin_eq_Fx_union_Cs (K := Qb p)] at j
  rw [sc_p0] at cv nu
  rw [sc_p0, ← proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ hp.out, ← proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ hp.out] at nu
  generalize adjoin (Qb p) (T : Set X.Ω) = M at *
  generalize adjoin K (T : Set X.Ω) = L at *
  obtain ⟨Q, _, _, _, _, k, k1, k2, k3⟩ := mvQ (N := NuS M ∅ {p}) (nuS_normal₂ _) (ProSigmaSurfaceGroups.isClosed_NuS _ _ _)
  have G : IsProPCurveGroup p ∅ k := ⟨cv, k1, k2, k3.trans (proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ hp.out)⟩
  obtain ⟨_, _, -⟩ := existsUnramifiedContinuousMap_holds p X p2 _ _ Q k G
  obtain ⟨A, tg, pk, on, -⟩ := exists_curve_model_baseChange existsUnramifiedContinuousMap_holds p2 G
  have nc : ∀ V, ¬ A.IsCuspPlace V := fun V ⟨v, s, m, e, n⟩ => by
    obtain ⟨u, rfl⟩ := on s m
    exact n ((pk u).2.trans (k3.ge (Subgroup.mem_sInf.2 fun U hU => hU.2.2.2 V (Pl_Qb_iff_Pl_padic.2 v) id u ((inertia_iff_restrictScalarsToAutOnGe_smul_eq v u).2 e))))
  obtain ⟨g, a, b, hQ, s, ⟨S⟩⟩ := isProPSurfaceGroup_of_complete_curve p2 tg (by
    obtain ⟨x, y, n⟩ := na
    obtain ⟨x, rfl⟩ := ψ.surjective x
    obtain ⟨y, rfl⟩ := ψ.surjective y
    refine ⟨_, (pk x).1, _, (pk y).1, fun o => n ?_⟩
    rw [(pk x).2, (pk y).2] at o
    simpa using (nu (x * y * x⁻¹ * y⁻¹)).1 (k3.le (by simp [o]))) nc
  refine ⟨{ Q := Q, g := g, a := a, b := b, odd := p2, pro := hQ, sf := s }, S, A, ⟨tg, nc, Subgroup.ext fun s => ⟨fun m => j.ge (on s m), fun m => (j.le m).elim fun u o => o ▸ (pk u).1⟩⟩, fun R f => ?_⟩
  obtain ⟨R', f', h⟩ := nearOne_inter ((galoisActionAndLayers_holds p X p2 _ A tg).2.2.1 ⊤).1 (R' := (· ∈ X.PointwiseFixingSubgroup R)) ⟨R, f, fun _ => id⟩
  obtain ⟨σ, m, i⟩ := iu ⟨(X.PointwiseFixingSubgroup R').comap (restrictScalarsToAut L), Subgroup.isOpen_of_mem_nhds _ (((eventually_all_finite f').2 fun y _ => RestrictedRamification.eventually_algEquiv_apply_eq₃ 1 y).mono fun u e => (mem_Fx_iff_forall_apply_eq (s := restrictScalarsToAut L u)).2 e)⟩
  obtain ⟨⟨κ, c, -⟩, d⟩ := h _ m
  refine ⟨κ, ⟨_, d, hB σ, c⟩, ?_⟩
  rintro ⟨q, rfl⟩
  obtain ⟨q, rfl⟩ := k2 q
  obtain ⟨u, u1, o⟩ := i _ (ψ q⁻¹).2
  obtain ⟨v, r⟩ := ψ.surjective ⟨u, u1⟩
  obtain rfl : (ψ v).1 = u := congrArg Subtype.val r
  obtain ⟨c1, -, c2⟩ := c.2 _ (pk v).1
  obtain ⟨w, w1⟩ := on _ c1
  rw [← w1, (pk w).2, (pk v).2] at c2
  have w2 : (ψ w).1 = σ * (ψ v).1 * σ⁻¹ := AlgEquiv.ext fun x => (e w x).trans ((DFunLike.congr_fun w1 x).trans (congrArg σ (e v _).symm))
  exact o ⟨_, (nu (q⁻¹ * w * q * v⁻¹)).1 (k3.le (by simp [c2, mul_assoc])), by simp [w2, mul_assoc]⟩
theorem im_of (lv : LevelsRanksParameters) : InfiniteImageCovering := by
  classical
  intro p hp X p2 D hy n B sn b0
  have cB : IsClosed (B : Set (padicAbsGaloisGroup p)) := by cases n; exacts [sn ▸ isClosed_univ, sn.1]
  have eB : (fixedField B).fixingSubgroup = B := InfiniteGalois.fixingSubgroup_fixedField ⟨B, cB⟩
  have gt := im_gt n B sn
  generalize fixedField B = K at *
  have : IsScalarTower ℚ_[p] K X.Ω := .of_algebraMap_eq fun x => IsScalarTower.algebraMap_apply ℚ_[p] (Qb p) X.Ω x
  have mi : MissesAlgebraicNumber K := (nonclosedMissesAlgebraic_holds p K fun _ => b0 (eB ▸ eq_bot_iff.2 fun σ m => AlgEquiv.ext fun x =>
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := Qb p)).2 x |>.elim fun y e => e ▸ m y)).2 inferInstance
  obtain ⟨S, f, j, ⟨t, t1, t2⟩, nm⟩ := im_gen D (geometric_le_curveStabilizer D) (lv p X p2 D).2.2.1
  have tr := fun (L : IntermediateField K X.Ω) (m : t ∈ L) => trdeg_eq_one_and_isAlgebraic_of_transcendental_mem (trdeg_ambient_eq_one (K := K)) L m fun a => t2 (isAlgebraic_Qb_iff_mem_Cs.2 (isAlgebraic_iff_mem_Cs.1 a))
  have m := subset_adjoin K S t1
  have := (tr _ m).2
  have j' := (range_adjoin_eq_Fx_union_Cs (K := K) S).trans j.symm
  have n' : ∀ g, D.NormalisesGroupAndCusps (restrictScalarsToAut (adjoin K S) g) := fun g => nm (mem_Fx_iff_forall_apply_eq.2 fun x a => g.commutes ⟨x, subset_adjoin _ _ a⟩)
  have fg := fg_adjoin_of_finite (F := K) f
  obtain ⟨_, le, ⟨T, rfl⟩, fx, na, iu⟩ := towerInfiniteImageOnLevel_of_finiteImage galois_tower_basic_holds towerCoveringProperty_holds n (towerFiniteImageAutomorphism_holds n) p Set.univ K X.Ω _ _ p2 trivial gt fg (tr _ m).1 (finite_comap_cusps j') (exists_commutator_not_mem_NuS_of_Hy j' n' hy)
    (towerInfiniteImageOfTripod_of_finiteImage galois_tower_basic_holds towerCoveringProperty_holds n constantsFixedByKernel_ft_holds (towerFiniteImageAutomorphism_holds n) p Set.univ K X.Ω _ _ p2 trivial gt fg (tr _ m).1 (finite_comap_cusps j') (exists_commutator_not_mem_NuS_of_Hy j' n' hy) (.inr ⟨rfl, mi⟩))
  refine ((lv p X p2 D).1 _ (open_fixing_union_of_unramified_kernel_fixes j' n' _ T.finite_toSet le fx)).imp fun D₁ a => ⟨a.1, fun D' l => ?_⟩
  obtain ⟨R, r, e, -⟩ := D'.lv
  lift R to Finset X.Ω using r
  have := (tr _ (le m)).2
  have le' : adjoin K (T : Set X.Ω) ≤ adjoin K (T ∪ R : Finset X.Ω) := adjoin.mono _ _ _ (by simp)
  have := (tr _ (le' (le m))).2
  obtain ⟨x, y, -⟩ := towerCoveringProperty_holds n p {p} K X.Ω _ ∅ p2 rfl gt ⟨T, rfl⟩ (tr _ (le m)).1 Set.finite_empty na _ le' ∅ ⟨_, rfl⟩ (fun _ => id) Set.finite_empty
  refine exists_hasInfiniteOuterImage p2 (T ∪ R) (fun g => eB.le fun z => X.c.injective ((c_res_eq_apply_c _ _).trans (g.commutes (algebraMap K _ z)))) x (y iu) (le_antisymm (fun s o => mem_Fx_iff_forall_apply_eq.2 fun z q => ?_) ((Fx_le_Fx_of_subset (by grind)).trans e.ge))
  have u := mem_Fx_iff_forall_apply_eq.1 (e.le o) z
  have w := mem_Fx_iff_forall_apply_eq.1 (a.2.le (l o)) z
  grind
end ProPGrothendieck.CurvesOverTowers
