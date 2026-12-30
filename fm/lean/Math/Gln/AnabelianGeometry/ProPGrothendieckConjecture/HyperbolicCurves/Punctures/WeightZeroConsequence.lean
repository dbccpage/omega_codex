import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.WeightZeroWalls
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.HomTheorem.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.InertiaGroups.UnramifiedCharacters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.InertiaGroups.InertiaClosed
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.InertiaGroups.ProcyclicSubgroups

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion ProPGrothendieck.CurvesBelowTowersStatements
open scoped Pointwise
theorem FZ_holds₂ : FZ := fz_of co_holds f1_holds (f3_of f1_holds f2_holds)
theorem TP_holds : CompleteTargetCase := tp_of_ts (completeTargetForStructures_of_formMap (bz_of_co_zz_sq_gp co_holds zeros_lemma_holds (sq_of countableConstantsSpecialise_holds) (sourcePointsOnTargetCurve_of_affineModelOfSource co_holds (existsFormMatrix_reduction co_holds) orderOfZeroOfForms_holds (rw_of co_holds (pullbackFamilyExists_of_formRules co_holds)) up_holds targetOverLimitField_holds (affineModelOfSource_of countableConstantsSpecialise_holds))) i3_holds)
variable {p : ℕ} [Fact p.Prime]
theorem hom_apply_zpow {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {l : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O 1 l) {a} (h : a ∈ O) (n : ℤ) : l (a ^ n) = n * l a := by
  let φ : O →* Multiplicative ℂ_[p] := .mk' (fun v => .ofAdd (l v)) fun a b => by simpa [← ofAdd_add] using (z.2.2.2 a a.2 b b.2).2
  simpa [φ] using congrArg Multiplicative.toAdd (map_zpow φ ⟨a, h⟩ n)
theorem hom_proportional_on_closure_zpowers {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {O : OpenSubgroup Q} {l m : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l) (z' : NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 m) {x : Q} {j : ℕ}
    (h : x ^ j ∈ O) (n : m (x ^ j) ≠ 0) {a} (i : a ∈ closure (Subgroup.zpowers x : Set Q)) (o : a ∈ O) : l a = l (x ^ j) / m (x ^ j) * m a := by
  have j0 : (j : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 fun e => n (by simpa [e] using hom_apply_zpow z' O.toSubgroup.one_mem 0)
  refine Set.EqOn.of_subset_closure (s := O ∩ Subgroup.zpowers x) (t := O ∩ closure (Subgroup.zpowers x)) (g := fun a => l (x ^ j) / m (x ^ j) * m a) ?_ (z.2.1.mono Set.inter_subset_left)
    (continuousOn_const.mul (z'.2.1.mono Set.inter_subset_left)) (Set.inter_subset_inter_right _ subset_closure) O.isOpen.inter_closure ⟨o, i⟩
  rintro _ ⟨u, i, rfl⟩
  have e : (x ^ i) ^ (j : ℤ) = (x ^ j) ^ i := by rw [← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  have a := (hom_apply_zpow z u j).symm.trans (e ▸ hom_apply_zpow z h i)
  have b := (hom_apply_zpow z' u j).symm.trans (e ▸ hom_apply_zpow z' h i)
  simp only [Int.cast_natCast] at a b
  field_simp
  exact mul_left_cancel₀ j0 (by linear_combination m (x ^ j) * a - l (x ^ j) * b)
variable {X : ClosedCurveField p} {M L : IntermediateField (Qb p) X.Ω} {C} {Q R : Type} [Group Q] [TopologicalSpace Q] [Group R] [TopologicalSpace R] {k : ProPGrothendieck.Ge M →* Q} {k' : ProPGrothendieck.Ge L →* R} {q : Q → R}
omit [TopologicalSpace Q] in
theorem map_eq_one_of_mem_klJ (G : IsCompleteCurveProPGroup p k') {t} (i : t ∈ klJ L ∅) : k' t = 1 :=
  let ⟨W, a, b, c⟩ := i
  G.2.2.2.ge (Subgroup.mem_sInf.2 fun _ u => u.2.2.2 W a b t c)
theorem quotient_map_eq_one_of_mem_klJ {V} (v : IsCompletedLevel k V k' q) {t} (i : t ∈ klJ M ∅) (m : k t ∈ V) : q (k t) = 1 := by
  obtain ⟨u, e, f⟩ := th_rep v m
  obtain ⟨W, a, -, c⟩ := i
  exact f ▸ map_eq_one_of_mem_klJ v.2.1 ⟨W, a, id, fun x o => e x ▸ c x o⟩
theorem exists_normal_Fz_class_pow_ne_zero (yw : WeightZeroSeesElements) {Y : ClosedProPSurfaceGroup p} {k : ProPGrothendieck.Ge L →* Y.Q} (G : IsCompleteCurveProPGroup p k) {y : Y.Q} (n : y ≠ 1) :
    ∃ (N : OpenSubgroup Y.Q) (j : ℕ) (m : _), y ^ j ∈ N ∧ NodalCurveWithGroup.IsCharacterCocyclePair N.toSubgroup 1 m ∧ (fun u : N.toSubgroup => m u) ∈ HodgeTateWeightZeroPart p k N.toSubgroup ∧ m (y ^ j) ≠ 0 := by
  have := G.1.2.2.2.1
  obtain ⟨S, -⟩ := curveRestriction_T0 p Y X L k G
  obtain ⟨-, -, t, B, π, mp, i⟩ := existsUnramifiedContinuousMap_holds p X Y.odd L ∅ Y.Q k G
  obtain ⟨N, j, m, a, z, b, c⟩ := yw p X Y S ⟨t, B, _, π, mp⟩ ⟨L, ∅, k, G, rfl, i⟩ (fun V ⟨v, s, h, e, o⟩ => by
    obtain ⟨u, f, g⟩ := i s h
    exact o (g.symm.trans (map_eq_one_of_mem_klJ G ⟨V, Pl_Qb_iff_Pl_padic.2 v, id, (inertia_iff_decomposition v _).2 fun z => (smul_valuationSubring_eq_iff₂.1 e z).symm.trans (by rw [show s z = u.1 z from f z])⟩))) y n
  exact ⟨N.toOpenSubgroup, j, m, a, z, (FZ_holds₂ p X Y.odd t B _ _ π mp X L ∅ k _ G i N.toOpenSubgroup m z).2 b, c⟩
variable [IsTopologicalGroup Q] [T2Space Q] (G : IsProPCurveGroup p C k)
include G
theorem exists_openSubgroup_pow_ne_one {x : Q} (H : x ∉ k '' klJ M ∅) : ∃ O : OpenSubgroup Q, ∀ (V : Subgroup Q) (L : IntermediateField (Qb p) X.Ω) (R : Type) [Group R] [TopologicalSpace R] (k' : ProPGrothendieck.Ge L →* R) q,
    V ≤ O.toSubgroup → IsCompletedLevel k V k' q → ∀ j : ℕ, j ≠ 0 → x ^ j ∈ V → q (x ^ j) ≠ 1 := by
  have := G.1.2.2.2.1
  have := compactSpace_Ge M
  have o1 := one_mem_inertiaElements_empty (L := M) G.1.2.1
  obtain ⟨N, n, oN, ⟨e, he⟩, sN⟩ := exists_open_normal_prime_pow_index_subset_of_quotient M (qt_of_gh G) _ (((isClosed_klJ o1).isCompact.image G.2.1).isClosed.isOpen_compl.preimage (continuous_mul_const x)) (by simpa using H)
  have n5 : ∀ t ∈ klJ M ∅, k t * x⁻¹ ∉ N := fun t i m => sN m ⟨t, i, by simp⟩
  obtain ⟨O, χ, c1, ⟨xO, c2⟩, c3⟩ := exists_zmod_character_ne_one₂ he (x := x) fun m => n5 1 o1 (by simpa using m)
  have oO := Subgroup.isOpen_mono c1 oN
  obtain ⟨M₀, l, cv, h⟩ := exists_curve_field_of_open_subgroup G.1 (O.comap k) (oO.preimage G.2.1)
  have := cv.2.2.2.1
  obtain ⟨ρ, r1, r0, r4⟩ := AbsoluteGenusZero.exists_continuous_inclusion_geometricGroup l
  have rO : ∀ t, k.comp ρ t ∈ O := fun t => (h _).2 fun z m => (r0 t z).trans (t.1.commutes ⟨z, m⟩)
  obtain ⟨x, rfl⟩ := G.2.2.1 x
  obtain ⟨u, rfl⟩ := r4 x ((h x).1 xO)
  refine ⟨⟨O, oO⟩, fun V L R _ _ k' q le v j j0 m o => c2 ?_⟩
  have := v.2.1.1.2.2.2.1
  have l' : M₀ ≤ L := fun z m => th_fix fun u => by
    obtain ⟨w, e⟩ := exists_geometric_eq_ringEquiv_of_fixes (M := M) u.1.toRingEquiv fun x o => u.1.commutes ⟨x, v.1 o⟩
    exact (e z).symm.trans ((h w).1 (le ((v.2.2.2 w).1.2 fun x o => (e x).trans (u.1.commutes ⟨x, o⟩))) z m)
  rw [← map_pow] at m o
  obtain ⟨w, e, f⟩ := th_rep v m
  refine unramified_character_eq_one_of_pow_mem cv.2.1 ⟨(IsAlgClosed.lift : _ →ₐ[Qb p] Qb p).toRingHom⟩ cv.1 (χ.comp ((k.comp ρ).codRestrict O rO)) (continuous_of_continuousAt_one _ (continuousAt_const.congr (f := 1) ?_))
    (fun t ⟨W, a, _, c⟩ => by_contra fun n => ?_) j0 (mem_unramifiedKernel_of_extension cv.1 cv.2.1 Set.finite_empty l' v.2.1.1.1 (fun _ => id) w _ (fun y => (r0 _ y).symm.trans (by rw [map_pow, e]))
      ((proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ Fact.out).ge (v.2.1.2.2.2.le (f.trans o))))
  · exact Filter.Eventually.mono ((oN.preimage (G.2.1.comp r1)).mem_nhds (by simp)) fun t ht => ((c3 ⟨_, rO t⟩).1 ht).symm
  · obtain ⟨j, hj⟩ := (c3 ⟨_, rO t⟩).2 n
    exact n5 _ (pow_mem_inertiaElements (t := ρ t) ⟨W, a, id, fun x o => r0 t x ▸ c x o⟩ j) (map_pow k _ j ▸ hj)
theorem exists_open_Fz_class_pow_ne_zero (yw : WeightZeroSeesElements) (hp : p ≠ 2) (na : ∃ a b : Q, a * b ≠ b * a) {x : Q} (H : x ∉ k '' klJ M ∅) :
    ∃ (W : OpenSubgroup Q) (j : ℕ) (m : _), x ^ j ∈ W ∧ NodalCurveWithGroup.IsCharacterCocyclePair W.toSubgroup 1 m ∧ (fun u : W.toSubgroup => m u) ∈ HodgeTateWeightZeroPart p k W.toSubgroup ∧ m (x ^ j) ≠ 0 := by
  obtain ⟨_, _, t, B, π, mp, i⟩ := existsUnramifiedContinuousMap_holds p X hp M C Q k G
  obtain ⟨O, h⟩ := exists_openSubgroup_pow_ne_one G H
  obtain ⟨_, _, -, lf⟩ := decompositionGroups_statement_holds p X hp M C Q k G na
  obtain ⟨V, L, Y, k', q, le, v, -⟩ := lf O
  have := V.toSubgroup.quotient_finite_of_isOpen V.isOpen'
  obtain ⟨j, j0, -, hj⟩ := V.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite x
  obtain ⟨N, r, m, a, z, b, c⟩ := exists_normal_Fz_class_pow_ne_zero yw v.2.1 (h _ L _ k' q le v j j0.ne' hj)
  have mu := th_mul G.2.2.1 v
  have e : q (x ^ (j * r)) = q (x ^ j) ^ r := by
    rw [pow_mul]
    exact map_pow (MonoidHom.mk' (fun y : V.toSubgroup => q y) fun x y => mu x x.2 y y.2) ⟨_, hj⟩ r
  obtain ⟨W, w⟩ := th_pre (V := V.toOpenSubgroup) v.2.2.1 mu N
  have z' : NodalCurveWithGroup.IsCharacterCocyclePair W.toSubgroup 1 (m ∘ q) := continuousHom_comp_of_map_mul z (v.2.2.1.mono fun x h => ((w x).1 h).1) (fun x h y o => mu x ((w x).1 h).1 y ((w y).1 o).1) fun x h => ((w x).1 h).2
  obtain ⟨J, c', -, d⟩ := (co_holds p X hp t B _ Q π mp V.toOpenSubgroup).1
  have o := (FZ_holds₂ p X hp t B J Y.Q _ (d Y.Q q v.2.2.1 mu) X L ∅ k' _ v.2.1 (th_id v i c') N m z).1 b
  exact ⟨W, j * r, m ∘ q, (w _).2 ⟨pow_mul x j r ▸ pow_mem hj r, e ▸ a⟩, z', (FZ_holds₂ p X hp t B _ Q π mp X M C k _ G i W _ z').2 o, fun f => c (e ▸ f)⟩
omit G
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem punctureConsequence_of_weightZeroSeesElements (yw : WeightZeroSeesElements) : GeometricMapCriterion := by
  intro p _ Ω P Q _ _ _ _ _ _ _ _ _ _ _ _ _ M M' C C' h h' φ hp G G' cφ na
  have := G.1.2.2.2.1
  have := G'.1.2.2.2.1
  obtain ⟨ζ, hζ⟩ := exists_compatible_primitiveRoots_prime_pow p
  have hd : Algebra.trdeg (Qb p) Ω = 1 := by rw [← trdeg_add_eq (Qb p) M (A := Ω), G.1.2.1, trdeg_eq_zero (R := M), add_zero]
  let X : ClosedCurveField p := { Ω := Ω, dim := hd, ζ := ζ, ep := hζ }
  obtain ⟨_, _, t, B, π, mp, i⟩ := existsUnramifiedContinuousMap_holds p X hp M C P h G
  obtain ⟨_, _, -⟩ := existsUnramifiedContinuousMap_holds p X hp M' C' Q h' G'
  have zc : ∀ {O : OpenSubgroup Q} {l : Q → ℂ_[p]}, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l → NodalCurveWithGroup.IsCharacterCocyclePair (O.comap φ cφ).toSubgroup 1 (l ∘ φ) := fun z =>
    continuousHom_comp_of_map_mul z cφ.continuousOn (fun a _ b _ => map_mul φ a b) fun _ h => h
  have A : ∀ (O : OpenSubgroup Q) l, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l → (pl p φ O.toSubgroup (fun u => l u) ∈ HodgeTateWeightZeroPart p h _ ↔ CocycleForm X t B π 1 (l ∘ φ) = 0) := fun O l z =>
    FZ_holds₂ p X hp t B _ P π mp X M C h _ G i (O.comap φ cφ) (l ∘ φ) (zc z)
  refine ⟨fun ⟨n, K, O, ψ, c, d, f⟩ => (th_head.1 p Ω P Q M M' C C' h h' φ hp G G' cφ (by_contra fun ab => f ?_)).1 ⟨K, O, ψ, c, d, f⟩, fun ⟨f, ⟨θ, j⟩, _⟩ => ?_⟩
  · push Not at ab
    obtain ⟨l, z, rfl⟩ := th_ext.1 ⟨c, d⟩
    obtain ⟨x, hx⟩ := closedAbelianProcyclic_holds p _ Ω Q M' C' h' hp ⟨.id _⟩ G' na φ.range (isCompact_range cφ).isClosed (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; simpa using ab a b)
    obtain ⟨W, j, m, a, z', b, e⟩ := exists_open_Fz_class_pow_ne_zero (X := X) G' yw hp na (x := x) fun ⟨s, ⟨V, v, _, si⟩, sx⟩ => by
      have := compactSpace_Ge M'
      obtain ⟨I, ic, hI⟩ := exists_isClosed_inertia_subgroup (L := M') V
      obtain ⟨y, hy⟩ := n V v
      obtain ⟨u, u1, u2⟩ := Subgroup.topologicalClosure_minimal (s := Subgroup.zpowers x) (t := (I.subgroupOf _).map h') (Subgroup.zpowers_le.2 ⟨s, (hI _).2 si, sx⟩)
        ((ic.preimage continuous_subtype_val).isCompact.image G'.2.1).isClosed (hx.ge ⟨y, rfl⟩)
      exact hy u ((hI _).1 u1) u2
    have := O.toSubgroup.quotient_finite_of_isOpen O.isOpen
    obtain ⟨r, r0, -, hr⟩ := O.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite (x ^ j)
    have mo : ∀ {U U' : Subgroup Q} {l : Q → ℂ_[p]}, U ≤ U' → NodalCurveWithGroup.IsCharacterCocyclePair U' 1 l → NodalCurveWithGroup.IsCharacterCocyclePair U 1 l := fun le z => continuousHom_comp_of_map_mul (q := id) z continuousOn_id (fun _ _ _ _ => rfl) le
    have z1 := mo (U := (O ⊓ W).toSubgroup) inf_le_left z
    have z2 := mo (U := (O ⊓ W).toSubgroup) inf_le_right z'
    have pr := fun u o => hom_proportional_on_closure_zpowers z1 z2 (x := x) (j := j * r) (pow_mul x j r ▸ ⟨hr, pow_mem a r⟩)
      (by rw [pow_mul, ← zpow_natCast, hom_apply_zpow z' a]; exact mul_ne_zero (by simpa using r0.ne') e) (hx.ge ⟨u, rfl⟩) o
    generalize l _ / m _ = s at pr
    have co := (co_holds p X hp t B _ P π mp ((O ⊓ W).comap φ cφ)).2 1
    rw [A O l z, (co _ (zc z1)).1 1 ((s - 1) • m ∘ φ + m ∘ φ) (fun _ _ => rfl) fun u o => by simp [pr u o, sub_mul], (co _ (zc z2)).2.1 _ _ (zc z2), (A W m z').1 (K W _ b)]
    simp
  obtain ⟨J, a, -, b⟩ := (co_holds p X hp t B _ P π mp ⊤).1
  obtain rfl : J = X.PointwiseFixingSubgroup M := Subgroup.ext fun s => (a s).trans (and_iff_left trivial)
  have mq := b Q φ cφ.continuousOn fun a _ b _ => map_mul φ a b
  have id := (th_geo i φ θ).2 ⟨f, j⟩
  obtain ⟨_, _, -, lf⟩ := decompositionGroups_statement_holds p X hp M' C' Q h' G' na
  obtain ⟨V, L, Y, k', q, -, v, -⟩ := lf ⊤
  obtain ⟨l, z, nz⟩ := (TP_holds p Y X L k' v.2.1).1
  have mu := th_mul G'.2.2.1 v
  obtain ⟨J, c, -, d⟩ := (co_holds p X hp t B _ Q _ mq V.toOpenSubgroup).1
  have z' : NodalCurveWithGroup.IsCharacterCocyclePair V.toSubgroup 1 (l ∘ q) := continuousHom_comp_of_map_mul z v.2.2.1 mu fun _ _ => trivial
  have nz' := mt (A V.toOpenSubgroup _ z').1 fun e => nz ((FZ_holds₂ p X hp t B J Y.Q _ (d Y.Q q v.2.2.1 mu) X L ∅ k' θ v.2.1 (th_id v id c) ⊤ l z).2 e)
  have := th_ext.2 ⟨_, z', rfl⟩
  refine ⟨fun W w => by_contra fun n => nz' ?_, fun O ψ f => ?_, V.toOpenSubgroup, _, this.1, this.2, nz'⟩
  · push Not at n
    convert Submodule.zero_mem _ using 1
    funext u
    obtain ⟨s, s1, s2⟩ := n u
    have := quotient_map_eq_one_of_mem_klJ v ⟨W, w, fun o => o, s1⟩ (s2 ▸ u.2)
    exact (congrArg l (s2 ▸ this)).trans (by simpa using hom_apply_zpow z (a := 1) trivial 0)
  · obtain ⟨l, z, rfl⟩ := th_ext.1 (th_fz (X' := X) f)
    exact (A O l z).2 ((FZ_holds₂ p X hp t B _ Q _ mq X M' C' h' θ G' id O l z).1 f)
end ProPGrothendieck.HyperbolicCurves
