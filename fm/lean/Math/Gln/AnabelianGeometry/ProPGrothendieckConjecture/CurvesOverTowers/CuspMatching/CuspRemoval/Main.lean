import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.CuspMatching.OpenKernel.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.CuspMatching.Image
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.CuspMatching.CuspRemoval.Levels

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology IntermediateField PadicInt
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {X : ClosedCurveField p} {L : IntermediateField (Qb p) X.Ω}
theorem algEquiv_mem_Ge (g : X.Ω ≃ₐ[L] X.Ω) : g ∈ Ge L := (mem_Ge_iff_fixes_algebraic _ _).2 fun x a => (isAlgebraic_Qb_iff_mem_Cs.1 a).elim fun y e => e ▸ g.commutes (algebraMap _ L y)
theorem exists_intermediateField_trdeg_one_range_eq_J (D : CurveWithCusps X) : ∃ L : IntermediateField (Qb p) X.Ω, L.FG ∧ Algebra.trdeg (Qb p) L = 1 ∧ Algebra.IsAlgebraic L X.Ω ∧ (restrictScalarsToAutOnGe L).range = D.J := by
  obtain ⟨S, f, j, t, a, b⟩ := D.lv
  obtain ⟨c, d⟩ := trdeg_eq_one_and_isAlgebraic_of_transcendental_mem X.dim (adjoin _ S) (subset_adjoin _ _ a) b
  exact ⟨_, fg_adjoin_of_finite f, c, d, (range_adjoin_eq_Fx_union_Cs S).trans j.symm⟩
variable [Algebra.IsAlgebraic L X.Ω]
theorem mem_of_forall_restrictScalarsToAutOnGe_fixed {x} (h : ∀ u, restrictScalarsToAutOnGe L u x = x) : x ∈ L := by
  have := isGalois_of_isAlgClosed_of_charZero L
  obtain ⟨y, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) x).2 fun g => h ⟨g, algEquiv_mem_Ge g⟩
  exact y.2
theorem class_restrictScalarsToAutOnGe_eq_zero {D : CurveWithCusps X} (j : (restrictScalarsToAutOnGe L).range = D.J) {e} (h : D.IsPadicClass p e) {u} (m : u ∈ NuS L (diC L D) {p}) : e (restrictScalarsToAutOnGe L u) = 0 := ext_of_toZModPow.1 fun k => by
  let f : Ge L →* Multiplicative (ZMod (p ^ k)) := .mk' (fun u => .ofAdd (toZModPow k (e (restrictScalarsToAutOnGe L u)))) fun a b => by rw [map_mul, h.1 _ (j.le ⟨a, rfl⟩) _ (j.le ⟨b, rfl⟩), map_add, ofAdd_add]
  obtain ⟨H, o, a⟩ := h.2.2 _ ((MeasureValuedCocycles.isLocallyConstant_toZModPow₉ k {0}).mem_nhds (map_zero (toZModPow k)))
  exact (Subgroup.mem_sInf.1 m f.ker ⟨inferInstance, Subgroup.isOpen_mono (fun u b => a _ b) (isOpen_comap_restrictScalarsToAutOnGe o.2.1), fun q b c => (Nat.prime_dvd_prime_iff_eq b hp.out).1 (b.dvd_of_dvd_pow
    (c.trans (by rw [Subgroup.index_ker]; simpa using f.range.card_subgroup_dvd_card))), fun V v c u i => a _ (o.2.2 V (Pl_iff_Pl_padic.1 v) (fun z => c ⟨V, z, rfl⟩) _ (j.le ⟨u, rfl⟩) ((inertia_iff_restrictScalarsToAutOnGe_smul_eq (Pl_iff_Pl_padic.1 v) u).1 i))⟩).trans (show (1 : Multiplicative (ZMod (p ^ k))) = toZModPow k (0 : ℤ_[p]) from (map_zero (toZModPow k)).symm)
theorem mem_of_proj_restrictScalarsToAutOnGe_eq_one {Q : Type} [Group Q] [TopologicalSpace Q] {E : HyperbolicCurves.Cu X Q} {D : CurveWithCusps X} (c : IsProPGroupOfCompletion E D) (j : (restrictScalarsToAutOnGe L).range = D.J) {u} (o : E.π (restrictScalarsToAutOnGe L u) = 1) : u ∈ NuS L ∅ {p} := by
  obtain ⟨⟨M, C, k, G, hJ, hI⟩, nc, e⟩ := c
  have := G.1.2.2.2.1
  obtain rfl : M = L := le_antisymm (fun x a => mem_of_forall_restrictScalarsToAutOnGe_fixed fun u => mem_Fx_iff_forall_apply_eq.1 (hJ.le (e.ge (j.le ⟨u, rfl⟩))) x a) fun x a => mem_of_forall_restrictScalarsToAutOnGe_fixed fun u => (j.ge (e.le (mem_J_and_proj_eq hJ hI u).1)).elim fun w r =>
    (DFunLike.congr_fun r x).symm.trans (w.1.commutes ⟨x, a⟩)
  rw [proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ hp.out, ← show k.ker = MaxProPUnramifiedKernel M ∅ p from G.2.2.2.trans (by_contra fun n => let ⟨V, c⟩ := exists_cusp_of_nu_ne G hJ hI n; nc V c)]
  exact (mem_J_and_proj_eq hJ hI u).2.symm.trans o
theorem near_forall_mem_of_finite {S : Set X.Ω} (f : S.Finite) {X' : ClosedCurveField p} {P : X.Ω → X'.Au → Prop} (h : ∀ y ∈ S, HyperbolicCurves.HoldsNearIdentity₃ X' (P y)) : HyperbolicCurves.HoldsNearIdentity₃ X' fun s => ∀ y ∈ S, P y s := by
  choose! T a b using h
  exact ⟨_, f.biUnion a, fun s m y o => b y o s (Fx_le_Fx_of_subset (Set.subset_biUnion_of_mem o) m)⟩
theorem Nr_exists_pair_of_res_mem_map (lv : LevelsRanksParameters) (p2 : p ≠ 2) {X' : ClosedCurveField p} {A D : CurveWithCusps X} {A' : CurveWithCusps X'} {n R} (w : A.IsClosedIsomorphismGraph₂ A' n R) (l : A.IsCoveringGroup D.J) (Γ : Subgroup X.Au) (h : HyperbolicCurves.HoldsNearIdentity₃ X fun g => ∃ a ∈ D.J, a * g ∈ Γ) :
    HyperbolicCurves.HoldsNearIdentity₃ X' fun s' => X'.res s' ∈ R.map (X'.res.comp (.snd _ _)) → ∃ s, (s, s') ∈ R ∧ D.NormalisesGroupAndCusps s ∧ ∃ a ∈ D.J, a * s ∈ Γ := by
  let U : Subgroup X.Au := ⟨⟨⟨{s ∈ curveStabilizer D | ∃ a ∈ D.J, a * s ∈ Γ}, fun {s t} ⟨q, a, a', r⟩ ⟨q', b, b', r'⟩ => ⟨mul_mem q q', _, mul_mem a' ((q.1 b).2 b'), by simpa [mul_assoc] using mul_mem r r'⟩⟩,
    one_mem _, 1, one_mem _, by simp⟩, fun {s} ⟨q, a, a', r⟩ => ⟨inv_mem q, _, ((inv_mem q).1 _).2 (inv_mem a'), by simpa using inv_mem r⟩⟩
  obtain ⟨Z, z1, z2, -, z3⟩ := im_gen D (U := U) (fun s q => ⟨geometric_le_curveStabilizer _ q, _, inv_mem q, by simp⟩) (nearOne_inter (lv p X p2 D).2.2.1 h)
  exact nearOne_mono (nearOne_inter w.2.1.nr (near_forall_mem_of_finite z1 fun y o => w.2.1.ct y fun s q => mem_Fx_iff_forall_apply_eq.1 (z2.le (Subgroup.mem_sInf.1 q _ l)) y (.inl o))) fun s' q ⟨_, a, b⟩ =>
    (q.1 ⟨_, mem_map_prodComm_iff.2 a, b⟩).imp fun s r => ⟨mem_map_prodComm_iff.1 r, z3 (mem_Fx_iff_forall_apply_eq.2 fun y o => q.2 y o s r)⟩
theorem Sn_map_res_snd_of_Pw {X' : ClosedCurveField p} {A : CurveWithCusps X} {A' : CurveWithCusps X'} {n R} (w : A.IsClosedIsomorphismGraph₂ A' n R) : Birational₂.IsSubnormalUpToFiniteIndex n (R.map (X'.res.comp (.snd _ _))) := by
  have := w.2.1.sn
  rwa [Subgroup.map_map] at this
theorem prod_subgroup_pow_mem_and_conj_mem {G H : Type} [Group G] [Group H] {R : Subgroup (G × H)} {a b : G} {c d : H} (h : (a, c) ∈ R) : (∀ i : ℕ, (a ^ i, c ^ i) ∈ R) ∧ ((b, d) ∈ R → (b * a * b⁻¹, d * c * d⁻¹) ∈ R) :=
  ⟨pow_mem h, fun k => mul_mem (mul_mem k h) (inv_mem k)⟩
theorem pow_smul_eq_and_conj_smul_eq {G T : Type} [Group G] [MulAction G T] {a s x : G} {V : T} (h : x • V = V) : (∀ i : ℕ, x ^ i • V = V) ∧ ((a * s) • V = V → (a * (s * x * s⁻¹) * a⁻¹) • V = V) :=
  ⟨pow_mem (show x ∈ MulAction.stabilizer _ V from h), fun t => by rw [show a * (s * x * s⁻¹) * a⁻¹ = a * s * x * (a * s)⁻¹ by group, mul_smul, inv_smul_eq_iff.2 t.symm, mul_smul, h, t]⟩
set_option maxHeartbeats 400000 in
theorem Pk_map_res_snd_of_pow_mem (lv : LevelsRanksParameters) (l1 : L1) (sb : TransportAlongGraphCoverings) (p2 : p ≠ 2) {X' : ClosedCurveField p} {A : CurveWithCusps X} {A' D : CurveWithCusps X'} {n R} (w : A.IsClosedIsomorphismGraph₂ A' n R) {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) (l : A'.IsCoveringWithSameCusps D) {Y : ClosedProPSurfaceGroup p} {E : HyperbolicCurves.Cu X' Y.Q} (cp : IsProPGroupOfCompletion E D)
    {x z} {k : ℕ} (x2 : x • V = V) (y3 : z ∈ E.J) (m' : (x ^ k, z) ∈ R) : KeepsPowerLines E (R.map (X'.res.comp (.snd _ _))) (E.π z) := by
  intro O i ch o
  have pw : ∀ i, E.π (z ^ i) = E.π z ^ i := fun i => by
    induction i with
    | zero => simpa using E.mp.mul 1 (one_mem _) 1 (one_mem _)
    | succ i h => rw [pow_succ, E.mp.mul _ (pow_mem y3 i) _ y3, h, pow_succ]
  rw [← pw] at o ⊢
  obtain ⟨H, h1, h2⟩ := go_op cp O
  obtain ⟨D₂, l₂, rfl⟩ := (lv p X' p2 D).1 _ h1
  obtain ⟨A₂, R₂, a1, a2, a3, -, a4⟩ := exists_Pw_succ_of_Le_right lv sb p2 w (A₁' := D₂) ⟨((((lv p X' p2 A').2.1 D l).2.2.2.2 _).1 h1).1, l₂.2.trans l.2⟩
  obtain ⟨h, b, g, g1, g2⟩ := go_co lv cp l₂ O h2
  obtain ⟨ξ, hξ⟩ := exists_class_eq_mul_on_stabilizer lv l1 p2 A₂ v
  have : ∀ i, ∃ c, ∀ s s', (s, s') ∈ R → s ∈ A₂.J → s • V = V → g i s' = c * ξ s := fun i => by
    obtain ⟨e, e1, e2⟩ := (sb p X p2 A₂ X' D₂ _ R₂ a2).2.2.1 _ (g1 i).2.1
    exact (hξ e e1).imp fun c q s s' r t u => (e2 _ (a4 _ r (.inl t)) t).symm.trans (q s t u)
  choose c hc using this
  obtain ⟨Z', q1, q2⟩ := Nr_exists_pair_of_res_mem_map lv p2 w a1.1 (MulAction.stabilizer _ V) ((lv p X p2 A₂).2.2.2.1 V v).2
  refine ⟨Z', q1, ?_⟩
  rintro κ ⟨s', s1, s2, s4⟩ φ ψ hφ hψ
  obtain ⟨s, r, t1, a, t2, t3⟩ := q2 s' s1 s2
  replace t3 : (a * s) • V = V := t3
  obtain ⟨a', t4⟩ := a2.1.su a t2
  have n1 := (h2 _).2 ⟨pow_mem y3 i, o⟩
  have n2 : ((x ^ k) ^ i, z ^ i) ∈ R := (prod_subgroup_pow_mem_and_conj_mem (b := 1) (d := 1) m').1 i
  have n3 : (x ^ k) ^ i ∈ A₂.J := (mem_geometric_iff_of_mem_graph a2 (a4 _ n2 (.inr n1))).2 n1
  have n4 : (x ^ k) ^ i • V = V := (pow_smul_eq_and_conj_smul_eq (a := 1) (s := 1) ((pow_smul_eq_and_conj_smul_eq (a := 1) (s := 1) x2).1 k)).1 i
  have n0 := pow_mem y3 i
  generalize (x ^ k) ^ i = x at n2 n3 n4
  generalize z ^ i = z at n0 n1 n2 ⊢
  have n5 : (s * x * s⁻¹, s' * z * s'⁻¹) ∈ R := (prod_subgroup_pow_mem_and_conj_mem n2).2 r
  have n6 := (t1.1 x).2 n3
  have n7 := (mem_geometric_iff_of_mem_graph a2 (a4 _ n5 (.inl n6))).1 n6
  have n8 : ∀ i, g i (s' * z * s'⁻¹) = c i * ξ (a * (s * x * s⁻¹) * a⁻¹) := fun i => (class_conj_eq (g1 i).2.1 ((mem_geometric_iff_of_mem_graph a2 t4).1 t2) n7).symm.trans
    (hc i _ _ ((prod_subgroup_pow_mem_and_conj_mem n5).2 (a3 t4)) (mul_mem (mul_mem t2 n6) (inv_mem t2)) ((pow_smul_eq_and_conj_smul_eq n4).2 t3))
  rw [← (s4.2 z n0).2.2, g2 _ hφ _ n1, g2 _ hψ _ n1, g2 _ hφ _ n7, g2 _ hψ _ n7]
  simp only [n8, fun i => hc i x z n2 n3 n4, map_mul (zC p), ← mul_assoc (φ _), ← mul_assoc (ψ _), ← Finset.sum_mul]
  ring
theorem cuspResiduesMatched_of_eulerRank (lv : LevelsRanksParameters) (eu : EulerRankExistsUnique) (l1 : L1) (sb : TransportAlongGraphCoverings) (zs : KeptPowerLinesTrivialSubnormal) : CuspResiduesMatched := by
  intro p hp X p2 A X' A' n R w dp c4 V hV
  have v := (A.st V hV).1
  obtain ⟨f, f1, x, x1, x2, x3⟩ := exists_Hz_stabilizer_apply_eq_one eu p2 hV ((chF_chF_C_nonempty_of_C4 c4 V V).mono fun _ a => a.1)
  obtain ⟨f', ⟨f2, f3⟩, -⟩ := (sb p X p2 A X' A' n R w).2.1 _ _ f nhds_neBot.ne f1 fun _ => Hz_apply_eq_zero_of_mem_K f1
  obtain ⟨x', m⟩ := w.1.su x x1
  obtain ⟨L, fg, d, _, j⟩ := exists_intermediateField_trdeg_one_range_eq_J A'
  obtain ⟨u, rfl⟩ := j.ge ((mem_geometric_iff_of_mem_graph w m).1 x1)
  have nm : ∀ g, A'.NormalisesGroupAndCusps (restrictScalarsToAut L g) := fun g => geometric_le_curveStabilizer A' (j.le ⟨⟨g, algEquiv_mem_Ge g⟩, rfl⟩)
  by_contra no
  obtain ⟨_, k, y, le, ⟨T, rfl⟩, fx, y1, y2⟩ := powerSurvivesOnCompletedLevel_of_trivialCentraliser auxiliaryStatement_holds₃ trivialCentraliserInfiniteImageUp_holds tracesFixedStatement_holds p {p} (Qb p) X'.Ω L _ p2 rfl ⟨ℚ_[p], _, _, inferInstance, ℚ_[p], _, _, fg_top_iff.2 inferInstance, ⟨.id _⟩⟩ fg d (finite_comap_cusps j) (exists_commutator_not_mem_NuS_of_Hy j nm w.2.1.hy) u
    (fun W a t i o => by
      have a := Pl_iff_Pl_padic.1 a
      have i := (inertia_iff_restrictScalarsToAutOnGe_smul_eq a t).1 i
      have q : ∀ e, A'.IsPadicClass p e → e (restrictScalarsToAutOnGe L t) = e (restrictScalarsToAutOnGe L u) := fun e h => by
        rw [← inv_mul_cancel_right t u, map_mul, h.1 _ (j.le ⟨_, rfl⟩) _ (j.le ⟨_, rfl⟩), class_restrictScalarsToAutOnGe_eq_zero j h o, zero_add]
      have r : f' (restrictScalarsToAutOnGe L t) ≠ 0 := by rw [q _ f2, ← f3 _ m x1, x3]; exact one_ne_zero
      exact no ⟨W, by_contra fun c => r (class_restrictScalarsToAutOnGe_eq_zero j f2 (mem_unramified_kernel_of_smul_eq_noncusp nm _ a c t i)), fun e e' b c g => by
        rw [Z0_iff_apply_eq_zero lv l1 p2 v x1 x2 f1 (x3 ▸ one_ne_zero) b, Z0_iff_apply_eq_zero lv l1 p2 a (j.le ⟨t, rfl⟩) i f2 r c, q _ c, g _ m x1]⟩) L le_rfl fg fun s _ z a => s.1.commutes ⟨z, a⟩
  obtain ⟨D, l, dj⟩ := (lv p X' p2 A').1 _ (open_fixing_union_of_unramified_kernel_fixes j nm _ T.finite_toSet le fx)
  rw [← range_adjoin_eq_Fx_union_Cs (K := Qb p)] at dj
  have := hs_alg le
  obtain ⟨Y, S, E, cp, io⟩ := dp D l.1.1
  have q : restrictScalarsToAutOnGe _ y = restrictScalarsToAutOnGe L u ^ k := (AlgEquiv.ext y1).trans (map_pow (restrictScalarsToAutOnGe L) u k)
  exact y2 (mem_of_proj_restrictScalarsToAutOnGe_eq_one cp dj.symm (zs p X' Y S E cp.1 cp.2.1 n _ _ (Sn_map_res_snd_of_Pw w) io (Pk_map_res_snd_of_pow_mem lv l1 sb p2 w v l cp (k := k) x2 (cp.2.2.ge (dj.ge ⟨y, rfl⟩)) (by rw [q]; exact (prod_subgroup_pow_mem_and_conj_mem (b := 1) (d := 1) m).1 k))))
end ProPGrothendieck.CurvesOverTowers
