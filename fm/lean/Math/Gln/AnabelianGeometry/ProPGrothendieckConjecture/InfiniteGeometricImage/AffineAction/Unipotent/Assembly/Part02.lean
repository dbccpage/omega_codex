import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Layers.FormsOfLayer

noncomputable section
namespace ProPGrothendieck.SO.A.U
open Module ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.P ProPGrothendieck.SO.F Matrix Submodule
open ProPGrothendieck.SurfaceGroupOuterActions (IteratedDifference₂ bc)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
theorem k1_f {K V : Type} [Field K] [AddCommGroup V] [Module K V] (T : End K V) (κ : K) (n : ℕ) (v) : (List.replicate n κ).foldr (fun κ A => T A - κ • A) v = ((T - κ • 1) ^ n) v := n.rec rfl fun n i => by simp [List.replicate_succ, i, pow_succ']
theorem k1_a {K V : Type} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] {T : End K V} {u b L} {κ : K} (g : kaG T u b L) (h : ∀ γ ∈ L, ∀ N ∈ u, N ≠ 0 → kaA T N = γ • N → γ = κ) : ∃ n : ℕ, u ≤ b.comap ((kaA T - κ • 1) ^ n) :=
  ⟨_, le_of_maxGenEigenspace_mem_of_invariant g.1 fun γ N m t => (em (N ∈ b)).elim (End.pow_apply_mem_of_forall_mem _ (fun A a => sub_mem (g.2.1 A a) (smul_mem _ _ a)) N) fun n => by
    obtain ⟨i, x⟩ := (End.mem_maxGenEigenspace ..).1 t
    obtain ⟨j, x, v⟩ := exists_last_pow_apply_not_of_pow_eq_zero (fun A : End K V => A = 0) rfl x fun o => n (by rw [show N = 0 from o]; exact zero_mem _)
    obtain rfl := h γ (not_not.1 (mt (mem_of_weight_not_mem g m t) n)) _ (End.pow_apply_mem_of_forall_mem (f' := kaA T - γ • 1) j (fun A a => sub_mem (g.1 A a) (smul_mem _ _ a)) N m) x (sub_eq_zero.1 v)
    rw [End.maxGenEigenspace_eq_genEigenspace_finrank, End.mem_genEigenspace_nat] at t
    exact mem_comap.2 (Set.mem_of_eq_of_mem t b.zero_mem)⟩
theorem IsLayerForms.gc' {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {G s} {U : Subgroup Y.Q} {e h Φ L} (H : IsLayerForms (h := h) G s U e Φ L) (cr : IsOpenCharacteristicSubgroup U) (c : ∀ k ∈ G, Continuous k) (d : Continuous s) {κ : ℂ_[p]} {n : ℕ} (K : kU G L ≤ (kB G L).comap ((kaA (L s) - κ • 1) ^ n)) : GeneratorWeightsBelowDegree G s U 2 (· = κ) := by
  classical
  refine ⟨.replicate n _, fun _ => List.eq_of_mem_replicate, fun k m => (Finsupp.mem_span_range_iff_exists_finsupp.1 (K (subset_span ⟨k, m, rfl⟩))).imp fun A u => ⟨0, fun l l1 l2 l3 => ?_⟩⟩
  obtain ⟨v, i⟩ := (H.ho (l - (U : Set Y.Q).indicator fun _ => l 1)).1 ⟨l1.sub (continuous_const.indicator (by simp [IsClopen.frontier_eq ⟨U.isClosed_of_isOpen cr.1, cr.1⟩])), fun y o => by simp [o, l2], fun y o t r => by
    have := congrFun (l3 [t, y] rfl (by simp [o, r])) 1
    simp [o, r, mul_mem, IteratedDifference₂] at this ⊢; linear_combination this⟩
  have j : ∀ k : MulAut Y.Q, Continuous k → lg k l = lg k (Φ v) := fun k o => funext fun y => congrArg (Filter.limUnder Filter.atTop) (funext fun n => by simp only [i, Pi.sub_apply, Set.indicator_apply, SetLike.mem_coe, (C.Ke_of_Cr cr (continuous_mulAut_pow o _)).2, sub_sub_sub_cancel_right])
  have e1 : ∀ C : List ℂ_[p], C.foldr (fun κ A => br A (lg s) - κ • A) (lg k) l = C.foldr (fun κ A => br A (lg s) - κ • A) (lg k) (Φ v) := fun C => C.rec (j k (c k m)) fun _ _ i => by
    simp only [List.foldr_cons, Pi.sub_apply, Pi.smul_apply, br, i, j s d]
  have e2 : (A.sum fun z c => c • br (lg z.1.1) (lg z.2.1) l) = A.sum fun z c => c • br (lg z.1.1) (lg z.2.1) (Φ v) := Finsupp.sum_congr fun z _ => by rw [br, br, j z.1.1 (c _ z.1.2), j z.2.1 (c _ z.2.2)]
  exact (e1 _).trans ((H.fo _ m v).trans ((congrArg Φ (LinearMap.congr_fun ((k1_f ..).trans u.symm) v)).trans ((H.bs A v).symm.trans (e2.symm.trans (add_zero _).symm))))
variable (cg : CompactAutomorphismGroups) (ph : WeightSignsExist) (ju : NoPlaneInnerError) (pl : P.PlanesFromVectors) (jh : NoPlaneConstantMoments) (r3 : R3) (hh : ConstantMomentsOrInnerKernel)
include cg ph ju pl jh r3 hh
set_option maxHeartbeats 600000 in
theorem k1_of (bl : BilinearFormBlocks) (nu : UnipotentLogsNilpotent) : K1 := by
  intro p _ Y G s q U a b c d e f g cr φ κ o gc ⟨N, m, n0, ev⟩ k1
  obtain ⟨h, Φ, L, H⟩ := exists_isLayerForms p Y G s q U a b c d e f g cr
  obtain ⟨J, x, y⟩ := H.gc (gc 2)
  obtain ⟨r, z⟩ := H.nl
  have F : ∀ N ∈ kU G L, N ≠ 0 → ∀ κ, kaA (L s) N = κ • N → ∃ w : ℚ, w ≠ 0 ∧ κ = w * lm p (zC p q) := fun N m n κ t =>
    have t : L s * N + κ • N = N * L s := by rw [← t]; simp [kaA]
    (bl _ _ (muBilinForm _ h) _ N _ κ ⟨fun x o => eq_zero_of_forall_muBilinForm_eq_zero fun u => by rw [t4_as, o, neg_zero], fun x => eq_zero_of_forall_muBilinForm_eq_zero⟩ (log_unit_ne_zero_of_not_isOfFinOrder d e o) n ⟨r, z.le (pow_mem_pow _ m r)⟩ (fun u v => ⟨H.t u v, H.sk N m u v⟩) t fun β v i v1 =>
      formsOfLayer_AF_Ly cg ph ju pl jh r3 hh p Y G s q U a b c d e f g cr h Φ L H N m κ β ⊤ (fun x _ => ⟨trivial, trivial, LinearMap.congr_fun t x⟩) v trivial ((End.mem_maxGenEigenspace ..).2 ⟨i, v1⟩)).1
  obtain ⟨-, D, d1, d2⟩ := (nu p Y G U a.1 (bracketOfLogarithms_of_Ju b fun k m => (c k m).1) cr).2 N m
  replace d2 := fun v => (d2 _ ((H.ho _).2 ⟨v, rfl⟩)).symm.trans (lw_eq_linearCombination₂ H.lk (fun k m => (d1 k m).1) v)
  obtain ⟨w, -, rfl⟩ := F _ ((Finsupp.mem_span_image_iff_linearCombination _).2 ⟨D, fun k m => (d1 k m).1, rfl⟩) (fun o => n0 fun l i => ((H.ho l).1 i).elim fun v j => by simp [← j, d2, o]) κ (LinearMap.ext fun v => H.inj (by
    simpa [d2, H.ls, kaA, sub_eq_iff_eq_add'] using (ev _ ((H.ho _).2 ⟨v, rfl⟩)).symm))
  refine ⟨?_, w, rfl⟩
  generalize lm p (zC p q) = E at F k1
  have fr : ∀ w : ℚ, φ (w * E) = w * φ E := fun w => by rw [← Rat.smul_def, map_rat_smul, Rat.smul_def]
  refine H.gc' cr (fun k m => (c k m).1.1) d.1 (k1_a y fun γ t N m n v => ?_).choose_spec
  obtain ⟨w', w0, rfl⟩ := F N m n γ v
  have e0 := right_ne_zero_of_mul (((fr w).symm.trans k1).trans_ne one_ne_zero)
  rw [show w' = w from Rat.cast_injective (mul_right_cancel₀ e0 (by rw [← fr, ← fr, k1]; exact (x _ t).2.resolve_left (fr w' ▸ mul_ne_zero (Rat.cast_ne_zero.2 w0) e0)))]
end ProPGrothendieck.SO.A.U
