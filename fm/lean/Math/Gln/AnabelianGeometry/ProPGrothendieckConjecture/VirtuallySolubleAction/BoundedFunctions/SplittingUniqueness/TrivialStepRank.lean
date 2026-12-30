import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.SplittingUniqueness.CharacterPreservingGroup

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries ProPGrothendieck.IR Module Submodule
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped MvPowerSeries.WithPiTopology Classical
section
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] {N : Set (V → V)} {ψ : Pt p V}
theorem id_mem_of_characterPreserving (H : hbN p N) : id ∈ N := let ⟨_, e, _⟩ := H; e ▸ ⟨1, one_mem _, rfl⟩
theorem comp_mem_of_hbN (H : hbN p N) {k k'} (m : k ∈ N) (m' : k' ∈ N) : k ∘ k' ∈ N := by
  obtain ⟨Γ, rfl, -⟩ := H
  obtain ⟨k, m, rfl⟩ := m
  obtain ⟨k', m', rfl⟩ := m'
  exact ⟨_, mul_mem m m', rfl⟩
omit [TopologicalSpace V] in
theorem yk_le_of_an_eq (i : id ∈ N) {S' S T' T} (e : an N T' T = an N S' S) (b : TwistedCoboundaries ψ ≤ T') (y : yk N ψ S ≤ S') : yk N ψ T ≤ T' := by
  refine sup_le b (span_le.2 ?_)
  rintro _ ⟨k, m, c, n, rfl⟩
  have s : ∀ c : V → ℂ_[p], ((Finsupp.single k (1 : ℂ_[p]) - .single id 1).sum fun k a => a • c ∘ k) = c ∘ k - c := fun c => show Finsupp.linearCombination ℂ_[p] (fun k => c ∘ k) _ = _ by simp
  exact s c ▸ (e.ge ⟨fun j o => by
    rcases Finset.mem_union.1 (Finsupp.support_sub o) with o | o <;> rw [Finset.mem_singleton.1 (Finsupp.support_single_subset o)]
    exacts [m, i], fun c n => (s c).symm ▸ y (comp_sub_mem_yk m n)⟩).2 c n
theorem sum_trace_sub_eq_zero_of_mem_an (H : hbN p N) (c : Continuous ψ) [FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ψ)] (A : (V → V) → End ℂ_[p] (IR.TwistedFirstCohomology ψ)) (a : ∀ k ∈ N, IsActionOnCohomology ψ k (A k)) {r} (l : finrank ℂ_[p] (ContinuousTwistedCocycles ψ) < r) : ∃ μ < r, ∀ S' S, yk N ψ S ≤ S' →
    ∀ b : (V → V) →₀ ℂ_[p], ↑b.support ⊆ N → (∀ T' T, IsSimpleStep₃ N ψ T' T → an N T' T ≠ an N S' S → b ∈ an N T' T) → ∀ k' ∈ N, ∑ k ∈ b.support, b k * (LinearMap.trace _ _ (A k * A k') - μ) = 0 := by
  obtain ⟨P, μ, n, l, t, -, h⟩ := pow_eq_zero_on_tvB_of_flag (st_bc_of_hbN H c) r _ (stable_cocycles_of_characterPreserving H c) l
  refine ⟨μ, l, fun S' S y b s g k' m => ?_⟩
  have := (LinearMap.isNilpotent_trace_of_isNilpotent (f := ∑ k ∈ b.support, b k • (A k * A k') - (∑ k ∈ b.support, b k) • P) ⟨n, LinearMap.ext fun x => h _ _ _ (fun T' T q => ?_) (fun _ _ => rfl) x ?_⟩).eq_zero
  · simpa [t, mul_sub, Finset.sum_mul] using this
  · rintro _ ⟨w, o, rfl⟩
    obtain ⟨w', e1, e2⟩ := a k' m w
    choose! z z1 z2 using fun k (o : k ∈ b.support) => a k (s o) w'
    have o' : w'.1 ∈ T := e1 ▸ q.2.1.2.2 _ m _ o
    rw [LinearMap.sum_apply, Finset.sum_congr rfl (g := fun k => mkQ _ (b k • z k)) fun k o => by exact congrArg (b k • ·) ((congrArg (A k) e2).trans (z2 k o)), ← map_sum, ← map_smul, ← map_sub]
    refine (quotient_mk_mem_iff_of_coboundaries_le q.1.1 _).2 ?_
    rw [Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_congr rfl (g := fun k => b k • w'.1 ∘ k) fun k o => by exact congrArg (b k • ·) (z1 k o)]
    split_ifs with u
    · rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
      refine sum_mem fun k i => ?_
      rw [← smul_sub, ← sub_add_sub_cancel _ w'.1]
      exact smul_mem _ _ (u (add_mem (comp_sub_mem_yk (s i) o') (e1 ▸ comp_sub_mem_yk m o)))
    · rw [zero_smul, sub_zero]
      exact (g T' T q fun e => u (yk_le_of_an_eq (id_mem_of_characterPreserving H) e q.1.1 y)).2 _ o'
  · obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (quotient_mk_mem_iff_of_coboundaries_le (bc_le_zc_of_continuous c) w).2 w.2
end
theorem exists_finrank_lt_sq_add_two {F H ι : Type} [Field F] [AddCommGroup H] [Module F H] [FiniteDimensional F H] (A : ι → End F H) {n : ℕ} (l : finrank F H ≤ n) {N : Set ι} {B : ι → ι → F} {μ : F}
    (h : ∀ k ∈ N, ∀ k' ∈ N, B k k' = LinearMap.trace _ _ (A k * A k') - μ) : ∃ W : Submodule F (N → F), FiniteDimensional F W ∧ finrank F W < n * n + 2 ∧ ∀ k ∈ N, (fun k' : N => B k k') ∈ W := by
  refine ⟨LinearMap.range (LinearMap.pi fun k' : N => (LinearMap.trace _ _ ∘ₗ LinearMap.mulRight F (A k')).coprod LinearMap.id), inferInstance, (LinearMap.finrank_range_le _).trans_lt ?_,
    fun k m => ⟨(A k, -μ), funext fun k' => by rw [h k m _ k'.2, sub_eq_add_neg]; rfl⟩⟩
  rw [finrank_prod, finrank_linearMap, finrank_self]
  exact Nat.succ_lt_succ (Nat.lt_succ_of_le (Nat.mul_le_mul l l))
theorem trivialStepCharacterConstant_holds : TrivialStepCharacterConstant := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ p2 hQ h3 h4 h5 E _ _ _ _ κ h6 h7 U₀ h8 h9 U le o
  obtain ⟨k1, k2⟩ := eventually_commutator_of_eventually p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U₀ h8 h9 U le o
  obtain ⟨h, x, χ, u⟩ := universalStatement_holds p Q g a b G₀ p2 hQ h3 h4 h5 U o
  refine ev_mono₃ (k2 U le o (fun _ => True) ⟨_, 0, h9, fun _ _ _ _ _ => trivial⟩) ?_
  rintro N ⟨K, l, e, -⟩
  have H : hbN p N := e ▸ k1 _ ((Subgroup.commutator_le.2 fun _ a _ b => mul_mem (mul_mem (mul_mem a b) (inv_mem a)) (inv_mem b)).trans (l.trans inf_le_left))
  clear e
  choose! t ht using fun k (m : k ∈ N) => exists_series_trace_eq_of_characterPreserving p2 hQ u H m
  have h2 := u.2.1.1
  let i : Fin h ⊕ Fin h := .inl ⟨0, by omega⟩
  have pt : ∀ e : SurfacePowerSeriesRing p h →+* ℂ_[p], Continuous e → e (X i) ≠ 0 → FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles (e.toMonoidHom.comp χ)) ∧ finrank ℂ_[p] (ContinuousTwistedCocycles (e.toMonoidHom.comp χ)) < 2 * h ∧
      ∃ A : (U → U) → End ℂ_[p] _, ∀ k ∈ N, IsActionOnCohomology (e.toMonoidHom.comp χ) k (A k) ∧ ∀ k' ∈ N, e (t (k' ∘ k)) = LinearMap.trace _ _ (A k * A k') := fun e c n => by
    have r := (cocycles_eq_g3Z_and_finrank p2 hQ u c (comp_ne_one_of_eval_X_ne_zero u n)).2
    choose! A a1 a2 using fun k m => ht k m ℂ_[p] e c ⟨i, n.isUnit⟩
    exact ⟨.of_finrank_pos (by omega), by omega, A, fun k m => ⟨a1 k m, fun k' m' => by rw [← a2 _ (comp_mem_of_hbN H m' m), gi_uniq (a1 _ (comp_mem_of_hbN H m' m)) (gi_mul (a1 _ m') (a1 _ m))]⟩⟩
  choose f f0 hf using fun μ : ℕ => gram_snd_eq_zero_on_radical (fun e : {e : SurfacePowerSeriesRing p h →+* ℂ_[p] // Continuous e} => e.1) mvPowerSeries_eq_zero_of_eval_eq_zero N (2 * h * (2 * h) + 2) (fun k k' => t (k' ∘ k) - μ) (X i) (mvPowerSeries_X_ne_zero i) fun e n => by
    obtain ⟨_, r, A, a⟩ := pt e.1 e.2 n
    exact exists_finrank_lt_sq_add_two A (B := fun k k' => e.1 (t (k' ∘ k) - μ)) (μ := μ) ((finrank_quotient_le _).trans r.le) fun k m k' m' => by rw [map_sub, map_natCast, (a k m).2 _ m']
  refine th_of_eval_ne_zero hQ u (mul_ne_zero (mvPowerSeries_X_ne_zero i) (Finset.prod_ne_zero_iff.2 fun μ (_ : μ ∈ Finset.range (2 * h)) => f0 μ)) fun e c n S' S _ y l cl θ B b b' hθ hB s g => ?_
  rw [map_mul, map_prod] at n
  obtain ⟨_, r, A, a⟩ := pt e c (left_ne_zero_of_mul n)
  have cψ := c.comp u.2.2.1
  obtain ⟨μ, m, w⟩ := sum_trace_sub_eq_zero_of_mem_an H cψ A (fun k m => (a k m).1) r
  obtain ⟨d, cd, ed⟩ := (t_conj_range_of_uv foxVectorStatement_holds p2 hQ u).2.2.1 (θ.comp (Subgroup.subtype _)) (((cψ.prodMk (cψ.mul cl)).congr fun y => (hθ y).symm).comp continuous_subtype_val)
  obtain rfl : d.toMonoidHom.comp χ = θ := MonoidHom.ext fun y => DFunLike.congr_fun ed ⟨y, trivial⟩
  have e0 : ∀ z, (d z).fst = e z := DFunLike.congr_fun (ringHom_ext_of_character (ub_of_uv hQ u) (e := (TrivSqZeroExt.fstHom ℂ_[p] ℂ_[p] ℂ_[p]).toRingHom.comp d) (TrivSqZeroExt.continuous_fst.comp cd) c fun y => congrArg TrivSqZeroExt.fst (hθ y))
  have s1 := Set.subset_union_left.trans s
  have s2 := Set.subset_union_right.trans s
  refine .trans (Finset.sum_congr rfl fun k m => Finset.sum_congr rfl fun k' m' => ?_) (hf μ d ((e0 _).trans_ne (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul n) μ (Finset.mem_range.2 m))) _ _ b b' s1 s2
    (fun k' m' => .trans (Finset.sum_congr rfl fun k m => ?_) (w S' S y b s1 (fun T' T q n => (g T' T q n).1) k' m')) fun k m => .trans (Finset.sum_congr rfl fun k' m' => ?_) (w S' S y b' s2 (fun T' T q n => (g T' T q n).2) k m))
  · obtain ⟨C, c1, c2⟩ := ht _ (comp_mem_of_hbN H (s2 m') (s1 m)) _ d cd ⟨i, TrivSqZeroExt.isUnit_iff_isUnit_fst.2 ((e0 _).trans_ne (left_ne_zero_of_mul n)).isUnit⟩
    rw [map_sub, map_natCast, ← c2, gi_uniq c1 (gi_mul (hB _ (s2 m')) (hB _ (s1 m)))]
    rw [TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_natCast, sub_zero]
  · rw [e0, map_sub, map_natCast, (a k (s1 m)).2 _ m']
  · rw [e0, map_sub, map_natCast, (a k m).2 _ (s2 m'), LinearMap.trace_mul_comm]
end ProPGrothendieck.VirtuallySolubleAction
