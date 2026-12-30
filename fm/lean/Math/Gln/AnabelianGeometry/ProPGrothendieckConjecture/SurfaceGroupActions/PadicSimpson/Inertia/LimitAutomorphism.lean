import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Inertia.CurveGroupMap

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
theorem exists_algEquiv_frequently_apply_eq {F E : Type} [Field F] [Field E] [Algebra F E] [IsGalois F E] (σ : ℕ → E ≃ₐ[F] E) : ∃ s : E ≃ₐ[F] E, ∀ x, ∃ᶠ n in atTop, σ n x = s x := by
  obtain ⟨s, hs⟩ := exists_clusterPt_of_compactSpace (map σ atTop)
  refine ⟨s, fun x => ?_⟩
  have o := (isOpen_setOf_fixes_of_finite (F := F) (Set.finite_singleton x)).preimage (continuous_const_mul s⁻¹)
  exact (mapClusterPt_iff_frequently.1 hs _ (o.mem_nhds (by simp))).mono fun n hn => s.symm_apply_eq.1 (hn x rfl)
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
theorem exists_aut_frequently_apply_eq_of_fixed (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2) {t : X.Ω} (ht : Transcendental (Qb p) t) (σ : ℕ → X.Au) (h : ∀ n, σ n t = t) : ∃ s : X.Au, ∀ x, ∃ᶠ n in atTop, σ n x = s x := by
  have := isGalois_intermediateField_of_mem ev hp ht (mem_adjoin_simple_self ℚ_[p] t)
  obtain ⟨s, hs⟩ := exists_algEquiv_frequently_apply_eq fun n => (galEquivFixingSubgroup ℚ_[p]⟮t⟯).symm ⟨σ n, by rw [Fx_adjoin_eq, mem_Fx_singleton_iff]; exact h n⟩
  exact ⟨(galEquivFixingSubgroup _ s).1, hs⟩
theorem toZModPow_appr_mul_one_of_le (x : ℤ_[p]) {j k : ℕ} (h : j ≤ k) : PadicInt.toZModPow j ((x.appr k : ℤ_[p]) * 1) = PadicInt.toZModPow j x := by
  rw [mul_one, eq_comm, ← RingHom.sub_mem_ker_iff, PadicInt.ker_toZModPow]
  exact Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ h) (x.appr_spec k)
theorem rootTower_pow_pow_eq_base {r : ℕ → X.Ω} (h : ∀ m, r (m + 1) ^ p = r m) (j : ℕ) : r j ^ p ^ j = r 0 := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', pow_mul, h, ih]
end
theorem lp_iy' (w0 : W0) (km : KummerCocyclesFixedFields) (cg : InertiaGeneration) : InertiaAtMarkedPoints := by
  intro p _ _ hp
  refine ⟨0, fun Q _ _ _ _ _ g h S O _ hQ _ _ b => ?_⟩
  obtain ⟨hP, -, -, he, hy⟩ := S.marking₂ b
  have ht := (S.curveCondition (S.vx b)).1
  have fg := fg_of_gn (S.curveCondition (S.vx b)).2
  obtain ⟨⟨u, hu⟩, ⟨s0, h0⟩, hc⟩ := cg p S.X hp _ S.t ht S.tr (gm_mem_fx_of_fg fg) _ hP.1
  obtain ⟨u0, -, hc⟩ := hc u hu
  obtain ⟨k1, k2, -⟩ := km p S.X hp
  obtain ⟨r, rfl, hr⟩ := k1 u
  have k3 := fun s hs => k2 r u0 hr s (fx_le_fx_insert_Cs_of_mem hu.1 hs)
  have k4 : ∀ n : ℕ, S.X.Km r (s0 ^ n) (n * 1) := fun n => (k3 s0 h0.1).2.2.1 1 n (by simpa using (hc _ hu.1 1 (pow_one _).symm).1 s0 r h0 rfl hr)
  have st : ∀ n : ℕ, s0 ^ n ∈ S.X.PointwiseFixingSubgroup (S.M (S.vx b)) ⊓ MulAction.stabilizer _ (S.P b) := fun n => pow_mem (Subgroup.mem_inf.2 ⟨h0.1, h0.2.1⟩) n
  have key : ∀ s ∈ S.X.PointwiseFixingSubgroup (S.M (S.vx b)), s • S.P b = S.P b → ∀ a, S.X.Km r s a → S.π (S.vx b) s = S.y b (.ofAdd (S.u (S.vx b) * a)) := by
    intro s hs e a ha
    rw [← inv_mul_eq_one]
    by_contra ne
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_compl_singleton (Set.mem_compl_singleton_iff.2 (Ne.symm ne))
    refine hN ?_ rfl
    have := N.isNormal'
    obtain ⟨k, hk⟩ := hQ N.toOpenSubgroup
    obtain ⟨L, h1, h2, h3, -⟩ := exists_fg_fixedField_fx_eq_J S (S.vx b) km hp N.toOpenSubgroup
    have hJ : ∀ s, s ∈ S.X.PointwiseFixingSubgroup L ↔ s ∈ S.X.PointwiseFixingSubgroup (S.M (S.vx b)) ∧ S.π (S.vx b) s ∈ N := fun s => Set.ext_iff.1 h3 s
    obtain ⟨w, m, -, -, a3, a4⟩ := ramificationIndex_eq_index_inertia cg hp ht S.tr fg h1 h2 hP.1 hu
    have dv : m ∣ p ^ k := by
      have : (S.X.PointwiseFixingSubgroup L ⊓ MulAction.stabilizer _ (S.P b)).subgroupOf (S.X.PointwiseFixingSubgroup (S.M (S.vx b)) ⊓ MulAction.stabilizer _ (S.P b)) =
          N.toSubgroup.comap ((curveGroupMap S (S.vx b)).comp (Subgroup.inclusion inf_le_left)) :=
        Subgroup.ext fun s => ⟨fun h => ((hJ s).1 h.1).2, fun h => ⟨(hJ s).2 ⟨s.2.1, h⟩, s.2.2⟩⟩
      rw [← a3, ← hk, Subgroup.relIndex, this, Subgroup.index_comap]
      exact Subgroup.relIndex_dvd_index_of_normal _ _
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow Fact.out).1 dv
    have m1 := mul_mem (inv_mem (show s ∈ S.X.PointwiseFixingSubgroup (S.M (S.vx b)) ⊓ MulAction.stabilizer _ (S.P b) from ⟨hs, e⟩)) (st (a.appr k))
    have m2 : curveGroupMap S _ (⟨s, hs⟩⁻¹ * ⟨s0, h0.1⟩ ^ a.appr k) ∈ N :=
      ((hJ _).1 (a4 (r j) (rootTower_pow_pow_eq_base hr j) _ m1.1 m1.2 (s.symm_apply_eq.2 ((k4 _ j).trans (by rw [ha j, toZModPow_appr_mul_one_of_le a hj]))))).2
    rw [map_mul, map_inv, map_pow] at m2
    change (S.π _ s)⁻¹ * S.π _ s0 ^ _ ∈ N at m2
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.1 (a.appr_spec k)
    have m3 := mul_mem m2 (show S.y b (.ofAdd (S.u (S.vx b) * z)) ^ p ^ k ∈ N from hk ▸ N.toSubgroup.pow_index_mem _)
    have m4 : (S.u (S.vx b) : ℤ_[p]) * a = a.appr k • (S.u (S.vx b) : ℤ_[p]) + p ^ k • (S.u (S.vx b) * z : ℤ_[p]) := by
      simp only [nsmul_eq_mul, Nat.cast_pow]
      linear_combination (S.u (S.vx b) : ℤ_[p]) * hz
    rw [m4, ofAdd_add, ofAdd_nsmul, ofAdd_nsmul, map_mul, map_pow, map_pow, ← hy s0 h0, ← mul_assoc]
    exact m3
  refine ⟨fun e0 => ?_, fun a => ?_, fun s hs e => ?_⟩
  · exact (valuation_sub_placeValue_lt_one hP.1 hP.2.1).ne (by rw [he _ hu, e0, pow_zero])
  · obtain ⟨x, hx⟩ : ∃ x : ℤ_[p], S.u (S.vx b) * x = a.toAdd := ⟨_, Units.mul_inv_cancel_left _ _⟩
    obtain ⟨s, hs⟩ := exists_aut_frequently_apply_eq_of_fixed w0.ev hp S.tr (fun k => s0 ^ x.appr k) fun k => mem_Fx_iff_forall_apply_eq.1 (st _).1 _ ht
    have a1 : s ∈ S.X.PointwiseFixingSubgroup (S.M (S.vx b)) := mem_Fx_iff_forall_apply_eq.2 fun f hf => (hs f).exists.elim fun k hk => hk ▸ mem_Fx_iff_forall_apply_eq.1 (st _).1 f hf
    have a2 : s • S.P b = S.P b := smul_valuationSubring_eq_iff₂.2 fun f => (hs f).exists.elim fun k hk => hk ▸ smul_valuationSubring_eq_iff₂.1 (st _).2 f
    refine ⟨s, a1, a2, (key s a1 a2 x fun m => ?_).trans (by rw [hx, ofAdd_toAdd])⟩
    obtain ⟨k, b1, b2⟩ := ((hs (r m)).and_eventually (eventually_ge_atTop m)).exists
    rw [← b1, k4 _ m, toZModPow_appr_mul_one_of_le x b2]
  · obtain ⟨⟨a, ha, -⟩, -, -, k5⟩ := k3 s hs
    refine ⟨a, key s hs e a ha, fun r' r0 hr' => ?_⟩
    simpa using k5 r' _ (S.e b) a hr' (mem_Fx_iff_forall_apply_eq.1 hs _ (r0 ▸ sub_mem ht ((S.M _).algebraMap_mem _))) hP.1 e (by rw [r0, he _ hu, zpow_natCast]) ha
theorem inertiaAtMarkedPoints_of_inertiaGeneration : W0 → KummerCocyclesFixedFields → InertiaGeneration → LayerRepresentations → InertiaAtMarkedPoints := fun a b c _ => lp_iy' a b c
end ProPGrothendieck.PadicSimpsonCocycles
