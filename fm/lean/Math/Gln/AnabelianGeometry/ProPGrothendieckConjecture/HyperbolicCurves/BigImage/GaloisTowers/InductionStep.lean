import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.GaloisTowers.CurveOverTower

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField
theorem towerFiniteImageAutomorphism_succ (_gtp : GT') (hsm : ∀ n, TowerCoveringProperty n) (N : ℕ) (fg : TowerFiniteImageAutomorphism N) (sq : TowerInfiniteImageGeometric N) : TowerFiniteImageAutomorphism (N + 1) := by
  rintro p _ P K Ω _ _ _ _ _ L _ C p2 pP ⟨k, _, _, _, sp⟩ f d c ⟨x, y, ab⟩ ni s ⟨t, t1, t2, t3⟩ sL sC
  let _ : Algebra k Ω := ((algebraMap K Ω).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K Ω := .of_algebraMap_eq fun _ => rfl
  have : CharZero k := (algebraMap k K).charZero
  have tr : Algebra.trdeg k Ω = 1 := by rw [← trdeg_add_eq k K, trdeg_eq_zero, zero_add, ← hs_tr L, d]
  have := isAlgebraic_of_trdeg_eq_one_of_trdeg_ne_zero tr k⟮t⟯ (trdeg_ne_zero_iff.2 ⟨⟨AdjoinSimple.gen k t, fun o => t2 ((isAlgebraic_iff.1 o).tower_top K)⟩⟩)
  obtain ⟨M, D₀, m1, m2, m3, m4, m5, m6, m7⟩ := fg_mod (k := k) f d c t1
  have s1 := m6 (s.restrictScalars k) t3 fun x => (sL x).2
  have s2 := m6 (s.restrictScalars k).symm (s.symm_apply_eq.2 t3.symm) fun x o => (sL _).1 ((s.apply_symm_apply x).symm ▸ o)
  obtain ⟨D, m5, m7, m8⟩ : ∃ D : Set (ValuationSubring M), D.Finite ∧ (∀ V, ProPGrothendieck.IsPlaceTrivialOnConstants K V → (V.comap (algebraMap M Ω) ∈ D ↔ V.comap (algebraMap L Ω) ∈ C)) ∧
      ∀ V : ValuationSubring Ω, V.comap (algebraMap M Ω) ∈ D ↔ (V.comap (s : Ω →+* Ω)).comap (algebraMap M Ω) ∈ D := by
    refine ⟨{W | ∃ V, ProPGrothendieck.IsPlaceTrivialOnConstants K V ∧ V.comap (algebraMap L Ω) ∈ C ∧ V.comap (algebraMap M Ω) = W}, m5.subset fun W ⟨V, v1, v2, v3⟩ => v3 ▸ (m7 V v1).2 v2,
      fun V v => ⟨fun ⟨V', v1, v2, v3⟩ => (m7 V v).1 (v3 ▸ (m7 V' v1).2 v2), fun o => ⟨V, v, o, rfl⟩⟩, fun V => ⟨fun ⟨V', v1, v2, v3⟩ => ?_, fun ⟨V', v1, v2, v3⟩ => ?_⟩⟩
    · exact ⟨_, place_comap_algEquiv₄ v1 s, (sC V').1 v2, ValuationSubring.ext _ _ fun z => SetLike.ext_iff.1 v3 ⟨_, s1 z z.2⟩⟩
    · refine ⟨_, place_comap_algEquiv₄ v1 s.symm, (sC _).2 ?_, ValuationSubring.ext _ _ fun z => (SetLike.ext_iff.1 v3 ⟨_, s2 z z.2⟩).trans ?_⟩
      · convert v2 using 2
        ext x
        simp
      · change s (s.symm z) ∈ V ↔ _
        rw [s.apply_symm_apply]
        rfl
  have := hs_alg m2
  have tm := (hs_tr M).trans tr
  have := compactSpace_Ge L
  have := compactSpace_Ge M
  have fx : ∀ g : Ω ≃ₐ[M] Ω, (∀ x ∈ Set.range (algebraMap K Ω), g x = x) → ∀ x ∈ L, g x = x := fun g o x m =>
    (adjoin_le_iff.2 fun z w => g.commutes ⟨z, w⟩ : adjoin K (M : Set Ω) ≤ (RingHom.eqLocusField (g : Ω →+* Ω) (.id Ω)).toIntermediateField fun c : K => o _ ⟨c, rfl⟩) (m4 m)
  have ak : ∀ x ∈ Set.range (algebraMap K Ω), IsAlgebraic k x := fun _ ⟨c, e⟩ => e ▸ (isAlgebraic_iff_of_constantExtension k K _).1 (isAlgebraic_algebraMap c)
  obtain ⟨ρ, r1, r2, r0, r3, r4⟩ := klR (L := M) (C := D) (M := L) (isAlgebraic_iff_of_constantExtension k K) ((algebraMap M Ω).codRestrict L fun x => m3 x x.2) fun _ => rfl
  replace r3 : ρ ⁻¹' klJ M D = klJ L C := r3.trans (Set.ext fun u => exists_congr fun V => and_congr_right fun v => and_congr_left' (not_congr (m7 V v)))
  have r5 : Function.Surjective ρ := fun u => r4 u (fx u fun x m => (hs_mem _).1 u.2 x (ak x m))
  have nu : ∀ P u, ρ u ∈ NuS M D P ↔ u ∈ NuS L C P := fun P u => by
    rw [klE, klE]
    exact ⟨klB ρ r1 r2 (by rw [ρ.range_eq_top.2 r5]; exact isOpen_univ) (fun x _ => r5 x) (fun _ u g => klS g.1 rfl u) r3.le le_rfl, klA ρ r1 r3.ge⟩
  obtain ⟨-, k2, k3, -⟩ := kl_main p P k Ω M M le_rfl D _ m1 m1 tm m5 rfl
  obtain ⟨E, _, _, _, _, j, j1, j2, j3⟩ := mvQ k2 k3
  have jn : ∀ u, j (ρ u).1 = 1 ↔ u ∈ NuS L C P := fun u => (SetLike.ext_iff.1 j3 _).trans ((Subgroup.mem_map_iff_mem (ProPGrothendieck.Ge M).subtype_injective).trans (nu P u))
  have ab' : ∃ x y : ProPGrothendieck.Ge M, x * y * x⁻¹ * y⁻¹ ∉ NuS M D {p} := ⟨ρ x, ρ y, fun o => ab ((nu _ _).1 (by simpa using o))⟩
  have H : HasInfiniteOuterImage₂ P M D → isCenterlessInfiniteOuterCurve N p P D j := fun iu => ⟨p2, pP, sp, sq, iu, m1, tm, m5, j1, j2, j3, ab', fun u m o => j3.ge (((hsm N p P k Ω M D p2 pP sp m1 tm m5 ab' M le_rfl D m1
    (fun _ h => h) m5).2.2 u fun v w _ => j3.le (by simp [MonoidHom.mem_ker, ← o v w])).2 m)⟩
  simp only [HasInfiniteOuterImage₂, not_forall, not_exists, not_and, not_not] at ni
  obtain ⟨U, hU⟩ := ni
  obtain ⟨B, hB⟩ := hs_fin (U.isOpen.mem_nhds U.one_mem)
  have H' : ¬ HasInfiniteOuterImage₂ P M D → ∃ θ : Ω ≃ₐ[k] Ω, (∀ x, IsAlgebraic k x → θ x = x) ∧
      ∀ u ∈ ProPGrothendieck.Ge M, ∃ v ∈ ProPGrothendieck.Ge M, ∃ w ∈ ProPGrothendieck.Ge M, (∀ x, v (θ (s x)) = θ (s (u x)) ∧ u (θ (s x)) = θ (s (w x))) ∧ j v = j u ∧ j w = j u := fun iu => by
    obtain ⟨θ, a1, a2⟩ := fg p P k Ω M D p2 pP sp m1 tm m5 ab' iu (s.restrictScalars k) ⟨t, m2 (mem_adjoin_simple_self k t), fun o => t2 (o.tower_top K), t3⟩
      (fun x => ⟨fun o => (s.symm_apply_apply x) ▸ s2 _ o, s1 x⟩) m8
    refine ⟨θ, a1, fun u o => ?_⟩
    obtain ⟨v, w, e, b1, b2⟩ := a2 ⟨u, o⟩
    refine ⟨v, v.2, w, w.2, e, ?_, ?_⟩
    · simpa [mul_inv_eq_one] using j3.ge ⟨_, b1, rfl⟩
    · simpa [mul_inv_eq_one] using j3.ge ⟨_, b2, rfl⟩
  obtain ⟨θ, a1, a2⟩ := (em _).symm.elim H' fun iu => exists_algEquiv_comp_acting_trivially (H iu) (s.restrictScalars k) s1 s2
    (Set.range (algebraMap K Ω)) (fun e _ ⟨c, o⟩ => o ▸ ⟨_, (e.restrictScalars k).restrictNormal_commutes K c⟩) (fun _ ⟨c, o⟩ => o ▸ s.commutes c) B (fun g g1 g2 => by
      obtain ⟨g', e⟩ : ∃ g' : Ω ≃ₐ[L] Ω, ∀ x, g' x = g x := ⟨.ofRingEquiv (f := g.toRingEquiv) fun z => fx g g2 z z.2, fun _ => rfl⟩
      obtain ⟨u, u1, u2⟩ := hU g' (hB g' fun x o => (e x).trans (g1 x o))
      refine ⟨ρ ⟨u, u1⟩, (ρ _).2, fun v o => ?_⟩
      obtain ⟨w, q⟩ := r5 ⟨v, o⟩
      obtain rfl : (ρ w).1 = v := congrArg Subtype.val q
      obtain ⟨n, n1, n2⟩ := u2 w w.2
      have n3 : n.1 * w.1 * (u * g') = u * g' * w.1 := by rw [show n.1 = _ from n2]; group
      have : (ρ n).1 * (ρ w).1 * ((ρ ⟨u, u1⟩).1 * g) = (ρ ⟨u, u1⟩).1 * g * (ρ w).1 := AlgEquiv.ext fun x => by
        simpa only [AlgEquiv.mul_apply, r0, e] using DFunLike.congr_fun n3 x
      simpa only [map_mul, (jn n).2 n1, one_mul] using congrArg j this) fun V v => by
      have v' : ProPGrothendieck.IsPlaceTrivialOnConstants K V := ⟨v.1, fun x o => v.2 x ((isAlgebraic_iff_of_constantExtension k K x).1 o)⟩
      exact ((m7 _ (place_comap_algEquiv₄ v' s)).trans (sC V).symm).trans (m7 V v').symm
  refine ⟨.ofRingEquiv (f := θ.toRingEquiv) fun c => a1 _ (ak _ ⟨c, rfl⟩), fun x o => a1 x ((isAlgebraic_iff_of_constantExtension k K x).1 o), fun u => ?_⟩
  obtain ⟨v, v1, w, w1, e, b1, b2⟩ := a2 _ (ρ u).2
  obtain ⟨v', q⟩ := r5 ⟨v, v1⟩
  obtain rfl : (ρ v').1 = v := congrArg Subtype.val q
  obtain ⟨w', q'⟩ := r5 ⟨w, w1⟩
  obtain rfl : (ρ w').1 = w := congrArg Subtype.val q'
  simp only [r0] at e
  exact ⟨v', w', e, (jn _).1 (by simp [b1]), (jn _).1 (by simp [b2])⟩
end ProPGrothendieck.HyperbolicCurves
