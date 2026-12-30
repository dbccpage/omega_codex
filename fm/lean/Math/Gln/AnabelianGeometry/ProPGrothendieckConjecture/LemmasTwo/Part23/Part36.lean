import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.FixedFieldCurve
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.CurveTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.ConstantFieldExtension.BaseChangeConstants

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.W
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois IntermediateField ProPGrothendieck.SurfaceActionLimitTower.C
open ProPGrothendieck.TowerLevels₃ Polynomial
theorem eventually_cofinite_mem_valuationSubring {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {M : IntermediateField K Ω} (cv : Cv M ∅) (w : Ω) :
    ∀ᶠ A in Filter.cofinite, ∀ V : ValuationSubring Ω, IsPlaceTrivialOnConstants K V → V.comap (algebraMap M Ω) = A → w ∈ V := by
  have := cv.2.2.2.1
  filter_upwards [(Filter.eventually_all_finset (minpoly M w).coeffs).2 fun f _ => (FourPuncturedLine.Z.cv_zeros_poles_of_cv_empty cv f).2.2.2.2.compl_mem_cofinite] with A o V v e
  subst e
  obtain ⟨q, a, -, b⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap V Ω) ((lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, (eq_or_ne ((minpoly M w).coeff n) 0).elim (fun u => by rw [u, map_zero]; exact zero_mem V)
    fun u => by_contra fun x => o _ (coeff_mem_coeffs u) ⟨fun c => v.2 _ (isAlgebraic_algebraMap c), .inl x⟩⟩, (coeff_map (algebraMap M Ω) n).symm⟩) ((minpoly.monic (Algebra.IsIntegral.isIntegral w)).map (algebraMap M Ω))
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (⟨q, b, by rw [← eval_map, a, eval_map]; exact minpoly.aeval M w⟩ : IsIntegral V w)
  exact y.2
theorem exists_Cv_inertia_mem_nhds {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {M : IntermediateField K Ω} (cv : Cv M ∅) {U : Set (Ω ≃ₐ[M] Ω)} (u : U ∈ nhds 1) :
    ∃ C, Cv M C ∧ ∀ V, IsPlaceTrivialOnConstants K V → V.comap (algebraMap M Ω) ∉ C → ∀ s : Ω ≃ₐ[M] Ω, (∀ x ∈ V, V.valuation (s x - x) < 1) → s ∈ U := by
  have := cv.2.2.2.1
  obtain ⟨B, hB⟩ := (mem_nhds_one_galois_iff_exists_finset U).1 u
  refine ⟨_, ⟨cv.1, cv.2.1, cv.2.2.1, this, (Filter.eventually_all_finset B).2 fun z _ => (eventually_cofinite_mem_valuationSubring cv z).and ((Filter.eventually_all_finite ((minpoly M z).rootSet_finite Ω)).2 fun y _ => eventually_cofinite_mem_valuationSubring cv (y - z)⁻¹)⟩,
    fun V v o s i => hB s fun z m => ?_⟩
  obtain ⟨a, b⟩ := not_not.1 o z m
  exact sub_eq_zero.1 ((V.mem_nonunits_iff_or.1 (V.mem_nonunits_iff.2 (i z (a V v rfl)))).resolve_right (not_not.2 (b _ (mem_rootSet.2 ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral z), by
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]⟩) V v rfl)))
theorem exists_galois_presentation_of_tower {k Q F E Ω : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
    [TotallyDisconnectedSpace Q] [Field F] [Algebra F k] [Algebra.IsAlgebraic F k] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] {j : Q →* E} {π : E →* (k ≃ₐ[F] k)} (hπ : Function.Surjective π) (T : BranchedGaloisCover k Q) [Algebra T.KK Ω] [Algebra.IsAlgebraic T.KK Ω] (Φ : E →* RingAut T.KK) (hi : Function.Injective Φ)
    (hΦ : ∀ e c, Φ e (algebraMap k _ c) = algebraMap k _ (π e c)) (hΦj : ∀ q, Φ (j q) = T.af q) (hO : ∀ z, IsOpen {e | Φ e z = z}) (θ : k →ₐ[F] Ω) (hθ : ∀ c, θ c = algebraMap T.KK Ω (algebraMap k _ c)) :
    ∃ (M : IntermediateField F Ω) (i : (Ω ≃ₐ[M] Ω) →* E), (∀ y, y ∈ M ↔ ∃ z, algebraMap T.KK Ω z = y ∧ ∀ e, Φ e z = z) ∧ Cv M ∅ ∧ Continuous i ∧ Function.Surjective i ∧ (∀ s z, algebraMap T.KK Ω (Φ (i s) z) = s (algebraMap T.KK Ω z)) ∧
      (∀ x, (∀ s ∈ i.ker, s x = x) → ∃ z, algebraMap T.KK Ω z = x) ∧ (∀ s y, θ (π (i s) y) = s (θ y)) ∧ ∀ s, s ∈ Ge M ↔ i s ∈ π.ker := by
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap k T.KK).injective
  obtain ⟨M, hM⟩ : ∃ M : IntermediateField F Ω, ∀ y, y ∈ M ↔ ∃ z, algebraMap T.KK Ω z = y ∧ ∀ e, Φ e z = z :=
    ⟨{ carrier := {y | ∃ z, algebraMap T.KK Ω z = y ∧ ∀ e, Φ e z = z}
       mul_mem' := fun ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩ => ⟨x * y, by rw [map_mul, hx, hy], fun e => by rw [map_mul, hx', hy']⟩
       add_mem' := fun ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩ => ⟨x + y, by rw [map_add, hx, hy], fun e => by rw [map_add, hx', hy']⟩
       algebraMap_mem' := fun c => ⟨_, (hθ _).symm.trans (θ.commutes c), fun e => by rw [hΦ e, AlgEquiv.commutes]⟩
       inv_mem' := fun _ ⟨x, hx, hx'⟩ => ⟨x⁻¹, by rw [map_inv₀, hx], fun e => by rw [map_inv₀, hx']⟩ }, fun _ => Iff.rfl⟩
  obtain ⟨c1, c2, c3⟩ := fixedField_fg_trdeg_one hπ T Φ hΦ hΦj hO (algebraMap T.KK Ω) M (fun c => (hθ _).symm.trans (θ.commutes c)) hM
  obtain ⟨u, hu⟩ := fin_hom (algebraMap M Ω) (algebraMap T.KK Ω) fun m => ((hM m.1).1 m.2).imp fun _ h => h.1
  let _ := u.toAlgebra
  have : IsScalarTower M T.KK Ω := IsScalarTower.of_algebraMap_eq fun m => (hu m).symm
  obtain ⟨c4, i, hic, his, hie, hif⟩ := fin_gal (M := M) (Ω := Ω) Φ hi hO
    (fun z hz => ⟨⟨_, (hM _).2 ⟨z, rfl, hz⟩⟩, (algebraMap T.KK Ω).injective (hu _)⟩) fun e m => by
      obtain ⟨z, hz, hz'⟩ := (hM m.1).1 m.2
      have : algebraMap M T.KK m = z := (algebraMap T.KK Ω).injective ((hu m).trans hz.symm)
      rw [this, hz']
  have hC : Cv M ∅ := ⟨c1, c2, c3, c4, Set.finite_empty⟩
  have hπi : ∀ s y, θ (π (i s) y) = s (θ y) := fun s y => by rw [hθ, hθ, ← hie, hΦ]
  obtain ⟨σ, hσ⟩ := fin_cl θ
  have hG : ∀ s, s ∈ Ge M ↔ i s ∈ π.ker := fun s => by
    rw [mem_Ge_iff_fixes_algebraic]
    refine ⟨fun H => AlgEquiv.ext fun c => θ.injective ?_, fun H x hx => ?_⟩
    · exact (hπi s c).trans (H _ ((Algebra.IsAlgebraic.isAlgebraic c).algHom θ))
    · obtain ⟨c, hc⟩ := σ.surjective ⟨x, mem_algebraicClosure_iff.2 hx⟩
      obtain rfl : θ c = x := (hσ c).symm.trans (congrArg Subtype.val hc)
      rw [← hπi, MonoidHom.mem_ker.1 H]
      rfl
  exact ⟨M, i, hM, hC, hic, his, hie, hif, hπi, hG⟩
theorem exists_Mc_compatible_with_action {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {k Q F E Ω : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
    [TotallyDisconnectedSpace Q] [Field F] [Algebra F k] [Algebra.IsAlgebraic F k] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] {j : Q →* E} {π : E →* (k ≃ₐ[F] k)} (hπ : Function.Surjective π) (T : BranchedGaloisCover k Q) [Algebra T.KK Ω] [Algebra.IsAlgebraic T.KK Ω] (Φ : E →* RingAut T.KK) (hi : Function.Injective Φ)
    (hΦ : ∀ e c, Φ e (algebraMap k _ c) = algebraMap k _ (π e c)) (hΦj : ∀ q, Φ (j q) = T.af q) (hO : ∀ z, IsOpen {e | Φ e z = z}) (θ : k →ₐ[F] Ω) (hθ : ∀ c, θ c = algebraMap T.KK Ω (algebraMap k _ c)) (hι : Nonempty (k →+* PadicAlgCl p)) (hjc : Continuous j) (hj : Function.Injective j) (hk : π.ker = j.range) {P} (hT : TowerHasGroupType p P T) :
    ∃ (M : IntermediateField F Ω) (D : _) (h : Ge M →* Q), (∀ y, y ∈ M ↔ ∃ z, algebraMap T.KK Ω z = y ∧ ∀ e, Φ e z = z) ∧ SurfaceActionLimitTower.IsHyperbolicCurveProGroup p P (PlaceStabilizers k T.af) M D h ∧ ∀ s z, algebraMap T.KK Ω (T.af (h s) z) = s.1 (algebraMap T.KK Ω z) := by
  obtain ⟨M, i, hM, hC, hic, his, hie, hif, hπi, hG⟩ := exists_galois_presentation_of_tower hπ T Φ hi hΦ hΦj hO θ hθ
  rw [hk] at hG
  have : CharZero F := (algebraMap F k).charZero
  obtain ⟨σ, hσ⟩ := fin_cl θ
  obtain ⟨h, hh⟩ := fin_grp (i.comp (Ge M).subtype) j hj fun s => (hG s.1).1 s.2
  replace hh : ∀ s : Ge M, j (h s) = i s.1 := hh
  have hc : Continuous h := by
    rw [(hjc.isClosedEmbedding hj).isInducing.continuous_iff]
    exact (hic.comp continuous_subtype_val).congr fun s => (hh s).symm
  have hs : Function.Surjective h := fun q => by
    obtain ⟨s, e⟩ := his (j q)
    exact ⟨⟨s, (hG s).2 ⟨q, e.symm⟩⟩, hj ((hh _).trans e)⟩
  have hker : i.ker = h.ker.map (Ge M).subtype := by
    ext s
    refine ⟨fun H => ⟨⟨s, (hG s).2 ⟨1, (map_one j).trans H.symm⟩⟩, hj ((hh _).trans (H.trans (map_one j).symm)), rfl⟩, ?_⟩
    rintro ⟨t, ht, rfl⟩
    exact (hh t).symm.trans ((congrArg j ht).trans (map_one j))
  have : CharZero (algebraicClosure F Ω) := charZero_of_injective_algebraMap (algebraMap F _).injective
  have : IsAlgClosed (algebraicClosure F Ω) := IsAlgClosed.of_ringEquiv k _ σ
  obtain ⟨T', J, hT', hSb, hJ, hJa⟩ := exists_tower_over_equiv_constants p P T hT σ
  let e : T'.KK →ₐ[algebraicClosure F Ω] Ω := ⟨(algebraMap T.KK Ω).comp J.toRingHom, fun c => by
    obtain ⟨c, rfl⟩ := σ.surjective c
    exact (congrArg (algebraMap T.KK Ω) (hJ c)).trans ((hθ c).symm.trans (hσ c).symm)⟩
  have he : ∀ z, e z = algebraMap T.KK Ω (J z) := fun _ => rfl
  have h2 : ∀ s z, e (T'.af (h s) z) = s.1 (e z) := fun s z => by rw [he, he, hJa, ← hΦj, hh, hie]
  have hR : Rep M h T' e := by
    refine ⟨fun x => ⟨?_, fun H => ?_⟩, h2⟩
    · rintro ⟨z, rfl⟩ s hs
      rw [← h2, MonoidHom.mem_ker.1 hs, map_one]
      rfl
    · obtain ⟨z, rfl⟩ := hif x fun s hs => by
        obtain ⟨t, ht, rfl⟩ := hker.le hs
        exact H t ht
      exact ⟨J.symm z, by rw [he, J.apply_symm_apply]⟩
  obtain ⟨C, hC', hN⟩ := exists_cv_nuS_le_ker p hC (mem_and_prime_dvd_index_mem_of_ty hT).2 hc hs hR
  obtain ⟨D, hD⟩ := (curveTower_F0 p P F Ω Q M C h hp (mem_and_prime_dvd_index_mem_of_ty hT).1 (hι.map (·.comp σ.symm.toRingHom)) hC' hc hs hN T' e hR).2 (hker ▸ i.normal_ker) hT'
  exact ⟨M, D, h, hM, hSb ▸ hD, fun s z => by rw [← hΦj, hh, hie]⟩
end ProPGrothendieck.MotivicMarkedExtensions.W
