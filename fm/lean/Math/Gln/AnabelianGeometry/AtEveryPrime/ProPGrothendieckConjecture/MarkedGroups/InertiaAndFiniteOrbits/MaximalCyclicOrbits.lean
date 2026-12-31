import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.MaximalCyclicOrbits
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.Main
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.WeightsInAnyDimension
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.NodalFibres.VertexFieldOfDefinition
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.NodalFibres.VertexModel
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.MarkedGroups.WeightOneDefs


noncomputable section

namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.NodalFibres
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc)
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroupAtEveryPrime p} {Z : AcAtEveryPrime Y} {A : Subgroup Z.E}

theorem actsAsOnCurve_of_smooth_fibre_atEveryPrime (hA : Z.Lo A) (S : NodalCurveWithGroup p Y.Q Y.g) (hR : Z.IsVertexArithmeticGroupNearOne A S) (k0 : S.k = 0) : ActsAsOnCurve p Z.κ Z.pr A {p} {{1}} := by
  obtain ⟨-, -, -, -, -, hD, -⟩ := weightCriterion_tw_holds_atEveryPrime p Y S k0
  obtain ⟨k, M, fd, cv, eM, H⟩ := exists_vertex_field_of_definition_atEveryPrime p Y Z A hA S 0 hR
  have := cv.2.2.2.1
  have : CharZero S.X.Ω := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  have := isGalois_of_isAlgClosed_charZero M S.X.Ω
  let ψ : ProPGrothendieck.Ge M ≃* S.X.PointwiseFixingSubgroup (S.M 0) := (geometricGroupFixingEquiv M).trans (MulEquiv.subgroupCongr (by rw [eM]))
  have ψe : ∀ γ, (ψ γ).1 = automorphismRestrictScalars M γ := fun _ => rfl
  let h : ProPGrothendieck.Ge M →* Y.Q := (vertexGroupMapAtEveryPrime S 0).comp ψ.toMonoidHom
  have he : ∀ γ, h γ = S.π 0 (ψ γ) := fun _ => rfl
  have hs : Function.Surjective h := fun d => by
    obtain ⟨s, m, e⟩ := hD d
    exact ⟨ψ.symm ⟨s, m⟩, e⟩
  have hI : ∀ V : S.X.ValuationRings, IsPlaceTrivialOnConstants k V → ∀ s : ProPGrothendieck.Ge M, (∀ x ∈ V, V.valuation (s.1 x - x) < 1) ↔ (ψ s).1 • V = V := fun V a s => inertia_iff_smul_eq_of_fixes_constants (s := (ψ s).1) (pl_iff_pl_padic₃.1 a) ((mem_geometric_iff_fixes_constants M).1 s.2)
  have hk : h.ker = NuS M ∅ {p} := by
    ext γ
    rw [MonoidHom.mem_ker, he, NuS, Subgroup.mem_sInf]
    refine (S.ker 0 (ψ γ)).trans ⟨fun a U ⟨u1, u2, u3, u4⟩ => ?_, fun a N n1 ⟨T, f, n2⟩ ⟨j, n3⟩ n4 => a (N.comap ψ.toMonoidHom) ⟨n1.comap _, (isOpen_geometric_subgroup_iff M _).2 ⟨T, f, fun s m => n2 (mem_Fx_iff_forall_apply_eq.2 m)⟩, fun q q1 q2 => ?_, fun V v1 v2 s m => ?_⟩⟩
    · obtain ⟨T, f, l⟩ := (isOpen_geometric_subgroup_iff M U).1 u2
      have i : (U.comap ψ.symm.toMonoidHom).index = U.index := U.index_comap_of_surjective ψ.symm.surjective
      refine a (U.comap ψ.symm.toMonoidHom) (u1.comap _) ⟨T, f, fun s m => l _ (mem_Fx_iff_forall_apply_eq.1 m)⟩ ⟨_, i.trans (Nat.eq_prime_pow_of_unique_prime_dvd (fun z => ?_) (u3 _))⟩
        fun V v1 v2 s m => u4 V (pl_iff_pl_padic₃.2 v1) id _ ((hI V (pl_iff_pl_padic₃.2 v1) _).2 m)
      exact absurd ((show 2 = p from u3 2 Nat.prime_two (z ▸ dvd_zero 2)).trans (show 3 = p from u3 3 Nat.prime_three (z ▸ dvd_zero 3)).symm) (by decide)
    · rw [N.index_comap_of_surjective ψ.surjective, n3] at q2
      exact (Nat.prime_dvd_prime_iff_eq q1 Fact.out).1 (q1.dvd_of_dvd_pow q2)
    · exact n4 V (pl_iff_pl_padic₃.1 v1) (fun b => (b.1.cast k0).elim0) _ ((hI V v1 s).1 m)
  have hc : Continuous h := continuous_of_continuousAt_one h fun U a => by
    rw [map_one] at a
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 a)
    obtain ⟨T, f, l⟩ := S.con 0 N.toOpenSubgroup
    exact Filter.mem_map.2 <| Filter.mem_of_superset (((isOpen_setOf_fixes_of_finite f).preimage continuous_subtype_val).mem_nhds fun _ _ => rfl) fun γ m =>
      interior_subset (s := U) (hN (l _ (mem_Fx_iff_forall_apply_eq.2 fun z o => o.elim (m z) (mem_Fx_iff_forall_apply_eq.1 (ψ γ).2 z))))
  have i0 : ∀ V : S.X.ValuationRings, IsPlaceTrivialOnConstants k V → h '' {s | ∀ x ∈ V, V.valuation (s.1 x - x) < 1} = {1} := fun V a => by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨1, by simp, map_one _⟩, ?_⟩
    rintro _ ⟨s, m, rfl⟩
    exact hk.ge (Subgroup.mem_sInf.2 fun U u => u.2.2.2 V a id s m)
  clear_value h ψ
  refine ⟨k, fd, S.X.Ω, _, _, inferInstance, M, ∅, IsScalarTower.toAlgHom k (Qb p) S.X.Ω, h, ⟨cv, hc, hs, hk, ?_, Set.ext fun J => ⟨?_, ?_⟩⟩, ?_⟩
  · obtain ⟨x, y, a⟩ := mvN Y.sf
    obtain ⟨x, rfl⟩ := hs x
    obtain ⟨y, rfl⟩ := hs y
    exact ⟨x, y, fun m => a (by simpa [mul_inv_eq_iff_eq_mul] using hk.ge m)⟩
  · rintro rfl
    obtain ⟨V, a, -⟩ := exists_pl_not_mk_atEveryPrime S 0
    exact ⟨V, pl_iff_pl_padic₃.2 a, (i0 V (pl_iff_pl_padic₃.2 a)).symm⟩
  · rintro ⟨V, a, rfl⟩
    exact i0 V a
  · rintro s σ _ a ⟨e, e1, e2, rfl⟩
    obtain ⟨f, f1, f2, f3⟩ := (H _ (automorphismRestrictScalars_mem_fx M s)).2
    obtain ⟨q, hq⟩ := hA.2.2.2 (f * e⁻¹) (mul_mem f1 (inv_mem e1)) (by
      rw [map_mul, map_inv, mul_inv_eq_one, f2]
      exact AlgEquiv.ext fun y => S.X.c.injective ((c_res_eq_apply_c _ y).trans ((a y).symm.trans (congrArg S.X.c (congrFun e2 y)))))
    refine ⟨q, fun u u' z => ?_⟩
    rw [← MulAut.conj_apply, ← hq, ← MulAut.mul_apply, ← map_mul, inv_mul_cancel_right]
    exact (he u').trans ((congrArg (S.π 0) ((ψe u').trans ((congrArg (automorphismRestrictScalars M) z).trans (by rw [map_mul, map_mul, map_inv, ψe])))).trans ((f3 _ (ψ u).2).trans (congrArg (Z.κ f) (he u).symm)))

theorem noFiniteOrbit_of_maxCyc_atEveryPrime (h : ∀ y, MaxCyc y → ¬ HasFiniteOrbitUnder Z.κ A y) : Z.HasNoStableCyclicClass A := by
  rintro x hx ⟨U, hU⟩
  obtain ⟨m1, m2, -⟩ := NodalSurfaceGroup.malnormal_main p Y.Q Y.g _ _ (proP_su_group_atEveryPrime Y) (isProPSurfaceGroup_surfaceSystem_top Y.sf)
  obtain ⟨c, hc, hxc⟩ := m1 x hx
  refine h c hc ⟨U, fun e he a => ?_⟩
  obtain ⟨q, hq⟩ := hU e a he
  have a1 : Z.κ e x ∈ Cyc (q * c * q⁻¹) := cyc_le_cyc_of_mem₄ (map_mem_cyc_map₄ (MulAut.conj q) (continuous_mulAut_conj₅ _) hxc) hq
  exact ⟨q, m2 _ (Z.κ e c) _ (maxCyc_conj q hc) (by simpa using hx) a1 ((conj_eq_self_of_mem_cyc (map_mem_cyc_map₄ (Z.κ e) (continuous_kappa₂_atEveryPrime e) hxc)).symm ▸ a1)⟩

theorem closed_weights_of_weights_atEveryPrime (h : SurfaceGroupOuterActions.K.HasWeightsZeroOneAlong p (Z.κ ·) Z.pr A) : Z.HasWeightsZeroOne₂ A := by
  refine SurfaceActionLimitTower.M.we_of_cyclotomic_weights_le_one_atEveryPrime A fun O f c => Submodule.span_mono ?_ (h O f c)
  rintro _ ⟨a, b, m, d, e⟩
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 e)
  exact ⟨a, b, m, d, N.toOpenSubgroup, fun x u v => interior_subset (hN v) u⟩

theorem l0_of_atEveryPrime (h1 : H1AtEveryPrime) : L0AtEveryPrime := by
  intro p _ Q E _ _ _ _ _ _ _ _ _ _ _ _ j κ r hp cj ij cr or rj hk un g a b pp sf wg w1 nf
  let Y : ClosedProPSurfaceGroupAtEveryPrime p := { Q := Q, g := g, a := a, b := b, odd := hp, pro := TowerLevels₃.exists_index_eq_pow_of_proP pp, sf := sf }
  let Z : AcAtEveryPrime Y := { E := E, j := j, κ := κ, pr := r, con := ⟨cj, ij, cr⟩, inn := fun e q => ⟨hk e q, DFunLike.congr_fun rj q⟩ }
  have lo : Z.Lo ⊤ := ⟨isClosed_univ, le_top, by rwa [← MonoidHom.range_eq_map], fun e _ => un e⟩
  have we : Z.HasWeightsZeroOne₂ ⊤ := closed_weights_of_weights_atEveryPrime wg
  obtain ⟨X, t, -⟩ := me_holds₃ p
  obtain ⟨S, fi, k0⟩ := weightCriterion_fi_holds_atEveryPrime p Y Z ⊤ lo we ((h1 p Y Z ⊤ lo we).1.1 w1) X _ t.tr
  exact actsAsOnCurve_of_smooth_fibre_atEveryPrime lo S fi.2.1 (k0 (noFiniteOrbit_of_maxCyc_atEveryPrime nf))

end ProPGrothendieck.MarkedSurfaceGroups
