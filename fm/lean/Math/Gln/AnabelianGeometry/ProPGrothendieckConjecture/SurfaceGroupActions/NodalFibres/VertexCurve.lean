import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalFibres.VertexModel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalFibres.VertexFieldOfDefinition

noncomputable section
namespace ProPGrothendieck.NodalFibres
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Pointwise
set_option maxHeartbeats 400000 in
theorem vertex_curve_of_first_vertex_statement (v1 : V1) : GraphVertexFieldExists := by
  intro p _ Y Z A hA S n G v hR hG hM
  obtain ⟨w, hD, hy⟩ := hM.2 v
  obtain ⟨k, M, fd, cv, eM, H⟩ := v1 p Y Z A hA S w hR
  obtain ⟨-, hP, hS⟩ := sg_tp_generators Y
  have rig := (NodalSurfaceGroup.nodal_rigidity_theorem p Y.odd _ _ _ _ n G hP hS hG.1 hG.2.1 hG.2.2.1 hG.2.2.2.2.1).1
  have := cv.2.2.2.1
  have : CharZero S.X.Ω := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  have := isGalois_of_isAlgClosed_charZero M S.X.Ω
  let ψ : ProPGrothendieck.Ge M ≃* S.X.PointwiseFixingSubgroup (S.M w) := (geometricGroupFixingEquiv M).trans (MulEquiv.subgroupCongr (by rw [eM]))
  have ψe : ∀ γ, (ψ γ).1 = automorphismRestrictScalars M γ := fun _ => rfl
  let h : ProPGrothendieck.Ge M →* G.D v := ((vertexGroupMap S w).comp ψ.toMonoidHom).codRestrict _ fun γ => hD.le ⟨_, (ψ γ).2, rfl⟩
  have he : ∀ γ, (h γ).1 = S.π w (ψ γ) := fun _ => rfl
  have hs : Function.Surjective h := fun d => by
    obtain ⟨s, m, e⟩ := hD.ge d.2
    exact ⟨ψ.symm ⟨s, m⟩, Subtype.ext e⟩
  let C : Set (ValuationSubring M) := (fun b => (S.P b).comap (algebraMap M S.X.Ω)) '' {b | S.vx b = w}
  have hC : ∀ V : S.X.ValuationRings, V.comap (algebraMap M S.X.Ω) ∈ C ↔ S.IsMarkedPlaceAtVertex w V := fun V => by
    constructor
    · rintro ⟨b, hb, e⟩
      obtain ⟨g, a⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ _ _ e
      rw [← (smul_valuationSubring_eq_iff₂ (s := automorphismRestrictScalars M g)).2 a]
      exact (H _ (automorphismRestrictScalars_mem_fx M g)).1 _ ⟨b, hb, 1, one_mem _, one_smul _ _⟩
    · rintro ⟨b, hb, s, m, rfl⟩
      refine ⟨b, hb, ValuationSubring.ext _ _ fun z => ?_⟩
      change (z : S.X.Ω) ∈ S.P b ↔ (z : S.X.Ω) ∈ s • S.P b
      conv_rhs => rw [← mem_Fx_iff_forall_apply_eq.1 m z (eM.le (subset_adjoin _ _ z.2))]
      exact apply_mem_smul_valuationSubring_iff.symm
  have hI : ∀ V : S.X.ValuationRings, IsPlaceTrivialOnConstants k V → ∀ s : ProPGrothendieck.Ge M, (∀ x ∈ V, V.valuation (s.1 x - x) < 1) ↔ (ψ s).1 • V = V := fun V a s => inertia_iff_smul_eq_of_fixes_constants (s := (ψ s).1) (pl_iff_pl_padic₃.1 a) ((mem_geometric_iff_fixes_constants M).1 s.2)
  have nm : ∀ V, (∀ b, S.vx b = w → ∀ s ∈ S.X.PointwiseFixingSubgroup (S.M w), s • S.P b ≠ V) ↔ ¬ S.IsMarkedPlaceAtVertex w V := fun V => by simp [NodalCurveWithGroup.IsMarkedPlaceAtVertex]
  have hk : h.ker = NuS M C {p} := by
    ext γ
    rw [MonoidHom.mem_ker, Subtype.ext_iff, he, NuS, Subgroup.mem_sInf]
    refine (S.ker w (ψ γ)).trans ⟨fun a U ⟨u1, u2, u3, u4⟩ => ?_, fun a N n1 ⟨T, f, n2⟩ ⟨j, n3⟩ n4 => a (N.comap ψ.toMonoidHom) ⟨n1.comap _, (isOpen_geometric_subgroup_iff M _).2 ⟨T, f, fun s m => n2 (mem_Fx_iff_forall_apply_eq.2 m)⟩, fun q q1 q2 => ?_, fun V v1 v2 s m => ?_⟩⟩
    · obtain ⟨T, f, l⟩ := (isOpen_geometric_subgroup_iff M U).1 u2
      have i : (U.comap ψ.symm.toMonoidHom).index = U.index := U.index_comap_of_surjective ψ.symm.surjective
      refine a (U.comap ψ.symm.toMonoidHom) (u1.comap _) ⟨T, f, fun s m => l _ (mem_Fx_iff_forall_apply_eq.1 m)⟩ ⟨_, i.trans (Nat.eq_prime_pow_of_unique_prime_dvd (fun z => ?_) (u3 _))⟩
        fun V v1 v2 s m => u4 V (pl_iff_pl_padic₃.2 v1) ((hC V).not.2 ((nm V).1 v2)) _ ((hI V (pl_iff_pl_padic₃.2 v1) _).2 m)
      exact Y.odd (u3 2 Nat.prime_two (z ▸ dvd_zero 2)).symm
    · rw [N.index_comap_of_surjective ψ.surjective, n3] at q2
      exact (Nat.prime_dvd_prime_iff_eq q1 Fact.out).1 (q1.dvd_of_dvd_pow q2)
    · exact n4 V (pl_iff_pl_padic₃.1 v1) ((nm V).2 ((hC V).not.1 v2)) _ ((hI V v1 s).1 m)
  have hc : Continuous h := Continuous.subtype_mk (continuous_of_continuousAt_one ((vertexGroupMap S w).comp ψ.toMonoidHom) fun U a => by
    rw [map_one] at a
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 a)
    obtain ⟨T, f, l⟩ := S.con w N.toOpenSubgroup
    exact Filter.mem_map.2 <| Filter.mem_of_superset (((isOpen_setOf_fixes_of_finite f).preimage continuous_subtype_val).mem_nhds fun _ _ => rfl) fun γ m =>
      interior_subset (s := U) (hN (l _ (mem_Fx_iff_forall_apply_eq.2 fun z o => o.elim (m z) (mem_Fx_iff_forall_apply_eq.1 (ψ γ).2 z))))) _
  have i0 : ∀ V : S.X.ValuationRings, IsPlaceTrivialOnConstants k V → ¬ S.IsMarkedPlaceAtVertex w V → h '' {s | ∀ x ∈ V, V.valuation (s.1 x - x) < 1} = {1} := fun V a b => by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨1, by simp, map_one _⟩, ?_⟩
    rintro _ ⟨s, m, rfl⟩
    exact hk.ge (Subgroup.mem_sInf.2 fun U u => u.2.2.2 V a ((hC V).not.2 b) s m)
  have i1 : ∀ b, S.vx b = w → ∀ r ∈ S.X.PointwiseFixingSubgroup (S.M w), IsPlaceTrivialOnConstants k (r • S.P b) ∧ h '' {s | ∀ x ∈ r • S.P b, (r • S.P b).valuation (s.1 x - x) < 1} =
      Subtype.val ⁻¹' Cyc (S.π w r * S.y b (.ofAdd 1) * (S.π w r)⁻¹) := fun b hb r m => by
    have a : IsPlaceTrivialOnConstants k (r • S.P b) := pl_iff_pl_padic₃.2 (Pl_smul_valuationSubring (S.marking₂ b).1.1 r)
    refine ⟨a, Set.ext fun d => ?_⟩
    subst hb
    refine Iff.trans ⟨?_, ?_⟩ (mark_inertia_iff_mem_cyclic S b ⟨r, m⟩ d.1)
    · rintro ⟨s, u, rfl⟩
      exact ⟨ψ s, (hI _ a s).1 u, rfl⟩
    · rintro ⟨s, u, e⟩
      exact ⟨ψ.symm s, (hI _ a _).2 u, Subtype.ext e⟩
  have fC : C.Finite := (Set.toFinite _).image _
  clear_value h ψ C
  refine ⟨k, fd, S.X.Ω, _, _, inferInstance, M, C, IsScalarTower.toAlgHom k (Qb p) S.X.Ω, h,
    ⟨⟨cv.1, cv.2.1, cv.2.2.1, cv.2.2.2.1, fC⟩, hc, hs, hk, ?_, Set.ext fun J => ⟨?_, ?_⟩⟩, ?_⟩
  · obtain ⟨x, y, a⟩ := marked_group_exists_commutator_ne_one (hG.1.1 v).2.1
    obtain ⟨x, rfl⟩ := hs x
    obtain ⟨y, rfl⟩ := hs y
    exact ⟨x, y, fun m => a (by simpa using hk.ge m)⟩
  · rintro (rfl | ⟨b, hb, d, hd, rfl⟩)
    · obtain ⟨V, a, b⟩ := exists_pl_not_mk S w
      exact ⟨V, pl_iff_pl_padic₃.2 a, (i0 V (pl_iff_pl_padic₃.2 a) b).symm⟩
    · obtain ⟨c, hc, e⟩ := hy.ge ⟨b, hb, rfl⟩
      obtain ⟨r, m, rfl⟩ := hD.ge hd
      exact ⟨_, (i1 c hc r m).1, e ▸ (i1 c hc r m).2.symm⟩
  · rintro ⟨V, a, rfl⟩
    by_cases b : S.IsMarkedPlaceAtVertex w V
    · obtain ⟨c, hc, r, m, rfl⟩ := b
      obtain ⟨b, hb, e⟩ := hy.le ⟨c, hc, rfl⟩
      exact .inr ⟨b, hb, _, hD.le ⟨r, m, rfl⟩, e ▸ (i1 c hc r m).2⟩
    · exact .inl (i0 V a b)
  · rintro s σ c a ⟨e, e1, e2, e3⟩
    obtain ⟨f, f1, f2, f3⟩ := (H _ (automorphismRestrictScalars_mem_fx M s)).2
    have b : ∀ u u' : ProPGrothendieck.Ge M, u'.1 = s * u.1 * s⁻¹ → (h u').1 = Z.κ f (h u) := fun u u' z =>
      (he u').trans ((congrArg (S.π w) ((ψe u').trans ((congrArg (automorphismRestrictScalars M) z).trans (by rw [map_mul, map_mul, map_inv, ψe])))).trans ((f3 _ (ψ u).2).trans (congrArg (Z.κ f) (he u).symm)))
    obtain ⟨q, hq⟩ := hA.2.2.2 (f * e⁻¹) (mul_mem f1 (inv_mem e1)) (by
      rw [map_mul, map_inv, mul_inv_eq_one, f2]
      exact AlgEquiv.ext fun y => S.X.c.injective ((c_res_eq_apply_c _ y).trans ((a y).symm.trans (congrArg S.X.c (congrFun e2 y)))))
    have z : ∀ d, Z.κ f d = q * Z.κ e d * q⁻¹ := fun d => by
      rw [← MulAut.conj_apply, ← hq, ← MulAut.mul_apply, ← map_mul, inv_mul_cancel_right]
    replace b : ∀ u u' : ProPGrothendieck.Ge M, u'.1 = s * u.1 * s⁻¹ → (h u').1 = q * (c (h u)).1 * q⁻¹ := fun u u' y =>
      (b u u' y).trans ((z _).trans (congrArg (fun x => q * x * q⁻¹) (e3 _).symm))
    refine ⟨⟨q, (rig v v q fun d hd => ?_).2⟩, fun u u' y => Subtype.ext (b u u' y)⟩
    · obtain ⟨u, y⟩ := hs ⟨d, hd⟩
      have m : s⁻¹ * u.1 * s ∈ ProPGrothendieck.Ge M := (mem_geometric_iff_fixes_constants M).2 fun x => by
        change s.symm (u.1 (automorphismRestrictScalars M s _)) = _
        rw [← c_res_eq_apply_c, (mem_geometric_iff_fixes_constants M).1 u.2, c_res_eq_apply_c]
        exact s.symm_apply_apply _
      have : d = _ := (congrArg Subtype.val y).symm.trans (b ⟨_, m⟩ u (show u.1 = s * (s⁻¹ * u.1 * s) * s⁻¹ by group))
      generalize c _ = x at this
      rw [this]
      simp [mul_assoc]
theorem nodalFibre_VC0 : GraphVertexFieldExists := vertex_curve_of_first_vertex_statement exists_vertex_field_of_definition
theorem nodalFibre_VC : V0 → GraphVertexFieldExists := fun _ => nodalFibre_VC0
end ProPGrothendieck.NodalFibres
