import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.OpenMaps.ProPKernelStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.OrbitOfCusps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceAndFreeGroups.FreeProPGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Main.CompleteCurve

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers.K
open Filter AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurveSurfaceGroup ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves IntermediateField
open scoped Topology Pointwise
theorem exists_noncommutative_pGroup_quotient {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {g n : ℕ} {a b : Fin g → E} {x : Fin n → E}
    (h : ProfiniteSurfaceGroupLocal.PreAll a b x) (l : 3 ≤ 2 * g + n) (q : ℕ) [Fact q.Prime] :
    ∃ (P : Type) (_ : Group P) (_ : Finite P) (t : E →* P), IsPGroup q P ∧ IsLocallyConstant t ∧ ∃ u v, t u * t v ≠ t v * t u := by
  obtain ⟨P, _, _, c, y, z, o⟩ := HigherDimensionalSources.exists_noncommutative_pGroup q
  rcases Nat.eq_zero_or_pos n with rfl | k
  · obtain ⟨t, ⟨t1, t2, -⟩, -⟩ := h.2 P (fun i => if (i : ℕ) = 0 then y else z) 1 1 (by simp [CuspedSurfaceGroupWeights.rel])
    exact ⟨P, inferInstance, inferInstance, t, c, t1, a ⟨0, by omega⟩, a ⟨1, by omega⟩, by simpa [t2] using o⟩
  · obtain ⟨e, he⟩ := ProfiniteSurfaceGroupLocal.profiniteSurfaceGroupLocal_Fr E _ _ a b x k h
    obtain ⟨t, ⟨t1, t2⟩, -⟩ := he P (fun i => if (i : ℕ) = 0 then y else z)
    exact ⟨P, inferInstance, inferInstance, t, c, t1, e ⟨0, by omega⟩, e ⟨1, by omega⟩, by simpa [t2] using o⟩
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
theorem Hy_of_commutator_not_mem (A : CurveWithCusps X) {H : Subgroup X.Au} (o : A.IsCoveringGroup H) (r : (H.subgroupOf A.J).Normal) {a b : X.Au} (a1 : a ∈ A.J) (b1 : b ∈ A.J) (n : a * b * a⁻¹ * b⁻¹ ∉ H) : A.IsHyperbolic₂ := by
  classical
  obtain ⟨M, g, gn, j⟩ := exists_intermediateField_genus_group_eq_fixing A
  have := isAlgebraic_of_gn gn
  obtain ⟨S, hS⟩ := exists_isCuspSet j
  obtain ⟨_, _, _, rfl⟩ := gn
  have := isGalois_of_isAlgebraic_ambient (L := M)
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap (Qb p) M).injective
  have : IsAlgClosure M X.Ω := ⟨inferInstance, inferInstance⟩
  obtain ⟨E, _, _, _, _, _, _, ρ, hc, hs, hk⟩ := CurveFundamentalGroupGenerators.fundamentalGroupExists_holds (Qb p) M X.Ω S
  let e := IsAlgClosure.equiv M (AlgebraicClosure M) X.Ω
  obtain ⟨α, β, x, -, hE, -⟩ := CurveGroupType.curveGroup_typeTheorem_holds (Qb p) M E _ _ S (ρ.comp (AlgEquiv.autCongr e).toMonoidHom) (CurveFundamentalGroupGenerators.padicAlgClCardContinuum_holds p).le (lists_equivFin_places S)
    ⟨hc.comp (continuous_autCongr₂ e), hs.comp (AlgEquiv.autCongr e).surjective, fun γ => (hk _).trans ⟨fun h => by
      have h2 := inAll_autCongr e.symm h
      rw [← AlgEquiv.autCongr_symm] at h2
      exact (AlgEquiv.autCongr e).symm_apply_apply γ ▸ h2, inAll_autCongr e⟩⟩
  have rg := (fixingAutInclusion_range M).trans j.symm
  have mJ γ : fixingAutInclusion M γ ∈ A.J := rg.le ⟨γ, rfl⟩
  have l : 3 ≤ 2 * FunctionFieldAdelesRiemannRoch.gen (Qb p) M + S.card := by_contra fun l => by
    obtain ⟨a, rfl⟩ := rg.ge a1
    obtain ⟨b, rfl⟩ := rg.ge b1
    obtain ⟨u, v⟩ := isOpen_comap_fixingAutInclusion j hS o
    replace v := Subgroup.comap_map_eq_self (f := ρ) (H := H.comap (fixingAutInclusion M)) fun γ h => v γ ((hk γ).1 h)
    replace u : IsOpen ((H.comap (fixingAutInclusion M)).map ρ : Set E) := (hc.isClosedMap.isQuotientMap hc hs).isOpen_preimage.1 (by rw [← Subgroup.coe_comap, v]; exact u)
    have : (H.comap (fixingAutInclusion M)).Normal := ⟨fun s m γ => by simpa using (show _ ∈ H from r.conj_mem ⟨_, mJ s⟩ m ⟨_, mJ γ⟩)⟩
    have := this.map ρ hs
    have := Subgroup.quotient_finite_of_isOpen _ u
    have := QuotientGroup.discreteTopology u
    suffices a * b * a⁻¹ * b⁻¹ ∈ H.comap (fixingAutInclusion M) from n (by simpa using this)
    refine v.le (Subgroup.mem_comap.2 ((QuotientGroup.eq_one_iff _).1 ?_))
    simp only [map_mul, map_inv, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_iff_eq_mul, one_mul]
    exact ev_ab hE (by omega) (QuotientGroup.mk' _) ((IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk) (ρ a) (ρ b)
  intro q hq
  have := Fact.mk hq
  obtain ⟨P, _, _, t, c, t1, u, v, w⟩ := exists_noncommutative_pGroup_quotient hE l q
  obtain ⟨u, rfl⟩ := hs u
  obtain ⟨v, rfl⟩ := hs v
  have m := fun s => Subgroup.mem_map_iff_mem (K := t.ker.comap ρ) (x := s) (fixingAutInclusion_injective M)
  refine ⟨(t.ker.comap ρ).map (fixingAutInclusion M), op_map_fixingAutInclusion_of_isOpen j hS (N := t.ker.comap ρ) ((t1.isOpen_fiber 1).preimage hc) fun b O δ n i => ?_, ⟨fun s k γ => ?_⟩, ?_, _, mJ u, _, mJ v, fun k => w ?_⟩
  · rw [Subgroup.mem_comap, (hk δ).2 fun N _ _ h => h b O δ n i]
    exact one_mem _
  · obtain ⟨s', k1, k2⟩ := k
    obtain ⟨γ', k3⟩ := rg.ge γ.2
    exact ⟨γ' * s' * γ'⁻¹, (inferInstance : (t.ker.comap ρ).Normal).conj_mem s' k1 γ', by rw [map_mul, map_mul, map_inv, k2, k3]; rfl⟩
  · rw [← rg, MonoidHom.range_eq_map, Subgroup.relIndex_map_map_of_injective _ _ (fixingAutInclusion_injective M), Subgroup.relIndex_top_right, Subgroup.index_comap_of_surjective _ hs, Subgroup.index_ker]
    exact (c.to_subgroup t.range).exists_card_eq
  · have : t (ρ (u * v * u⁻¹ * v⁻¹)) = 1 := (m _).1 (by simpa using k)
    simpa [mul_inv_eq_iff_eq_mul] using this
variable {Q : Type} [Group Q] [TopologicalSpace Q]
theorem exists_curve_ker_eq_proPKernel (a : HyperbolicCurves.Cu X Q) (h : a.IsProPGroupOfCurve₂) (na : ∃ x y : Q, x * y ≠ y * x) : ∃ D : CurveWithCusps X, D.J = a.J ∧ D.IsHyperbolic₂ ∧ ∀ s ∈ D.J, a.π s = 1 ↔ s ∈ ProPQuotientKernel₂ D := by
  obtain ⟨M, C, k, ⟨⟨fg, td, -, al, fC⟩, -, ks, kk⟩, j, id⟩ := h
  obtain ⟨S, rfl⟩ := fg
  have jS : a.J = X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃) := j.trans (le_antisymm (Fx_le_Fx_of_subset (Set.union_subset (subset_adjoin _ _) (by
    rintro _ ⟨c, rfl⟩
    exact IntermediateField.algebraMap_mem _ c))) fun s a => mem_Fx_iff_forall_apply_eq.2 (ringEquiv_fixes_adjoin_of_fixes_generators s.toRingEquiv _ (fun c => mem_Fx_iff_forall_apply_eq.1 a _ (.inr ⟨c, rfl⟩)) fun x o => mem_Fx_iff_forall_apply_eq.1 a x (.inl o)))
  have jr := (range_adjoin_eq_Fx_union_Cs (K := Qb p) (S : Set X.Ω)).trans jS.symm
  have tr : ∃ t ∈ (S : Set X.Ω), Transcendental (Qb p) t := by_contra fun o => by
    have := isAlgebraic_adjoin (K := Qb p) (S := (S : Set X.Ω)) fun x m => (not_not.1 fun t => o ⟨x, m, t⟩).isIntegral
    exact zero_ne_one ((trdeg_eq_zero (R := Qb p) (A := adjoin (Qb p) (S : Set X.Ω))).symm.trans td)
  generalize adjoin (Qb p) (S : Set X.Ω) = M at *
  let D : CurveWithCusps X := ⟨a.J, {V | IsPlaceTrivialOnConstants ℚ_[p] V ∧ V.comap (algebraMap M X.Ω) ∈ C}, ⟨S, S.finite_toSet, jS, tr⟩,
    fun V v => ⟨v.1, fun s m => ⟨Pl_smul_valuationSubring v.1 s, ((comap_eq_comap_iff_exists_smul_eq V _).2 ⟨s, j.le m, rfl⟩).symm ▸ v.2⟩⟩,
    _, fC.image (Function.invFun (·.comap (algebraMap M X.Ω))), fun V v => by
      obtain ⟨s, m, e⟩ := (comap_eq_comap_iff_exists_smul_eq V _).1 (Function.invFun_eq (f := (·.comap (algebraMap M X.Ω))) ⟨V, rfl⟩)
      exact ⟨s, j.ge m, _, v.2, e.symm⟩⟩
  have m := fun (U : Subgroup (Ge M)) s => Subgroup.mem_map_iff_mem (K := U) (x := s) (restrictScalarsToAutOnGe_injective M)
  have up : ∀ U : Subgroup (Ge M), U.Normal → IsOpen (U : Set (Ge M)) → (∃ e, U.index = p ^ e) →
      (∀ V, IsPlaceTrivialOnConstants (Qb p) V → V.comap (algebraMap M X.Ω) ∉ C → ∀ s : Ge M, (∀ x ∈ V, V.valuation (s.1 x - x) < 1) → s ∈ U) →
      D.IsCoveringGroup (U.map (restrictScalarsToAutOnGe M)) ∧ ((U.map (restrictScalarsToAutOnGe M)).subgroupOf D.J).Normal ∧ ∃ e, (U.map (restrictScalarsToAutOnGe M)).relIndex D.J = p ^ e := fun U u1 u2 u3 u4 => by
    refine ⟨⟨(U.map_le_range _).trans jr.le, ?_, fun V v c s k e => ?_⟩, ⟨fun s k g => ?_⟩, ?_⟩
    · obtain ⟨W, w, k⟩ := (mem_nhds_subtype _ _ _).1 (u2.mem_nhds U.one_mem)
      obtain ⟨T, k'⟩ := (mem_nhds_one_galois_iff_exists_finset _).1 w
      refine (Gm_and (go_geo D).2 (Q := (· ∈ X.PointwiseFixingSubgroup T)) ⟨T, T.finite_toSet, fun s m => Fx_le_Fx_of_subset Set.subset_union_left m⟩).imp fun R a => ⟨a.1, fun s o => ?_⟩
      obtain ⟨s, rfl⟩ := jr.ge (a.2 s o).1
      exact (m U s).2 (k (k' _ (mem_Fx_iff_forall_apply_eq.1 (a.2 _ o).2)))
    · obtain ⟨s, rfl⟩ := jr.ge k
      exact (m U s).2 (u4 V (Pl_iff_Pl_padic.2 v) (fun o => c ⟨v, o⟩) s ((inertia_iff_restrictScalarsToAutOnGe_smul_eq v s).2 e))
    · obtain ⟨u, a, b⟩ := k
      obtain ⟨v, c⟩ := jr.ge g.2
      exact ⟨_, u1.conj_mem u a v, by rw [map_mul, map_mul, map_inv, b, c]; rfl⟩
    · rw [show D.J = (restrictScalarsToAutOnGe M).range from jr.symm, MonoidHom.range_eq_map, Subgroup.relIndex_map_map_of_injective _ _ (restrictScalarsToAutOnGe_injective M), Subgroup.relIndex_top_right]
      exact u3
  refine ⟨D, rfl, ?_, fun s ms => ?_⟩
  · obtain ⟨x, y, n⟩ := na
    obtain ⟨x, rfl⟩ := ks x
    obtain ⟨y, rfl⟩ := ks y
    have c : x * y * x⁻¹ * y⁻¹ ∉ MaxProPUnramifiedKernel M C p := fun o => n (by simpa [mul_inv_eq_iff_eq_mul] using (show k (x * y * x⁻¹ * y⁻¹) = 1 from kk.ge o))
    obtain ⟨U, ⟨u1, u2, u3, u4⟩, c⟩ : ∃ U ∈ _, _ ∉ U := by_contra fun o => c (Subgroup.mem_sInf.2 fun U m => by_contra fun k => o ⟨U, m, k⟩)
    obtain ⟨o, r, -⟩ := up U u1 u2 u3 u4
    exact Hy_of_commutator_not_mem D o r (jr.le ⟨x, rfl⟩) (jr.le ⟨y, rfl⟩) fun k => c ((m U _).1 (by simpa using k))
  obtain ⟨u, e, ku⟩ := id s ms
  obtain rfl : restrictScalarsToAutOnGe M u = s := AlgEquiv.ext fun x => (e x).symm
  rw [← ku, ← MonoidHom.mem_ker, kk]
  refine ⟨fun hu => Subgroup.mem_sInf.2 fun H ⟨o, r, e, i⟩ => Subgroup.mem_sInf.1 hu (H.comap (restrictScalarsToAutOnGe M))
    ⟨⟨fun u m g => by simpa using (show _ ∈ H from r.conj_mem ⟨_, jr.le ⟨u, rfl⟩⟩ m ⟨_, jr.le ⟨g, rfl⟩⟩)⟩, isOpen_comap_restrictScalarsToAutOnGe o.2.1, ⟨e, by rw [Subgroup.index_comap, jr]; exact i⟩,
      fun V v c u k => o.2.2 V (Pl_iff_Pl_padic.1 v) (fun o => c o.2) _ (jr.le ⟨u, rfl⟩) ((inertia_iff_restrictScalarsToAutOnGe_smul_eq (Pl_iff_Pl_padic.1 v) u).1 k)⟩,
    fun hs => Subgroup.mem_sInf.2 fun U ⟨u1, u2, u3, u4⟩ => (m U u).1 (Subgroup.mem_sInf.1 hs _ (up U u1 u2 u3 u4))⟩
theorem proPKernelCurveExists_holds : ProPKernelCurveExists := fun p _ Q _ _ _ _ _ _ hp ty hQ _ a h => exists_curve_ker_eq_proPKernel a h (SurfaceGroupCocycleLayers.auxiliary_group_statement_of p Q hp ty hQ).2.1
theorem exists_proP_target_map (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) : ∃ (Y : ClosedProPSurfaceGroup p) (X : ClosedCurveField p) (a : HyperbolicCurves.Cu X Y.Q), SurfaceGroupCocycleLayers.IsSurfaceOrFreeGroup p Y.Q ∧ (∀ U : OpenSubgroup Y.Q, ∃ e, U.toSubgroup.index = p ^ e) ∧ a.IsProPGroupOfCurve₂ :=
  let ⟨Y, S, _, k⟩ := exists_smoothStructure_of_two_le_genus hp 2 le_rfl
  ⟨Y, S.X, _, .inl ⟨_, _, _, Y.sf⟩, Y.pro, IR.tg_of_smooth_structure S k⟩
end ProPGrothendieck.CurvesOverTowers.K
