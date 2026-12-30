import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SenTheory.Lemmas.Part10

noncomputable section
namespace ProPGrothendieck.SO.G
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology Matrix
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac UnramifiedBaseExtension)
open scoped Pointwise
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
theorem senTheory_goal_of_rimInertiaCoversOpen (u1 : U1) (u2 : U2) (on : RimInertiaCoversOpen) : F.ExistsInertiaFamily := by
  intro p _ Y Z W0 d1
  have hp := Y.odd
  obtain ⟨W, t, tS, tr⟩ := exists_transcendental_of_dimension_one W0 d1
  obtain ⟨B, fB, hB⟩ := SurfaceActionWeightCriterion.base_coordinate_statement_holds p Y Z W t (IntermediateField.subset_adjoin _ _ tS) tr
  obtain ⟨z, hz⟩ := fB.infinite_compl.nonempty
  obtain ⟨V, v⟩ := PP_singleton_nonempty tr z
  replace v : V ∈ W.X.PP t Bᶜ := PP_mono (Set.singleton_subset_iff.2 hz) v
  obtain ⟨H, s, o, cs, hs⟩ := s_sec W tS tr (hB V v).1 v.2.1 (hB V v).2
  obtain ⟨Θ, a, b⟩ := SurfaceGroupOuterActions.se_holds₂ p H hp o
  obtain ⟨U0, h0⟩ := ProPGrothendieck.VirtuallySolubleAction.exists_open_trivial_on_frattini_mod_inner Z
  have : Z.j.range.Normal := W.rng.2.1 ▸ inferInstance
  have : U0.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let N := Z.j.range ⊔ U0.toSubgroup.normalCore
  have oN : IsOpen (N : Set Z.E) := Subgroup.isOpen_mono le_sup_right (Subgroup.isOpen_of_isClosed_of_finiteIndex _ (U0.toSubgroup.normalCore_isClosed U0.isClosed))
  have ft : ∀ e, W.π e t = t := fun e => mem_Fx_iff_forall_apply_eq.1 (W.rng.1.le ⟨e, rfl⟩) t tS
  have ge : ∀ {e}, Z.pr e = 1 ↔ W.π e ∈ W.X.PointwiseFixingSubgroup W.X.ConstantField₃ := by intro e; rw [projection_eq_restriction_comp W, res_eq_one_iff_fixes_Cs]
  let 𝓦 : Set (Subgroup Z.E) := {I | ∃ w, ∃ h : LiesOverDiscRim W.X t w, I = (rimInertiaSubgroup h).comap W.π ⊓ N}
  have dn : ∀ {n} {ρ : Z.E →* Matrix (Fin n) (Fin n) ℚ_[p]}, F.IsVirtuallyOuterModule ρ → ∃ (U : OpenSubgroup Z.E) (T : _) (σ : _), t ∈ T ∧ W.X.IsFixingGroupRep T σ ∧ W.X.IsUnramifiedAtPlaces T σ t (W.X.PP t Bᶜ) ∧ (∀ e ∈ U, cx W.X σ (W.π e) = bc (ρ e)) ∧
      (∀ g, Z.pr g = 1 → W.X.IsSenOperatorAt σ (W.π g • V) (bc (ρ g) * Θ _ (ρ.comp s) * bc (ρ g⁻¹))) ∧ (F.HoldsNearIdentityInKernel 𝓦 (ρ · = 1) → Z0 W.X t B σ) := fun {n ρ} h => by
    obtain ⟨U, T, σ, n1, k, sT, hT, r, d⟩ := s_dn W h
    have d' : ∀ e ∈ U, cx W.X σ (W.π e) = bc (ρ e) := fun e m => by rw [← d e m]; rfl
    have inj : Function.Injective fun A : Matrix (Fin n) (Fin n) ℤ_[p] => A.map ((↑) : _ → ℚ_[p]) := Matrix.map_injective Subtype.val_injective
    have u : W.X.IsUnramifiedAtPlaces T σ t (W.X.PP t Bᶜ) := fun V m x a c => by
      obtain ⟨e, rfl, f⟩ := W.unr V (hB V m).1 x (mem_Fx_iff_forall_apply_eq.2 fun y o => o.elim (mem_Fx_iff_forall_apply_eq.1 ((hB V m).2 x a c) y) fun o => mem_Fx_iff_forall_apply_eq.1 a y (.inr o)) c
      exact ⟨hT.le ⟨e, k f, rfl⟩, inj ((d e (k f)).trans ((h.2.1 f).trans (Matrix.map_one _ rfl rfl).symm))⟩
    obtain ⟨Ξ, x, -⟩ := (wi_holds₂ p W.X hp n T σ t B r tr fB u V v).1
    obtain rfl := ((b _ (ρ.comp s) (h.1.comp cs)).1 Ξ).1 (by
      obtain ⟨P, S, fS, x⟩ := x
      refine ⟨P, ?_⟩
      filter_upwards [cs.tendsto' 1 1 (map_one _) ((eventually_mem_fixingSubgroup_of_finite W fS).and (U.isOpen.mem_nhds (one_mem U)))] with y m l l1 l2
      have e : W.X.res (W.π (s y)) = y := (projection_eq_restriction_comp W _).symm.trans (hs y).1
      have := x _ m.1 (hs y).2 l l1 (by rw [l2, ClosedCurveField.χ, MonoidHom.comp_apply, e]; rfl)
      rw [e] at this
      exact (congrArg (· * _) (d' _ m.2)).symm.trans this)
    refine ⟨U, T, σ, sT tS, r, u, d', fun g => senOperator_conj_of_geometric n1 hT r.1 d' x, fun q => u1 p W.X hp t B T n σ tr fB (sT tS) r u fun w hw => ?_⟩
    refine ((s_fin (ρ := ρ) ((rimInertiaSubgroup hw).comap W.π ⊓ Z.pr.ker) ((s_cl W hw).inter (isClosed_singleton.preimage Z.con.2.2)) ?_).preimage inj.injOn).subset ?_
    · filter_upwards [q _ ⟨w, hw, rfl⟩, oN.mem_nhds (one_mem N)] with e x y m using x ⟨m.1, y⟩ m.2
    · rintro _ ⟨x, ⟨x1, x2⟩, rfl⟩
      obtain ⟨e, m, rfl⟩ := hT.ge (Fx_le_Fx_of_subset Set.subset_union_left x2)
      exact ⟨e, ⟨x1, ge.2 (Fx_le_Fx_of_subset Set.subset_union_right x2)⟩, (d e m).symm⟩
  have x : ∀ y, F.ch (s y) = SurfaceGroupOuterActions.cH y := fun y => by rw [F.ch, (hs y).1]; rfl
  have bi : ∀ {n}, Function.Injective (bc : Matrix (Fin n) (Fin n) ℚ_[p] → _) := @fun _ => Matrix.map_injective (RingHom.injective _)
  have ev := fun S f => ((ev_holds₂ p W.X hp).1 V v.1).2.2.2 S f
  have nb : ∀ U : OpenSubgroup (padicAbsGaloisGroup p), ∀ᶠ e in 𝓝 1, Z.pr e ∈ U := fun U => Z.con.2.2.tendsto' 1 1 (map_one _) (U.isOpen.mem_nhds (one_mem U))
  refine ⟨𝓦, fun ι _ _ ρ => Θ ι (ρ.comp s), (s_ex hp tr).elim fun w h => ⟨_, w, h, rfl⟩, ⟨fun ρ e => a.1 _ fun t => by rw [← x, ← e]; rfl, fun ι κ _ _ _ _ ρ ρ' u v => ⟨fun A e => (a.2 ι κ _ _ (u.comp cs) (v.comp cs)).1 A
    (cs.tendsto' 1 1 (map_one _) e), fun r e => (a.2 ι κ _ _ (u.comp cs) (v.comp cs)).2 _ fun t => e _⟩⟩, ?_, fun n ρ h => ?_⟩
  · rintro _ ⟨w, h, rfl⟩
    refine ⟨(s_cl W h).inter (N.isClosed_of_isOpen oN), le_inf (W.rng.2.1.ge.trans (Subgroup.ker_le_comap _ _)) le_sup_left, fun e => ⟨_, rim_comp_of_fixed h (ft e⁻¹), Subgroup.ext fun y => ?_⟩, fun e m => ⟨?_, ?_⟩, ?_⟩
    · rw [Subgroup.mem_map_equiv]
      refine and_congr ((W.π e⁻¹).surjective.forall.trans (forall_congr' fun c => ?_)) (Subgroup.Normal.mem_comm_iff (inferInstance : N.Normal) |>.trans (by simp))
      refine imp_congr_right fun _ => (congrArg (w · < 1) ?_).to_iff
      show W.π (e⁻¹ * y * e) _ - _ = W.π e⁻¹ _
      rw [map_sub, ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, ← map_mul, ← map_mul, mul_inv_cancel_right]
    · obtain ⟨_, ⟨q, rfl⟩, u, k, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 m.2
      exact h0 q u (U0.toSubgroup.normalCore_le k)
    · exact mem_padicInertiaSubgroup_of_norm_sub_lt_one fun c l => by simpa only [← c_res_eq_apply_c, ← map_sub, h.2.1, ← projection_eq_restriction_comp] using m.1 (W.X.c c) ((h.2.1 c).trans_le l)
    · obtain ⟨T, fT, hT⟩ := s_sub W (oN.mem_nhds (one_mem N))
      obtain ⟨C, fC, k⟩ := on p W.X hp t w T h fT
      filter_upwards [continuous_subtype_val.tendsto' (1 : padicInertiaSubgroup p) 1 rfl ((eventually_all_finite fC).2 fun c _ => FinitelyGeneratedFields.eventually_nhds_one_algEquiv_apply_eq c)] with σ m
      obtain ⟨y, ⟨y1, y2⟩, y3⟩ := k σ m (s_in σ.2)
      obtain ⟨e, m, rfl⟩ := hT y y2
      exact ⟨e, ⟨y1, m⟩, (projection_eq_restriction_comp W e).trans y3⟩
  obtain ⟨U, T, σ, tT, r, u, d, sn, z0⟩ := dn h
  have s1 : W.X.IsSenOperatorAt σ V (Θ _ (ρ.comp s)) := by simpa [bc] using sn 1 (map_one _)
  have nU := U.isOpen.mem_nhds (one_mem U)
  have pa := senTheory_first_statement_holds p W.X hp t B T n σ tr fB tT r u
  have u2 := u2 p W.X hp t B T n σ tr fB tT r u
  refine ⟨fun q => ?_, fun M ts g y g1 y0 => ?_, fun l => ?_⟩
  · rintro _ ⟨w, h, rfl⟩
    obtain ⟨R, fR, k⟩ := u2 (z0 q) w h V v
    constructor
    · obtain ⟨P, S, fS, x⟩ := s1
      obtain ⟨C, c⟩ := ev _ (fR.union fS)
      refine ⟨P, ?_⟩
      filter_upwards [nb C, eventually_mem_fixingSubgroup_of_finite W fR, nU] with e e1 e2 e3 m l l1 l2
      obtain ⟨y, y1, y2, y3⟩ := c _ e1
      have := x y (Fx_le_Fx_of_subset Set.subset_union_right y1) y2 l l1 (by rw [l2, ClosedCurveField.χ, MonoidHom.comp_apply, y3])
      rw [y3, ← k _ ⟨m.1, e2⟩ y (Fx_le_Fx_of_subset Set.subset_union_left y1) y2 (y3.trans (projection_eq_restriction_comp W e))] at this
      exact (congrArg (· * _) (d _ e3)).symm.trans this
    · rintro _ ⟨w', h', rfl⟩
      obtain ⟨R', fR', k'⟩ := u2 (z0 q) w' h' V v
      obtain ⟨C, c⟩ := ev _ (fR.union fR')
      filter_upwards [continuous_fst.tendsto' (1 : Z.E × Z.E) 1 rfl ((nb C).and ((eventually_mem_fixingSubgroup_of_finite W fR).and nU)), continuous_snd.tendsto' (1 : Z.E × Z.E) 1 rfl ((eventually_mem_fixingSubgroup_of_finite W fR').and nU)] with e e1 e2 m m' f
      obtain ⟨y, y1, y2, y3⟩ := c _ e1.1
      refine bi ((d _ e1.2.2).symm.trans (Eq.trans ?_ (d _ e2.2)))
      rw [cx, cx, k _ ⟨m.1, e1.2.1⟩ y (Fx_le_Fx_of_subset Set.subset_union_left y1) y2 (y3.trans (projection_eq_restriction_comp W _)), k' _ ⟨m'.1, e2.1⟩ y (Fx_le_Fx_of_subset Set.subset_union_right y1) y2 (y3.trans (f.trans (projection_eq_restriction_comp W _)))]
  · obtain ⟨M', c⟩ := M.exists_isCompl
    obtain ⟨E, E1, E2⟩ : ∃ E : Matrix (Fin n) (Fin n) ℚ_[p], (∀ v, E *ᵥ v ∈ M) ∧ ∀ v ∈ M, E *ᵥ v = v := ⟨LinearMap.toMatrix' (M.subtype ∘ₗ M.linearProjOfIsCompl M' c),
      fun v => by rw [LinearMap.toMatrix'_mulVec]; exact Subtype.prop _, fun v m => by rw [LinearMap.toMatrix'_mulVec]; exact congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left c ⟨v, m⟩)⟩
    have e1 : ∀ e, E * (ρ e * E) = ρ e * E := fun e => Matrix.ext_of_mulVec_single fun i => by rw [← mulVec_mulVec, ← mulVec_mulVec, E2 _ (ts.1 e _ (E1 _))]
    have e2 : E * E = E := by simpa using e1 1
    have e3 : ∀ A, E * (E * A) = E * A := fun A : Matrix (Fin n) (Fin n) ℚ_[p] => by rw [← mul_assoc, e2]
    have e4 : ∀ e A, E * (ρ e * (E * A)) = ρ e * (E * A) := fun e (A : Matrix (Fin n) (Fin n) ℚ_[p]) => by rw [← mul_assoc (ρ e), ← mul_assoc E, e1]
    have key : ∀ (f : Matrix (Fin n) (Fin n) ℚ_[p] → _) (f1 : f 1 = 1) (f2 : ∀ e e', f (ρ e * ρ e') = f (ρ e) * f (ρ e')), Continuous f → F.HoldsNearIdentityInKernel 𝓦 (fun e => f (ρ e) = 1) → ∀ V ∈ W.X.PP t Bᶜ, ∀ P,
        ((∀ e, P * f (ρ e) = ρ e * P) → th W.X t (cx W.X σ) V * bc P = 0) ∧ ((∀ e, P * ρ e = f (ρ e) * P) → bc P * th W.X t (cx W.X σ) V = 0) := fun f f1 f2 cf q V v P => by
      obtain ⟨U', T', σ', -, r', u', d', -, z⟩ := dn (ρ := ⟨⟨fun e => f (ρ e), by rw [map_one, f1]⟩, fun e e' => (congrArg f (map_mul ρ e e')).trans (f2 e e')⟩) ⟨cf.comp h.1, fun e m => show f _ = 1 by rw [h.2.1 m, f1],
        h.2.2.mono fun e m => show f _ = 1 by rw [m, f1]⟩
      obtain ⟨R, fR, k⟩ := s_sub W (inter_mem nU (U'.isOpen.mem_nhds (one_mem U')))
      refine ⟨fun i => ((fieldNaturality_holds p W.X hp t B _ n _ (g_rc tr fB r' u') V v).1 _ n _ _ (g_rc tr fB r u) ⟨R, fR, fun x m => ?_⟩).symm.trans (by rw [z q V v, mul_zero]),
        fun i => ((fieldNaturality_holds p W.X hp t B _ n _ (g_rc tr fB r u) V v).1 _ n _ _ (g_rc tr fB r' u') ⟨R, fR, fun x m => ?_⟩).trans (by rw [z q V v, zero_mul])⟩ <;>
        obtain ⟨e, m', rfl⟩ := k x (Fx_le_Fx_of_subset Set.subset_union_left m) <;> beta_reduce <;> rw [d e m'.1, d' e m'.2, ← Matrix.map_mul, ← Matrix.map_mul] <;> exact congrArg bc (i e)
    have k1 := fun V v => (key (fun A => A * E + (1 - E)) (by simp) (fun e e' => by simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, e1, e2, mul_one, one_mul]; abel) (by fun_prop)
      (fun I m => (ts.2 I m).mono fun e k a b => by
        beta_reduce
        rw [show ρ e * E = E from Matrix.ext_of_mulVec_single fun i => by rw [← mulVec_mulVec, (k a b _).2 (E1 _)], add_sub_cancel]) V v E).1 fun e => by simp [mul_add, mul_sub, e1, e2]
    have k2 := fun V v => (key (fun A => (1 - E) * A + E) (by simp) (fun e e' => by simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, e1, e2, e3, e4, mul_one, one_mul]; abel) (by fun_prop)
      (fun I m => (ts.2 I m).mono fun e k a b => by
        beta_reduce
        have : E * (ρ e - 1) = ρ e - 1 := Matrix.ext_of_mulVec_single fun i => by rw [← mulVec_mulVec, sub_mulVec, one_mulVec, E2 _ (k a b _).1]
        rw [mul_sub, mul_one] at this
        rw [sub_mul, one_mul, sub_add, this, sub_sub_cancel]) V v (1 - E)).2 fun e => by simp only [add_mul, mul_sub, sub_mul, mul_assoc, e1, e2, mul_one, one_mul]; abel
    have b1 : bc (1 - E) = 1 - bc E := (map_sub (algebraMap ℚ_[p] ℂ_[p]).mapMatrix 1 E).trans (by rw [map_one]; rfl)
    have k3 : ∀ V ∈ W.X.PP t Bᶜ, ∀ x, bc (1 - E) *ᵥ x = 0 → th W.X t (cx W.X σ) V *ᵥ x = 0 := fun V v x k => by
      rw [b1, sub_mulVec, one_mulVec, sub_eq_zero] at k
      rw [k, mulVec_mulVec, k1 V v, zero_mulVec]
    have k4 : ∀ V ∈ W.X.PP t Bᶜ, bc (1 - E) *ᵥ th W.X t (cx W.X σ) V *ᵥ y = 0 := fun V v => by rw [mulVec_mulVec, k2 V v, zero_mulVec]
    have y0 : Θ _ (ρ.comp s) *ᵥ y = 0 := y0
    have k5 : ∀ V' ∈ W.X.PP t Bᶜ, ∀ T, W.X.IsSenOperatorAt σ V' T → bc (1 - E) *ᵥ T *ᵥ y = 0 := fun V' v' T k => by
      simpa only [zero_smul, zero_add, y0, mulVec_zero] using sen_quadratic_mulVec_eq_of_points hp tr fB tT r u 0 (bc (1 - E)) y (fun V v T β _ _ e => by
        rw [e, zero_smul, zero_smul, add_mulVec, smul_mulVec, mulVec_add, mulVec_smul, k4 V v, smul_zero, add_zero]) v' v k s1
    have g2 : Z.pr g⁻¹ = 1 := by rw [map_inv, g1, inv_one]
    have := sen_quadratic_mulVec_eq_of_points hp tr fB tT r u 1 (-1) y (fun V v T β _ k e => by
      have := congrArg (· *ᵥ y) (pa V v T k)
      simp only [add_mulVec, ← mulVec_mulVec, k3 V v _ (k5 V v T k), zero_add] at this
      simp only [e, one_smul, add_mulVec, smul_mulVec, mulVec_add, mulVec_smul, neg_mulVec, one_mulVec, this, k3 V v _ (k5 V v T k), k3 V v _ (k4 V v), smul_zero, add_zero, smul_neg]
      abel) (smul_mem_PP_of_mem_Fx_insert_Cs (mem_Fx_iff_forall_apply_eq.2 fun x m => m.elim (· ▸ ft _) (mem_Fx_iff_forall_apply_eq.1 (ge.1 g2) x)) v) v (sn _ g2) s1
    have i : ∀ x, bc (ρ g) *ᵥ bc (ρ g⁻¹) *ᵥ x = x := fun x => by rw [mulVec_mulVec, ← Matrix.map_mul, ← map_mul]; simp
    have := congrArg (bc (ρ g) *ᵥ ·) this
    simpa only [← mulVec_mulVec, inv_inv, one_smul, y0, mulVec_zero, add_zero, mulVec_add, neg_mulVec, one_mulVec, mulVec_neg, i, sub_eq_add_neg, add_mulVec] using this
  · rintro _ ⟨w, h, rfl⟩
    obtain ⟨R, fR, k⟩ := u2 (fun V' v' => by
      obtain ⟨⟨Ξ, x, -⟩, c⟩ := wi_holds₂ p W.X hp n T σ t B r tr fB u V' v'
      have c := Ξ.aeval_self_charpoly.symm.trans (congrArg (Polynomial.aeval Ξ) (((c V v).1 _ _ x s1).1.trans (sub_eq_zero.1 (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent l).eq_zero)))
      rw [map_pow, Polynomial.aeval_X] at c
      have q : SemiconjBy (th W.X t (cx W.X σ) V') (Ξ + 1) Ξ := ((pa V' v' Ξ x).trans (by rw [mul_add, mul_one])).symm
      exact ((IsNilpotent.isUnit_add_one ⟨_, c.symm⟩).pow _).mul_left_eq_zero.1 ((q.pow_right _).eq.trans (by rw [← c, zero_mul]))) w h V v
    filter_upwards [eventually_mem_fixingSubgroup_of_finite W fR, nU] with e e1 e2 m g
    refine bi ((d e e2).symm.trans ?_)
    rw [cx, k _ ⟨m.1, e1⟩ 1 (one_mem _) (one_smul _ _) (by rw [← projection_eq_restriction_comp, g, map_one]), r.2.1]
    simp [bc]
end ProPGrothendieck.SO.G
