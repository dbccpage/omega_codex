import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.ProPSurfaceExtensions.FreeCover
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.ProPSurfaceExtensions.OpenCentralizer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.FormOfFamily

noncomputable section
namespace ProPGrothendieck.SO.D
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SurfaceGroupFreeCover ProPGrothendieck.SO.C ProPGrothendieck.SO.U Multiplicative
theorem invariant_eq_zero_on_normalClosure {H M : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [AddCommGroup M] [TopologicalSpace M] [T1Space M] {K : Subgroup H} {r : H} (e : (Subgroup.normalClosure {r}).topologicalClosure = K) {β : H → M}
    (h : Inv K ⊤ β) : β r = 0 → ∀ y ∈ K, β y = 0 := u2_z e (e ▸ Subgroup.is_normal_topologicalClosure _) (e ▸ Subgroup.isClosed_topologicalClosure _) (e.le (Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure rfl))) h
theorem exists_invariant_isUnit_degree {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {U W : Subgroup Y.Q} [CompactSpace U] {Φ : Type} [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ] [CompactSpace Φ] [T2Space Φ] [TotallyDisconnectedSpace Φ] {g s₀} {x : AbsoluteGrothendieck.ProPSurfaceGroupDuality.Gen g 0 → Φ} {pr : Φ →* U}
    (hP : ProP p U) (cv : Cvr p s₀ x pr) {R : Subgroup Φ} (nR : R.Normal) (oW : IsOpen (W : Set Y.Q)) (WU : W ≤ U) {z : W} {k m : W →* Multiplicative ℤ_[p]} (dz : IsPairingDual W z k) (cm : Continuous m) (um : IsUnit (m z).toAdd)
    (kl : ∀ r ∈ R, ∃ w : W, w.1 = pr r ∧ k w = 1 ∧ m w = 1) : ∃ f : Φ → ℤ_[p], Inv R ((W.subgroupOf U).comap pr) f ∧ IsUnit (cor ⊤ ((W.subgroupOf U).comap pr) f (AbsoluteGrothendieck.ProPSurfaceGroupDuality.surfaceRelator₄ x)) := by
  obtain ⟨I, hI⟩ := exists_isIntersectionPairingFamily intersection_numbers_exist Y
  obtain ⟨u, hu⟩ := (isPairingDual_iff hI oW z.2 k).1 dz
  obtain ⟨M, m1, m2⟩ := sh_ext (l := fun w => (m w).toAdd) ⟨cm.continuousOn, fun y _ w _ => map_mul m y w⟩
  have cl : IsClopen (W : Set Y.Q) := ⟨W.isClosed_of_isOpen oW, oW⟩
  obtain ⟨y, my, ey⟩ := ((hI W oW).1 (Set.indicator W M)).1 ⟨continuous_indicator (by simp [cl.frontier_eq]) (cl.1.closure_eq.symm ▸ m1.1), fun _ o => Set.indicator_of_notMem o _, fun a u b v => by
    simp only [Set.indicator_of_mem u, Set.indicator_of_mem v, Set.indicator_of_mem (mul_mem u v), m1.2 a u b v]⟩
  replace ey : ∀ w : W, I W y w = (m w).toAdd := fun w => by rw [ey, Set.indicator_of_mem w.2, m2]
  obtain ⟨h, t, -, sf, -⟩ := exists_surface_generators_dual_basis Y oW
  obtain ⟨ε, hε⟩ := (hI W oW).2.2.2.2 h _ _ sf
  have sf' := isProPSurfaceGroup_comp_equiv (Subgroup.subgroupOfEquivOfLe WU).symm ((continuous_subtype_val.subtype_mk _).subtype_mk _) ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _) sf
  have oW' : IsOpen (W.subgroupOf U : Set U) := oW.preimage continuous_subtype_val
  have ih {y} (m : y ∈ W) : IsHom p (W.subgroupOf U) fun u => I W y u := ⟨((u_ho hI oW m).1.comp continuous_subtype_val).continuousOn, fun a u b v => (u_ho hI oW m).2.2 _ u _ v⟩
  obtain ⟨v, hv⟩ := surfaceQuotient_relator_obstruction p U Φ g s₀ x pr _ h _ _ hP cv oW' ⟨sf'.1, sf'.2.1, fun P _ _ q α β r => by simpa only [funext_iff, Function.comp_apply] using sf'.2.2 P q α β r⟩
  obtain ⟨⟨f, f1, f2⟩, f3⟩ := hv _ _ (ih z.2) (ih my)
  replace f3 := f3 f f1 f2
  have k0 : ∀ r ∈ R, r ∈ (W.subgroupOf U).comap pr ∧ I W z (pr r) = 0 ∧ I W y (pr r) = 0 := fun r o => by
    obtain ⟨w, w1, w2, w3⟩ := kl r o
    replace w1 : (pr r).1 = w := w1.symm
    exact ⟨show (pr r).1 ∈ W from w1.symm ▸ w.2, by rw [w1, ← u.mul_right_eq_zero, ← hu, w2, toAdd_one], by rw [w1, ey, w3, toAdd_one]⟩
  have iv : Inv R ((W.subgroupOf U).comap pr) f := ⟨⟨f1.mono fun r o => (k0 r o).1, fun a o b o' => by rw [f2 a (k0 a o).1 b (k0 b o').1, (k0 a o).2.1, zero_mul, add_zero]⟩, fun a o r o' => by
    have n := k0 _ (nR.conj_mem r o' a)
    have := f2 _ n.1 a o
    rw [inv_mul_cancel_right, f2 a o r (k0 r o').1, n.2.1, (k0 r o').2.2] at this
    linear_combination -this⟩
  refine ⟨f, iv, isUnit_of_mul_isUnit_right (x := (ε : ℤ_[p])) ?_⟩
  rw [f3, mul_left_comm]
  refine v.isUnit.mul ((congrArg IsUnit (Eq.trans ?_ ((hε z y).symm.trans (((hI W oW).2.1 z y).trans (congrArg _ (ey z)))))).mpr um.neg)
  exact congrArg _ (Finset.sum_congr rfl fun _ _ => rfl)
theorem formsDependentOnKernel_of (dg : DegreeIsUnit) : FormsDependentOnKernel := by
  intro p hp B _ _ _ _ hB Y₀ j jc ji jo jn jz Y U π α oU c s a1 a2 fr l l' hl hl'
  replace dg := dg p B hB Y₀ j jc ji jo jn jz Y U π α oU c s a1 a2 fr
  have := V.profinite_t2Space (B := B)
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen oU).isCompact
  obtain ⟨hP, g, s₀, Φ, _, _, _, _, _, _, x, pr, cv⟩ := exists_free_cover_of_layer Y oU
  obtain ⟨hΦ, ⟨e, hF⟩, pc, ps, -, pk⟩ := id cv
  obtain ⟨O, TO, lo⟩ := exists_tower_le_open jo
  have ρc : Continuous (π.comp pr) := c.comp pc
  have ρs : Function.Surjective (π.comp pr) := s.comp ps
  have T := tower_comap_of_surjective _ ρc ρs TO
  have mR : ∀ y, y ∈ (⊥ : Subgroup B).comap (π.comp pr) ↔ π (pr y) = 1 := fun _ => .rfl
  generalize (⊥ : Subgroup B).comap (π.comp pr) = R at T mR
  have rl {Ψ : Type} [Group Ψ] [TopologicalSpace Ψ] [IsTopologicalGroup Ψ] (r : Ψ) : r ∈ (Subgroup.normalClosure {r}).topologicalClosure := Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure rfl)
  have mx := (mR _).2 ((congrArg π (pk.ge (rl _))).trans π.map_one)
  have T0 : (O 0).comap (π.comp pr) = ⊤ := T.2.2.1
  obtain ⟨b, f1, f2, f3⟩ := exists_fixed_family_degree_one T hΦ ⟨_, _, hF⟩ mx (fun l h => form_relator_eq_zero (T0 ▸ h) x) (fun i => by
    obtain ⟨W, z, k, m, oW, le, dz, cm, um, kl⟩ := dg _ (TO.2.2.2.1 i).2.1
    have WU := le.trans (Subgroup.map_subtype_le _)
    obtain ⟨f, iv, un⟩ := exists_invariant_isUnit_degree hP cv T.1 oW WU dz cm um fun r o => kl ⟨_, (mR r).1 o⟩
    have := fun A => finite_quotient_subgroupOf_of_isOpen A _ (show IsOpen ((W.subgroupOf U).comap pr : Set Φ) from (oW.preimage continuous_subtype_val).preimage pc)
    have := fun A => finite_quotient_subgroupOf_of_isOpen A _ (T.2.2.2.1 i).2.1
    obtain ⟨w, hw⟩ := un.exists_left_inv
    refine ⟨_, Inv_linear_combination (on_cor_inv T.1 iv) (on_cor_inv T.1 iv) w 0, ?_⟩
    rw [u2_cc T, zero_mul, add_zero, T0, ← on_cor_trans T.1 le_top (fun a o => (Subgroup.mem_map_iff_mem U.subtype_injective).1 (le o)) iv.2 mx]
    exact hw) fun i => by
      obtain ⟨-, h, s', Ψ, _, _, _, _, _, _, x', q, hΨ, ⟨e', hF'⟩, qc, qs, -, qk⟩ := exists_free_cover_of_layer Y₀ (U := (O (i + 1)).comap j) ((TO.2.2.2.1 _).2.1.preimage jc)
      choose z hz using fun k => ρs (j (q (x' (e' k))))
      obtain ⟨θ, tc, ht⟩ := exists_continuous_hom_lift_of_freeSystem p _ hF' Φ hΦ z
      have eq : ∀ y, π (pr (θ y)) = j (q y) := freeProP_hom_ext p hΨ hF' ((π.comp pr).comp θ) (j.comp ((Subgroup.subtype _).comp q)) (ρc.comp tc) (jc.comp (continuous_subtype_val.comp qc)) fun k => (congrArg _ (ht k)).trans (hz k)
      have hb : ∀ y, θ y ∈ (O (i + 1)).comap (π.comp pr) := fun y => show π (pr (θ y)) ∈ O (i + 1) from (eq y).symm ▸ (q y).2
      refine ⟨θ (AbsoluteGrothendieck.ProPSurfaceGroupDuality.surfaceRelator₄ x'), fun η a o => as_h2 Φ Ψ _ R _ θ η T.1 T.2.1 (T.2.2.2.1 _).2.2.2 tc hb (fun y m => ?_) a ⟨0, ⟨continuousOn_const, by simp⟩, fun y m => (invariant_eq_zero_on_normalClosure (qk.symm.trans (Subgroup.ext fun y => ?_)) (invariant_comap_comp tc hb a) o y m).symm⟩⟩
      · obtain ⟨w, r⟩ := lo i m
        obtain ⟨u, n⟩ := qs ⟨w, show j w ∈ O (i + 1) from r.symm ▸ m⟩
        exact ⟨u, (mR _).2 (by rw [map_mul, map_mul, map_inv, map_inv, eq, n]; exact mul_inv_eq_one.2 r.symm)⟩
      rw [Subgroup.mem_comap, mR, eq, map_eq_one_iff j ji, OneMemClass.coe_eq_one, MonoidHom.mem_ker]
  obtain ⟨Ψ, _, _, _, _, _, _, -, -, θ, r, -, -, tc, -, on, -, -, cl, -⟩ := surfaceQuotient_one_relator p as_h2 Φ R _ b ⊤ 1 hΦ ⟨_, _, hF⟩ T f1 f2 le_top fun ⟨χ, u, v⟩ => one_ne_zero (f3.symm.trans ((f1.2 0 _ mx).trans ((T0 ▸ (v _ mx).symm :).trans (form_relator_eq_zero u x))))
  have sj := frattini_argument_of_characters p hΦ ⊥ ⊤ inferInstance isClosed_singleton θ tc fun f o n => by
    have h : AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn ⊤ f := ⟨continuousOn_iff_continuous_domRestrict.2 o.2.2.1.continuous, o.1⟩
    obtain ⟨β, u, v⟩ := exists_continuous_factor_of_ker_le pr pc ps (.mk' (fun y => ofAdd (f y)) fun y z => o.1 y trivial z trivial) (continuousOn_univ.1 h.1) (invariant_eq_zero_on_normalClosure pk.symm (u2_hi h le_top) (form_relator_eq_zero h x))
    refine funext fun y => (on y trivial).elim fun z m => ?_
    rw [← inv_mul_cancel_right y (θ z), o.1 _ trivial _ trivial, n, add_zero]
    exact (v _).symm.trans (fr β u ((mR _).1 m))
  have fin (a b : ℂ_[p]) (o : a * l (pr (θ r)) + b * l' (pr (θ r)) = 0) : ∀ v ∈ π.ker, a * l v + b * l' v = 0 := ps.forall.2 fun y m => by
    obtain ⟨z, k⟩ := sj y trivial
    obtain rfl := mul_inv_eq_one.1 k
    have := continuous_subtype_val.comp (pc.comp tc)
    exact invariant_eq_zero_on_normalClosure cl (β := fun z => a * l (pr (θ z)) + b * l' (pr (θ z))) (u2_hi ⟨((continuous_const.mul (hl.1.comp this)).add (continuous_const.mul (hl'.1.comp this))).continuousOn, fun y _ z _ => by
      simp only [map_mul, Subgroup.coe_mul, hl.2.2 _ (pr _).2 _ (pr _).2, hl'.2.2 _ (pr _).2 _ (pr _).2]; ring⟩ le_top) o z ((mR _).2 m)
  exact (em (l (pr (θ r)) = 0)).elim (fun o => ⟨1, 0, .inl one_ne_zero, fin 1 0 (by simp [o])⟩) fun o => ⟨_, _, .inr o, fin (-l' (pr (θ r))) _ (by ring)⟩
end ProPGrothendieck.SO.D
