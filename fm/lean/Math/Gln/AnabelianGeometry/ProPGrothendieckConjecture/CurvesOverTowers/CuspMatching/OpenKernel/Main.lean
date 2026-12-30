import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.CuspMatching.OpenKernel.Characters

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology
open scoped Pointwise
theorem go_co {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} {A : HyperbolicCurves.Cu X Y.Q} {D D₂ : CurveWithCusps X} (lv : LevelsRanksParameters) (c : IsProPGroupOfCompletion A D) (l : D.IsCoveringWithSameCusps D₂) (K : OpenSubgroup Y.Q) (j : ∀ s, s ∈ D₂.J ↔ s ∈ A.LayerAutomorphismSet K.toSubgroup) :
    ∃ (h : ℕ) (x : Ix h → Y.Q) (e : Ix h → X.Au → ℤ_[p]), (∀ i, x i ∈ K ∧ D₂.IsPadicClass p (e i) ∧ ∀ s, A.π s = 1 → e i s = 0) ∧ ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair K.toSubgroup 1 c → ∀ s ∈ D₂.J, c (A.π s) = ∑ i, c (x i) * zC p (e i s) := by
  classical
  obtain ⟨h, x, sx⟩ := (systemsCocyclesSecondHomology_holds p Y K).1 K.isOpen
  obtain ⟨-, s2, s3, s4⟩ := (systemsCocyclesSecondHomology_holds p Y K).2 h x sx
  choose! n hn using s4
  have zi : Function.Injective (zC p) := (algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective
  have d : ∀ i, ∃ l, NodalCurveWithGroup.IsCharacterCocyclePair K.toSubgroup 1 l ∧ ∀ u ∈ K, l u = zC p (n u i) := fun i => by
    obtain ⟨ψ, l, a, b, e⟩ := (s2 1 0 (by simp) (Pi.single i 1)).1 (by simp [sy])
    have z := d1_mono le_rfl a (s3 1 0 ψ l (cocycle_one_zero _) a b.symm).1
    exact ⟨l, z, fun u m => by simp [hn u m l z, show ∀ k, l (x k) = _ from congrFun e, Pi.single_apply]⟩
  refine ⟨h, x, fun i => Set.indicator D₂.J fun s => n (A.π s) i, fun i => ?_, fun c z s m => by simp [hn _ ((j s).1 m).2 c z, m, mul_comm]⟩
  obtain ⟨f, z, e⟩ := d i
  refine ⟨sx.2.elim fun y o => o.1 i ▸ (y i).2, ⟨fun s a s' b => zi ?_, fun s a => Set.indicator_of_notMem a _, fun W w => ?_⟩, fun s o => Set.indicator_apply_eq_zero.2 fun _ => zi (by rw [o, ← e 1 (one_mem _), twistedCocycle_one_eq_zero z, map_zero])⟩
  · have a' := (j s).1 a
    have b' := (j s').1 b
    beta_reduce
    rw [Set.indicator_of_mem (mul_mem a b), Set.indicator_of_mem a, Set.indicator_of_mem b, map_add, A.mp.mul _ a'.1 _ b'.1, ← e _ (mul_mem a'.2 b'.2), ← e _ a'.2, ← e _ b'.2, (z.2.2.2 _ a'.2 _ b'.2).2]; simp
  obtain ⟨ε, e0, e1⟩ := Metric.mem_nhds_iff.1 w
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (z.2.1.isOpen_inter_preimage K.isOpen (Metric.isOpen_ball (x := 0) (ε := ε))) ⟨one_mem _, by simpa [twistedCocycle_one_eq_zero z] using e0⟩
  obtain ⟨H, o, r⟩ := go_op c N.toOpenSubgroup
  have le : H ≤ D₂.J := fun s m => (j s).2 ⟨((r s).1 m).1, (hN ((r s).1 m).2).1⟩
  refine ⟨H, (((lv p X Y.odd D).2.1 D₂ l).2.2.2.2 H).2 ⟨o, le⟩, fun s m => e1 ?_⟩
  have := hN ((r s).1 m).2
  simpa [le m, e _ this.1, norm_zC₂] using this.2
theorem go_of (lv : LevelsRanksParameters) (sw : SheetWeierstrassFactorization) (l1 : L1) (l2 : L2) (im : InfiniteImageCovering) (fc : FillingOneCusp) (bg : BigLayersCofinal) (op : OpenPartsConjugateCharacters) (nb : PointValueNonzeroOnFaithfulPart) : PointValuesInfiniteOrbits := by
  intro p hp X p2 A hy V hV
  have L := lv p X p2
  refine ((L A).2.2.2.2 hy ⟨V, hV⟩).imp fun A₀ ⟨a0, c4⟩ => ⟨a0, fun A₁ t ρ b n B a1 sh sn b0 => ?_⟩
  have v := (A.st V hV).1
  obtain ⟨D', j', hy', c'⟩ := fc p X p2 A₁ (((L A₀).2.1 A₁ a1).2.2.1 c4) V
  obtain ⟨D₁, ⟨d1, -⟩, dp⟩ := im p X p2 D' hy' n B sn b0
  obtain ⟨D, d, dj⟩ := (L A₁).1 D₁.J ⟨j' ▸ d1.1, d1.2.1, fun W w o s m => d1.2.2 W w (fun q => o ((c' W).1 q).1) s (j'.ge m)⟩
  have iv : ∀ s ∈ A₁.J, s • V = V → s ∈ D.J := fun s m r => dj.ge (d1.2.2 V v (fun q => ((c' V).1 q).2 1 (one_mem _) (one_smul _ _)) s (j'.ge m) r)
  obtain ⟨ρ₁, b₁, sh₁⟩ := go_sh sw p2 sh d iv
  obtain ⟨Y, S, E, cp, io⟩ := dp D dj.le
  obtain ⟨S₀, f₀, ir⟩ := op p X Y S E cp.1 cp.2.1
  obtain ⟨O, -, ch, big⟩ := bg p X Y S E cp.1 cp.2.1 _ B S₀ ⊤ sn io f₀
  obtain ⟨h, x, sx⟩ := (systemsCocyclesSecondHomology_holds p Y O).1 O.isOpen
  obtain ⟨i⟩ : Nonempty (Ix h) := let ⟨_, _, c⟩ := sx.2; ⟨.inl ⟨0, zero_lt_two.trans_le c.1⟩⟩
  obtain ⟨r, e, en⟩ := exists_enumeratesComplementOfPair i
  obtain ⟨ζ, tr, bz⟩ := big h x r i e sx en
  have dH := analyticCocycleFamilyData_of_analytic_koszulCocycle S characterDiscOfFreeGroup_holds properRingLawsAndGerms_holds properSmallGrowthVanishing_holds qc_holds sx ch (fun i j => (koszulCocycleRows_holds p Y S O h x sx ch X E i j).1) i
  obtain ⟨K, hK⟩ := go_ker O.isOpen tr
  obtain ⟨H₂, o₂, r₂⟩ := go_op cp K
  obtain ⟨D₂, d₂, rfl⟩ := (L D).1 _ o₂
  have p1 : ∀ s ∈ D.J, s • V = V → E.π s = 1 := fun s m r => by_contra fun n => cp.2.1 V ⟨v, s, cp.2.2.ge m, r, n⟩
  have i₂ : ∀ s ∈ D.J, s • V = V → s ∈ D₂.J := fun s m r => (r₂ s).2 ⟨cp.2.2.ge m, p1 s m r ▸ one_mem _⟩
  obtain ⟨ρ₂, b₂, sh₂⟩ := go_sh sw p2 sh₁ d₂ i₂
  refine ⟨D₂, ⟨((((L A₁).2.1 D d).2.2.2.2 _).1 o₂).1, d₂.2.trans d.2⟩, fun s m r => i₂ s (iv s m r) r, fun H rt => by_contra fun fi => ?_⟩
  replace rt : ∀ σ ∈ H.topologicalClosure, D₂.FixesValueRatios t V σ := fun σ m e e' a a' u u' => closure_minimal (fun τ o => rt τ o e e' a a' u u')
    (isClosed_eq ((continuous_padicAbsGalois_orbit a).mul continuous_const) (continuous_const.mul (continuous_padicAbsGalois_orbit a'))) m
  obtain ⟨T, fT, hT⟩ := nearOne_inter (nearOne_inter (Nr_res_mem_of_closed_relIndex_ne_zero H.isClosed_topologicalClosure (mt (Subgroup.relIndex_eq_zero_of_le_left H.le_topologicalClosure) fi) X) (L D₂).2.2.1)
    (nearOne_inter ((L D₂).2.2.2.1 V v).2 (R' := (· ∈ X.PointwiseFixingSubgroup {t})) ⟨_, Set.finite_singleton t, fun _ => id⟩)
  obtain ⟨j, k, e₀, a₀, w₀, c₀, j0, z₀, q₀, v₀, n₀⟩ := nb p Y S O h x sx ch X E cp.1 cp.2.1 D D₂ ζ t V ρ₁ b₁ cp.2.2 d₂ tr ⟨_, dH.U.m i, bz.1⟩
    (fun s => (r₂ s).trans ((and_congr_right' (hK _)).trans and_assoc.symm)) sh₁
  obtain ⟨m, y, g, g1, g2⟩ := go_co lv cp d₂ K r₂
  have : ∀ i, ∃ a, D₂.HasValueAtPlace₅ t V (g i) a := fun i => by
    obtain ⟨sa, al⟩ := (l1 p X p2 D₂ t V ρ₂ b₂ sh₂).1
    obtain ⟨c, φ, o⟩ := al _ (g1 i).2.1
    obtain rfl := (((l1 p X p2 D₂ t V _ _ sa).2 p X.ζ _ X.ep (g1 i).2.1).2 c _ o.2).1.2 fun s m r => (g1 i).2.2 s (p1 s (d₂.1.1 m) r)
    exact ⟨_, _, _, φ, o, rfl⟩
  choose a ha using this
  have R : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup (ζ.1 ^ j) c → NodalCurveWithGroup.IsCharacterCocyclePair K.toSubgroup 1 c := fun c z => d1_mono (N := K.toSubgroup) (fun u b => ((hK u).1 b).1) z fun u b => by simp [((hK u).1 b).2]
  let f : (Y.Q → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] := ∑ i, a i • LinearMap.proj (y i)
  have ef : ∀ c, f c = ∑ i, c (y i) * a i := fun c => by simp [f, mul_comm]
  have key : ∀ {I : Type} [Fintype I] (e : I → X.Au → ℤ_[p]) (a w : I → ℂ_[p]) c, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup (ζ.1 ^ j) c → (∀ i, D₂.HasValueAtPlace₅ t V (e i) (a i)) → (∀ s ∈ D₂.J, c (E.π s) = ∑ i, w i * zC p (e i s)) → f c = ∑ i, w i * a i :=
    fun e a' w c z u q => by
      have := go_lin l1 l2 p2 sh₂ (e := Sum.elim g e) (a := Sum.elim a a') (w := Sum.elim (c ∘ y) (-w)) (by rintro (i | i); exacts [ha i, u i]) fun s o => by simp [← q s o, ← g2 c (R c z) s o]
      simpa [ef, add_neg_eq_zero] using this
  obtain ⟨i₀, -, a0⟩ := Finset.exists_ne_zero_of_sum_ne_zero n₀
  replace a0 := right_ne_zero_of_mul a0
  refine n₀ ((key e₀ a₀ w₀ c₀ z₀ v₀ q₀).symm.trans (ir B _ h x r i e ζ T j (by cases n; exacts [sn ▸ isClosed_univ, sn.1]) sx ch en tr bz fT j0 f (fun c ⟨β, o⟩ => ?_) ?_ c₀ z₀))
  · rw [ef]
    exact Finset.sum_eq_zero fun i _ => by simp [o _ ((hK _).1 (g1 i).1).1, ((hK _).1 (g1 i).1).2]
  rintro κ ⟨s, s1, s2, s3⟩ tv
  obtain ⟨⟨t1, t2⟩, ⟨u, u1, u2⟩, t3⟩ := hT s s1
  have ru : X.res (u * s)⁻¹ = (X.res s)⁻¹ := by rw [map_inv, map_mul, res_eq_one_iff_fixes_Cs.2 ((go_geo D₂).1 u1), one_mul]
  have nm : D₂.NormalisesGroupAndCusps (u * s)⁻¹ := ⟨fun z => by rw [← t2.1, ← mul_mem_cancel_left u1, ← mul_mem_cancel_right (inv_mem u1)]; simp [mul_assoc], fun W => by
    rw [← t2.2, mul_inv_rev, mul_smul, smul_inv_smul]
    exact ⟨fun o => by simpa using (D₂.st _ o).2 u u1, fun o => (D₂.st _ o).2 _ (inv_mem u1)⟩⟩
  have gt : (u * s)⁻¹ t = t := mem_Fx_iff_forall_apply_eq.1 (inv_mem (mul_mem (sh₂.2.1 u1) t3)) t rfl
  refine ⟨zC p (X.χ (u * s)) * ((X.res s)⁻¹ • a₀ i₀ / a₀ i₀), fun c z => ?_⟩
  have z' := dp_comp ch tv.1 z
  rw [show (ζ.1 ^ j) ∘ κ = ζ.1 ^ j from congrArg (· ^ j) (character_comp_eq_of_tv dH tv ζ)] at z'
  rw [key (fun i => (X.χ (u * s)⁻¹).1 • cj ℤ_[p] (u * s)⁻¹ (g i)) (fun i => (X.res s)⁻¹ • a i) (fun i => zC p (X.χ (u * s)) * c (y i)) _ z' (fun i => ?_) fun w o => ?_, ef, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have := rt _ (inv_mem (t1 s2)) _ _ _ _ (ha i) (v₀ i₀)
    rw [(eq_div_iff a0).2 this]; ring
  · obtain ⟨r, d, φ, o, q⟩ := ha i
    have := (l2 p X p2 D₂ t V r d _ 0 φ o).2.2.2.1 _ nm
    rw [gt, inv_smul_eq_iff.2 u2.symm, ru] at this
    exact ⟨_, _, _, this, congrArg _ q⟩
  have o' := (t2.1 w).2 o
  rw [Function.comp_apply, ← (s3.2 w ((r₂ w).1 o).1).2.2, g2 c (R c z) _ o']
  refine Finset.sum_congr rfl fun i _ => ?_
  have ad := (g1 i).2.1.1
  have : g i (u * (s * w * s⁻¹) * u⁻¹) = g i (s * w * s⁻¹) := by
    have := ad _ (mul_mem (mul_mem u1 o') (inv_mem u1)) u u1
    rw [inv_mul_cancel_right, ad _ u1 _ o'] at this
    linear_combination -this
  rw [mul_right_comm, ← map_mul, mul_comm, ← this, Pi.smul_apply, smul_eq_mul, ← mul_assoc (X.χ _).1, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, one_mul]
  simp [cj, LinearMap.funLeft_apply, mul_assoc]
end ProPGrothendieck.CurvesOverTowers
