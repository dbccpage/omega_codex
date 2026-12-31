import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.Forms.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.ModuleOfClasses
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.CuspMatching.Image

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves Topology IntermediateField PadicInt Multiplicative
open scoped Pointwise Classical
variable {p : ℕ} [hp : Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω} {D : CurveWithCusps X}
def IsProPGroupOf (D : CurveWithCusps X) {Q : Type} [Group Q] [TopologicalSpace Q] (E : HyperbolicCurves.Cu X Q) : Prop := E.IsProPGroupOfCurve₂ ∧ E.J = D.J ∧ (∀ s ∉ D.J, E.π s = 1) ∧ (∀ V, E.IsCuspPlace V → V ∈ D.C) ∧
  ∀ k (l : X.Au → ZMod (p ^ k)), D.IsHomExtendedByZero (pure 0) l → ∃ μ : Q →* Multiplicative (ZMod (p ^ k)), IsLocallyConstant μ ∧ ∀ s ∈ D.J, μ (E.π s) = ofAdd (l s)
theorem exists_proPGroupOf (p2 : p ≠ 2) (D : CurveWithCusps X) (ht : Transcendental (Qb p) t) (ft : D.J ≤ X.PointwiseFixingSubgroup {t}) {Y : Set (Qb p)} (fY : Y.Finite) : ∃ (Q : Type) (_ : Group Q) (_ : TopologicalSpace Q) (_ : IsTopologicalGroup Q) (_ : CompactSpace Q)
    (_ : T2Space Q) (_ : TotallyDisconnectedSpace Q) (B : _) (π : X.Au → Q) (mp : IsUnramifiedContinuousMap X t B D.J π), Y ⊆ B ∧ IsProPGroupOf D ⟨t, B, D.J, π, mp⟩ := by
  obtain ⟨S, f, j, u, u1, u2⟩ := D.lv
  lift S to Finset X.Ω using f
  obtain ⟨c1, c2, c3, c4, -⟩ := isCurve_adjoin_of_transcendental X.dim S (Set.empty_subset _) u1 u2
  have j' := (range_adjoin_eq_Fx_union_Cs (K := Qb p) (S : Set X.Ω)).trans j.symm
  have e : D.J = X.PointwiseFixingSubgroup (adjoin (Qb p) (S : Set X.Ω)) := le_antisymm (fun s m => by
    obtain ⟨w, rfl⟩ := j'.ge m
    exact mem_Fx_iff_forall_apply_eq.2 fun z o => w.1.commutes ⟨z, o⟩) ((Fx_le_Fx_of_subset (Set.union_subset (subset_adjoin _ _) (t := X.ConstantField₃) fun _ ⟨z, a⟩ => a ▸ IntermediateField.algebraMap_mem _ z)).trans j.ge)
  generalize adjoin (Qb p) (S : Set X.Ω) = M at *
  have nm : ∀ g, D.NormalisesGroupAndCusps (restrictScalarsToAut M g) := fun g => geometric_le_curveStabilizer D (e.ge (mem_Fx_iff_forall_apply_eq.2 fun z o => g.commutes ⟨z, o⟩))
  have := nuS_normal₂ (L := M) (C := diC M D) {p}
  have := ProSigmaSurfaceGroups.isClosed_NuS M (diC M D) {p}
  let k := QuotientGroup.mk' (NuS M (diC M D) {p})
  have G : IsProPCurveGroup p (diC M D) k := ⟨⟨c1, c2, c3, c4, finite_comap_cusps j'⟩, continuous_quot_mk, QuotientGroup.mk'_surjective _, (QuotientGroup.ker_mk' _).trans (proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ hp.out)⟩
  obtain ⟨q1, q2, _, _, π, mp, id⟩ := existsUnramifiedContinuousMap_holds p X p2 _ _ _ k G
  rw [← e] at mp id
  have pk : ∀ u, (D.J : Set X.Au).mulIndicator π (restrictScalarsToAutOnGe M u) = k u := fun u => by
    obtain ⟨u', a, b⟩ := id _ (j'.le ⟨u, rfl⟩)
    rw [Set.mulIndicator_of_mem (j'.le ⟨u, rfl⟩), ← b, show u' = u from Subtype.ext (AlgEquiv.ext fun z => (a z).symm)]
  have ur : ∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → V ∉ D.C → ∀ s ∈ D.J, s • V = V → (D.J : Set X.Au).mulIndicator π s = 1 := fun V v c s m o => by
    obtain ⟨w, rfl⟩ := j'.ge m
    exact (pk w).trans ((QuotientGroup.eq_one_iff _).2 (mem_unramified_kernel_of_smul_eq_noncusp nm _ v c w o))
  obtain ⟨T, fT, hT⟩ := D.fin
  have ev := (((eventually_all_finset S).2 fun f _ => eventually_cofinite_stabilizer_fixes₂ ev_holds₂ p2 ht f).and ((fT.image (X.ev · t)).union fY).eventually_cofinite_notMem).and (eventually_cofinite_ne 0)
  refine ⟨_, _, _, inferInstance, q1, inferInstance, q2, _, (D.J : Set X.Au).mulIndicator π, ⟨⟨ht, ev, mp.rc.2.2.1, rfl, mp.rc.2.2.2.2.1, mp.rc.2.2.2.2.2.1, fun V v s a b => ⟨j.ge (mem_Fx_iff_forall_apply_eq.2 fun z o => o.elim
    (fun o => (not_not.1 v.2.2).1.1 z o V ⟨v.1, v.2.1, rfl⟩ s a b) fun o => mem_Fx_iff_forall_apply_eq.1 a z (.inr o)), rfl⟩⟩, ft, ⟨0, fun a => a.2 rfl⟩, fun s a s' a' => ?_, fun N => gm_imp (gm_and_homomorphismSpace (go_geo D).2 (mp.con N)) fun s m => ?_,
    fun V v => ur V v.1 fun c => ?_⟩, fun z m o => o.1.2 (.inr m), ⟨M, _, k, G, e, fun s m => (id s m).imp fun w o => ⟨o.1, o.2.trans (Set.mulIndicator_of_mem m π).symm⟩⟩, rfl, fun s m => Set.mulIndicator_of_notMem m _,
    fun V c => by_contra fun o => c.2.elim fun s a => a.2.2 (ur V c.1 o s a.1 a.2.1), fun n l h => ?_⟩
  · rw [Set.mulIndicator_of_mem a, Set.mulIndicator_of_mem a', Set.mulIndicator_of_mem (D.J.mul_mem a a'), mp.mul s a s' a']
  · exact (Set.mulIndicator_of_mem m.1 π).symm ▸ m.2
  · obtain ⟨s, a, b⟩ := hT V c
    have q := ev_smul_apply_of_fixes_c v.1 (fun y => mem_Fx_iff_forall_apply_eq.1 ((go_geo D).1 a) _ ⟨y, rfl⟩) v.2.1
    rw [mem_Fx_iff_forall_apply_eq.1 (ft a) t rfl] at q
    exact (not_not.1 v.2.2).1.2 (.inl ⟨_, b, q⟩)
  obtain ⟨H, o, h0⟩ := h.2.2 {0} rfl
  let μ : Ge M →* Multiplicative (ZMod (p ^ n)) := .mk' (fun u => ofAdd (l (restrictScalarsToAutOnGe M u))) fun a b => by rw [map_mul, h.1 _ (j'.le ⟨a, rfl⟩) _ (j'.le ⟨b, rfl⟩), ofAdd_add]
  have le : H.comap (restrictScalarsToAutOnGe M) ≤ μ.ker := fun u m => h0 _ m
  have op := Subgroup.isOpen_mono le (isOpen_comap_restrictScalarsToAutOnGe o.2.1)
  have lc : IsLocallyConstant μ := (IsLocallyConstant.iff_eventually_eq _).2 fun u => (((continuous_const_mul u⁻¹).tendsto' u 1 (by simp)).eventually (op.mem_nhds μ.ker.one_mem)).mono fun w m =>
    by rw [← mul_inv_cancel_left u w, map_mul, show μ (u⁻¹ * w) = 1 from m, mul_one]
  have ku : NuS M (diC M D) {p} ≤ μ.ker := (proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ hp.out).le.trans (sInf_le ⟨inferInstance, op, ((Nat.dvd_prime_pow hp.out).1 (show μ.ker.index ∣ p ^ n by
    rw [Subgroup.index_ker]; exact (Subgroup.card_subgroup_dvd_card μ.range).trans (Nat.card_zmod (p ^ n)).dvd)).imp fun _ a => a.2, fun V v c u a => le (o.2.2 V (Pl_iff_Pl_padic.1 v) (mt (comap_mem_cusps_iff nm V).2 c) _ (j'.le ⟨u, rfl⟩) ((inertia_iff_restrictScalarsToAutOnGe_smul_eq (Pl_iff_Pl_padic.1 v) u).1 a))⟩)
  refine ⟨QuotientGroup.lift _ μ ku, fun Z => (QuotientGroup.isQuotientMap_mk _).isOpen_preimage.1 (lc Z), fun s m => ?_⟩
  obtain ⟨w, rfl⟩ := j'.ge m
  exact congrArg (QuotientGroup.lift _ μ ku) (pk w)
theorem exists_subgroup_mem_iff_additive_mem {M : Type} [AddCommGroup M] {l : X.Au → M} (h : ∀ s ∈ D.J, ∀ s' ∈ D.J, l (s * s') = l s + l s') (N : AddSubgroup M) : ∃ H : Subgroup X.Au, ∀ s, s ∈ H ↔ s ∈ D.J ∧ l s ∈ N :=
  ⟨(N.toSubgroup.comap (.mk' (fun u : D.J => ofAdd (l u)) fun a b => congrArg ofAdd (h _ a.2 _ b.2))).map D.J.subtype, fun s => ⟨by rintro ⟨u, m, rfl⟩; exact ⟨u.2, m⟩, fun m => ⟨⟨s, m.1⟩, m.2, rfl⟩⟩⟩
theorem formRoots_fil {V} (v : V ∈ D.C) {e : X.Au → ℤ_[p]} : (chF D V).IsPadicClass p e ↔ D.IsPadicClass p e ∧ D.Z0 V e := ⟨fun a => ⟨⟨a.1, a.2.1, fun U u => (a.2.2 U u).imp fun _ c => ⟨⟨c.1.1, c.1.2.1, fun Z d f => c.1.2.2 Z d fun g => f g.1⟩, c.2⟩⟩,
    fun u i j => Hz_apply_eq_zero_of_mem_K a (Subgroup.mem_sInf.2 fun _ c => c.2.2 V (D.st V v).1 (fun g => g.2 1 (one_mem _) (one_smul _ _)) u i j)⟩, fun ⟨a, z⟩ => ⟨a.1, a.2.1, fun U u => by
  obtain ⟨N, n⟩ := NonarchimedeanAddGroup.is_nonarchimedean U u
  obtain ⟨K, o, k⟩ := a.2.2 N N.mem_nhds_zero
  obtain ⟨H, h⟩ := exists_subgroup_mem_iff_additive_mem a.1 N.toAddSubgroup
  refine ⟨H, ⟨fun s m => ((h s).1 m).1, gm_imp o.2.1 fun s m => (h s).2 ⟨o.1 m, k s m⟩, fun W w c s m r => (h s).2 ⟨m, ?_⟩⟩, fun s m => n ((h s).1 m).2⟩
  by_cases b : W ∈ D.C
  · obtain ⟨g, g1, rfl⟩ : ∃ g ∈ D.J, g • V = W := by_contra fun q => c ⟨b, fun g x y => q ⟨g, x, y⟩⟩
    rw [← class_conj_eq a (inv_mem g1) m, z _ (mul_mem (mul_mem (inv_mem g1) m) (inv_mem (inv_mem g1))) (by rw [inv_inv, mul_smul, mul_smul, r, inv_smul_smul])]
    exact zero_mem _
  · exact k s (o.2.2 W w b s m r)⟩⟩
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {E : HyperbolicCurves.Cu X Q} (p2 : p ≠ 2) (h : IsProPGroupOf D E)
include p2 h
theorem formRoots_dn1 {e : X.Au → ℤ_[p]} (a : D.IsPadicClass p e) : ∃ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l ∧ l ∘ E.π = fun s => zC p (e s) := by
  choose σ s1 s2 using (galoisActionAndLayers_holds p X p2 Q E h.1).1
  choose μ m1 m2 using fun m => h.2.2.2.2 m (fun s => toZModPow m (e s)) ⟨fun s b u c => by simp only [a.1 s b u c, map_add], fun s b => by simp only [a.2.1 s b, map_zero], fun W w =>
    a.2.2 (toZModPow m ⁻¹' W) ((MeasureValuedCocycles.isLocallyConstant_toZModPow₉ m W).mem_nhds (by simpa using w))⟩
  have k : ∀ m q, toZModPow m (e (σ q)) = (μ m q).toAdd := fun m q => by rw [← toAdd_ofAdd (toZModPow _ _), ← m2 m _ (h.2.1.le (s1 q)), s2]
  have z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 fun q => zC p (e (σ q)) := ⟨continuousOn_const, Continuous.continuousOn ((AddMonoidHomClass.continuous_of_bound (zC p) 1 fun x => by simp [norm_zC₂]).comp (continuous_iff_continuousAt.2 fun q =>
    tendsto_of_eventually_pow_dvd_sub fun m => ((m1 m).eventually_eq q).mono fun u o => toZModPow_eq_zero_iff_dvd.1 (by rw [map_sub, k, k, o, sub_self]))), rfl, fun u _ w _ => ⟨by simp, by
      rw [Pi.one_apply, one_mul, ← map_add]
      exact congrArg _ (ext_of_toZModPow.1 fun m => by rw [map_add, k, k, k, map_mul, toAdd_mul])⟩⟩
  refine ⟨_, z, funext fun s => (em (s ∈ D.J)).elim (fun m => congrArg _ (ext_of_toZModPow.1 fun n => by rw [k, m2 n s m, toAdd_ofAdd])) fun m => ?_⟩
  rw [Function.comp_apply, h.2.2.1 s m, a.2.1 s m, map_zero]
  exact twistedCocycle_one_eq_zero z
theorem formRoots_up {N : ℕ} {x : Fin N → Q} (fr : HyperbolicCurves.Fr p ⊤ x) (n2 : 2 ≤ N) : ∃ e : Fin N → X.Au → ℤ_[p], (∀ i, D.IsPadicClass p (e i)) ∧ ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → ∀ s, l (E.π s) = ∑ i, zC p (e i s) * l (x i) := by
  obtain ⟨N, rfl⟩ : ∃ r, N = r + 1 := ⟨N - 1, by omega⟩
  obtain ⟨-, -, -, e1, -, e2⟩ := exponentialLogarithm_ec_holds p Q ⊤ N x p2 (by omega) fr
  choose! ν hν using e2
  refine ⟨fun i s => ν (E.π s) i, fun i => ?_, fun l z s => hν _ trivial l z⟩
  obtain ⟨l, z, e⟩ : ∃ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l ∧ ∀ u, l u = zC p (ν u i) := by
    obtain ⟨a, b, -⟩ := e1 1 (Pi.single i 1) (cocycle_one_zero _)
    exact ⟨_, a, fun u => by simp [hν u trivial _ a, show ∀ k, ec ⊤ x 1 (Pi.single i 1) (x k) = _ from congrFun b, Pi.single_apply]⟩
  have zi : Function.Injective (zC p) := (algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective
  have o : ν 1 i = 0 := zi (by rw [← e, twistedCocycle_one_eq_zero z, map_zero])
  have ad : ∀ s ∈ D.J, ∀ s' ∈ D.J, ν (E.π (s * s')) i = ν (E.π s) i + ν (E.π s') i := fun s a s' b => zi (by
    rw [map_add, E.mp.mul s (h.2.1.ge a) s' (h.2.1.ge b), ← e, ← e, ← e, (z.2.2.2 _ trivial _ trivial).2]; simp)
  refine ⟨ad, fun s m => (congrArg (ν · i) (h.2.2.1 s m)).trans o, fun U u => ?_⟩
  obtain ⟨K, n⟩ := NonarchimedeanAddGroup.is_nonarchimedean U u
  obtain ⟨H, k⟩ := exists_subgroup_mem_iff_additive_mem (l := fun s => ν (E.π s) i) ad K.toAddSubgroup
  obtain ⟨ε, e0, e1⟩ := Metric.mem_nhds_iff.1 K.mem_nhds_zero
  obtain ⟨O, hO⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ((Metric.isOpen_ball (x := 0) (ε := ε)).preimage (continuousOn_univ.1 z.2.1)) (by simpa [twistedCocycle_one_eq_zero z] using e0)
  exact ⟨H, ⟨fun s m => ((k s).1 m).1, gm_imp (gm_and_homomorphismSpace (go_geo D).2 (E.mp.con O.toOpenSubgroup)) fun s m => (k s).2 ⟨m.1, e1 (by simpa [e, norm_zC₂] using hO m.2)⟩, fun W w c s m r => (k s).2 ⟨m, by
    rw [show E.π s = 1 from by_contra fun q => c (h.2.2.2.1 W ⟨w, s, h.2.1.ge m, r, q⟩), o]; exact zero_mem _⟩⟩, fun s m => n ((k s).1 m).2⟩
omit p2 [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem eulerRank_add_one_le_of_free {N r : ℕ} {x : Fin N → Q} (fr : HyperbolicCurves.Fr p ⊤ x) (eu : D.HasEulerRank r) : r + 1 ≤ N := by
  obtain ⟨-, -, z, -, fr⟩ := fr
  have c := eu p hp.out 1 D ⟨⟨le_rfl, (go_geo D).2, fun _ _ _ _ m _ => m⟩, rfl⟩
  choose! μ m1 m2 using h.2.2.2.2 1
  have := Set.ncard_le_ncard_of_injOn (s := {l | D.IsHomExtendedByZero (pure 0) l}) (t := .univ) (fun l i => μ l (z i)) (fun _ _ => trivial) (fun l a l' b e => funext fun s => (em (s ∈ D.J)).elim (fun m => ofAdd.injective (by
    rw [← m2 l a s m, ← m2 l' b s m]
    exact DFunLike.congr_fun ((fr _ (IsPGroup.of_card (n := 1) (by simp)) _).unique (y₁ := (μ l).comp (⊤ : Subgroup Q).subtype) (y₂ := (μ l').comp (⊤ : Subgroup Q).subtype)
                       ⟨(m1 l a).comp_continuous continuous_subtype_val, e⟩ ⟨(m1 l' b).comp_continuous continuous_subtype_val, rfl⟩) ⟨_, trivial⟩)) fun m => (a.2.1 s m).trans (b.2.1 s m).symm)
  rw [c, Set.ncard_univ] at this
  simpa [Nat.pow_le_pow_iff_right hp.out.one_lt] using this
omit h in
theorem auxiliary_property_of_function {I : Type} (F : Finset I) {c : I → Q → ℂ_[p]} (z : ∀ i, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (c i)) (w : I → ℂ_[p]) : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (∑ i ∈ F, w i • c i) ∧ E.bz 1 (∑ i ∈ F, w i • c i) = ∑ i ∈ F, w i • E.bz 1 (c i) := by
  have L := fun c z => ((co_holds p X p2 E.t E.B E.J Q E.π E.mp ⊤).2 1 c z).2.1
  induction F using Finset.induction_on with
  | empty => exact ⟨cocycle_one_zero _, by simpa using L 0 (cocycle_one_zero _) 1 0 (cocycle_one_zero _)⟩
  | insert i F n ih =>
    rw [Finset.sum_insert n, Finset.sum_insert n, ← ih.2]
    refine ⟨⟨continuousOn_const, ((z i).2.1.const_smul _).add ih.1.2.1, rfl, fun a m b o => ⟨by simp, ?_⟩⟩, L _ (z i) _ _ ih.1⟩
    simp only [Pi.add_apply, Pi.smul_apply, ((z i).2.2.2 a m b o).2, (ih.1.2.2.2 a m b o).2, smul_eq_mul]
    ring
end ProPGrothendieck.CurvesOverTowers
