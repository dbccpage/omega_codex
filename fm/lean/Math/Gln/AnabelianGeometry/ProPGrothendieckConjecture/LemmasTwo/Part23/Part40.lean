import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Towers.ExtensionKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Levels.BaseChange
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.OpenKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.ArithmeticGroup

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.W
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃
open ProPGrothendieck.MeasureValuedCocycles (Pf)
variable {p : ℕ} [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] {κ : E →* MulAut Q}
theorem tt_dn {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {J : Set Q} (l : ProPLevel p J) {T : ProPGrothendieck.BranchedGaloisCover k Q} {T1 : ProPGrothendieck.BranchedGaloisCover k l.Y.Q} {i : T1.KK →ₐ[k] T.KK} (u : Quo T l.O.toSubgroup l.q T1 i)
    (kc : ∀ e, Continuous (κ e)) (kj : TowerLevels₃.IsStableUnderAction κ J) (ko : TowerLevels₃.IsStableUnderAction κ l.O) (B : Finset T1.KK) {σ : k → k} {e : E} {τ} (o : T.LiesOverWithActionFixing σ τ (κ e) (B.map ⟨i, i.injective⟩)) :
    ∃ τ c, T1.LiesOverWithActionFixing σ τ c B ∧ l.In (κ e) c := by
  have kk := fun e => level_map_eq_one_of_level_eq_one l l (κ e).toMonoidHom (kc e) (kj e) (ko e)
  have : ∀ e, ∃ f : l.Y.Q →* l.Y.Q, ∀ v : l.O.toSubgroup, f (l.q v) = l.q ⟨κ e v, ko e _ v.2⟩ := fun e =>
    ⟨l.q.liftOfSurjective l.sur ⟨l.q.comp (((κ e).toMonoidHom.comp l.O.toSubgroup.subtype).codRestrict _ fun v => ko e _ v.2), fun v m => kk e v m⟩,
      fun v => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ v⟩
  choose f hf using this
  have iv : ∀ a b : E, a * b = 1 → (f a).comp (f b) = .id _ := fun a b w => MonoidHom.ext (l.sur.forall.2 fun v => by
    rw [MonoidHom.comp_apply, hf, hf]
    refine congrArg l.q (Subtype.ext ?_)
    show κ a (κ b v) = v
    rw [← MulAut.mul_apply, ← map_mul, w, map_one, MulAut.one_apply])
  obtain ⟨τ1, h1⟩ := exists_ringAut_restrict_range i.toRingHom τ fun w => ⟨fun a => (u.2 w).2 fun v m => τ.injective ((o.2.1 _ _).trans ((u.2 _).1 a ⟨κ e v, ko e _ v.2⟩ (kk e v m))), fun a => (u.2 _).2 fun v m => by
    have b : T.af (κ e⁻¹ v) w = w := (u.2 _).1 a ⟨κ e⁻¹ v, ko _ _ v.2⟩ (kk _ v m)
    have d := o.2.1 (κ e⁻¹ v) w
    rw [b, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply] at d
    exact d.symm⟩
  replace h1 : ∀ z, i (τ1 z) = τ (i z) := h1
  refine ⟨τ1, (f e).toMulEquiv (f e⁻¹) (iv _ _ (inv_mul_cancel e)) (iv _ _ (mul_inv_cancel e)), ⟨fun c => i.injective ?_, l.sur.forall.2 fun v z => i.injective ?_, fun z m => i.injective ?_⟩, fun v w a => ?_⟩
  · show i _ = i _
    rw [h1, i.commutes, i.commutes, o.1]
  · show i (τ1 _) = i (T1.af (f e (l.q v)) _)
    rw [h1, hf, u.1, u.1, h1, o.2.1]
  · exact (h1 z).trans (o.2.2 _ (Finset.mem_map_of_mem _ m))
  · exact (congrArg l.q (Subtype.ext a)).trans (hf e v).symm
variable [Pf Q] [TopologicalSpace E] [Pf E] {r : E →* padicAbsGaloisGroup p}
set_option maxHeartbeats 800000 in
theorem tt_tw (hp : p ≠ 2) (rc : Continuous r) (kc : ∀ x, Continuous fun e => κ e x) (U : OpenSubgroup E) {𝓙 : Set (Set Q)} (G : MarkedSurfaceGroups.ActsAsOnCurve p κ r U {p} 𝓙) :
    ∃ T : ProPGrothendieck.BranchedGaloisCover (PadicAlgCl p) Q, TowerLevels₃.TowerHasGroupType p {p} T ∧ TowerLevels₃.PlaceStabilizers (PadicAlgCl p) T.af = 𝓙 ∧ ∀ B, ∀ᶠ e in 𝓝 (1 : E), ∃ τ, T.LiesOverWithActionFixing (r e) τ (κ e) B := by
  obtain ⟨F, _, Ω, _, _, _, M, C, θ, h, H, R⟩ := G
  have ⟨hC, hc, hs, hk, _⟩ := H
  have : IsAlgClosed (algebraicClosure F Ω) := IsAlgClosure.isAlgClosed F
  have : CharZero (algebraicClosure F Ω) := charZero_of_injective_algebraMap (algebraMap F _).injective
  have := hC.2.2.2.1
  have := isGalois_of_isAlgClosed_of_charZero M
  have hn := Ge_normal₃ M
  obtain ⟨ι, hι⟩ := exists_algEquiv_algebraicClosure_eq_algHom θ
  obtain ⟨-, ⟨T0, e, hR⟩, -⟩ := ProSigmaSurfaceGroups.res_main F Ω M C hC {p} Q h hc hs hk.ge
  obtain ⟨y1, y2⟩ := (curveTower_F0 p {p} F Ω Q M C h hp rfl ⟨ι.symm.toRingEquiv.toRingHom⟩ hC hc hs hk.ge T0 e hR).1 𝓙 H
  obtain ⟨T, J, J1, J2⟩ := exists_branchedGaloisCover_transport_constants ι.symm.toRingEquiv T0
  let ε : T.KK →+* Ω := e.toRingHom.comp J.symm.toRingHom
  have e0 : ∀ z, ε (J z) = e z := fun z => congrArg e (J.symm_apply_apply z)
  have t1 : ∀ x, x ∈ Set.range ε ↔ ∀ s ∈ h.ker, s.1 x = x := fun x => Iff.trans ⟨fun ⟨z, a⟩ => ⟨_, a⟩, fun ⟨z, a⟩ => ⟨_, (e0 z).trans a⟩⟩ (hR.1 x)
  have t2 : ∀ s z, ε (T.af (h s) z) = s.1 (ε z) := fun s => J.surjective.forall.2 fun z => by rw [← J2, e0, e0, hR.2]
  have t3 : ∀ c, ε (algebraMap (PadicAlgCl p) _ c) = θ c := fun c => by
    rw [← hι, show algebraMap (PadicAlgCl p) T.KK c = J (algebraMap _ _ (ι c)) by simp [J1], e0, e.commutes]
    rfl
  clear_value ε
  have hN : (h.ker.map (Ge M).subtype).Normal := by
    rw [hk, proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ Fact.out]
    exact normal_map_Nu M C p
  have k1 : ∀ (s : Ω ≃ₐ[M] Ω) w, s w ∈ Set.range ε → w ∈ Set.range ε := fun s w a => (t1 w).2 fun u m => s.injective (by
    obtain ⟨v, b, d⟩ := hN.conj_mem _ ⟨u, m, rfl⟩ s
    have := (t1 _).1 a v b
    rw [show v.1 = s * u.1 * s⁻¹ from d] at this
    simpa using this)
  choose ψ h0 using fun s : Ω ≃ₐ[M] Ω => exists_ringAut_restrict_range ε s.toRingEquiv fun w => ⟨k1 s w, fun a => k1 s⁻¹ _ (by simpa using a)⟩
  replace h0 : ∀ s z, ε (ψ s z) = s (ε z) := h0
  let c : (Ω ≃ₐ[M] Ω) →* MulAut (Ge M) := MulAut.conjNormal
  have c1 : ∀ s u, (c s u).1 = s * u.1 * s⁻¹ := fun s u => MulAut.conjNormal_apply s u
  clear_value c
  let A : Subgroup (E × (Ω ≃ₐ[M] Ω)) :=
    { carrier := {z | (∀ y, θ (r z.1 y) = z.2 (θ y)) ∧ ∀ u, h (c z.2 u) = κ z.1 (h u)}
      one_mem' := ⟨fun y => by simp, fun u => by simp⟩
      mul_mem' := fun {a b} x y => ⟨fun w => by simp [x.1, y.1], fun u => by simp [x.2, y.2]⟩
      inv_mem' := fun {a} x => ⟨fun w => a.2.injective (by rw [← x.1]; simp), fun u => (κ a.1).injective (by rw [← x.2]; simp)⟩ }
  have cl : IsClosed (A : Set (E × (Ω ≃ₐ[M] Ω))) := by
    refine IsClosed.inter (s₁ := {z : E × (Ω ≃ₐ[M] Ω) | ∀ y, θ (r z.1 y) = z.2 (θ y)}) (s₂ := {z : E × (Ω ≃ₐ[M] Ω) | ∀ u, h (c z.2 u) = κ z.1 (h u)}) ?_ ?_
    · rw [Set.ofPred_forall]
      exact isClosed_iInter fun y => ⟨(((isLocallyConstant_algEquiv_apply₄ y).comp_continuous (rc.comp continuous_fst)).prodMk ((isLocallyConstant_algEquiv_apply₄ (θ y)).comp_continuous continuous_snd)) {z | θ z.1 = z.2}ᶜ⟩
    · rw [Set.ofPred_forall]
      exact isClosed_iInter fun u => isClosed_eq (hc.comp (continuous_induced_rng.2 (((continuous_snd.mul continuous_const).mul continuous_snd.inv).congr fun z => (c1 z.2 u).symm)))
        ((kc _).comp continuous_fst)
  have : CompactSpace A := isCompact_iff_compactSpace.1 cl.isCompact
  have on : ∀ᶠ x in 𝓝 (1 : E), ∃ z : A, ((MonoidHom.fst _ _).comp A.subtype) z = x := by
    filter_upwards [U.isOpen.mem_nhds U.one_mem, (F.fixingSubgroup_isOpen.preimage rc).mem_nhds (show r 1 ∈ F.fixingSubgroup by rw [map_one]; exact one_mem _)] with x m n
    obtain ⟨s, a⟩ := restrictToConstants_surjective₂ M hC.2.2.1 ((ι.symm.trans (F.fixingSubgroupEquiv ⟨r x, n⟩)).trans ι)
    have s1 : ∀ y, θ (r x y) = s (θ y) := fun y => by
      rw [← hι, ← hι, ← restrictToConstants_apply, a]
      exact (congrArg (fun z => (ι (r x z) : Ω)) (ι.symm_apply_apply y)).symm
    obtain ⟨q, b⟩ := R s (F.fixingSubgroupEquiv ⟨r x, n⟩) _ s1 ⟨x, m, rfl, rfl⟩
    obtain ⟨v, rfl⟩ := hs q
    refine ⟨⟨(x, (v⁻¹).1 * s), fun y => ?_, fun u => ?_⟩, rfl⟩
    · show _ = (v⁻¹).1 (s (θ y))
      rw [← s1]
      exact ((mem_Ge_iff_fixes_algebraic M _).1 (v⁻¹).2 _ ((Algebra.IsAlgebraic.isAlgebraic _).algHom θ)).symm
    · have d : c ((v⁻¹).1 * s) u = v⁻¹ * c s u * v := Subtype.ext (by
        rw [c1, Subgroup.coe_mul, Subgroup.coe_mul, c1, Subgroup.coe_inv]
        group)
      show h (c ((v⁻¹).1 * s) u) = κ x (h u)
      rw [d, map_mul h, map_mul h, map_inv h, b u _ (c1 s u)]
      group
  refine ⟨T, towerHasGroupType_transport_constants _ J J1 J2 y1, (sb_transport_eq _ J J1 J2).trans y2.symm, fun B => ?_⟩
  have o : IsOpen {s : Ω ≃ₐ[M] Ω | ∀ y ∈ B, s (ε y) = ε y} := by
    simp only [Set.ofPred_forall]
    exact isOpen_biInter_finset fun y _ => isOpen_stabilizer_algEquiv M _
  filter_upwards [MarkedSurfaceGroups.eventually_exists_preimage_mem_nhds _ ((MonoidHom.snd _ _).comp A.subtype) (continuous_fst.comp continuous_subtype_val) (continuous_snd.comp continuous_subtype_val) on
    (o.mem_nhds (x := 1) fun _ _ => rfl)] with x ⟨⟨⟨x', s⟩, a, b⟩, d, f⟩
  obtain rfl : x' = x := f
  refine ⟨ψ s, fun y => ε.injective ?_, hs.forall.2 fun u z => ε.injective ?_, fun z m => ε.injective ((h0 s z).trans (d z m))⟩
  · rw [h0, t3, t3]
    exact (a y).symm
  · rw [← show h (c s u) = κ x' (h u) from b u, h0, t2, t2, h0, c1]
    simp
theorem tt_holds : TT := by
  rintro p _ Q E _ _ _ _ _ _ j κ r ⟨hp, -, cj, ij, rc, ro, rj, hκ, -⟩ 𝓙 ⟨kj, U, G⟩ N hN
  have em := (cj.isClosedEmbedding ij).isInducing
  have kc : ∀ e, Continuous (κ e) := fun e => em.continuous_iff.2 (((continuous_const.mul cj).mul continuous_const).congr fun x => (hκ e x).symm)
  obtain ⟨T, ty, rfl, ov⟩ := tt_tw hp rc (fun x => em.continuous_iff.2 (((continuous_id.mul continuous_const).mul continuous_inv).congr fun e => (hκ e x).symm)) U G
  have le := lv_of_f0 curveTower_F0 p _ Q hp ⟨.id _⟩ {p} T ty
  obtain ⟨N₀, h0⟩ := le.1
  obtain ⟨V, v1, v2, v3⟩ := mem_nhds_iff.1 hN
  obtain ⟨N₁, h1⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one v2 v3
  obtain ⟨O, -, o1, o2⟩ := exists_characteristic_openNormal_central_le (tg_top_and_center_trivial_of_ty ty).1 (tg_top_and_center_trivial_of_ty ty).2 (N₀ ⊓ N₁)
  obtain ⟨l, rfl⟩ := h0 O (o1.trans inf_le_left)
  have ko : TowerLevels₃.IsStableUnderAction κ l.O := fun e => o2 _ (kc e)
  obtain ⟨T1, i, u, fu⟩ := le.2 l
  obtain ⟨Φ, _, w⟩ := IR.extensionKernelTowerStatement_holds p (PadicAlgCl p) Q hp ⟨.id _⟩ ℚ_[p] E j r κ ⟨ℚ_[p], _, _, IntermediateField.fg_of_noetherian ⊤, ⟨RingHom.id _⟩⟩
    ⟨cj, ij, rc, ro, by rintro _ ⟨q, rfl⟩; exact DFunLike.congr_fun rj q, hκ⟩ _ (fun _ => l) (fun _ => T1) kj fun _ => ⟨ko, le_rfl, fu, fun B => by
      obtain ⟨W, w1, w2, w3⟩ := mem_nhds_iff.1 (ov (B.map ⟨i, i.injective⟩))
      obtain ⟨Z, z⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one w2 w3
      exact ⟨Z.toOpenSubgroup, fun e m => (w1 (z m)).elim fun τ o => tt_dn l u kc kj ko B o⟩⟩
  exact ⟨l, T1, Φ 0, fun x m => v1 (h1 ((o1.trans inf_le_right) m)), ko, (gu_of_rk curveTower_RK p _ Q hp ⟨.id _⟩ _ T ⟨.id _⟩ le l).1, (w 0).1, (w 0).2.1⟩
theorem tt_of : TT := tt_holds
end ProPGrothendieck.MotivicMarkedExtensions.W
