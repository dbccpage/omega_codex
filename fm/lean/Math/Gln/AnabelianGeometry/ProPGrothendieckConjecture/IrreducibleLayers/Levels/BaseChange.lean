import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.HyperbolicCurveStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.CurveTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.FixedFieldCurve
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.ConstantsTransport
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.CompleteCurveTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.SignPullback
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.AutomorphismLifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.ConstantExtensionStabilizers.Main

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃ Filter Topology
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {k Q F E : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
  [TotallyDisconnectedSpace Q] [Field F] [Algebra F k] [Algebra.IsAlgebraic F k] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
  {j : Q →* E} {π : E →* (k ≃ₐ[F] k)} {𝓘 : Set (Set Q)}
omit [CompactSpace Q] [TotallyDisconnectedSpace Q] [IsTopologicalGroup E] [CompactSpace E] in
theorem exists_tower_with_action_of_Gm (hp : p ≠ 2) (η : k →+* Qb p) (j2 : Function.Injective j) (G : SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} 𝓘 j π) :
    ∃ (T : BranchedGaloisCover k Q) (Φ : E →* RingAut T.KK), TowerLevels₃.TowerHasGroupType p {p} T ∧ TowerLevels₃.PlaceStabilizers k T.af = 𝓘 ∧ TowerLevels₃.IsSmoothSemilinearAction₂ π Φ ∧ Φ.comp j = T.af := by
  obtain ⟨Ω, _, _, _, M, C, θ, h, i, H, i1, i2, i3, i4⟩ := G
  have ⟨hC, hc, hs, hk, _⟩ := H
  have : CharZero F := (algebraMap F k).charZero
  have : IsAlgClosed (algebraicClosure F Ω) := IsAlgClosure.isAlgClosed F
  have : CharZero (algebraicClosure F Ω) := charZero_of_injective_algebraMap (algebraMap F _).injective
  have := hC.2.2.2.1
  have := isGalois_of_isAlgClosed_of_charZero M
  have hn := Ge_normal₃ M
  obtain ⟨ι, hι⟩ := exists_algEquiv_algebraicClosure_eq_algHom θ
  obtain ⟨-, ⟨T0, e, hR⟩, -⟩ := ProSigmaSurfaceGroups.res_main F Ω M C hC {p} Q h hc hs hk.ge
  obtain ⟨y1, y2⟩ := (curveTower_F0 p {p} F Ω Q M C h hp rfl ⟨η.comp ι.symm.toRingEquiv.toRingHom⟩ hC hc hs hk.ge T0 e hR).1 𝓘 H
  obtain ⟨T, J, J1, J2⟩ := exists_branchedGaloisCover_transport_constants ι.symm.toRingEquiv T0
  let ε : T.KK →+* Ω := e.toRingHom.comp J.symm.toRingHom
  have e0 : ∀ z, ε (J z) = e z := fun z => congrArg e (J.symm_apply_apply z)
  have t1 : ∀ x, x ∈ Set.range ε ↔ ∀ s ∈ h.ker, s.1 x = x := fun x => Iff.trans ⟨fun ⟨z, a⟩ => ⟨_, a⟩, fun ⟨z, a⟩ => ⟨_, (e0 z).trans a⟩⟩ (hR.1 x)
  have t2 : ∀ s z, ε (T.af (h s) z) = s.1 (ε z) := fun s => J.surjective.forall.2 fun z => by rw [← J2, e0, e0, hR.2]
  have t3 : ∀ c, ε (algebraMap k _ c) = θ c := fun c => by
    rw [← hι, show algebraMap k T.KK c = J (algebraMap _ _ (ι c)) by simp [J1], e0, e.commutes]
    rfl
  have t0 : ∀ x, IsAlgebraic F x → x ∈ Set.range (ε.comp (algebraMap k T.KK)) := fun x a =>
    ⟨ι.symm ⟨x, mem_algebraicClosure_iff.2 a⟩, (t3 _).trans (by rw [← hι, ι.apply_symm_apply])⟩
  clear_value ε
  have k1 : ∀ (s : Ω ≃ₐ[M] Ω) w, s w ∈ Set.range ε → w ∈ Set.range ε := fun s w a => (t1 w).2 fun u m => s.injective (by
    simpa using (t1 _).1 a ⟨s * u.1 * s⁻¹, hn.conj_mem _ u.2 s⟩ (j2 (by simp [i3, ← i3 u, show h u = 1 from m])))
  choose ψ0 h0 using fun s : Ω ≃ₐ[M] Ω => exists_ringAut_restrict_range ε s.toRingEquiv fun w => ⟨k1 s w, fun a => k1 s⁻¹ _ (by simpa using a)⟩
  replace h0 : ∀ s z, ε (ψ0 s z) = s (ε z) := h0
  let ψ : (Ω ≃ₐ[M] Ω) →* RingAut T.KK := MonoidHom.mk' ψ0 fun s t => RingEquiv.ext fun z => ε.injective (by
    show _ = ε (ψ0 s (ψ0 t z))
    rw [h0, h0, h0]
    rfl)
  have k2 : i.ker ≤ ψ.ker := fun s m => RingEquiv.ext fun z => ε.injective ((h0 s z).trans ((t1 _).1 ⟨z, rfl⟩ ⟨s, (mem_Ge_iff_fixes_algebraic M s).2 fun x a => by
    obtain ⟨c, rfl⟩ := t0 x a
    show s (ε _) = ε _
    rw [t3, ← i4, show i s = 1 from m, map_one]
    rfl⟩ (j2 ((i3 _).trans (m.trans j.map_one.symm)))))
  have q := fun s => i.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv i2) ⟨ψ, k2⟩ s
  generalize i.liftOfRightInverse _ (Function.rightInverse_surjInv i2) ⟨ψ, k2⟩ = Φ at q
  replace q : ∀ s z, ε (Φ (i s) z) = s (ε z) := fun s z => by rw [q]; exact h0 s z
  refine ⟨T, Φ, towerHasGroupType_transport_constants _ J J1 J2 y1, (sb_transport_eq _ J J1 J2).trans y2.symm,
    ⟨i2.forall.2 fun s c => ε.injective (by rw [q, t3, t3, i4]), fun z => (i1.isClosedMap.isQuotientMap i1 i2).isOpen_preimage.1 ?_⟩,
    MonoidHom.ext (hs.forall.2 fun s => RingEquiv.ext fun z => ε.injective (by rw [MonoidHom.comp_apply, i3, q, t2]))⟩
  convert isOpen_stabilizer_algEquiv M (ε z) using 1
  exact Set.ext fun s => ε.injective.eq_iff.symm.trans (by rw [q]; rfl)
omit [IsTopologicalGroup E] [CompactSpace E] in
theorem Gm_base_change {k' F' E' : Type} [Field k'] [CharZero k'] [IsAlgClosed k'] [Field F'] [Algebra F' k'] [Algebra.IsAlgebraic F' k'] [Group E'] [TopologicalSpace E']
    [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E'] {j' : Q →* E'} {π' : E' →* (k' ≃ₐ[F'] k')} {κ} (hp : p ≠ 2) (sp : IsSubPadic p F') (ex : TowerLevels₃.IsGaloisExtensionBy j' π' κ) (su : Function.Surjective π')
    (j2 : Function.Injective j) (G : SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} 𝓘 j π) (ι : k →+* k') (f : E' →* E) (cf : Continuous f) (fj : ∀ q, f (j' q) = j q) (hz : ∀ e z, ι (π (f e) z) = π' e (ι z)) :
    SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} 𝓘 j' π' := by
  obtain ⟨η⟩ := (emb p k' F' sp).1
  obtain ⟨T, Φ, ty, rfl, sl, hΦ⟩ := exists_tower_with_action_of_Gm hp (η.comp ι) j2 G
  obtain ⟨U, J, x⟩ := bcx_holds k k' Q ι T
  obtain ⟨ty', sb⟩ := AbsoluteGenusZero.type_and_stabilizers_constant_extension hp ⟨η⟩ T U ty ι J x.cst x.eqv (x.gen ▸ le_top)
  have ind : ∀ P : U.KK → Prop, (∀ z, P (J z)) → (∀ c, P (algebraMap k' _ c)) → (∀ y z, P y → P z → P (y + z) ∧ P (y * z) ∧ P y⁻¹) → ∀ z, P z := fun P a b c z =>
    adjoin_induction (F := k') (s := Set.range J) (p := fun z _ => P z) (by rintro _ ⟨z, rfl⟩; exact a z) b (fun y z _ _ u v => (c y z u v).1) (fun y _ u => (c y y u u).2.2)
      (fun y z _ _ u v => (c y z u v).2.1) (x.gen.ge trivial)
  have un : ∀ a b : U.KK →+* U.KK, (∀ z, a (J z) = b (J z)) → (∀ c, a (algebraMap k' _ c) = b (algebraMap k' _ c)) → ∀ z, a z = b z := fun a b u v =>
    ind _ u v fun y z s t => by simp [s, t]
  choose τ h1 h2 using fun e => ((glu_holds₂ k k' Q ι T T U U J J x x).1 (Φ (f e)) (π (f e)).toRingEquiv (π' e).toRingEquiv (sl.1 _) (hz e)).exists
  replace h1 : ∀ e z, τ e (J z) = J (Φ (f e) z) := h1
  replace h2 : ∀ e c, τ e (algebraMap k' _ c) = algebraMap k' _ (π' e c) := h2
  have m : ∀ e d z, τ (e * d) z = τ e (τ d z) := fun e d => un _ ((τ e).comp (τ d)) (fun z => by simp [h1]) fun c => by simp [h2]
  have o : ∀ z, τ 1 z = z := un _ (.id _) (fun z => by simp [h1]) fun c => by simp [h2]
  let Ψ : E' →* RingAut U.KK := .mk' (fun e => .ofRingHom (τ e) (τ e⁻¹) (RingHom.ext fun z => (m ..).symm.trans (by simp [o])) (RingHom.ext fun z => (m ..).symm.trans (by simp [o])))
    fun e d => RingEquiv.ext (m e d)
  refine sb ▸ curveTower_FN curveTower_F0 p k' Q hp ⟨η⟩ F' E' j' π' κ sp ex su {p} U Ψ ty' ⟨h2, fun z => ?_⟩ (MonoidHom.ext fun q => RingEquiv.ext (un (τ (j' q)) (U.af q) (fun z => ?_) fun c => ?_))
  · refine Subgroup.isOpen_of_mem_nhds ((MulAction.stabilizer _ z).comap Ψ) (g := 1) (ind (fun z => ∀ᶠ e in 𝓝 1, τ e z = z) (fun z => ?_) (fun c => ?_) (fun y z s t => ?_) z)
    · filter_upwards [((sl.2 z).preimage cf).mem_nhds (by simp)] with e h
      rw [h1, show Φ (f e) z = z from h]
    · filter_upwards [(((isLocallyConstant_algEquiv_apply c).comp_continuous ex.2.2.1) {c}).mem_nhds (by simp)] with e h
      rw [h2, show π' e c = c from h]
    · refine ⟨?_, ?_, ?_⟩ <;> filter_upwards [s, t] with e s t <;> simp [s, t]
  · rw [h1, fj, show Φ (j q) = T.af q from DFunLike.congr_fun hΦ q, x.eqv]
    rfl
  · rw [h2, show π' (j' q) = 1 from ex.2.2.2.2.1.ge ⟨q, rfl⟩]
    exact (U.lin.1 q c).symm
end ProPGrothendieck.IR
