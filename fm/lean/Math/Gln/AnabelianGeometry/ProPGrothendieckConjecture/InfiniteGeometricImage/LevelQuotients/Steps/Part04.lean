import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.TowerLevels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.Steps.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.SmallAdditiveMap

noncomputable section
namespace ProPGrothendieck.SO.M
open Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃ ProPGrothendieck.IR
theorem markedArithmeticCurveCriterion_of_familyOfFiniteOrbit (l1 : A.L1) (p1 : P1) (k6 : IR.K6) (fa : SingleIrreducibleLayer.ForallTranscendenceBasisSetting fun r _ _ f _ _ => r → f) (xx : OneExponentOnOpenPart) (nf : FamilyOfFiniteOrbit) (lv : ExistsDeepLevels₂) (hx : MarkExponentIsMultiplier) (tq : InfiniteOrderOffCusps) (b0 : B0) (a1 : A1) (a3 : A3) : MarkedArithmeticCurveCriterion := by
  rintro p _ k _ _ _ hp hc Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π rfl rfl cj ij cπ sπ hk ur g n a b x ms pro kp inf
  have : T2Space Q := .of_injective_continuous ij cj
  have pp : AbsoluteGrothendieck.SecondMomentDistributions.ProP p Q := fun U o _ => pro ⟨U, o⟩
  obtain ⟨Y, i, i', r, t, o, db, one⟩ := MarkedSurfaceGroups.doubleExists_holds p Q g n a b x hp pp ms
  have H := fun ar : A0 j π (⋃₀ MarkedSurfaceGroups.In x) => exists_padicInertia_level_iff xx nf lv hx tq b0 a1 a3 p k hp Ω Q E _ A _ j π rfl rfl cj ij cπ sπ hk ur g n a b x ms pro kp (by
      rwa [show (Ge _).comap π = ⊤ from eq_top_iff.2 fun e _ => ProPGrothendieck.AbsoluteGenusZero.algEquiv_mem_geometricGroup (π e), Subgroup.relIndex_top_right]) fun v u cv _ hu e _ => by
    let M : MarkedSurfaceGroups.MarkedGroupWithDouble p := ⟨Q, g, n, a, b, x, u, Y, i, i', r, t, o, pp, ms, fun c => ⟨(hu c).1, (hu c).2.1⟩, db, one⟩
    obtain ⟨⟨Ω₀, _, _, _, L, C, h, mc⟩, N, lv⟩ := lv p M
    obtain ⟨-, _, _, _, _, T₀, -, ty, -⟩ := exists_tower_placeStabilizers_eq (κ := PadicAlgCl p) (R := fun _ _ => False) curveTower_F0 hp (Set.mem_singleton p) ⟨.id _⟩ ⟨Ω₀, _, _, ‹_›, L, C, Algebra.ofId _ _, h, mc, fun _ _ _ _ => False.elim⟩
    obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j ij (hk ▸ inferInstance)
    have kc : ∀ e, Continuous (κ e) := fun e => (OpenSubgroupCriterionFirstCase.continuous_action_of_conj_embedding cj ij hκ).comp (.prodMk_right e)
    have kq : IsStableUnderAction κ (⋃₀ MarkedSurfaceGroups.In x) := fun e y m => let ⟨_, a, b⟩ := kp e y m; ij (b.trans (hκ e y).symm) ▸ a
    obtain ⟨O, le, cr⟩ := exists_characteristic_level_le ms pp N
    obtain ⟨l, rfl⟩ := lv O le
    have ko : IsStableUnderAction κ l.O := fun e => cr.2 _ (kc e)
    obtain ⟨α, ha⟩ := exists_action_on_level₂ l kc kq ko
    obtain ⟨m, w, m0⟩ := (((mapClusterPt_one_atTop_pow e).frequently (eventually_all.2 fun c => (hu c).2.2)).and_eventually (eventually_ne_atTop 0)).exists
    choose τ w using w
    exact .of_pow (map_pow v e m ▸ ((nl_of_iv_of_towers l1 hc Ω Q E _ A _ j π rfl rfl cj ij cπ sπ hk ur (tg_top_and_center_trivial_of_ty ty).1 (tg_top_and_center_trivial_of_ty ty).2 _ κ l α hκ kq cr fun e => (ha e).2).1 ar).1 fa (e ^ m) _
      ⟨(ha _).1, hx p M l _ _ τ _ ⟨kc _, fun c => ij ((hκ _ _).trans (w c))⟩ (fun y => ⟨fun s => by simpa using ko (e ^ m)⁻¹ _ s, ko _ y⟩) (((ha _).2 _).2 rfl)⟩) m0
  choose _ u cu u1 _ using fun c => AbsoluteGrothendieck.MarkedGraphOfGroups.exists_padicPower pp (x c) 1
  have rf := (lv p ⟨Q, g, n, a, b, x, u, Y, i, i', r, t, o, pp, ms, fun c => ⟨cu c, u1 c⟩, db, one⟩).1
  replace p1 := p1 p k hp hc {p} rfl Ω Q E _ A _ j π rfl rfl cj ij cπ sπ hk ur _ rf kp
  exact ⟨fun gm => have ar : A0 j π (⋃₀ MarkedSurfaceGroups.In x) := (k6 p {p} k hp rfl hc Ω Q E _ A _ j π rfl rfl cj ij cπ sπ hk ur _ rf kp gm).1.imp fun _ b s σ u v => (b s σ u v).imp fun _ w => ⟨⟨w.1, w.2.2.2⟩, w.2.1⟩
    ⟨ar, (H ar).2.2.1 (p1.2 ⟨gm, (H ar).2.1⟩).2⟩, fun ⟨ar, nc⟩ => (p1.1 ⟨ar, (H ar).2.2.2 nc⟩).1⟩
end ProPGrothendieck.SO.M
