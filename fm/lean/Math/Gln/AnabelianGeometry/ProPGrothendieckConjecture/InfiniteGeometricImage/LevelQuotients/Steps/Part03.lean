import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.InfiniteOuterImageStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.ClassStabilizer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Levels.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.Part01.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.Part02.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.CyclotomicCharacter.InfiniteImage

noncomputable section
namespace ProPGrothendieck.SO.M
open Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃ ProPGrothendieck.IR
theorem infiniteOuterImage_of_markedPointsCurveCriterion (mk : MarkedPointsCurveCriterion) (lv : ExistsDeepLevels₂) (a1 : A1) (a3 : A3) : InfiniteOuterImageStatement := by
  rintro p _ K _ hp sK Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π rfl rfl cj ij cπ sπ hk ur g n a b x u ms pro hu inf
  refine mk p K hp sK Ω Q E _ A _ j π rfl rfl cj ij cπ sπ hk ur g n a b x u ms pro hu (by_contra fun z => ?_)
  have : CharZero K := by
    obtain ⟨L, _, _, -, ⟨f⟩⟩ := sK
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L).injective
    exact f.charZero
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : T2Space Q := .of_injective_continuous ij cj
  have : j.range.Normal := hk ▸ inferInstance
  let φ := MonoidHom.ofInjective ij
  obtain ⟨κ, hκ⟩ : ∃ κ : E →* MulAut Q, ∀ e q, j (κ e q) = e * j q * e⁻¹ :=
    ⟨(MulAut.congr φ.symm).toMonoidHom.comp MulAut.conjNormal, fun e q => congrArg Subtype.val (φ.apply_symm_apply (MulAut.conjNormal e (φ q)))⟩
  have ex : TowerLevels₃.IsGaloisExtensionBy j π κ := ⟨cj, ij, cπ, by rw [MonoidHom.range_eq_top.2 sπ]; exact isOpen_univ, hk, hκ⟩
  have kc := continuous_action_of_isGaloisExtensionBy ex
  have pp : AbsoluteGrothendieck.SecondMomentDistributions.ProP p Q := fun U o _ => pro ⟨U, o⟩
  obtain ⟨Y, i, i', r, t, o, db, one⟩ := MarkedSurfaceGroups.doubleExists_holds p Q g n a b x hp pp ms
  let M : MarkedSurfaceGroups.MarkedGroupWithDouble p := ⟨Q, g, n, a, b, x, u, Y, i, i', r, t, o, pp, ms, fun c => ⟨(hu c).1, (hu c).2.1⟩, db, one⟩
  choose τ bY using fun e => show ∃ τ, M.RaisesMarksToPower (κ e) (cyclotomicCharacter Ω p (π e).toRingEquiv) τ from let ⟨τ, w⟩ := Classical.skolem.1 fun c => (hu c).2.2 e; ⟨τ, kc e, fun c => ij ((hκ _ _).trans (w c))⟩
  have kq : IsStableUnderAction κ (⋃₀ MarkedSurfaceGroups.In x) := fun e => MarkedSurfaceGroups.map_mem_sUnion_In_of_By M (bY e)
  obtain ⟨rf, N₀, lv⟩ := lv p M
  have cκ : Continuous fun z : E × Q => κ z.1 z.2 := (cj.isClosedEmbedding ij).isInducing.continuous_iff.2 (by simp only [Function.comp_def, hκ]; fun_prop)
  obtain ⟨N₁, a1⟩ := a1 p M
  have gm : ∀ e, e ∈ (Ge _).comap π ↔ ∀ s, IsAlgebraic K s → π e s = s := fun e => mem_Ge_iff_fixes_algebraic _ _
  generalize eG : (Ge _).comap π = G at *
  have : CompactSpace G := isCompact_iff_compactSpace.1 (IsClosed.isCompact (by
    rw [show (G : Set E) = {e | ∀ s, IsAlgebraic K s → π e s = s} from Set.ext gm, Set.ofPred_forall]
    exact isClosed_iInter fun s => by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun _ => ((MulAction.stabilizer _ s).isClosed_of_isOpen (stabilizer_isOpen_of_isIntegral s)).preimage cπ))
  have jG : ∀ q, j q ∈ G := fun q => (gm _).2 fun s _ => by rw [show π (j q) = 1 from hk.ge ⟨_, rfl⟩]; rfl
  have b1 : ∀ e : G, M.RaisesMarksToPower (κ e) 1 (τ e) := fun e => (MarkedSurfaceGroups.cyclotomicCharacter_eq_one_iff (π e).toRingEquiv).2 (fun k s d => (gm e).1 e.2 s (.of_pow (pow_pos (Fact.out : p.Prime).pos k) (d ▸ isAlgebraic_one))) ▸ bY e
  have := isGalois_of_isAlgClosed_of_charZero (adjoin K (A : Set Ω))
  refine a3 p M G _ (j.codRestrict G jG) (κ.comp G.subtype) (π.comp G.subtype) (cj.subtype_mk _) (fun _ _ e => ij (congrArg Subtype.val e)) (cπ.comp continuous_subtype_val)
    (SetLike.ext fun e => ⟨fun m => (hk.le m).imp fun _ => Subtype.ext, fun ⟨q, m⟩ => hk.ge ⟨q, congrArg Subtype.val m⟩⟩) (fun e q => Subtype.ext (hκ e q)) (fun e => ⟨_, b1 e⟩) (fun N => ?_) ?_
  · obtain ⟨O, le, cr⟩ := exists_characteristic_level_le ms pp (N ⊓ N₀ ⊓ N₁)
    obtain ⟨l, rfl⟩ := lv O fun y m => (le m).1.2
    have ko : IsStableUnderAction κ l.O := fun e => cr.2 _ (kc e)
    obtain ⟨α, ha⟩ := exists_action_on_level₂ l kc kq ko
    have fi : ((MulAut.conj.range.comap α).subgroupOf G).FiniteIndex := ⟨fun w => z ⟨l, (hasInfiniteOuterImageOnLevel_iff π fun e d => (inducesOnLevel_iff ij hκ e d).trans ((ha e).2 d)).2 ⟨cr, by rw [eG, ← Subgroup.relIndex_comap]; exact w⟩⟩⟩
    have cl : IsClosed {e : G | ∃ d : l.Y.Q, ∀ s : l.O.toSubgroup, l.q ⟨_, ko e _ s.2⟩ = d * l.q s * d⁻¹} := by
      convert isClosedMap_fst_of_compactSpace {w : G × l.Y.Q | ∀ s : l.O.toSubgroup, l.q ⟨_, ko w.1 _ s.2⟩ = w.2 * l.q s * w.2⁻¹} (by
        rw [Set.ofPred_forall]
        exact isClosed_iInter fun s => isClosed_eq (l.con.comp ((cκ.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_const)).subtype_mk _)) (by fun_prop)) using 1
      exact Set.ext fun e => ⟨fun ⟨d, w⟩ => ⟨(e, d), w, rfl⟩, fun ⟨w, c, d⟩ => ⟨w.2, d ▸ c⟩⟩
    have ac : ∀ e (s : l.O.toSubgroup), l.q ⟨_, ko e _ s.2⟩ = α e (l.q s) := fun e s => ((ha e).2 _).2 rfl s _ rfl
    refine ⟨_, fun y m => (le m).1.1, ?_⟩
    filter_upwards [(((MulAut.conj.range.comap α).subgroupOf G).isOpen_of_isClosed_of_finiteIndex (by
      convert cl using 1
      exact Set.ext fun e => ⟨fun ⟨d, w⟩ => ⟨d, fun s => (ac _ s).trans (DFunLike.congr_fun w _).symm⟩, fun ⟨d, w⟩ => ⟨d, MulEquiv.ext (l.sur.forall.2 fun s => (w s).symm.trans (ac _ s))⟩⟩)).mem_nhds (one_mem _),
      isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : G)) (P := fun e y => y⁻¹ * κ e y ∈ l.O) fun y _ => (l.O.isOpen.preimage (continuous_snd.inv.mul (cκ.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))).mem_nhds (by simp)] with e ⟨d, w⟩ c
    exact a1 l (fun y m => (le m).2) _ _ d (b1 e) (c · trivial) (((ha e).2 _).2 (congrArg _ w))
  rw [MonoidHom.range_comp, Subgroup.range_subtype, ← Subgroup.relIndex_comap]
  refine Subgroup.relIndex_eq_zero_of_le_left (fun e ⟨q, w⟩ => ?_) inf
  rw [← mul_inv_cancel_left (j q) e]
  refine Subgroup.mul_mem_sup ⟨q, rfl⟩ ?_
  rintro _ ⟨y, rfl⟩
  rw [eq_comm, ← mul_inv_eq_iff_eq_mul, mul_inv_rev, inv_inv, mul_assoc _ e, mul_assoc, ← mul_assoc (e * j y), ← hκ, ← w]
  simp [mul_assoc]
end ProPGrothendieck.SO.M
