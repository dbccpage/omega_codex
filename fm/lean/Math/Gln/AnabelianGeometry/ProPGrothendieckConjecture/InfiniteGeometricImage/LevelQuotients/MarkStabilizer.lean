import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.ClassStabilizer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Levels.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.Part01.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.Part02.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.CyclotomicCharacter.InfiniteImage

noncomputable section
namespace ProPGrothendieck.SO.M
open Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃ ProPGrothendieck.IR
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
theorem mk_of (pk : GeometricOrbitsForPrimeSet) (nf : FamilyOfFiniteOrbit) (lv : ExistsDeepLevels₂) (hx : MarkExponentIsMultiplier) (tq : InfiniteOrderOffCusps) (b0 : B0) : MarkedPointsCurveCriterion := by
  rintro p _ K _ hp sK Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π rfl rfl cj ij cπ sπ hk ur g n a b x u ms pro hu ⟨l₀, iv⟩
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
  replace pk := pk p {p} K hp rfl sK Ω Q E _ A _ j π rfl rfl cj ij cπ sπ hk ur _ rf fun e y m => ⟨_, kq e y m, hκ e y⟩
  have cκ : Continuous fun z : E × Q => κ z.1 z.2 := (cj.isClosedEmbedding ij).isInducing.continuous_iff.2 (by simp only [Function.comp_def, hκ]; fun_prop)
  have mm : ∀ e y S, e * j y * e⁻¹ ∈ Subgroup.map j S ↔ κ e y ∈ S := fun e y S => by rw [← hκ, Subgroup.mem_map_iff_mem ij]
  have kj : ∀ q, κ (j q) = MulAut.conj q := fun q => MulEquiv.ext fun y => ij (by rw [hκ]; simp)
  refine ⟨fun c y my ny U => by_contra fun z => ?_, fun nc => (pk.1 fun U => by_contra fun z => ?_).1⟩
  · simp only [not_exists, not_and, not_forall, not_not, mm] at z
    obtain ⟨N, hN⟩ := tq p M y ny
    obtain ⟨l, le, ⟨cr, -⟩, -, f⟩ := pk.2 ⟨c, l₀, iv⟩ N.toOpenSubgroup
    have := l.O.toSubgroup.quotient_finite_of_isOpen cr.1
    obtain ⟨V, w⟩ := mk_op cκ y cr.1 (fun e => cr.2 _ (kc e)) (mem_of_superset (U.isOpen.mem_nhds U.one_mem) z)
    have m := l.O.toSubgroup.pow_index_mem y
    obtain ⟨e, v, d, d1, d2⟩ := f _ (hN l le ⟨_, m⟩ _ Subgroup.index_ne_zero_of_finite rfl) V
    obtain ⟨q, q1, q2⟩ := w e v
    replace q2 := pow_mem_cyc_pow q2 l.O.toSubgroup.index
    rw [← map_pow, conj_pow] at q2
    refine d2 (l.q ⟨q, q1⟩) ?_
    rw [← d1 _ ⟨_, cr.2 _ (kc e) _ m⟩ (hκ _ _), ← map_inv, ← map_mul, ← map_mul]
    refine mk_mp l.q l.con (self_mem_cyc₆ _) (IsInducing.subtypeVal.closure_eq_preimage_closure_image _ |>.ge (closure_mono ?_ q2))
    rintro _ ⟨k, rfl⟩
    exact ⟨_, ⟨k, rfl⟩, rfl⟩
  obtain ⟨α₀, a₀⟩ := exists_action_on_level₂ l₀ kc kq fun e => iv.1.2 _ (kc e)
  obtain ⟨y, my, ny, T, hT⟩ := b0 p M κ.range (by rintro _ ⟨q, rfl⟩; exact ⟨_, kj q⟩) (by rintro _ ⟨e, rfl⟩; exact ⟨_, _, bY e⟩) fun N => by
    obtain ⟨W, w⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one U.isOpen U.one_mem
    obtain ⟨O, le, cr⟩ := exists_characteristic_level_le ms pp (N ⊓ N₀ ⊓ (l₀.O ⊓ W))
    obtain ⟨l, rfl⟩ := lv O fun y m => (le m).1.2
    have ko : IsStableUnderAction κ l.O := fun e => cr.2 _ (kc e)
    obtain ⟨α, ha⟩ := exists_action_on_level₂ l kc kq ko
    have ad : ∀ e c, IR.InducesOnLevel j l e c ↔ c = α e := fun e d => (inducesOnLevel_iff ij hκ e d).trans ((ha e).2 d)
    have h2 := fun e c d => hx p M l _ _ _ c (bY e) (fun y => ⟨fun m => by simpa using ko e⁻¹ _ m, ko e y⟩) ((inducesOnLevel_iff ij hκ e c).1 d)
    have inf : MulAut.conj.range.relIndex (((Ge _).comap π).map α) = 0 := by
      have := ((hasInfiniteOuterImageOnLevel_iff π fun e d => (inducesOnLevel_iff ij hκ e d).trans ((a₀ e).2 d)).1 iv).2
      rw [← Subgroup.relIndex_comap] at this ⊢
      exact Subgroup.relIndex_eq_zero_of_le_left (comap_conj_range_le_of_deeper_level l₀ l (fun y m => (le m).2.1) ko (fun e => ((a₀ e).2 _).2 rfl) fun e => ((ha e).2 _).2 rfl) this
    have z' := fun f => z ⟨l, fun y m => w (le m).2.2, (hasInfiniteOuterImageOnLevel_iff π ad).2 ⟨cr, inf⟩, h2, f⟩
    simp only [ad, exists_eq_left, not_forall, not_exists, not_and, not_not, imp_false] at z'
    obtain ⟨y, y1, V, v⟩ := z'
    have : CompactSpace l.O.toSubgroup := isCompact_iff_compactSpace.1 l.O.isClosed.isCompact
    have ac : ∀ e (s : l.O.toSubgroup), l.q ⟨_, ko e _ s.2⟩ = α e (l.q s) := fun e s => ((ha e).2 _).2 rfl s _ rfl
    have gm : ∀ e, e ∈ (Ge _).comap π ↔ ∀ s, IsAlgebraic K s → π e s = s := fun e => mem_Ge_iff_fixes_algebraic _ _
    obtain ⟨S, s1, s2, s3, s4⟩ := nf p l.Y E α ((Ge _).comap π) V (((continuous_id.prodMap l.con).isClosedMap.isQuotientMap (continuous_id.prodMap l.con) (Function.surjective_id.prodMap l.sur)).continuous_iff.2
      ((l.con.comp ((cκ.comp (continuous_id.prodMap continuous_subtype_val)).subtype_mk _)).congr fun z => ac z.1 z.2))
      ⟨fun e m d => (gm _).2 fun s c => by simp [(gm e).1 m ((π d).symm s) (c.algHom ((π d).symm.restrictScalars K).toAlgHom)]⟩
      (by
        rw [show (((Ge _).comap π : Subgroup E) : Set E) = {e | ∀ s, IsAlgebraic K s → π e s = s} from Set.ext gm, Set.ofPred_forall]
        exact isClosed_iInter fun s => by
          rw [Set.ofPred_forall]
          exact isClosed_iInter fun _ => ((MulAction.stabilizer _ s).isClosed_of_isOpen (stabilizer_isOpen_of_isIntegral s)).preimage cπ)
      (by
        rintro _ ⟨q, rfl⟩
        obtain ⟨q, rfl⟩ := l.sur q
        exact ⟨j q, show π (j q) ∈ Ge _ by rw [show π (j q) = 1 from hk.ge ⟨_, rfl⟩]; exact one_mem _, MulEquiv.ext (l.sur.forall.2 fun s => by
          rw [← ac, MulAut.conj_apply, ← map_inv, ← map_mul, ← map_mul]; exact congrArg _ (Subtype.ext (DFunLike.congr_fun (kj q) s.1))) ⟩) inf
      (fun e m => ⟨(ha e).1, (MarkedSurfaceGroups.cyclotomicCharacter_eq_one_iff (π e).toRingEquiv).2 (fun k s d => (gm e).1 m s (.of_pow (pow_pos (Fact.out : p.Prime).pos k) (d ▸ isAlgebraic_one))) ▸ h2 e _ ((ad _ _).2 rfl)⟩) y y1 v
    exact ⟨l, fun y m => (le m).1.1, cr, S, s1, s2, s3, by rintro _ ⟨e, rfl⟩ s ⟨_, _⟩ rfl m; exact ac e s ▸ s4 e _ m⟩
  obtain ⟨H, c, h⟩ := mk_H cκ y (O := ⊤) isClosed_univ fun _ _ _ => trivial
  choose f f1 q f2 using fun e => hT _ ⟨e, rfl⟩
  have : Finite (E ⧸ H) := .of_injective (fun s => (⟨_, f1 s.out⟩ : T)) fun s s' w => by
    rw [← s.out_eq', ← s'.out_eq']
    have := mem_cyc_conj_iff₅.1 ((f2 s'.out).le (self_mem_cyc₆ _))
    rw [← show f s.out = f s'.out from congrArg Subtype.val w] at this
    exact QuotientGroup.eq.2 ((h _).2 ⟨κ s.out⁻¹ (q s'.out * (q s.out)⁻¹), trivial, by
      simpa [mul_assoc] using mk_mp (κ s.out⁻¹).toMonoidHom (kc _) (y := y) (by simpa using self_mem_cyc₆ y) ((f2 s.out).ge ((mem_cyc_conj_iff₅ (z := q s.out * ((q s'.out)⁻¹ * κ s'.out y * q s'.out) * (q s.out)⁻¹)).2 (by simpa [mul_assoc] using this)))⟩)
  have := H.finiteIndex_of_finite_quotient
  obtain ⟨e, m, w⟩ := nc y my ny ⟨H, H.isOpen_of_isClosed_of_finiteIndex c⟩
  obtain ⟨s, -, v⟩ := (h e).1 m
  exact w s ((mm _ _ _).2 (mem_cyc_conj_iff₅.2 v))
end ProPGrothendieck.SO.M
