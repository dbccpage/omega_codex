import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CuspidalActionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.FixedField
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.EqualGenusRamification
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.LevelGenus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.LevelActionKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.CurveTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.QuotientTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.TwistedConstants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.ExtensionAndLimit
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.EquivariantFixedFields
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.Fibres

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃
def extensionWithLargerKernel {Q k F E : Type} [Group Q] [TopologicalSpace Q] [Field k] [Field F] [Algebra F k] [Group E] [TopologicalSpace E] (j : Q →* E) (π : E →* (k ≃ₐ[F] k)) (κ : E →* MulAut Q) : Prop :=
  Continuous j ∧ Function.Injective j ∧ Continuous π ∧ IsOpen (π.range : Set (k ≃ₐ[F] k)) ∧ j.range ≤ π.ker ∧ ∀ e q, j (κ e q) = e * j q * e⁻¹
def forallExtensions (T : ∀ (p : ℕ) [Fact p.Prime] (k Q F E : Type) [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [Field F] [Algebra F k] [Group E] [TopologicalSpace E],
    (Q →* E) → (E →* (k ≃ₐ[F] k)) → (E →* MulAut Q) → Prop) : Prop := TowerLevels₃.ForAllFieldsAndGroups fun p _ k Q _ _ _ _ _ _ => ∀ (F E : Type) [Field F] [Algebra F k] [Algebra.IsAlgebraic F k] [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] j π κ, IsSubPadic p F → extensionWithLargerKernel j π κ → T p k Q F E j π κ
def levelMaps : Prop := forallExtensions fun p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ π κ => ∀ J (l l' : ProPLevel p J) T T' e, TowerLevels₃.IsStableUnderAction κ J → TowerLevels₃.IsStableUnderAction κ l.O → TowerLevels₃.IsStableUnderAction κ l'.O → l'.O ≤ l.O → l.ActsOnLevelTowerNearOne π κ T → l'.ActsOnLevelTowerNearOne π κ T' →
  ∃! θ : T.KK →+* T'.KK, (∀ c, θ (algebraMap _ _ c) = algebraMap _ _ (π e c)) ∧ ∀ (u : l.O.toSubgroup) (v : l'.O.toSubgroup), v.1 = κ e u → ∀ z, θ (T.af (l.q u) z) = T'.af (l'.q v) (θ z)
def extensionKernelTowerStatement : Prop := forallExtensions fun p _ k _ _ E _ _ _ _ _ _ _ _ _ j π κ => ∀ J (l : ℕ → ProPLevel p J) (T : ∀ n, BranchedGaloisCover k (l n).Y.Q), TowerLevels₃.IsStableUnderAction κ J → (∀ n, TowerLevels₃.IsStableUnderAction κ (l n).O ∧ (l (n + 1)).O ≤ (l n).O ∧ (l n).ActsOnLevelTowerNearOne π κ (T n)) →
  ∃ (Φ : ∀ n, E →* RingAut (T n).KK) (θ : ∀ n, (T n).KK →ₐ[k] (T (n + 1)).KK), ∀ n, IsSmoothSemilinearAction₂ π (Φ n) ∧ (l n).ActsOnLevelTower (T n) ((Φ n).comp j) ∧ ∀ e z, θ n (Φ n e z) = Φ (n + 1) e (θ n z)
theorem levelMaps_holds : levelMaps := by
  intro p _ k Q _ _ _ _ _ _ _ _ _ _ hk F E _ _ _ _ _ _ _ _ j π κ sp ⟨jc, ji, pc, po, _, hκ⟩ J l l' T T' e kj _ ko le on on'
  have kc : ∀ e, Continuous (κ e) := fun e => by
    rw [(jc.isClosedEmbedding ji).isInducing.continuous_iff]
    simp only [Function.comp_def, hκ]
    fun_prop
  have km : ∀ a b x, κ a (κ b x) = κ (a * b) x := fun a b x => by rw [map_mul]; rfl
  have : CompactSpace l.O.toSubgroup := isCompact_iff_compactSpace.1 l.O.isClosed.isCompact
  have : CompactSpace l'.O.toSubgroup := isCompact_iff_compactSpace.1 l'.O.isClosed.isCompact
  have : CompactSpace π.range := isCompact_iff_compactSpace.1 (isCompact_range pc)
  have om : IsOpenMap π := po.isOpenMap_subtype_val.comp (π.rangeRestrict.isOpenMap_of_sigmaCompact π.rangeRestrict_surjective (pc.subtype_mk _))
  let φ : l'.O.toSubgroup →* l.O.toSubgroup := ((κ e⁻¹ : Q →* Q).comp l'.O.toSubgroup.subtype).codRestrict _ fun v => le (ko _ _ v.2)
  have fc : Continuous φ := ((kc _).comp continuous_subtype_val).subtype_mk _
  let r : l'.Y.Q →* l.Y.Q := l'.q.liftOfSurjective l'.sur ⟨l.q.comp φ, fun v hv => show φ v ∈ l.q.ker from
    l.ker ▸ klA φ fc (fun x hx => kj _ _ hx) (l'.ker ▸ hv)⟩
  have hr : ∀ v, r (l'.q v) = l.q (φ v) := fun v => l'.q.liftOfRightInverse_comp_apply _ _ _ v
  have fe : ∀ (u : l.O.toSubgroup) (v : l'.O.toSubgroup), v.1 = κ e u → φ v = u := fun u v h => Subtype.ext (show κ e⁻¹ v.1 = u by rw [h, km]; simp)
  have rc : Continuous r := (l'.con.isClosedMap.isQuotientMap l'.con l'.sur).continuous_iff.2 (by rw [show r ∘ l'.q = l.q ∘ φ from funext hr]; exact l.con.comp fc)
  have ro : IsOpen (r.range : Set l.Y.Q) := Subgroup.isOpen_mono (H₁ := (l'.O.toSubgroup.subgroupOf _).map l.q)
    (fun _ ⟨u, hu, h⟩ => ⟨l'.q ⟨κ e u, ko _ _ hu⟩, by rw [hr, fe u _ rfl, h]⟩) (l.q.isOpenMap_of_sigmaCompact l.sur l.con _ (l'.O.isOpen.preimage continuous_subtype_val))
  refine (existsUnique_congr fun θ => and_congr_right fun _ => ⟨fun h u v w z => ?_, fun h v z => ?_⟩).1
    (existsUnique_equivariant_tower_hom (a := tp l.Y.a) (b := tp l.Y.b) ⟨l.Y.odd, fun N hN _ => l.Y.pro ⟨N, hN⟩, surfaceSystem_top_of_isProPSurfaceGroup l.Y.sf⟩ hk sp T T' on.1 r rc ro (π e) fun B B' => ?_)
  · rw [← h, hr, fe u v w]
  · obtain ⟨v, rfl⟩ := l'.sur v
    rw [hr]
    exact h _ v (show v.1 = κ e (κ e⁻¹ v.1) by rw [km]; simp) z
  obtain ⟨U, hU⟩ := on.2 B
  obtain ⟨U', hU'⟩ := on'.2 B'
  obtain ⟨c, hc⟩ := (mem_nhds_one_galois_iff_exists_finset _).1 ((om _ ((U.isOpen.preimage (f := fun x => e⁻¹ * x * e) (by fun_prop)).inter U'.isOpen)).mem_nhds
    ⟨1, ⟨show e⁻¹ * 1 * e ∈ U by simp [one_mem], one_mem U'⟩, map_one π⟩)
  refine ⟨c, fun s hs => ?_⟩
  obtain ⟨d, ⟨d1, d2⟩, rfl⟩ := hc s hs
  obtain ⟨τ, μ, o, w⟩ := hU _ d1
  obtain ⟨τ', μ', o', w'⟩ := hU' _ d2
  refine ⟨τ, τ', μ, μ', by rwa [← map_inv, ← map_mul, ← map_mul], o', fun v => ?_⟩
  obtain ⟨v, rfl⟩ := l'.sur v
  rw [← w' v ⟨κ d v, ko _ _ v.2⟩ rfl, hr, hr]
  exact w _ _ (show κ e⁻¹ (κ d v.1) = κ (e⁻¹ * d * e) (κ e⁻¹ v.1) by rw [km, km, mul_inv_cancel_right])
theorem extensionKernelTowerStatement_holds : extensionKernelTowerStatement := by
  intro p _ k Q _ _ _ _ _ _ _ _ _ hp hk F E _ _ _ _ _ _ _ _ j π κ sp ex J l T kj h
  have H := levelMaps_holds p k Q hp hk F E j π κ sp ex J
  choose φ h1 h2 using fun n e => H (l n) (l n) (T n) (T n) e kj (h n).1 (h n).1 le_rfl (h n).2.2 (h n).2.2
  choose θ t1 t2 using fun n e => H (l n) (l (n + 1)) (T n) (T (n + 1)) e kj (h n).1 (h (n + 1)).1 (h n).2.1 (h n).2.2 (h (n + 1)).2.2
  have m : ∀ n e e', (φ n e).comp (φ n e') = φ n (e * e') := fun n e e' => h2 n _ _ ⟨fun c => by rw [RingHom.comp_apply, (h1 n e').1, (h1 n e).1, map_mul]; rfl, fun u v hv z => by
    rw [RingHom.comp_apply, (h1 n e').2 u ⟨_, (h n).1 e' _ u.2⟩ rfl, (h1 n e).2 _ v (by rw [hv, map_mul]; rfl)]; rfl⟩
  have pj : ∀ q, π (j q) = 1 := fun q => ex.2.2.2.2.1 ⟨q, rfl⟩
  have a : ∀ n (u : (l n).O.toSubgroup), ((T n).af ((l n).q u) : _ →+* _) = φ n (j u) := fun n u => h2 n _ _ ⟨fun c => by rw [pj]; exact (T n).lin.1 _ c, fun w v hv z => by
    have : v = u * w * u⁻¹ := Subtype.ext (ex.2.1 (by rw [hv, ex.2.2.2.2.2]; simp))
    show ((T n).af _ * (T n).af _) z = ((T n).af _ * (T n).af _) z
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, this, inv_mul_cancel_right]⟩
  have o : ∀ n z, φ n 1 z = z := fun n z => by have := a n 1; rw [map_one, map_one, OneMemClass.coe_one, map_one] at this; rw [← this]; rfl
  have m' : ∀ n e e' z, φ n e (φ n e' z) = φ n (e * e') z := fun n e e' z => RingHom.congr_fun (m n e e') z
  let Φ : ∀ n, E →* RingAut (T n).KK := fun n => MonoidHom.mk' (fun e => { φ n e with
      invFun := φ n e⁻¹
      left_inv := fun y => (m' n _ _ y).trans (by rw [inv_mul_cancel, o])
      right_inv := fun y => (m' n _ _ y).trans (by rw [mul_inv_cancel, o]) }) fun e e' => RingEquiv.ext fun z => (m' n e e' z).symm
  refine ⟨Φ, fun n => ⟨θ n 1, fun c => by simpa using (t1 n 1).1 c⟩, fun n => ⟨⟨fun e => (h1 n e).1, fun z => ?_⟩, ⟨(h n).2.2.1, fun d c => ((h1 n _).1 c).trans (by rw [pj]; rfl),
    fun u => RingEquiv.ext fun z => (RingHom.congr_fun (a n u) z).symm⟩, fun e z => ?_⟩⟩
  · obtain ⟨U, hU⟩ := (h n).2.2.2 {z}
    refine Subgroup.isOpen_mono (H₁ := U.toSubgroup) (H₂ := (MulAction.stabilizer (RingAut (T n).KK) z).comap (Φ n)) (fun e he => ?_) U.isOpen
    obtain ⟨τ, c, b, i⟩ := hU e he
    exact (RingHom.congr_fun (h2 n e (τ : _ →+* _) ⟨b.1, fun u v hv y => (b.2.1 _ y).trans (by rw [i u v hv]; rfl)⟩) z).symm.trans (b.2.2 z (Finset.mem_singleton_self z))
  · have e1 := t2 n e ((θ n 1).comp (φ n e)) ⟨fun c => by rw [RingHom.comp_apply, (h1 n e).1, (t1 n 1).1, map_one]; rfl, fun u v hv y => by
      rw [RingHom.comp_apply, (h1 n e).2 u ⟨v, (h n).2.1 v.2⟩ hv, (t1 n 1).2 _ v (by simp)]; rfl⟩
    have e2 := t2 n e ((φ (n + 1) e).comp (θ n 1)) ⟨fun c => by rw [RingHom.comp_apply, (t1 n 1).1, (h1 _ e).1, map_one]; rfl, fun u v hv y => by
      have mu : u.1 ∈ (l (n + 1)).O := by have := (h (n + 1)).1 e⁻¹ _ v.2; rw [hv] at this; simpa using this
      rw [RingHom.comp_apply, (t1 n 1).2 u ⟨u, mu⟩ (by simp), (h1 _ e).2 _ v hv]; rfl⟩
    exact RingHom.congr_fun (e1.trans e2.symm) z
theorem levelsDetermineUnderLargerGroup_holds : ProPGrothendieck.IR.LevelsDetermineUnderLargerGroup := by
  intro p _ k Q _ _ _ _ _ _ _ _ _ hp hk F E _ _ _ _ _ _ _ _ j π κ P 𝓘 sp x1 x2 x3 x4 x5 x6 hP ⟨Ω, _, _, _, M, D, h', mc⟩ kp on
  have ex : extensionWithLargerKernel j π κ := ⟨x1, x2, x3, x4, x5, x6⟩
  obtain ⟨-, k₀, _, _, _, T₀, h0, ty, rfl⟩ := exists_tower_placeStabilizers_eq (k := PadicAlgCl p) (κ := PadicAlgCl p) (R := fun _ _ => False) curveTower_F0 hp hP ⟨.id _⟩
    ⟨Ω, _, _, inferInstance, M, D, Algebra.ofId _ _, h', mc, fun _ _ _ _ o => o.elim⟩
  have G := gu_of_rk curveTower_RK p k Q hp hk k₀ T₀ h0 (lv_of_f0 curveTower_F0 p k₀ Q hp h0 P T₀ ty)
  obtain ⟨C, -, -, c3⟩ := exists_antitone_characteristic_openNormal_basis (tg_top_and_center_trivial_of_ty ty).1
  choose f f1 f2 using on
  obtain ⟨l, l1, l2⟩ : ∃ l : ℕ → ProPLevel p (⋃₀ PlaceStabilizers k₀ T₀.af), (∀ n, ∃ U, l n = f U) ∧ ∀ n, l (n + 1) = f ((l n).O.toOpenSubgroup ⊓ (C n).toOpenSubgroup) :=
    ⟨fun n => n.rec (f ⊤) fun n l => f (l.O.toOpenSubgroup ⊓ (C n).toOpenSubgroup), fun n => n.casesOn ⟨_, rfl⟩ fun _ => ⟨_, rfl⟩, fun _ => rfl⟩
  have l3 : ∀ n, (l (n + 1)).O.toOpenSubgroup ≤ (l n).O.toOpenSubgroup ⊓ (C n).toOpenSubgroup := fun n => (congrArg (·.O.toOpenSubgroup) (l2 n)).trans_le (f1 _)
  have ko : ∀ n, TowerLevels₃.IsStableUnderAction κ (l n).O := fun n => let ⟨U, e⟩ := l1 n; e ▸ (f2 U).1
  have an : ∀ m n, m ≤ n → (l n).O ≤ (l m).O := antitone_nat_of_succ_le (f := fun n => (l n).O) fun n x hx => (l3 n hx).1
  have cf : ∀ U : OpenSubgroup Q, ∃ n, (l n).O.toSubgroup ≤ U := fun U => let ⟨n, a⟩ := c3 U; ⟨n + 1, fun x hx => a (l3 n hx).2⟩
  choose T hT using fun n => show ∃ T : BranchedGaloisCover k (l n).Y.Q, (l n).ActsOnLevelTowerNearOne π κ T from let ⟨U, e⟩ := l1 n; e ▸ (f2 U).2
  obtain ⟨Φ, θ, h⟩ := extensionKernelTowerStatement_holds p k Q hp hk F E j π κ sp ex _ l T kp fun n => ⟨ko n, an _ _ n.le_succ, hT n⟩
  obtain ⟨L, _, _, Ψ, i, i1, i2⟩ := curveTower_LM k E _ Φ θ fun n => (h n).2.2
  have fi : ∀ n z e, Ψ e (i n z) = i n z ↔ Φ n e z = z := fun n z e => by rw [← (i1 n z).2]; exact (i n).injective.eq_iff
  have sl : IsSmoothSemilinearAction₂ π Ψ := ⟨fun e c => by rw [← (i 0).commutes, ← (i1 0 _).2, (h 0).1.1, (i 0).commutes], fun y => by obtain ⟨n, z, rfl⟩ := i2 y; simp only [fi]; exact (h n).1.2 z⟩
  have li : ProfiniteSurfaceGroupLocal.Lin k (Ψ.comp j) := ⟨fun d c => by rw [← (i 0).commutes]; exact (fi 0 _ _).2 ((h 0).2.1.2.1 d c), fun z => (sl.2 z).preimage ex.1⟩
  have ij : Function.Injective (Ψ.comp j) := (injective_iff_map_eq_one _).2 fun d hd => by
    by_contra n
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := d)) (Ne.symm n)
    obtain ⟨m, hm⟩ := cf U.toOpenSubgroup
    obtain ⟨u, rfl, -⟩ := (G (l m)).1 d (induces_conj_id_of_acts_trivially (h m).2.1 (RingEquiv.ext fun z => (fi m z _).1 (RingEquiv.congr_fun hd _)))
    exact hU (hm u.2) rfl
  have dn : ∀ n m z, (∀ d ∈ (l n).O, Φ m (j d) z = z) → ∃ w, i n w = i m z := fun n m => by
    rcases le_total m n with a | a
    · rintro z -
      induction n, a using Nat.le_induction with
      | base => exact ⟨z, rfl⟩
      | succ n a ih => exact ih.elim fun w hw => ⟨θ n w, (i1 n w).1.trans hw⟩
    · induction m, a using Nat.le_induction with
      | base => exact fun z _ => ⟨z, rfl⟩
      | succ m a ih =>
        intro z hz
        obtain ⟨w, hw⟩ := surjective_of_gn_of_two_le (fixedFieldRestriction₂ (h m).2.1.2.1 (θ m) (fun d => (h m).2.2 (j d)) (l m).O.toSubgroup) ((G _).2.2 _ _ _ _ (h m).2.1 le_rfl (G _).2.1)
          ((G _).2.2 _ _ _ _ (h (m + 1)).2.1 (an _ _ m.le_succ) (G _).2.1) (l m).Y.sf.1 ⟨z, subset_adjoin _ _ fun d hd => hz d (an _ _ a hd)⟩
        obtain rfl : θ m w = z := congrArg Subtype.val hw
        rw [(i1 m _).1]
        exact ih w fun d hd => (θ m).injective (((h m).2.2 _ _).trans (hz d hd))
  have gn : ∀ (U : OpenSubgroup Q) n, IsFunctionFieldOfGenus k₀ (fx k₀ T₀.af U) n → IsFunctionFieldOfGenus k (fx k (Ψ.comp j) U) n := fun U g a => by
    obtain ⟨n, b⟩ := cf U
    refine (gn_iff_of_surjective (fixedFieldRestriction₂ (h n).2.1.2.1 (i n) (fun d z => (i1 n z).2 (j d)) U) fun y => ?_).1 ((G _).2.2 _ _ _ _ (h n).2.1 b a)
    obtain ⟨m, z, e⟩ := i2 y
    have f := (mem_fx_iff li.1).1 y.2
    obtain ⟨w, hw⟩ := dn n m z fun d hd => (fi m z _).1 (e ▸ f d (b hd))
    exact ⟨⟨w, subset_adjoin _ _ fun d hd => (fi n w _).1 (by rw [hw, e]; exact f d hd)⟩, Subtype.ext (hw.trans e)⟩
  obtain ⟨r1, r2⟩ := curveTower_CM fx_holds₂ gs_holds₂ p k Q hp hk k₀ L T₀ _ li ij gn
  refine ⟨⟨L, _, li, ij, T₀.curveCondition.imp (gn ⊤), T₀.ram.elim fun S a => (r1 S a).imp fun _ b => b.2⟩, Ψ, ?_, r2, sl, rfl⟩
  rcases ty with ⟨g, a, b, s, f⟩ | ⟨r, s, n, S, a, b, c, d⟩
  · obtain ⟨S, c, d⟩ := r1 ∅ fun O x n m => absurd (f.2 O x m) n
    obtain rfl := Finset.card_eq_zero.1 c
    exact .inl ⟨g, a, b, s, gn ⊤ g f.1, fun O x m => by_contra fun n => by simpa using d O x n m⟩
  · obtain ⟨S', e, f⟩ := r1 S d
    exact .inr ⟨r, s, n, S', gn ⊤ n a, Finset.card_pos.1 (e ▸ b.card_pos), e ▸ c, f⟩
end ProPGrothendieck.IR
