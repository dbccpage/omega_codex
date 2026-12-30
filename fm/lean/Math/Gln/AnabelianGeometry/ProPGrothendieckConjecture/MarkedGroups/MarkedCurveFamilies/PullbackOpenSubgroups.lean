import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.MarkedCurveFamilies.FinitelyGeneratedCentreFree
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.Part02.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.Normaliser
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.ContinuousAutomorphisms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.QuotientActionSubgroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.Adjunction

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃ ProPGrothendieck.PadicSimpsonCocycles
open ProPGrothendieck.SenTheoryCharts (Qb)
theorem isOpen_map_of_isOpen_range {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] (f : G →* H) (c : Continuous f)
    (o : IsOpen (f.range : Set H)) (R : OpenSubgroup G) : IsOpen (R.toSubgroup.map f : Set H) := by
  have := Subgroup.finiteIndex_of_finite_quotient (H := R.toSubgroup)
  have : (R.toSubgroup.map f.rangeRestrict).FiniteIndex := ⟨ne_zero_of_dvd_ne_zero this.1 (Subgroup.index_map_dvd _ f.rangeRestrict_surjective)⟩
  convert o.isOpenMap_subtype_val _ (Subgroup.isOpen_of_isClosed_of_finiteIndex (R.toSubgroup.map f.rangeRestrict) (R.isClosed.isCompact.image (c.subtype_mk _)).isClosed) using 1
  ext s
  exact ⟨fun ⟨e, a, b⟩ => ⟨_, ⟨e, a, rfl⟩, b⟩, by rintro ⟨_, ⟨e, a, rfl⟩, rfl⟩; exact ⟨e, a, rfl⟩⟩
section
variable {p : ℕ} [Fact p.Prime] {M : MarkedGroupWithDouble p} (l : M.L)
def levelPullbackOpenSubgroup (N : OpenSubgroup l.Y.Q) : OpenSubgroup M.Q := ⟨(N.toSubgroup.comap l.q).map l.O.toSubgroup.subtype, l.O.isOpen.isOpenMap_subtype_val _ (N.isOpen.preimage l.con)⟩
theorem exists_mem_of_mem_levelPullbackOpenSubgroup {N : OpenSubgroup l.Y.Q} {x : M.Q} (h : x ∈ levelPullbackOpenSubgroup l N) : ∃ m : x ∈ l.O.toSubgroup, l.q ⟨x, m⟩ ∈ N := by
  obtain ⟨u, a, rfl⟩ := h
  exact ⟨u.2, a⟩
theorem exists_induced_mulAut_on_level (cn : DoubleOfMapProperties) {c v τ} (h : M.RaisesMarksToPower c v τ) (o : ∀ x, x ∈ l.O.toSubgroup ↔ c x ∈ l.O.toSubgroup) : ∃ c₁ : MulAut l.Y.Q, Continuous c₁ ∧ l.In c c₁ := by
  obtain ⟨φ, x, -⟩ := (((cn p M).2 _ _).1 _ h).1
  obtain ⟨-, t, -, h', -⟩ := (((cn p M).2 _ _).2 _ x).2.1
  have : CompactSpace l.O.toSubgroup := isCompact_iff_compactSpace.1 l.O.isClosed.isCompact
  obtain ⟨c₁, e⟩ := SurfaceActionLimitTower.J.exists_mulAut_induced_of_surjective l.q l.sur { c.toEquiv.subtypeEquiv o with map_mul' := fun a b => Subtype.ext (map_mul c _ _) } fun u =>
    ⟨fun k => (congrArg l.q (Subtype.ext (c.symm_apply_apply u).symm)).trans (level_map_eq_one_of_level_eq_one l l c⁻¹.toMonoidHom h'.1 (map_mem_sUnion_In_of_By M h') (fun x m => (o _).2 ((c.apply_symm_apply x).symm ▸ m)) _ k),
      level_map_eq_one_of_level_eq_one l l c.toMonoidHom h.1 (map_mem_sUnion_In_of_By M h) (fun x => (o x).1) u⟩
  exact ⟨c₁, (l.con.isClosedMap.isQuotientMap l.con l.sur).continuous_iff.2 ((l.con.comp ((h.1.comp continuous_subtype_val).subtype_mk _)).congr e), fun u v k => (congrArg l.q (Subtype.ext k)).trans (e u)⟩
theorem hom_eq_of_eq_on_level (O : OpenSubgroup l.Y.Q) (C : OpenSubgroup M.Q) (le : C ≤ levelPullbackOpenSubgroup l O) {a b : MulAut M.Q} {a' b' : MulAut l.Y.Q} (ha : l.In a a') (hb : l.In b b') (ka : ∀ x ∈ C, a x ∈ C) (kb : ∀ x ∈ C, b x ∈ C)
    (h : ∀ F : M.Q → ℂ_[p], SurfaceGroupOuterActions.C.IsZeroExtendedHom C.toSubgroup F → ∀ y, F (a y) = F (b y)) {f : l.Y.Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 f) {u} (ma : a' u ∈ O) (mb : b' u ∈ O) : f (a' u) = f (b' u) := by
  classical
  have ad : ∀ x ∈ O, ∀ y ∈ O, f (x * y) = f x + f y := fun x m y n => by simpa using (z.2.2.2 x m y n).2
  have pw : ∀ x ∈ O, ∀ n : ℕ, f (x ^ n) = n * f x := fun x m n => by
    induction n with
    | zero => simpa using ad 1 (one_mem _) 1 (one_mem _)
    | succ n ih => rw [pow_succ, ad _ (pow_mem m n) _ m, ih]; push_cast; ring
  obtain ⟨F, e, e0⟩ : ∃ F : M.Q → ℂ_[p], (∀ y (m : y ∈ C), F y = f (l.q ⟨y, (exists_mem_of_mem_levelPullbackOpenSubgroup l (le m)).1⟩)) ∧ ∀ y ∉ C, F y = 0 :=
    ⟨fun y => if m : y ∈ C then f (l.q ⟨y, (exists_mem_of_mem_levelPullbackOpenSubgroup l (le m)).1⟩) else 0, fun y m => dif_pos m, fun y m => dif_neg m⟩
  have cF : Continuous F := by
    rw [← continuousOn_univ, ← Set.union_compl_self (C : Set M.Q)]
    refine ContinuousOn.union_of_isOpen (continuousOn_iff_continuous_domRestrict.2 ?_) (continuousOn_const.congr e0) C.isOpen C.isClosed.isOpen_compl
    exact (z.2.1.comp_continuous (l.con.comp (continuous_subtype_val.subtype_mk _)) fun y => (exists_mem_of_mem_levelPullbackOpenSubgroup l (le y.2)).2).congr fun y => (e y y.2).symm
  obtain ⟨w, rfl⟩ := l.sur u
  obtain ⟨n, n0, -, m⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.finiteIndex_of_finite_quotient (H := C.toSubgroup)).1 w.1
  have := h F ⟨cF, e0, fun x r y s => by rw [e _ r, e _ s, e _ (mul_mem r s), ← ad _ (exists_mem_of_mem_levelPullbackOpenSubgroup l (le r)).2 _ (exists_mem_of_mem_levelPullbackOpenSubgroup l (le s)).2, ← map_mul]; rfl⟩ (w ^ n)
  rw [e _ (ka _ m), e _ (kb _ m), ha (w ^ n) ⟨_, (exists_mem_of_mem_levelPullbackOpenSubgroup l (le (ka _ m))).1⟩ rfl, hb (w ^ n) ⟨_, (exists_mem_of_mem_levelPullbackOpenSubgroup l (le (kb _ m))).1⟩ rfl, map_pow, map_pow, map_pow, pw _ ma, pw _ mb] at this
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 n0.ne') this
end
theorem smoothFibreLevelRigidity_of (cn : ProPGrothendieck.MarkedSurfaceGroups.DoubleOfMapProperties) (le : ProPGrothendieck.MarkedSurfaceGroups.LevelGroupExists) : ProPGrothendieck.MarkedSurfaceGroups.SmoothFibreLevelRigidity := by
  rintro p _ M Z E _ _ _ _ _ j κ m ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ A l ⟨l1, l2, l3, l4⟩ ⟨k, fk, cm⟩ ko
  obtain ⟨-, -, -, -, -, ri, -⟩ := id M.dbl
  have mj : ∀ q, m (j q) = Z.j (M.i q) := fun q => DFunLike.congr_fun o5 q
  have mi : Function.Injective m := (injective_iff_map_eq_one _).2 fun e h => by
    obtain ⟨q, rfl⟩ : e ∈ j.range := o8 ▸ ⟨1, (map_one _).trans h.symm⟩
    rw [← ri q, Z.con.2.1 ((mj q).symm.trans (h.trans (map_one _).symm)), map_one, map_one]
  have : CompactSpace (A.comap m) := isCompact_iff_compactSpace.1 (l1.preimage o3).isCompact
  have : TotallyDisconnectedSpace E := ⟨isTotallyDisconnected_of_image o3.continuousOn mi (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  let j' : M.Q →* A.comap m := j.codRestrict _ fun q => show m (j q) ∈ A from mj q ▸ l2 ⟨_, rfl⟩
  let r := Z.pr.comp (m.comp (A.comap m).subtype)
  have cr : Continuous r := Z.con.2.2.comp (o3.comp continuous_subtype_val)
  have rj : ∀ q, r (j' q) = 1 := fun q => show Z.pr (m (j q)) = 1 from mj q ▸ (Z.inn 1 _).2
  have or : IsOpen (r.range : Set (padicAbsGaloisGroup p)) := Subgroup.isOpen_mono (by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨d, e, rfl⟩ := o7 z
    exact ⟨⟨e, (A.mul_mem_cancel_left (l2 ⟨d, rfl⟩)).1 hz⟩, by rw [map_mul, (Z.inn 1 d).2, one_mul]; rfl⟩) l3
  have kb : ∀ e, ∃ v τ, M.RaisesMarksToPower (κ e) v τ := fun e => let ⟨_, _, _, b, _⟩ := o6 e; ⟨_, _, b⟩
  by_contra no
  refine le p M (A.comap m) j' (κ.comp (A.comap m).subtype) l (o1.subtype_mk _) (fun a b h => o2 (congrArg Subtype.val h)) (fun e q => Subtype.ext (o4 e q))
    (fun e => let ⟨_, _, b⟩ := kb e; map_mem_sUnion_In_of_By M b) (fun e => ko e) ?_
  rintro l R E₁ _ _ _ _ _ _ j₁ κ₁ m₁ - ⟨c1, i1, h2, c2, s2, jR, ⟨N, n1, n2, n3, n4⟩, lv⟩ rfl
  refine no ?_
  have : CompactSpace R := isCompact_iff_compactSpace.1 R.isClosed.isCompact
  have : CompactSpace R.toSubgroup := this
  obtain ⟨r₁, hr⟩ : ∃ r₁ : E₁ →* padicAbsGaloisGroup p, ∀ e, r₁ (m₁ e) = r e := ⟨m₁.liftOfSurjective s2 ⟨r.comp R.toSubgroup.subtype, fun e h => by
    obtain ⟨q, a⟩ := (lv e).2.2.1 h
    exact (congrArg r a.symm).trans (rj q)⟩, fun e => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ e⟩
  let Z₁ : Ac l.Y :=
    { E := E₁, j := j₁, κ := κ₁, pr := r₁
      con := ⟨c1, i1, (c2.isClosedMap.isQuotientMap c2 s2).continuous_iff.2 ((cr.comp continuous_subtype_val).congr fun e => (hr e).symm)⟩
      inn := fun e q => ⟨h2 e q, by
        obtain ⟨u, rfl⟩ := l.sur q
        rw [← (lv ⟨j' u, (jR _).2 u.2⟩).2.1 u rfl, hr]
        exact rj u⟩ }
  have lo : Z₁.Lo ⊤ := ⟨isClosed_univ, le_top, Subgroup.isOpen_mono (by rintro _ ⟨e, a, rfl⟩; exact ⟨m₁ ⟨e, a⟩, trivial, hr _⟩) (isOpen_map_of_isOpen_range r cr or R), fun e _ h => by
    obtain ⟨e, rfl⟩ := s2 e
    obtain ⟨d, hd⟩ := l4 (m e.1) e.1.2 ((hr e).symm.trans h)
    obtain ⟨q, -, hq⟩ := (((cn p M).2 _ _).2 _ (o6 e.1)).2.2.2.1 d hd
    refine ⟨l.q ⟨q, (lv e).2.2.2 q hq⟩, MulEquiv.ext fun y => ?_⟩
    obtain ⟨u, rfl⟩ := l.sur y
    rw [MulAut.conj_apply, ← map_inv, ← map_mul, ← map_mul]
    exact ((lv e).1 u _ (DFunLike.congr_fun hq u.1).symm).symm⟩
  obtain ⟨k₂, a, Ω, _, _, _, L, θ, h, b1, b2, b3, b4, b5⟩ := curveTower_L2 p (Qb p) M.Q M.Y.odd ⟨RingHom.id _⟩ {p} ℚ_[p] k _ l N (fun σ c => ∃ e, m e ∈ A ∧ σ = Z.pr (m e) ∧ c = κ e) rfl
    ⟨ℚ_[p], _, _, IntermediateField.fg_of_noetherian ⊤, ⟨RingHom.id _⟩⟩ fk n1 n2 n3 cm
  obtain ⟨we, ns, hh⟩ := weightCriterion_cw_holds p _ Z₁ ⊤ lo (weightCriterion_cu_holds p _ Z₁ ⊤ lo k₂ a ⟨Ω, _, _, inferInstance, L, θ, h, b1, b2, b3, b4, fun s σ c u x => b5 s σ c u (by
    obtain ⟨y, -, v, rfl⟩ := x
    obtain ⟨e, rfl⟩ := s2 y
    exact ⟨_, ⟨e.1.1, e.1.2, v.trans (congrArg DFunLike.coe (hr e)), rfl⟩, (lv e).1, n4 e e.2⟩)⟩)
  obtain ⟨X, t, -⟩ := SenTheoryCharts.me_holds₃ p
  obtain ⟨S, fi, k0⟩ := weightCriterion_fi_holds p _ Z₁ ⊤ lo we ⟨⊤, fun e a _ => hh e a⟩ X _ t.tr
  obtain ⟨N₁, hN⟩ := OpenSubgroupCriterionFirstCase.ri_of_ua OpenSubgroupCriterionFirstCase.ua_holds₂ p _ Z₁ ⊤ lo X _ S we ⟨⊤, fun e a _ => hh e a⟩ fi (k0 ns)
  refine ⟨levelPullbackOpenSubgroup l N₁, fun c v τ hc ch sm => ?_⟩
  have o : ∀ x, x ∈ l.O.toSubgroup ↔ c x ∈ l.O.toSubgroup := fun x => by
    rw [← l.O.toSubgroup.mul_mem_cancel_right (y := c x) (exists_mem_of_mem_levelPullbackOpenSubgroup l (sm x)).1, mul_inv_cancel_left]
  obtain ⟨c₁, cc, hi⟩ := exists_induced_mulAut_on_level l cn hc o
  refine (hN c₁ cc (fun O hO => ?_) fun y => by
    obtain ⟨u, rfl⟩ := l.sur y
    rw [← hi u ⟨_, (o _).1 u.2⟩ rfl, ← map_inv, ← map_mul]
    exact (exists_mem_of_mem_levelPullbackOpenSubgroup l (sm u)).2).imp fun d (e : c₁ = MulAut.conj d) => e ▸ hi
  obtain ⟨C, -, d2, d3⟩ := exists_antitone_characteristic_openNormal_basis (finitelyGenerated_and_center_trivial M).1
  obtain ⟨n, hn⟩ := d3 (levelPullbackOpenSubgroup l O)
  obtain ⟨W, w1, w2, w3⟩ := mem_nhds_iff.1 (((continuous_subtype_val.comp continuous_subtype_val).tendsto' (1 : R) (1 : E) rfl).eventually (ch (C n).toOpenSubgroup (d2 n)))
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := R.toSubgroup) w2 w3
  refine ⟨⟨_, isOpen_map_of_isOpen_range (G := R.toSubgroup) m₁ c2 (by rw [MonoidHom.range_eq_top.2 s2]; exact isOpen_univ) V.toOpenSubgroup⟩, ?_⟩
  rintro _ - ⟨e, he, rfl⟩ f z u hu
  obtain ⟨_, _, ck, -⟩ := kb e.1.1
  have c3 := SurfaceActionLimitTower.J.continuous_surface_action Z₁ (m₁ e)
  exact hom_eq_of_eq_on_level l O (C n).toOpenSubgroup hn (a := κ e.1.1 * c) (b := c * κ e.1.1) (a' := κ₁ (m₁ e) * c₁) (b' := c₁ * κ₁ (m₁ e))
    (fun x y q => ((lv e).1 ⟨_, (o _).1 x.2⟩ y q).trans (congrArg _ (hi x _ rfl))) (fun x y q => (hi ⟨_, ko _ _ x.2⟩ y q).trans (congrArg _ ((lv e).1 x _ rfl)))
    (d2 n _ (ck.comp hc.1)) (d2 n _ (hc.1.comp ck)) (w1 (hV he)) z (hO _ c3 _ (hO _ cc u hu)) (hO _ cc _ (hO _ c3 u hu))
end ProPGrothendieck.MarkedSurfaceGroups
