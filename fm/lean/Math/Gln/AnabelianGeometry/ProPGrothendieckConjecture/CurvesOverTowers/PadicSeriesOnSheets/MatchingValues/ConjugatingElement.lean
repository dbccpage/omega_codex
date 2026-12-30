import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.MatchingValues.Frames

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology
open scoped Pointwise
variable {p n : ℕ} [hp : Fact p.Prime] {X X' : ClosedCurveField p} {W : CurveWithCusps X → CurveWithCusps X' → ℕ → Subgroup (X.Au × X'.Au) → Prop} {A : CurveWithCusps X} {A' : CurveWithCusps X'} {R : Subgroup (X.Au × X'.Au)} (p2 : p ≠ 2) (H : frameProperties W) (w : W A A' n R)
variable (W A A' n R) in
structure tpI (t : X.Ω) (d : SheetWithZero 2 X) (d' : SheetWithZero 2 X') where
  (D : CurveWithCusps X) (D' : CurveWithCusps X') (S : Subgroup (X.Au × X'.Au)) (f : X.Au → ℤ_[p]) (f' : X'.Au → ℤ_[p]) (c : SheetWithZero 2 X) (c' : SheetWithZero 2 X')
  L : tpL n W A A' R t D D' S
  z : IsSimpleZeroOffCusps D f c ∧ LiesOverPoint₃ A d c
  z' : IsSimpleZeroOffCusps D' f' c' ∧ LiesOverPoint₃ A' d' c'
theorem curveWithCusps_rank_unique {D : CurveWithCusps X} {a b c} (u : D.RankCuspCondition a c) (v : D.RankCuspCondition b c) : a = b := by
  simpa using Nat.pow_right_injective le_rfl ((u 2 Nat.prime_two 1 D (curveWithCusps_le_self D)).symm.trans (v 2 Nat.prime_two 1 D (curveWithCusps_le_self D)))
include p2 H w
theorem exists_tpI_Le (lf : LF) {t e e' d d' E E'} (ht : Transcendental (Qb p) t) (z : IsSimpleZeroOffCusps A e d) (z' : IsSimpleZeroOffCusps A' e' d') (l : A.IsCoveringWithSameCusps E) (l' : A'.IsCoveringWithSameCusps E') : ∃ x : tpI n W A A' R t d d', E.IsCoveringWithSameCusps x.D ∧ E'.IsCoveringWithSameCusps x.D' := by
  obtain ⟨D, D', S, L, a⟩ := exists_tpL_Le p2 H w ht l l'
  obtain ⟨f, c, u⟩ := exists_Zo_Ly_of_Le p2 lf z L.1
  obtain ⟨f', c', u'⟩ := exists_Zo_Ly_of_Le p2 lf z' L.2.1
  exact ⟨⟨D, D', S, f, f', c, c', L, u, u'⟩, a⟩
theorem exists_forall_matchesValuesAfterMove (T : commonDeepLevel W) (ev : CuspOrbitProperty) (ly : ValuesAtPointsOverPoint₂) (lf : LF) {t r c e e'} {d : Fin r → _} {d' : Fin r → _} (ht : Transcendental (Qb p) t) (jt : ∀ s ∈ A.J, s t = t) (r0 : r ≠ 0) (v : A.RankCuspCondition r c) (z : IsZeroFamilyOffCusps A e d) (z' : IsZeroFamilyOffCusps A' e' d') (m : MatchAlongGraph A R e e') :
    ∃ i j τ, ∀ x : tpI n W A A' R t (d i) (d' j), ∃ δ ∈ A.J, matchesValuesAfterMove x.D x.D' R x.c x.c' δ τ := by
  obtain ⟨i, j, h⟩ : ∃ i j, ∀ x : tpI n W A A' R t (d i) (d' j), ∃ τ, ∃ δ ∈ A.J, matchesValuesAfterMove x.D x.D' R x.c x.c' δ τ := by
    by_contra o
    choose x o using fun q : Fin r × Fin r => not_forall.1 fun h => o ⟨q.1, q.2, h⟩
    obtain ⟨A₁, A₁', a, a', T⟩ := T A A' n R e e' r d d' w z z'
    obtain ⟨E, b, k⟩ := exists_curveWithCusps_upperBound_of_finite p2 (fun q => Option.elim q A₁ fun q => (x q).D) (Option.rec a fun q => (x q).L.1)
    obtain ⟨E', b', k'⟩ := exists_curveWithCusps_upperBound_of_finite p2 (fun q => Option.elim q A₁' fun q => (x q).D') (Option.rec a' fun q => (x q).L.2.1)
    obtain ⟨D, D', S, L, l, l'⟩ := exists_tpL_Le p2 H w ht b b'
    obtain ⟨u, s⟩ := lf p X p2 A e r d D z L.1
    obtain ⟨j, f, f1, f2, f3⟩ := u r0
    obtain ⟨y, y1, y2⟩ := s j f f1 f3
    obtain ⟨f', g1, g2⟩ := (H _ _ _ _ L.2.2.1).2.2.2.2.2.1 f f1
    have v1 := (ev p X p2 A).2 r c D v L.1
    have := (lf p X' p2 A' e' r d' D' z' L.2.1).2 j f' g1 (eq_of_Mt_of_eq_off_J H L.2.2.1 (b := p ^ j • f) (fun s q => by simp [q, g1.2.1 s q]) (fun g q o => by
      rw [← f3, Set.indicator_of_mem (show g.1 ∈ (D.J : Set X.Au) from o), Set.indicator_of_mem (show g.2 ∈ (D'.J : Set X'.Au) from (L.2.2.2.2.2.1 g (L.2.2.2.1 q)).1 o)]
      exact m g (L.2.2.2.1 q) (L.1.1.1 o)) fun g q o => congrArg (p ^ j • ·) (g2 g q o))
    rw [curveWithCusps_rank_unique ((ev p X' p2 A').2 r c D' ((H _ _ _ _ w).2.2.2.2.1 r c v) L.2.1) ((H _ _ _ _ L.2.2.1).2.2.2.2.1 _ c v1)] at this
    obtain ⟨y', y3, y4⟩ := this
    obtain ⟨i, i', τ, u, u0, h⟩ := T t D D' S f f' _ c y y' L (hz_le p2 (k none) l) (hz_le p2 (k' none) l') v1 y1 y3 g2 f2 (mul_ne_zero r0 ((levelsRanksParameters_holds p X p2 A).2.1 D L.1).2.2.2.1) fun i => ⟨y2 i, y4 i⟩
    obtain ⟨q, s⟩ := y2 i
    obtain ⟨q', s'⟩ := y4 i'
    exact o (q, q') ⟨τ, matchesValuesAfterMove_descend p2 H w ly lf jt (z q).1 (z' q').1 (x (q, q')).L L (hz_le p2 (k (some (q, q'))) l) (hz_le p2 (k' (some (q, q'))) l') (x (q, q')).z (x (q, q')).z' ⟨(y1 i).1, s⟩ ⟨(y3 i').1, s'⟩
      ⟨1, one_mem _, u, u0, fun b b' a a' _ k o => h b b' a a' (fun g q => k g (L.2.2.2.1 q)) (cj_one₂ (b := b) ▸ o)⟩⟩
  have : Nonempty (tpI n W A A' R t (d i) (d' j)) := (exists_tpI_Le p2 H w lf ht (z i).1 (z' j).1 (curveWithCusps_le_self A) (curveWithCusps_le_self A')).nonempty
  have cl : ∀ x : tpI n W A A' R t (d i) (d' j), IsClosed {τ | ∃ δ ∈ A.J, matchesValuesAfterMove x.D x.D' R x.c x.c' δ τ} := fun x => isClosed_setOf_matchesValuesAfterMove p2 x.z.1 x.z'.1
    (fun b o => ((H _ _ _ _ x.L.2.2.1).2.2.2.2.2.1 b o).imp fun _ q => ⟨q.1, Mt_of_tpL p2 H w x.L q.1 q.2⟩) x.L.1 fun s o => ((H _ _ _ _ w).1.su s o).elim fun _ r => (x.L.2.2.2.2.2.2 _ r (jt s o)).1
  obtain ⟨τ, k⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (fun x : tpI n W A A' R t (d i) (d' j) => {τ | ∃ δ ∈ A.J, matchesValuesAfterMove x.D x.D' R x.c x.c' δ τ}) (fun x y => by
    obtain ⟨E, b, k⟩ := exists_curveWithCusps_upperBound_of_finite p2 (Bool.rec x.D y.D) (Bool.rec x.L.1 y.L.1)
    obtain ⟨E', b', k'⟩ := exists_curveWithCusps_upperBound_of_finite p2 (Bool.rec x.D' y.D') (Bool.rec x.L.2.1 y.L.2.1)
    obtain ⟨u, l, l'⟩ := exists_tpI_Le p2 H w lf ht (z i).1 (z' j).1 b b'
    exact ⟨u, fun τ => matchesValuesAfterMove_descend p2 H w ly lf jt (z i).1 (z' j).1 x.L u.L (hz_le p2 (k false) l) (hz_le p2 (k' false) l') x.z x.z' u.z u.z',
      fun τ => matchesValuesAfterMove_descend p2 H w ly lf jt (z i).1 (z' j).1 y.L u.L (hz_le p2 (k true) l) (hz_le p2 (k' true) l') y.z y.z' u.z u.z'⟩) h (fun x => (cl x).isCompact) cl
  exact ⟨i, j, τ, Set.mem_iInter.1 k⟩
theorem res_eq_conj_res_of_fixes_zeros (ly : ValuesAtPointsOverPoint₂) (lf : LF) (hz : SmallTowerThirdLemma) {t e e' d d' τ g g'} (ht : Transcendental (Qb p) t) (jt : ∀ s ∈ A.J, s t = t) (z : IsSimpleZeroOffCusps A e d) (z' : IsSimpleZeroOffCusps A' e' d') (h : ∀ x : tpI n W A A' R t d d', ∃ δ ∈ A.J, matchesValuesAfterMove x.D x.D' R x.c x.c' δ τ)
    (m : (g, g') ∈ R) (f : g ∈ X.PointwiseFixingSubgroup {t, d.τ 1, d.b}) (f' : ∀ y ∈ ({d'.τ 1, d'.b} : Set _), g' y = y) (u : X.res g • d.z = d.z) (u' : X'.res g' • d'.z = d'.z) : X'.res g' = τ * X.res g * τ⁻¹ := by
  obtain ⟨a, b, -⟩ := H _ _ _ _ w
  have := hz p X p2 A e d (τ⁻¹ * (X'.res g' * τ * (X.res g)⁻¹)) a.hy z fun A₁ l => by
    obtain ⟨x, i, -⟩ := exists_tpI_Le p2 H w lf ht z z' l (curveWithCusps_le_self A')
    obtain ⟨δ, j, k⟩ := h x
    have s := x.L.2.2.2.2.2.2
    have n1 : ∀ s ∈ A.J, x.D.NormalisesGroupAndCusps s := fun v o => (a.su v o).elim fun _ r => (s _ r (jt v o)).1
    have n2 := s _ m (mem_Fx_iff_forall_apply_eq.1 f t (by simp))
    obtain ⟨β, b1, b2⟩ := exists_mul_pair_mem_of_fixes_zero p2 ly z x.L.1 x.z.1 x.z.2 n1 (a.nm _ m).1 n2.1 (mem_Fx_iff_forall_apply_eq.1 f _ (by simp)) (mem_Fx_iff_forall_apply_eq.1 f _ (by simp)) u
    obtain ⟨β', b3, b4⟩ := exists_mul_pair_mem_of_fixes_zero p2 ly z' x.L.2.1 x.z'.1 x.z'.2 (fun v o => (b.su v o).elim fun _ r => (s _ (mem_map_prodComm_iff.1 r) (jt _ ((mem_J_iff_mem_J_of_Hf a b (mem_map_prodComm_iff.1 r)).2 o))).2) (b.nm _ (mem_map_prodComm_iff.2 m)).1 n2.2 (f' _ (by simp)) (f' _ (by simp)) u'
    obtain ⟨ε, r⟩ := b.su _ b3
    rw [mem_map_prodComm_iff] at r
    have e1 := (mem_J_iff_mem_J_of_Hf a b r).2 b3
    have e2 : β * g * δ * (ε * g)⁻¹ ∈ A.J := by simpa only [mul_assoc, mul_inv_rev] using mul_mem (mul_mem b1 (((a.nm _ m).1.1 δ).2 j)) (inv_mem e1)
    obtain ⟨-, v, v0, q⟩ := mem_hzG_of_matchesValuesAfterMove p2 x.z.1 x.z'.1 (fun b o => ((H _ _ _ _ x.L.2.2.1).2.2.2.2.2.1 b o).imp fun _ q => ⟨q.1, Mt_of_tpL p2 H w x.L q.1 q.2⟩) (n1 δ j) (n1 _ e2) k
      (matchesValuesAfterMove_mul p2 x.z.1 x.z'.1 k b2 b4 (k := ε * g) (mul_mem r m) (normalizes_mul₂ (n1 ε e1) n2.1))
    exact ⟨x.D, x.f, x.c, v, _, mul_mem j (inv_mem e2), i, n1, x.z.1, x.z.2, v0, q⟩
  rw [inv_mul_eq_one, eq_mul_inv_iff_mul_eq] at this
  rw [this, mul_inv_cancel_right]
theorem exists_Nr_res_eq_conj (T : commonDeepLevel W) (sm : SmallGroupProperties) (bv : SmallTowerSecondLemma) (ev : CuspOrbitProperty) (ly : ValuesAtPointsOverPoint₂) (lf : LF) (gv : GoodClassesGenericAtPoint₂) (gz : ZeroValuesInfiniteOrbits) (hz : SmallTowerThirdLemma) : ∃ τ : padicAbsGaloisGroup p, HyperbolicCurves.HoldsNearIdentity₃ X fun s => ∀ s', (s, s') ∈ R → X'.res s' = τ * X.res s * τ⁻¹ := by
  have c4 : ∀ {X : ClosedCurveField p} {A : CurveWithCusps X}, A.IsHyperbolic₂ → ∃ E, A.IsCoveringWithSameCusps E ∧ ∀ D, E.IsCoveringWithSameCusps D → D.C = ∅ ∨ D.C4 := fun {X A} hy => A.C.eq_empty_or_nonempty.elim (fun o => ⟨A, curveWithCusps_le_self A, fun D l => .inl (l.2.trans o)⟩)
    fun o => ((levelsRanksParameters_holds p X p2 A).2.2.2.2 hy o).imp fun E a => ⟨a.1, fun D l => .inr (((levelsRanksParameters_holds p X p2 E).2.1 D l).2.2.1 a.2)⟩
  obtain ⟨E, e1, e2⟩ := c4 (H _ _ _ _ w).1.hy
  obtain ⟨E', e3, e4⟩ := c4 (H _ _ _ _ w).2.1.hy
  obtain ⟨Z, -, zj, t, t1, ht⟩ := A.lv
  obtain ⟨D, D', S, ⟨l0, -, v, -, nr, -⟩, l, l'⟩ := exists_tpL_Le p2 H w ht e1 e3
  have jt : ∀ s ∈ D.J, s t = t := fun s o => mem_Fx_iff_forall_apply_eq.1 (zj.le (l0.1.1 o)) t (.inl t1)
  obtain ⟨a, b, cl, ⟨g₀, g1, g2⟩, -⟩ := H _ _ _ _ v
  obtain ⟨r, c, r0, u⟩ := (ev p X p2 D).1 a.hy
  obtain ⟨e, e', d, d', z, z', m⟩ := exists_Zf_Zf_Mt p2 H v bv gv u (e2 D l) (e4 D' l')
  obtain ⟨i, j, τ, h⟩ := exists_forall_matchesValuesAfterMove p2 H v T ev ly lf ht jt r0 u z z' m
  obtain ⟨N, n1, n2, n3, -, n4, -⟩ := gz p X p2 D e _ a.hy (z i).1
  obtain ⟨N', k1, k2, k3, -, k4, -⟩ := gz p X' p2 D' e' _ b.hy (z' j).1
  have sh := (z' j).1.2.2.2.2.1
  obtain ⟨F, f1, f2⟩ := nearOne_inter (nearOne_inter a.nr (near_forall_mem_of_finite (S := {(d' j).τ 1, (d' j).b}) (Set.toFinite _) fun y o => a.ct y fun s q => by
    have := Subgroup.mem_sInf.1 q _ (open_geometric_group_self D')
    rcases o with rfl | rfl
    exacts [mem_Fx_iff_forall_apply_eq.1 (sh.2.1 this) _ rfl, sh.2.2.2.1.2.2.1 s this])) (R' := (· ∈ X.PointwiseFixingSubgroup {t, (d i).τ 1, (d i).b})) ⟨_, Set.toFinite _, fun _ => id⟩
  obtain ⟨U, hU⟩ := exists_openSubgroup_res_lift_stabilizer (z i).1.2.2.2.2.1.2.2.2.1.2.1.1.1 f1
  have nb : ∀ {M : Subgroup (padicAbsGaloisGroup p)}, HasFewCyclicDegreePExtensions M → IsClosed (M : Set (padicAbsGaloisGroup p)) → M ≠ ⊥ := fun s q o => ((sm p p2).2.1 _ s q).elim fun σ y => y.2.2 (o.le y.1)
  have cM : IsClosed (N ⊓ U.toSubgroup.normalCore : Subgroup _).carrier := n2.inter (U.toSubgroup.normalCore_isClosed U.isClosed)
  have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  have : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have s2 := b.sn
  rw [Subgroup.map_map] at s2
  refine ⟨τ, nearOne_mono nr fun s q s' o => snd_eq_conj_fst_of_eq_on_subgroups cl (by rintro _ ⟨⟨g, g'⟩, o, rfl⟩ q; exact res_eq_one_of_mem_J ((b.nm _ (mem_map_prodComm_iff.2 o)).2 q).2) (by rw [Subgroup.map_map]; exact a.sn) (by rw [Subgroup.map_map]; exact s2)
    (fun o => g2 (o.le ⟨_, ⟨g₀, g1, rfl⟩, rfl⟩)) inferInstance cM (nb ((sm p p2).1 N _ n3 fun o => U.toSubgroup.normalCore.index_ne_zero_of_finite
      (Subgroup.index_eq_zero_of_relIndex_eq_zero ((Subgroup.inf_relIndex_left _ _).symm.trans o))) cM) k1 k2 (nb k3 k2) ?_ _ ⟨_, q s' o, rfl⟩⟩
  rintro _ ⟨⟨γ, γ'⟩, o, rfl⟩ (x : X.res γ ∈ _) (x' : X'.res γ' ∈ _)
  obtain ⟨g, y1, -, y2⟩ := hU _ (Subgroup.normalCore_le _ x.2)
  obtain ⟨⟨y3, y4⟩, y5⟩ := f2 g y1
  obtain ⟨g', y6⟩ := y3 ⟨_, o, y2.symm⟩
  have q : X'.res g' = X'.res γ' := by
    have := res_eq_one_of_mem_J ((a.nm (g * γ⁻¹, g' * γ'⁻¹) (mul_mem y6 (inv_mem o))).2 (by rw [map_mul, map_inv, y2, mul_inv_cancel])).2
    rwa [map_mul, map_inv, mul_inv_eq_one] at this
  change X'.res γ' = τ * X.res γ * τ⁻¹
  rw [← q, ← y2]
  exact res_eq_conj_res_of_fixes_zeros p2 H v ly lf hz ht jt (z i).1 (z' j).1 h y6 y5 (fun y k => y4 y k g' y6) (n4 _ (y2 ▸ x.1)) (k4 _ (q ▸ x'))
end ProPGrothendieck.CurvesOverTowers
