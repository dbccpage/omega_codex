import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.GraphsAndZeros.Lemmas.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.Graphs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.OrbitOfCusps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.ModuleOfClasses

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open ProPGrothendieck.Birational₂ ProPGrothendieck.SenTheoryCharts ProPGrothendieck.HyperbolicCurves IntermediateField Filter Topology AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
variable {p n m : ℕ} [Fact p.Prime] {X Y : HyperbolicCurve} {Z Z' : ClosedCurveField p} {A : CurveWithCusps Z} {A' : CurveWithCusps Z'} {ω ω' ι ι'} (M : tbM n X A ω ι) (M' : tbM n Y A' ω' ι')
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurveSurfaceGroup ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion in
theorem lemmas_lemma6 {X : ClosedCurveField p} (hp : p ≠ 2) {A : CurveWithCusps X} (h : A.IsHyperbolic₂) (e : A.C = ∅) : ∃ r, A.RankCuspCondition r 2 := by
  obtain ⟨M, g, gn, j⟩ := exists_intermediateField_genus_group_eq_fixing A
  have := isAlgebraic_of_gn gn
  obtain ⟨S, hS⟩ := exists_isCuspSet j
  have b := (level_genus_bound_and_ncard_zmod_classes j hS gn).1 h
  have em {B : CurveWithCusps X} {M : IntermediateField (Qb p) X.Ω} [Algebra.IsAlgebraic M X.Ω] {g} (gn : IsFunctionFieldOfGenus (Qb p) M g) {S} (hS : IsCuspSet M B S) : S = ∅ ↔ B.C = ∅ := by
    refine ⟨fun o => Set.eq_empty_of_forall_notMem fun V m => ?_, fun o => Finset.eq_empty_of_forall_notMem fun b m => ?_⟩
    · obtain ⟨b, e⟩ := (pl_iff_exists_place_comap_eq₂ (L := M) V).1 (B.st V m).1
      simpa [o] using (hS b V e).2 m
    · obtain ⟨W, w⟩ := ev_up gn b
      simpa [o] using (hS b W w).1 m
  obtain rfl := (em gn hS).2 e
  obtain ⟨t, ht, -⟩ := exists_transcendental_group_le_fixing_insert A
  obtain ⟨V, v, -⟩ := (((ev_holds₂ p X hp).2 t ht).2.1 0).1
  refine ⟨2 * g - 2, fun q hq k A₁ l => ?_⟩
  obtain ⟨M₁, g₁, gn₁, j₁⟩ := exists_intermediateField_genus_group_eq_fixing A₁
  have := isAlgebraic_of_gn gn₁
  obtain ⟨S₁, h₁⟩ := exists_isCuspSet j₁
  rw [(level_genus_bound_and_ncard_zmod_classes j₁ h₁ gn₁).2 (by rw [(em gn₁ h₁).2 (l.2.trans e)]; rfl) _ (pow_ne_zero _ hq.ne_zero), ← pow_mul]
  obtain ⟨T, hT⟩ := exists_isCuspSet (A := evP hp e v (curveWithCusps_le_refl A)) j
  obtain ⟨T₁, hT₁⟩ := exists_isCuspSet (A := evP hp e v l) j₁
  have c0 := (cuspSet_card_eq_relIndex hp e v _ j gn hT).trans A.J.relIndex_self
  have c1 := cuspSet_card_eq_relIndex hp e v _ j₁ gn₁ hT₁
  have i0 := relIndex_ne_zero_of_Op hp l.1
  obtain ⟨c, c2, c3⟩ := exists_ncard_zmod_hom_level_eq_pow (A := evP hp e v (curveWithCusps_le_refl A)) j hT (fun _ => Op_iff_of_Le) gn (r := 2 * g) (Finset.card_pos.1 (by omega)) (by omega) (A₁ := evP hp e v l)
    ⟨⟨l.1.1, l.1.2.1, fun W w _ => l.1.2.2 W w (by simp [e])⟩, rfl⟩
  obtain ⟨c', c4, c5⟩ := exists_ncard_zmod_hom_level_eq_pow (A := evP hp e v l) j₁ hT₁ (fun _ => Op_iff_of_Le) gn₁ (r := 2 * g₁ + T₁.card - 1) (Finset.card_pos.1 (by omega)) (by omega) (curveWithCusps_le_refl _)
  obtain rfl : c = c' := Nat.pow_right_injective le_rfl ((c3 2 two_ne_zero).symm.trans (c5 2 two_ne_zero))
  rw [Subgroup.relIndex_self] at c4
  change c + A₁.J.relIndex A.J = A₁.J.relIndex A.J * _ + 1 at c2
  obtain ⟨d, rfl⟩ : ∃ d, g = d + 1 := ⟨g - 1, by simp at b; omega⟩
  rw [show 2 * (d + 1) - 2 = 2 * d by omega, show 2 * g₁ = 2 * d * A₁.J.relIndex A.J + 2 by
    have : A₁.J.relIndex A.J * (2 * (d + 1)) = 2 * d * A₁.J.relIndex A.J + 2 * A₁.J.relIndex A.J := by ring
    omega]
include M
theorem lemmas_lemma3 (c : ¬ X.IsAffineCurve) : ∃ A₀, tbM n X A₀ ω ι ∧ A₀.C = ∅ := by
  let B : CurveWithCusps Z := ⟨A.J, ∅, A.lv, nofun, ∅, Set.finite_empty, nofun⟩
  have o : ∀ H, B.IsCoveringGroup H ↔ A.IsCoveringGroup H := fun H => ⟨fun h => ⟨h.1, h.2.1, fun V v _ => h.2.2 V v nofun⟩, fun h => ⟨h.1, h.2.1, fun V v _ s j e => sInf_le (s := {H | A.IsCoveringGroup H}) h (M.k.ge (by
    obtain ⟨g, u, rfl⟩ := M.j.le j
    have pl : IsPlaceTrivialOnConstants X.L (V.comap (ω : X.Ω →+* Z.Ω)) := ⟨fun e => v.1 (eq_top_iff.2 fun x _ => (ω.surjective x).elim fun y o => o ▸ (e.ge trivial : y ∈ V.comap _)), fun x a => v.2 _ (isAlgebraic_padic_iff_mem_Cs.2 ((M.c x).2 a))⟩
    refine ⟨g, (f_ker X).ge ⟨⟨g, u⟩, ?_, rfl⟩, rfl⟩
    rw [klE]
    refine Subgroup.mem_sInf.2 fun U w => w.2.2.2 ⟨_, pl, fun q => c ⟨_, pl, q⟩, fun x m => ?_⟩
    have a := ev_smul_apply_of_fixes_c v (fun a => mem_Fx_iff_forall_apply_eq.1 ((go_geo A).1 j) _ ⟨a, rfl⟩) m
    have b := valuation_sub_placeValue_lt_one v ((smul_valuationSubring_eq_iff₂.1 e _).2 m)
    rw [e] at a
    rw [or_lt, map_sub]
    have := V.valuation.map_sub_lt (a ▸ b) (valuation_sub_placeValue_lt_one v m)
    rw [sub_sub_sub_cancel_right] at this
    exact (congrArg (fun y => V.valuation (y - ω x)) (M.i g x).symm).trans_lt this))⟩⟩
  exact ⟨B, ⟨M.i, M.c, fun q h => (M.hy q h).imp fun H a => ⟨(o H).2 a.1, a.2⟩, M.j, (congrArg sInf (Set.ext o)).trans M.k, fun g => ⟨(M.nm g).1, fun _ => .rfl⟩, M.sn, M.nr, (c · |>.elim)⟩, rfl⟩
theorem lemmas_lemma11 {r c k : ℕ} (e : A.RankCuspCondition r c) (h : X.GeometricRankLe p k) : r + c ≤ k := by
  have hp : p.Prime := Fact.out
  have := e p hp 1 A ⟨op_group_self A, rfl⟩
  rw [pow_one, one_mul, Subgroup.relIndex_self, mul_one] at this
  have j : ∀ g : Ge X.F, ι g ∈ A.J := fun g => M.j.ge ⟨g, g.2, rfl⟩
  choose! f hf using fun l (o : A.IsHomExtendedByZero (pure (0 : ZMod p)) l) => show ∃ χ : Ge X.F →* Multiplicative (ZMod p), ∀ g, (χ g).toAdd = l (ι g) from
    ⟨.mk' (fun g => .ofAdd (l (ι g))) fun a b => (congrArg l (map_mul ι a.1 b.1)).trans (o.1 _ (j a) _ (j b)), fun _ => rfl⟩
  replace h := LE.le.trans' h (Set.encard_le_encard_of_injOn (f := f) (s := {l | A.IsHomExtendedByZero (pure 0) l}) (fun l o => (o.2.2 {0} rfl).elim fun H ⟨u, v⟩ => u.2.1.elim fun D ⟨d, a⟩ => ⟨Subgroup.isOpen_of_mem_nhds _ (g := 1)
    (((continuous_subtype_val.tendsto (1 : Ge X.F)).eventually ((eventually_all_finite d).2 fun y _ => lyingOver_hom_eventually_apply_eq M 1 y)).mono fun g w => (hf l o g).trans (v _ (a _ (mem_Fx_iff_forall_apply_eq.2 fun x i => i.elim (fun i => by simpa using w x i) (mem_Fx_iff_forall_apply_eq.1 ((go_geo A).1 (j g)) x))))),
    fun g i => (hf l o g).trans (v _ (sInf_le (s := {H | A.IsCoveringGroup H}) u (M.k.ge ⟨g, (f_ker X).ge ⟨g, i, rfl⟩, rfl⟩)))⟩) fun l o l' o' w => funext fun s => (em (s ∈ A.J)).elim
    (fun i => (M.j.le i).elim fun g u => u.2 ▸ (hf l o ⟨g, u.1⟩).symm.trans (w ▸ hf l' o' ⟨g, u.1⟩)) fun i => (o.2.1 s i).trans (o'.2.1 s i).symm)
  rw [← (Set.finite_of_ncard_ne_zero (this.trans_ne (pow_ne_zero _ hp.ne_zero))).cast_ncard_eq, this] at h
  exact (Nat.pow_le_pow_iff_right hp.one_lt).1 (by exact_mod_cast h)
theorem lemmas_lemma12 {U : Subgroup X.G} (o : IsOpen (U : Set X.G)) : Birational₂.IsSubnormalUpToFiniteIndex (n + 1) (U.map (Z.res.comp ι)) := by
  have := isGalois_of_isAlgClosed_of_charZero X.F
  have : T2Space (padicAbsGaloisGroup p) := krullTopology_t2
  have := U.quotient_finite_of_isOpen o
  refine ⟨((U.isClosed_of_isOpen o).isCompact.image (continuous_res_comp_lyingOver_hom M)).isClosed, _, Subgroup.map_le_range _ _, .inl ?_, M.sn⟩
  rw [MonoidHom.range_eq_map, ← Subgroup.relIndex_comap, Subgroup.relIndex_top_right]
  exact ne_zero_of_dvd_ne_zero U.index_ne_zero_of_finite (Subgroup.index_dvd_of_le (U.le_comap_map _))
theorem lemmas_lemma9 {P : X.G → Prop} (h : ∀ᶠ g in 𝓝 1, P g) : HyperbolicCurves.HoldsNearIdentity₃ Z fun s => Z.res s ∈ (Z.res.comp ι).range → ∃ g, P g ∧ ι g = s :=
  M.nr.elim fun S a => (near_of_eventually_nhds_one M h).elim fun T b => ⟨S ∪ T, a.1.union b.1, fun s m r => (a.2 s (Fx_le_Fx_of_subset Set.subset_union_left m) r).imp fun g e => ⟨b.2 s (Fx_le_Fx_of_subset Set.subset_union_right m) g e, e⟩⟩
include M'
theorem lemmas_lemma4 (tu : OntoGraphConjugateSmallRank) (p2 : p ≠ 2) {φ : X.P →* Y.P} (og : Og φ) (nb : (Z'.res.comp ι').range ≠ ⊥) (cp : A.C = ∅) (rk : X.GeometricRankLe p p) : ∃ τ, LiesOverNearOne φ τ := by
  obtain ⟨r, q⟩ := exists_isSurjectiveRestrictionHom X
  obtain ⟨r', q'⟩ := exists_isSurjectiveRestrictionHom Y
  have := (f_p0 Y).1
  have := isGalois_of_isAlgClosed_of_charZero X.F
  have := isGalois_of_isAlgClosed_of_charZero Y.F
  have : T2Space X.P := krullTopology_t2
  have : T2Space Y.P := krullTopology_t2
  have : CompactSpace X.P := q.2.1.compactSpace q.1
  have : T2Space (padicAbsGaloisGroup p) := krullTopology_t2
  have fx : ∀ {g g'}, φ (r g) = r' g' → g ∈ Ge X.F → g' ∈ Ge Y.F := fun e m => (Fx_restriction_iff_mem_Ge q' _).1 (e ▸ og.2.2.1 _ ((Fx_restriction_iff_mem_Ge q _).2 m))
  obtain ⟨W, oW, w1, w2, w3⟩ : ∃ W : Subgroup Y.P, IsOpen (W : Set Y.P) ∧ (∀ g ∈ Ge X.F, φ (r g) ∈ W) ∧ (∀ g', r' g' ∈ W → ∃ g, φ (r g) = r' g') ∧ ∀ g' ∈ Ge Y.F, r' g' ∈ W → ∃ g ∈ Ge X.F, φ (r g) = r' g' := by
    obtain ⟨V, v⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 (og.2.2.2.and (og.2.1.mem_nhds (one_mem _))))
    refine ⟨(Ge X.F).map (φ.comp r) ⊔ V.toSubgroup, Subgroup.isOpen_mono le_sup_right V.isOpen, fun g m => Subgroup.mem_sup_left ⟨g, m, rfl⟩,
      fun g' m => q.2.1.exists.1 ((sup_le (fun _ ⟨g, _, e⟩ => ⟨_, e⟩) fun _ o => (interior_subset (v o)).2 : (Ge X.F).map (φ.comp r) ⊔ V.toSubgroup ≤ φ.range) m), fun g' m i => ?_⟩
    obtain ⟨_, ⟨g, u, rfl⟩, s, j, e⟩ := Subgroup.mem_sup_of_normal_right.1 i
    obtain ⟨a, ha⟩ := q'.2.1 (φ (r g))
    obtain ⟨b, b1, b2⟩ := q.2.1.exists.1 ((interior_subset (v j)).1 ((show r' (a⁻¹ * g') = s by rw [map_mul, map_inv, ha, ← e]; exact inv_mul_cancel_left _ _) ▸ (Fx_restriction_iff_mem_Ge q' _).2 (mul_mem (inv_mem (fx ha.symm u)) m)))
    exact ⟨_, mul_mem u ((Fx_restriction_iff_mem_Ge q b).1 b1), by rw [map_mul, map_mul, b2]; exact e⟩
  have nW : ∀ᶠ g in 𝓝 1, φ (r g) ∈ W := ((og.1.comp q.1).tendsto' 1 1 (by simp)).eventually (oW.mem_nhds (one_mem _))
  have nW' : ∀ᶠ g in 𝓝 1, r' g ∈ W := (q'.1.tendsto' 1 1 (by simp)).eventually (oW.mem_nhds (one_mem _))
  obtain ⟨R, h⟩ : ∃ R : Subgroup (Z.Au × Z'.Au), ∀ s s', (s, s') ∈ R ↔ ∃ g g', φ (r g) = r' g' ∧ φ (r g) ∈ W ∧ ι g = s ∧ ι' g' = s' :=
    ⟨((((φ.comp r).comp (MonoidHom.fst X.G Y.G)).eqLocus (r'.comp (MonoidHom.snd X.G Y.G))) ⊓ W.comap ((φ.comp r).comp (MonoidHom.fst X.G Y.G))).map (ι.prodMap ι'), fun s s' => ⟨fun ⟨g, a, b⟩ => ⟨g.1, g.2, a.1, a.2, Prod.mk.inj b⟩, fun ⟨g, g', a, c, b⟩ => ⟨(g, g'), ⟨a, c⟩, Prod.ext b.1 b.2⟩⟩⟩
  have su : ∀ g, φ (r g) ∈ W → ∃ s', (ι g, s') ∈ R := fun g m => (q'.2.1 (φ (r g))).elim fun g' e => ⟨_, (h _ _).2 ⟨g, g', e.symm, m, rfl, rfl⟩⟩
  have su' : ∀ g', r' g' ∈ W → ∃ s, (s, ι' g') ∈ R := fun g' m => (w2 g' m).elim fun g e => ⟨_, (h _ _).2 ⟨g, g', e, e ▸ m, rfl, rfl⟩⟩
  have kW : A'.K ≤ (W.comap r').map ι' := M'.k.le.trans (Subgroup.map_mono fun g m => show r' g ∈ W from ((restrictionHom_eq_one_iff_mem_fixingSubgroup q' g).2 m).symm ▸ W.one_mem)
  obtain ⟨B, le, eB⟩ := (levelsRanksParameters_holds p Z' p2 A').1 (A'.J ⊓ (W.comap r').map ι') ⟨inf_le_left, (go_geo A').2.elim fun S a => (near_of_eventually_nhds_one M' nW').elim fun T b => ⟨S ∪ T, a.1.union b.1, fun s m =>
    have j := a.2 s (Fx_le_Fx_of_subset (Set.union_subset_union_left _ Set.subset_union_left) m)
    ⟨j, (M'.j.le j).imp fun g e => ⟨b.2 s (Fx_le_Fx_of_subset (Set.subset_union_right.trans Set.subset_union_left) m) g e.2, e.2⟩⟩⟩, fun V v c s j e => ⟨j, kW (Subgroup.mem_sInf.2 fun H o => o.2.2 V v c s j e)⟩⟩
  obtain ⟨kB, hB, -⟩ := (levelsRanksParameters_holds p Z' p2 A').2.1 B le
  have jB : ∀ g' ∈ Ge Y.F, r' g' ∈ W → ι' g' ∈ B.J := fun g' m i => eB.ge ⟨M'.j.ge ⟨g', m, rfl⟩, g', i, rfl⟩
  have e2 : R.map (Z'.res.comp (.snd _ _)) = (W.comap r').map (Z'.res.comp ι') := Subgroup.ext fun σ => ⟨fun ⟨s, m, e⟩ => ((h s.1 s.2).1 m).elim fun g ⟨g', a, b, _, c⟩ => ⟨g', (a ▸ b : r' g' ∈ W), (congrArg Z'.res c).trans e⟩, fun ⟨g, m, e⟩ => (su' g m).elim fun _ o => ⟨_, o, e⟩⟩
  have s2 := lemmas_lemma12 M' (U := W.comap r') (oW.preimage q'.1)
  obtain ⟨k, ev⟩ := lemmas_lemma6 p2 M.hy cp
  obtain ⟨τ, S, f, t⟩ := tu p Z p2 A Z' B (n + 1) R ⟨⟨M.hy, hB M'.hy, cp⟩, fun ⟨s, s'⟩ m => by
      obtain ⟨g, g', e, w, rfl, rfl⟩ := (h _ _).1 m
      have : ι' g' ∈ (W.comap r').map ι' := ⟨g', (e ▸ w : r' g' ∈ W), rfl⟩
      exact ⟨M.nm g, ⟨fun s => by rw [eB]; exact and_congr ((M'.nm g').1 s) ((mul_mem_cancel_right (inv_mem this)).trans (mul_mem_cancel_left this)), le.2 ▸ (M'.nm g').2⟩,
        fun o => ⟨M.j.ge ⟨g, (res_eq_one_iff_mem_geometric M g).1 o, rfl⟩, jB _ (fx e ((res_eq_one_iff_mem_geometric M g).1 o)) (e ▸ w)⟩, fun o => jB _ ((res_eq_one_iff_mem_geometric M' g').1 o) (e ▸ w)⟩,
    ⟨fun s m => (M.k.le m).elim fun g a => (h _ _).2 ⟨g, 1, by simp [(restrictionHom_eq_one_iff_mem_fixingSubgroup q g).2 a.1], by simp [(restrictionHom_eq_one_iff_mem_fixingSubgroup q g).2 a.1], a.2, map_one _⟩, fun s => by
      rw [h, kB, M'.k]
      exact ⟨fun ⟨g, g', e, _, a, b⟩ => ⟨g', (restrictionHom_eq_one_iff_mem_fixingSubgroup q' g').1 (by rw [← e, lyingOver_hom_injective M (a.trans ι.map_one.symm), map_one, map_one]), b⟩, fun ⟨g, a, b⟩ => ⟨1, g, by simp [(restrictionHom_eq_one_iff_mem_fixingSubgroup q' g).2 a], by simp, map_one _, b⟩⟩⟩,
    ⟨fun s m => (M.j.le m).elim fun g e => e.2 ▸ su g (w1 g e.1), fun s m => by
      obtain ⟨j, g', i, rfl⟩ := eB.le m
      obtain ⟨g, a, e⟩ := w3 g' ((Subgroup.mem_map_iff_mem (lyingOver_hom_injective M')).1 (M'.j.le j)) i
      exact ⟨_, M.j.ge ⟨g, a, rfl⟩, (h _ _).2 ⟨g, g', e, w1 g a, rfl, rfl⟩⟩⟩,
    ⟨by
      convert lemmas_lemma12 M (U := W.comap (φ.comp r)) (oW.preimage (og.1.comp q.1)) using 1
      exact Subgroup.ext fun σ => ⟨fun ⟨s, m, e⟩ => ((h s.1 s.2).1 m).imp fun g ⟨_, _, b, a, _⟩ => ⟨b, (congrArg Z.res a).trans e⟩, fun ⟨g, m, e⟩ => (su g m).elim fun _ o => ⟨_, o, e⟩⟩, e2 ▸ s2, by_contra fun o => by
      have := (Birational₂.k2_of kf_holds (k0_of k0a_holds) subnormalKummerSpanBound_holds p ℚ_[p] (Qb p) (.inr ⟨.refl _⟩) n _ M'.sn nb).1
      have := (W.comap r').quotient_finite_of_isOpen (oW.preimage q'.1)
      have i := Subgroup.index_dvd_of_le (show W.comap r' ≤ (Z'.res.comp ι').ker from fun g m => (su' g m).elim fun s u => by_contra fun c => o ⟨_, u, c⟩)
      rw [Subgroup.index_ker, Nat.card_eq_zero_of_infinite, zero_dvd_iff] at i
      exact Subgroup.index_ne_zero_of_finite i⟩,
    ⟨nearOne_mono (lemmas_lemma9 M nW) fun s a ⟨g, m, e⟩ => ((h g.1 g.2).1 m).elim fun u ⟨_, _, _, b, _⟩ => (a ⟨u, (congrArg Z.res b).trans e⟩).elim fun u v => v.2 ▸ su u v.1,
      nearOne_mono (lemmas_lemma9 M' nW') fun s a ⟨g, m, e⟩ => ((h g.1 g.2).1 m).elim fun _ ⟨u, _, _, _, b⟩ => (a ⟨u, (congrArg Z'.res b).trans e⟩).elim fun u v => v.2 ▸ su' u v.1⟩, fun y a => by
      obtain ⟨y, rfl⟩ := ω'.surjective y
      have m : y ∈ Y.T := InfiniteGalois.fixedField_fixingSubgroup Y.T ▸ (mem_fixedField_iff _ _).2 fun g o => ω'.injective ((M'.i g y).symm.trans (a _ (kB.ge (M'.k.ge ⟨g, o, rfl⟩))))
      refine nearOne_mono (near_of_eventually_nhds_one M (((og.1.comp q.1).tendsto' 1 1 (by simp)).eventually (RestrictedRamification.eventually_algEquiv_apply_eq₃ (1 : Y.P) ⟨y, m⟩))) fun s b s' o => ?_
      obtain ⟨g, g', e, -, c, rfl⟩ := (h _ _).1 o
      exact (M'.i g' y).trans (congrArg ω' ((q'.2.2 g' ⟨y, m⟩).symm.trans (congrArg Subtype.val ((DFunLike.congr_fun e _).symm.trans (b g c))))), by
      convert (((isClosed_eq ((og.1.comp q.1).comp continuous_fst) (q'.1.comp continuous_snd)).inter ((W.isClosed_of_isOpen oW).preimage ((og.1.comp q.1).comp continuous_fst))).isCompact.image ((continuous_res_comp_lyingOver_hom M).prodMap (continuous_res_comp_lyingOver_hom M'))).isClosed using 1
      refine Set.ext fun σ => ⟨fun ⟨⟨s, s'⟩, m, e⟩ => ?_, fun ⟨g, a, e⟩ => ⟨_, (h _ _).2 ⟨g.1, g.2, a.1, a.2, rfl, rfl⟩, e⟩⟩
      obtain ⟨g, g', a, w, rfl, rfl⟩ := (h _ _).1 m
      exact ⟨(g, g'), ⟨a, w⟩, e⟩⟩ k 2 ev (lemmas_lemma11 M ev rk)
  obtain ⟨e, he⟩ := exists_ringEquiv_constants_compatible M
  obtain ⟨e', he'⟩ := exists_ringEquiv_constants_compatible M'
  obtain ⟨U, hU⟩ := exists_openSubgroup_of_eventually_nhds_one₂ (((eventually_all_finite f).2 fun y _ => lyingOver_hom_eventually_apply_eq M 1 y).and nW)
  refine ⟨e.symm.trans (τ.toRingEquiv.trans e'), mem_of_superset ((hs_map r q.1 (by rw [r.range_eq_top.2 q.2.1]; exact isOpen_univ) _ U.isOpen).mem_nhds (one_mem _)) ?_⟩
  rintro _ ⟨g, m, rfl⟩ a b x y u v w
  obtain ⟨g', o⟩ := q'.2.1 (φ (r g))
  obtain ⟨a, rfl⟩ := e.surjective a
  obtain ⟨b, rfl⟩ := e.surjective b
  obtain rfl : Z.res (ι g) a = b := Z.c.injective (by rw [c_res_eq_apply_c, ← he, ← he, M.i, ← u, ← q.2.2, w])
  refine ω'.injective ?_
  simp only [RingEquiv.trans_apply, e.symm_apply_apply] at v ⊢
  rw [← o, q'.2.2, v, ← M'.i, he', he', ← c_res_eq_apply_c, t _ (mem_Fx_iff_forall_apply_eq.2 (by simpa using (hU g m).1)) _ ((h _ _).2 ⟨g, g', o.symm, (hU g m).2, rfl, rfl⟩)]
  simp
omit M M' in
theorem wh_of (tu : OntoGraphConjugateSmallRank) : CompleteSourceHomTheorem := fun _ _ _ X Y _ p2 x y cy af rk og =>
  let ⟨_, _, _, _, M⟩ := exists_curveWithCusps_of_tower X x
  let ⟨_, _, _, _, M'⟩ := exists_curveWithCusps_of_tower Y y
  let ⟨_, M, c⟩ := lemmas_lemma3 M af
  (lemmas_lemma4 M M' tu p2 og (range_res_comp_ne_bot M' y cy) c rk).elim fun _ => lemmas_lemma5 p2 y cy og
end ProPGrothendieck.CurvesOverTowers
