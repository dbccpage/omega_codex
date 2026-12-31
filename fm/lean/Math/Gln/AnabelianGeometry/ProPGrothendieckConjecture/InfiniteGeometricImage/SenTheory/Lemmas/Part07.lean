import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SenTheory.Lemmas.Part21
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.SO.G
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T.B Filter
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {X : ClosedCurveField p} {w : AbsoluteValue X.Ω ℝ} {D : Derivation (Qb p) X.Ω X.Ω} {L : IntermediateField (Qb p) X.Ω} {W : ResidueDisc₂ X.Ω} {s t : X.Ω} {B : Set (Qb p)} {T : Set X.Ω} {N : Subgroup X.Au}
theorem z_as (na : IsNonarchimedean w) {ζ y G : X.Ω} (z : IsPrimitiveRoot ζ p) (z1 : w (ζ - 1) < 1) (G1 : w G ≤ 1) (e : y ^ p = 1 + (ζ - 1) ^ p * G) {c : X.Au} (i : c ∈ AbsoluteValueInertiaSet X w) (c1 : c ζ = ζ) (c2 : c G = G) : c y = y := by
  have rt : ∀ {η ω : X.Ω}, IsPrimitiveRoot η p → ω ^ p = 1 → w (ω - 1) ≤ w (η - 1) := fun {η ω} h o => by
    obtain ⟨k, -, rfl⟩ := h.eq_pow_of_pow_eq_one o
    have : w η = 1 := (pow_eq_one_iff_of_nonneg (w.nonneg _) hp.out.ne_zero).1 (by rw [← map_pow, h.1, map_one])
    clear o
    induction k with
    | zero => simp
    | succ k ih => exact (show η * (η ^ k - 1) + (η - 1) = η ^ (k + 1) - 1 by ring) ▸ (na _ _).trans (max_le (by rwa [map_mul, this, one_mul]) le_rfl)
  have n := sub_ne_zero.2 (z.ne_one hp.out.one_lt)
  have y1 : w (y - 1) ≤ w (ζ - 1) := not_lt.1 fun l => by
    have := congrArg w (z.pow_sub_pow_eq_prod_sub_mul y 1 hp.out.pos)
    rw [map_prod, Finset.prod_congr rfl fun ω m => show w (y - ω * 1) = w (y - 1) from abv_eq_of_abv_sub_lt₂ na (by
      rw [mul_one, sub_sub_sub_cancel_left, w.map_sub]; exact (rt z ((Polynomial.mem_nthRootsFinset hp.out.pos _).1 m)).trans_lt l), Finset.prod_const, z.card_nthRootsFinset, e, one_pow, add_sub_cancel_left, map_mul, map_pow] at this
    exact (pow_lt_pow_left₀ l (w.nonneg _) hp.out.ne_zero).not_ge (this.ge.trans (mul_le_of_le_one_right (by positivity) G1))
  have y2 : w y = 1 := (abv_eq_of_abv_sub_lt₂ na (b := 1) (by rw [map_one]; exact y1.trans_lt z1)).trans (map_one w)
  have y0 : y ≠ 0 := w.ne_zero_iff.1 (y2 ▸ one_ne_zero)
  have o : (c y / y) ^ p = 1 := by rw [div_pow, ← map_pow, e, map_add, map_mul, map_pow, map_sub, c1, c2, map_one, ← e, div_self (pow_ne_zero _ y0)]
  refine (div_eq_one_iff_eq y0).1 (by_contra fun u => ?_)
  have := i ((y - 1) / (ζ - 1)) (by rw [map_div₀]; exact div_le_one_of_le₀ y1 (w.nonneg _))
  rw [map_div₀ c, map_sub c, map_sub c, c1, map_one, show (c y - 1) / (ζ - 1) - (y - 1) / (ζ - 1) = (c y / y - 1) * y / (ζ - 1) by field, map_div₀, map_mul, y2, mul_one, div_lt_one (w.pos n)] at this
  exact this.not_ge (rt (by have := IsPrimitiveRoot.orderOf (c y / y); rwa [orderOf_eq_prime o u] at this) z.1)
variable (tr : Transcendental (Qb p) t) (tT : t ∈ T) (mL : ∀ a, a ∈ L ↔ ∀ g ∈ N, g a = a)
  (pp : ∀ s ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃), s ∉ N → ∃ U : Subgroup X.Au, N ≤ U ∧ s ∉ U ∧ (∃ F : Set X.Ω, F.Finite ∧ X.PointwiseFixingSubgroup (F ∪ X.ConstantField₃) ≤ U) ∧ ∃ e, ∀ g ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃), g ^ p ^ e ∈ U) (le : N ≤ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃))
include mL le in
theorem z_le : adjoin (Qb p) T ≤ L := fun a m => (mL a).2 fun _ k => mem_Fx_iff_forall_apply_eq.1 ((Fx_adjoin_Qb_eq_Fx_union_Cs T).ge (le k)) a m
include tr tT mL pp le
theorem z_cl : X.PointwiseFixingSubgroup L ≤ N := fun h m => by_contra fun n => by
  have := z_gal tr (subset_adjoin (Qb p) T tT)
  have m' := Fx_le_Fx_of_subset (z_le mL le) m
  obtain ⟨U, u1, u2, u3, -⟩ := pp h ((Fx_adjoin_Qb_eq_Fx_union_Cs T).le m') n
  obtain ⟨γ, rfl⟩ := z_on m'
  refine u2 ((InfiniteGalois.fixingSubgroup_fixedField ⟨U.comap (zi _), Subgroup.isClosed_of_isOpen _ (z_op u3)⟩).le fun a => mem_Fx_iff_forall_apply_eq.1 m a ((mL a).2 fun g k => ?_))
  obtain ⟨δ, rfl⟩ := z_on ((Fx_adjoin_Qb_eq_Fx_union_Cs T).ge (le k))
  exact (mem_fixedField_iff _ _).1 a.2 δ (u1 k)
omit le in
theorem exists_sm_dk_or_exists_sp1 (p2 : p ≠ 2) (na : IsNonarchimedean w) (vc : ∀ a, w (X.c a) = ‖a‖) (un : ∀ V ∈ X.PP t Bᶜ, ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • V = V → s ∈ N) {M} (m0 : adjoin (Qb p) T ≤ M) (l : M < L) (hs : IsSmoothWithCoordinate w D M s) (dk' : IsDiscParameter₂ w D M W s)
    (sP : ∀ V, CurveTowers.T.L.PlaceLiesInLocalDisc p W V → V ∈ X.PP t Bᶜ) (m4 : AbsoluteValueInertiaSet X w ∩ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) ⊆ X.PointwiseFixingSubgroup M) : (∃ M' W', M ≤ M' ∧ ¬ M' ≤ M ∧ W.A ≤ W'.A ∧ M' ≤ L ∧ IsSmoothWithCoordinate w D M' s ∧ IsDiscParameter₂ w D M' W' s ∧ AbsoluteValueInertiaSet X w ∩ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) ⊆ X.PointwiseFixingSubgroup M') ∨
      ∃ ζ η G y z σ, IsRadicialStep w D M ζ η G y z σ ∧ y ∈ L ∧ y ≠ 0 := by
  have m1 := l.le
  have d0 := hs.2.2.2.1
  have al := MarkedLine.isAlgebraic_over_simple_adjoin X.dim (u1_tr dk' d0)
  have tM : t ∈ M := m0 (subset_adjoin _ _ tT)
  have := z_gal tr tM
  have G : ∀ γ, zi M γ ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) := fun γ => (Fx_adjoin_Qb_eq_Fx_union_Cs T).le (Fx_le_Fx_of_subset m0 (lift_mem_fixingSubgroup γ))
  obtain ⟨a, a1, a2⟩ := SetLike.exists_of_lt l
  obtain ⟨γ, n⟩ := not_forall.1 (mt (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := M) a).2 fun ⟨x, e⟩ => a2 (e ▸ x.2))
  obtain ⟨U, u1, u2, u3, e, u4⟩ := pp _ (G γ) fun o => n ((mL a).1 a1 _ o)
  obtain ⟨ζ, y, σ, hζ, y0, hy, e, k⟩ := exists_kummer_step_of_degree_prime (U.comap (zi M)) (z_op u3) (fun o => u2 (o.ge trivial)) fun g => show zi M _ ∈ U from map_pow (zi M) g _ ▸ u4 _ (G g)
  have yL : y ∈ L := (mL y).2 fun g o => by
    obtain ⟨δ, rfl⟩ := z_on (L := M) (mem_Fx_iff_forall_apply_eq.2 fun x m => (mL x).1 (m1 m) g o)
    exact k δ (u1 o)
  obtain ⟨g, hg, G, hG, η, e1, vG, hη⟩ := kummerNormalForm_of s0_holds p X.Ω w D M p2 na vc s ζ hs hζ (y ^ p) hy (pow_ne_zero _ y0)
  have g0 : g ≠ 0 := fun h => pow_ne_zero p y0 (by rw [e1, h, zero_pow hp.out.ne_zero, zero_mul])
  have e2 : (y / g) ^ p = 1 + η ^ p • G := by rw [div_pow, e1, mul_div_cancel_left₀ _ (pow_ne_zero _ g0)]
  have e3 : σ (y / g) = ζ • (y / g) := by rw [map_div₀, e, show σ g = g from σ.commutes ⟨g, hg⟩, smul_div_assoc]
  replace yL := div_mem yL (m1 hg)
  replace y0 := div_ne_zero y0 g0
  generalize y / g = y at e2 e3 yL y0
  have ne : σ y ≠ y := fun o => hζ.ne_one hp.out.one_lt (smul_left_injective _ y0 (e3.symm.trans (o.trans (one_smul _ _).symm)))
  rcases hη with rfl | ⟨h1, h2, h3⟩
  · have MM : M ≤ M⟮y⟯.restrictScalars (Qb p) := fun x m => M⟮y⟯.algebraMap_mem ⟨x, m⟩
    have ad : ∀ g ∈ X.PointwiseFixingSubgroup M, g y = y → g ∈ X.PointwiseFixingSubgroup (M⟮y⟯.restrictScalars (Qb p)) := fun g m o => by
      obtain ⟨δ, rfl⟩ := z_on m
      exact fun x => (mem_fixingSubgroup_adjoin_iff {y} δ).2 (by rintro _ rfl; exact o) x
    obtain ⟨A', a1, a2⟩ := h1_of p X.Ω w D M p2 na vc s al d0 _ ζ G y hs dk' hζ hG vG e2 fun R r => by
      by_contra! n
      have := z_gal tr (MM tM)
      obtain ⟨c, c1, c2⟩ := exists_smul_eq_of_agree_on_subfield (L := M⟮y⟯.restrictScalars (Qb p)) (V := R) (V' := (zi M σ)⁻¹ • R) fun a m => by
        rw [mem_smul_valuationSubring_iff_inv_apply_mem, inv_inv, ← R.valuation_le_one_iff, ← R.valuation_le_one_iff]
        exact iff_of_eq (congrArg (· ≤ 1) (valuation_map_eq_of_mem_adjoin (p := p) R (β := ⟨_, add_mem (one_mem _) (IntermediateField.smul_mem _ hG)⟩) y0 e2 σ (e3.trans (Algebra.smul_def _ _))
          ((pow_eq_one_iff_left hp.out.ne_zero).1 (by rw [← map_pow, ← map_pow, hζ.pow_eq_one, map_one, map_one])) (fun b => n b b.2) m).symm)
      exact ne ((congrArg σ (mem_Fx_iff_forall_apply_eq.1 c1 y (mem_adjoin_simple_self M y))).symm.trans ((mL y).1 yL _ (un R (sP R r) (zi M σ * c)
        (Fx_le_Fx_of_subset (Set.insert_subset tM z_cs) (mul_mem (lift_mem_fixingSubgroup σ) (Fx_le_Fx_of_subset MM c1))) (by rw [mul_smul, c2, smul_inv_smul]))))
    obtain ⟨W', k1, k2⟩ := (h0_main p X.Ω w D _ p2 na vc s al d0).2 _ a2
    refine .inl ⟨_, W', MM, fun o => ne (σ.commutes ⟨y, o (mem_adjoin_simple_self M y)⟩), fun x m => k2 x (a1 m) ((dk'.2.2.1 x).1 m).2.1,
      fun x m => (mL x).2 fun g o => mem_Fx_iff_forall_apply_eq.1 (ad g (mem_Fx_iff_forall_apply_eq.2 fun x m => (mL x).1 (m1 m) g o) ((mL y).1 yL g o)) x m, CurveTowers.T.K.sl_of p X.Ω w D M p2 na vc s ζ G y hs hζ hG vG e2, k1, fun c m => ad c (m4 m) ?_⟩
    exact z_as na (ζ := X.c ζ) (hζ.map_of_injective X.c.injective) (by rw [← map_one X.c, ← map_sub, vc]; exact (norm_sub_one_pos_and_lt_one hζ).2) vG (by rw [e2, Algebra.smul_def, map_pow, map_sub, map_one]; rfl) m.1
      (mem_Fx_iff_forall_apply_eq.1 m.2 _ (.inr ⟨_, rfl⟩)) (mem_Fx_iff_forall_apply_eq.1 (m4 m) G hG)
  · exact .inr ⟨ζ, η, G, y, η⁻¹ • (y - 1), σ, ⟨hζ, h1, h2, ((s0_holds p X.Ω w D _ p2 na vc s hs).2 G hG).2.2 h3, e2, by rw [smul_inv_smul₀ (norm_pos_iff.1 ((norm_nonneg _).trans_lt h1)), add_sub_cancel], e3⟩, yL, y0⟩
theorem z_max (p2 : p ≠ 2) (na : IsNonarchimedean w) (vc : ∀ a, w (X.c a) = ‖a‖) (un : ∀ V ∈ X.PP t Bᶜ, ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • V = V → s ∈ N) (sm : IsSmoothWithCoordinate w D (adjoin (Qb p) T) s) (dk : IsDiscParameter₂ w D (adjoin (Qb p) T) W s)
    (sP : ∀ V, CurveTowers.T.L.PlaceLiesInLocalDisc p W V → V ∈ X.PP t Bᶜ) : ∃ M W', adjoin (Qb p) T ≤ M ∧ M ≤ L ∧ IsSmoothWithCoordinate w D M s ∧ IsDiscParameter₂ w D M W' s ∧ W.A ≤ W'.A ∧ AbsoluteValueInertiaSet X w ∩ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) ⊆ X.PointwiseFixingSubgroup M ∧
      (M = L ∨ ∃ ζ η G y z σ, IsRadicialStep w D M ζ η G y z σ ∧ y ∈ L ∧ y ≠ 0) := by
  classical
  have d0 := sm.2.2.2.1
  have s0 : s ≠ 0 := fun o => d0 (by rw [o, map_zero])
  have al := MarkedLine.isAlgebraic_over_simple_adjoin X.dim (u1_tr dk d0)
  have h0 := fun L => h0_main p X.Ω w D L p2 na vc s al d0
  let P : Set (IntermediateField (Qb p) X.Ω × Subring X.Ω) := {x | x.1 ≤ L ∧ IsSmoothWithCoordinate w D x.1 s ∧ (∃ R, IsDiscParameter₂ w D x.1 ⟨R, x.2⟩ s) ∧ AbsoluteValueInertiaSet X w ∩ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) ⊆ X.PointwiseFixingSubgroup x.1 ∧ (adjoin (Qb p) T, W.A) ≤ x}
  have b : (adjoin (Qb p) T, W.A) ∈ P := ⟨z_le mL le, sm, ⟨W.W, dk⟩, fun _ m => (Fx_adjoin_Qb_eq_Fx_union_Cs T).ge m.2, le_rfl⟩
  obtain ⟨⟨M, A⟩, -, ⟨m1, hs, ⟨R, dk'⟩, m4, m5⟩, mx⟩ := zorn_le_nonempty₀ P (fun c cP ch _ _ => by
    have cP := Set.insert_subset b cP
    have ch := ch.insert (a := (adjoin (Qb p) T, W.A)) fun x m _ => .inl (cP (.inr m)).2.2.2.2
    let _ := IsChain.linearOrder (s := insert (adjoin (Qb p) T, W.A) c) fun _ ha _ hb h => Or.imp (fun l => lt_of_le_of_ne l h) (fun l => lt_of_le_of_ne l h.symm) (ch ha hb h)
    let _ : OrderBot ↥(insert (adjoin (Qb p) T, W.A) c) := { bot := ⟨_, .inl rfl⟩, bot_le := fun x => (cP x.2).2.2.2.2 }
    choose R hR using fun x : ↥(insert (adjoin (Qb p) T, W.A) c) => (cP x.2).2.2.1
    have mo : Monotone fun x : ↥(insert (adjoin (Qb p) T, W.A) c) => x.1.1 := fun _ _ h => h.1
    have u : ∀ a, a ∈ ⨆ x : ↥(insert (adjoin (Qb p) T, W.A) c), x.1.1 ↔ ∃ x : ↥(insert (adjoin (Qb p) T, W.A) c), a ∈ x.1.1 := fun a => by
      rw [← SetLike.mem_coe, coe_iSup_of_directed mo.directed_le, Set.mem_iUnion]; rfl
    obtain ⟨W', k1, k2⟩ := (h0 _).2 _ (embedding_condition_iSup hR s0 (fun x => (h0 _).1 _ (hR x)) (fun x y (h : x.1 ≤ y.1) => h.2) u)
    have l : ∀ x : ↥(insert (adjoin (Qb p) T, W.A) c), x.1 ≤ (⨆ x : ↥(insert (adjoin (Qb p) T, W.A) c), x.1.1, W'.A) := fun x => ⟨fun a m => (u a).2 ⟨x, m⟩,
      fun a m => k2 a (le_iSup (fun x => (⟨R x, x.1.2⟩ : ResidueDisc₂ X.Ω).A) x m) (((hR x).2.2.1 a).1 m).2.1⟩
    exact ⟨_, ⟨iSup_le fun x => (cP x.2).1, smooth_field_of_monotone_union vc na (fun x => (cP x.2).2.1) mo u, ⟨W'.W, k1⟩, fun g m => mem_Fx_iff_forall_apply_eq.2 fun a o => ((u a).1 o).elim fun x => mem_Fx_iff_forall_apply_eq.1 ((cP x.2).2.2.2.1 m) a, l ⊥⟩,
      fun x m => l ⟨x, .inr m⟩⟩) _ b
  refine ⟨M, ⟨R, A⟩, m5.1, m1, hs, dk', m5.2, m4, m1.eq_or_lt.imp_right fun l => ?_⟩
  exact (exists_sm_dk_or_exists_sp1 tr tT mL pp p2 na vc un m5.1 l hs dk' (fun V r => sP V (u1_dn vc dk' r d0 dk m5.2)) m4).resolve_left fun ⟨M', W', a1, a2, a3, a4, a5, a6, a7⟩ =>
    a2 (mx (y := (M', W'.A)) ⟨a4, a5, ⟨W'.W, a6⟩, a7, m5.1.trans a1, m5.2.trans a3⟩ ⟨a1, a3⟩).1
omit tr tT mL pp le
theorem transcendental_of_rim (h : LiesOverDiscRim X t w) : Transcendental (Qb p) t := fun o => by
  obtain ⟨a, rfl⟩ := isAlgebraic_Qb_iff_mem_Cs.1 o
  obtain ⟨-, -, z, r, r0, k⟩ := h
  exact ((norm_pos_iff.2 r0).trans_le (le_max_left _ _)).ne (by rw [← k a, sub_self, map_zero])
theorem z_in (p2 : p ≠ 2) (na : IsNonarchimedean w) (vc : ∀ a, w (X.c a) = ‖a‖) {ζ η G y z σ} (h : IsRadicialStep w D L ζ η G y z σ) {a} (m : a ∈ L⟮y⟯) (l : w a ≤ 1) : w (σ a - a) < 1 :=
  lt_of_mul_lt_mul_right (a := ‖η‖) (((st_of s0_holds p X.Ω w D _ p2 na vc ζ η G y z σ _ _ h rfl rfl).2.2.2 a m).2.1.trans_lt
    ((mul_le_of_le_one_right (norm_nonneg _) l).trans_lt (by rw [one_mul]; exact h.2.1))) (norm_nonneg _)
omit hp in
theorem auxiliary_statement_holds₆ : DD := by
  intro p hp X p2 t B w T N _ rm fT tT le nm pp un i D s W L sm dk sP mL
  have tr := transcendental_of_rim rm
  obtain ⟨M, W', m0, m1, hs, dk', l, -, rfl | ⟨ζ, η, G, y, z, σ, h, yL, y0⟩⟩ := z_max tr tT mL pp le p2 rm.1 rm.2.1 un sm dk sP
  · refine ⟨W', dk', l, fun V v => ⟨insert (s - X.c (X.ev V s)) T, fT.insert _, fun g m gV gi => ?_⟩⟩
    obtain ⟨a, b⟩ := u1_sz v dk'.2.2.2.2.2.1
    obtain ⟨k, d⟩ := z_rc rm.1 rm.2.1 dk' sm.2.2.2.1 (b dk'.2.1.2.1)
    have st : ∀ g ∈ X.PointwiseFixingSubgroup T, ∀ a, g a ∈ M → a ∈ M := fun g m a o => (mL a).2 fun n k => g.injective (by simpa using (mL _).1 o _ (nm g m n k))
    have m' := Fx_le_Fx_of_subset (Set.subset_insert _ _) m
    exact (exists_mul_mem_absoluteValueInertiaSet rm.1 rm.2.1 k d v (valuation_sub_placeValue_lt_one (Pl_Qb_iff_Pl_padic.1 v.1) a) (mem_Fx_iff_forall_apply_eq.1 m _ (.inl rfl)) gV (fun a => ⟨st g m' a, fun o => st _ (inv_mem m') _ (by rwa [hf2_ii'])⟩) gi).imp fun h o => ⟨z_cl tr tT mL pp le o.1, o.2⟩
  · have := z_gal tr (m0 (subset_adjoin _ _ tT))
    obtain ⟨R, r⟩ := on_V rm.1
    obtain ⟨τ, t1, t2⟩ := exists_inertia_lift R M⟮y⟯ σ fun a m o => (r _).2.2 (z_in p2 rm.1 rm.2.1 h m ((r a).1.1 o))
    have := (mL y).1 yL _ (i ⟨fun a o => (r _).2.1 (t1 a ((r a).1.2 o)), (Fx_adjoin_Qb_eq_Fx_union_Cs T).le (Fx_le_Fx_of_subset m0 (lift_mem_fixingSubgroup τ))⟩)
    exact (h.1.ne_one hp.out.one_lt (smul_left_injective _ y0 (h.2.2.2.2.2.2.symm.trans ((t2 y (mem_adjoin_simple_self M y)).symm.trans (this.trans (one_smul _ _).symm))))).elim
end ProPGrothendieck.SO.G
