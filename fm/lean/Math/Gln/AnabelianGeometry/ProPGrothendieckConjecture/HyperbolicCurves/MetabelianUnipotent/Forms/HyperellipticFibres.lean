import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.FormalCocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.InnerElements

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped Pointwise IntermediateField
theorem one_le_order_of_same_fibre_double_cover {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
    (g : 2 ≤ gen k F) (hy : IsHyperelliptic₂ k F) {Z : Set (Place k F)} (z : Z.Finite) :
    ∃ P ∉ Z, ∃ Q ∉ Z, P ≠ Q ∧ ∀ ω : F, ω ≠ 0 → (∀ R : Place k F, 0 ≤ formOrder₂ R ω) → 1 ≤ formOrder₂ P ω → 1 ≤ formOrder₂ Q ω := by
  obtain ⟨d, u, e⟩ := (canonical_map_birational_or_hyperelliptic g).1.resolve_left (canonical_subfield_ne_top_of_hyperelliptic g hy)
  obtain ⟨P⟩ := exists_place (k := k) (F := F)
  obtain ⟨η, n0, r, -⟩ := exists_regular_differential_ord_eq_zero (by omega) P
  obtain ⟨c, hc⟩ := (((z.union (finite_support_ordw η)).union (finite_support_ordw (dx k F u))).biUnion (t := fun P => {c | 1 ≤ ord P (u - algebraMap k F c)}) fun P _ =>
    Set.Subsingleton.finite fun a m b o => by_contra fun n => by
      have := ord_add_ge P (.inr o) (.inr ((ord_neg P _).symm ▸ m : 1 ≤ ord P (-(u - algebraMap k F a))))
      rw [neg_sub, sub_add_sub_cancel', ← map_sub, ord_const, map_eq_zero] at this
      exact this.elim (sub_ne_zero.2 n) (by omega)).exists_notMem
  have q : ∀ P, 1 ≤ ord P (u - algebraMap k F c) → P ∉ Z ∧ formOrder₂ P η = 0 ∧ ord P (u - algebraMap k F c) = 1 := fun P o => by
    have a := fun m => hc (Set.mem_biUnion (x := P) m o)
    have b := (ordw_dx_eq_ord_sub_one P (f := u - algebraMap k F c) (by omega)).2
    rw [map_sub, Derivation.map_algebraMap, sub_zero, (not_not.1 (mt Or.inr a) : formOrder₂ P _ = 0)] at b
    exact ⟨fun m => a (.inl (.inl m)), by_contra fun m => a (.inl (.inr m)), by omega⟩
  have v : k⟮(u - algebraMap k F c)⁻¹⟯ = can k F := e ▸ le_antisymm (IntermediateField.adjoin_simple_le_iff.2
    (inv_mem (sub_mem (IntermediateField.mem_adjoin_simple_self k u) (IntermediateField.algebraMap_mem _ c)))) (IntermediateField.adjoin_simple_le_iff.2 (by
      simpa using add_mem (inv_mem (IntermediateField.mem_adjoin_simple_self k (u - algebraMap k F c)⁻¹)) (IntermediateField.algebraMap_mem _ c)))
  obtain ⟨P, a, Q, b, n⟩ : {P : Place k F | 1 ≤ ord P (u - algebraMap k F c)}.Nontrivial := Set.not_subsingleton_iff.1 fun s => by
    obtain ⟨P, s⟩ : ∃ P, ∀ R : Place k F, 1 ≤ ord R (u - algebraMap k F c) → R = P := s.eq_empty_or_singleton.elim (fun o => ⟨P, fun R m => (o.le m).elim⟩) fun ⟨P, o⟩ => ⟨P, fun R m => o.le m⟩
    have := SurfaceActionLimitTower.C.finrank_adjoin_eq_finsum_poles (k := k) (u - algebraMap k F c)⁻¹
    rw [v, d, finsum_eq_single _ P fun R n => by have := mt (s R) n; rw [ord_inv]; omega, ord_inv] at this
    have := q P (by omega)
    omega
  refine ⟨P, (q P a).1, Q, (q Q b).1, n, fun ω o l m => ?_⟩
  have w := SurfaceActionLimitTower.C.mem_place_iff_on_adjoin_of_poles (u - algebraMap k F c)⁻¹ P Q (by rw [mem_iff_ord, ord_inv, (q P a).2.2]; omega) (by rw [mem_iff_ord, ord_inv, (q Q b).2.2]; omega) (η / ω)
    (v.ge (IntermediateField.subset_adjoin _ _ ⟨η, .inr r, ω, .inr l, rfl⟩))
  have t := fun R : Place k F => ordw_mul_eq_ord_add_ordw R (div_ne_zero n0 o) o
  rw [div_mul_cancel₀ _ o] at t
  have := t P
  have := t Q
  have := (q P a).2.1
  have := (q Q b).2.1
  rw [mem_iff_ord, mem_iff_ord] at w
  omega
theorem not_hypE_of_fibre_conditions {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] (A : Cu X Q) {O : Subgroup Q} (nc : ∀ V, ¬ A.IsCuspPlace V)
    (hN : ∀ V W : A.P, (∀ G, A.Lw O G → X.ev V G = 0 → X.ev W G = 0) → A.AreConjugatePlaces₂ O V W) {L : IntermediateField (Qb p) X.Ω} [Algebra (RatFunc (Qb p)) L] [FiniteDimensional (RatFunc (Qb p)) L]
    [IsScalarTower (Qb p) (RatFunc (Qb p)) L] [Algebra.IsAlgebraic L X.Ω] (hJ : ∀ s, s ∈ X.PointwiseFixingSubgroup L ↔ s ∈ A.LayerAutomorphismSet O) (hL : (L : Set X.Ω) = A.LayerFunctionSet O) {τ : L} (hτ : τ.1 = A.t) (hd : dx (Qb p) L τ ≠ 0)
    (g2 : 2 ≤ gen (Qb p) L) {pl : X.ValuationRings → Place (Qb p) L} (hpl : ∀ W : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] W → W.comap (algebraMap L X.Ω) = (pl W).1) (ur : ∀ W : A.P, formOrder₂ (pl W) (dx (Qb p) L τ) = 0)
    (zr : ∀ (W : A.P) {f : L}, f ≠ 0 → 0 ≤ ord (pl W) f → (X.ev W f = 0 ↔ 1 ≤ ord (pl W) f)) : ¬ IsHyperelliptic₂ (Qb p) L := fun hy => by
  have ht' : Transcendental (Qb p) τ.1 := hτ ▸ A.mp.rc.1
  have up : ∀ R : Place (Qb p) L, ∃ W, IsPlaceTrivialOnConstants ℚ_[p] W ∧ pl W = R := fun R => (exists_valuationSubring_extension (algebraMap L X.Ω) R.1).imp fun W w =>
    ⟨(pl_iff_exists_place_comap_eq₂ W).2 ⟨R, w⟩, Subtype.ext ((hpl _ ((pl_iff_exists_place_comap_eq₂ W).2 ⟨R, w⟩)).symm.trans w)⟩
  obtain ⟨P, p1, R, r1, n, k⟩ := one_le_order_of_same_fibre_double_cover g2 hy ((ord_finite τ).union (A.mp.rc.2.1.biUnion fun b _ => ord_finite (τ - algebraMap _ L b)))
  have pp : ∀ W, IsPlaceTrivialOnConstants ℚ_[p] W → pl W ∉ (Function.support fun V => ord V τ) ∪ ⋃ b ∈ A.B, (Function.support fun V => ord V (τ - algebraMap _ L b)) → W ∈ X.PP A.t A.Bᶜ := fun W v o => by
    have m := (i4_mem (hpl _ v) τ).2 (not_not.1 (mt Or.inl o) : ord _ τ = 0).ge
    obtain ⟨u, a, -, c, -⟩ := i4_fin (hpl _ v) ht' v m
    rw [show u = τ - algebraMap _ L (X.ev W τ) from Subtype.ext a] at c
    rw [hτ] at m c
    exact ⟨v, m, fun q => o (.inr (Set.mem_biUnion q (Function.mem_support.2 (by omega))))⟩
  obtain ⟨V, v, rfl⟩ := up P
  obtain ⟨W, w, rfl⟩ := up R
  obtain ⟨s, s1, s2⟩ := hN ⟨V, pp V v p1⟩ ⟨W, pp W w r1⟩ fun G l z => by
    obtain ⟨f, rfl⟩ : ∃ f : L, f.1 = G := ⟨⟨G, hL.ge l.1⟩, rfl⟩
    obtain rfl | f0 := eq_or_ne f 0
    · exact place_ev_zero w
    have r0 := fun U : A.P => (i4_mem (hpl _ U.2.1) f).1 (l.2.1 U)
    have := k _ (mul_ne_zero f0 hd) fun R => by
      obtain ⟨U, u, rfl⟩ := up R
      rw [ordw_mul_eq_ord_add_ordw _ f0 hd]
      by_cases o : U ∈ X.PP A.t A.Bᶜ
      · exact add_nonneg (r0 ⟨U, o⟩) (ur ⟨U, o⟩).ge
      obtain ⟨y, y', q⟩ : ∃ y y', IsParameterWithDlog A.t A.B U y y' := (em (A.t ∈ U)).elim (fun m => ⟨_, _, .inl ⟨⟨u, m, by_contra fun c => o ⟨u, m, c⟩⟩, rfl, rfl⟩⟩) fun m => ⟨_, _, .inr ⟨u, m, rfl, rfl⟩⟩
      have a := (l.2.2 U y y' q).2.resolve_left (nc U)
      obtain ⟨c, rfl, c0, d⟩ := exists_ord_differential_eq_ord_sub_one (hpl _ u) ht' (hτ ▸ q)
      rw [← IntermediateField.coe_mul, i4_lt (hpl _ u), or_iff_right (mul_ne_zero c0 f0), ord_mul _ c0 f0] at a
      omega
    have a1 := ordw_mul_eq_ord_add_ordw (pl V) f0 hd
    have a2 := ordw_mul_eq_ord_add_ordw (pl W) f0 hd
    have a3 := ur ⟨V, pp V v p1⟩
    have a4 := ur ⟨W, pp W w r1⟩
    have a5 := (zr ⟨V, pp V v p1⟩ f0 (r0 _)).1 z
    refine (zr ⟨W, pp W w r1⟩ f0 (r0 _)).2 ?_
    dsimp only at a3 a4 a5 ⊢
    omega
  exact n (Subtype.ext ((hpl _ v).symm.trans (((comap_eq_comap_iff_exists_smul_eq (L := L) V W).2 ⟨s, (hJ s).2 s1, s2⟩).symm.trans (hpl _ w))))
theorem s9_i6_of_forms_separate_points : AT' fun _ _ X _ A O h _ => (∀ V W : A.P, (∀ G, A.Lw O G → X.ev V G = 0 → X.ev W G = 0) → A.AreConjugatePlaces₂ O V W) → 6 ≤ h → A.S9 O fun _ V => A.I6 O V := by
  classical
  intro p _ Y S O h x sy ch X A tg nc hN h6
  have hp := Y.odd
  have hB := j_B
  have on := (hB.2.2.2.2.2.2.1 p X hp Y.Q A tg).1
  have mp := co_mp A.mp ⟨O, sy.1⟩ (q := id) continuousOn_id fun _ _ _ _ => rfl
  have zc := fun l => affine_matrix_cocycle_comp_openSubgroup A.mp ⟨O, sy.1⟩ (ψ := 1) (c := l)
  have ht := A.mp.rc.1
  obtain ⟨-, L, ⟨F, hF⟩, e, hL, -⟩ := (kummerCocyclesFixedFields_of_hypothesis padicSimpson_w0 p X hp).2.2 A.t _ ht (re_le mp.rc mp.ft) (homomorphismSpace_gm_of_rc mp.rc)
  have hJ : ∀ s, s ∈ X.PointwiseFixingSubgroup L ↔ s ∈ A.LayerAutomorphismSet O := fun s => e ▸ Iff.rfl
  replace hL : (L : Set X.Ω) = A.LayerFunctionSet O := hL
  rw [← e] at mp zc
  have st : ∀ {W : X.ValuationRings} {s}, IsPlaceTrivialOnConstants ℚ_[p] W → s ∈ A.J → s • W = W → A.π s = 1 := fun v a b => by_contra fun c => nc _ ⟨v, _, a, b, c⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : L, τ.1 = A.t := ⟨⟨A.t, hL.ge fun s m => mem_Fx_iff_forall_apply_eq.1 (A.mp.ft m.1) _ rfl⟩, rfl⟩
  obtain ⟨γ, gn⟩ := have := isAlgebraic_adjoin_transcendental ht; exists_genus_of_adjoin_finset _ ht F L hF (hτ ▸ τ.2)
  have g6 : 6 ≤ γ := by
    obtain ⟨n, V, s, y, rp, cg, -, -, pg⟩ := inertia_presentation_of_base padicSimpson_w0 curveGroupComparison_holds p X hp A.t A.B L γ (hτ ▸ τ.2) A.mp.ne gn mp.rc
    choose l l1 l2 using fun i => ((hB.1 p Y S O h x sy ch).2.2 1 (Pi.single i 1) ⟨continuousOn_const, continuousOn_const, rfl, by simp⟩).2 (by simp [SeriesGrowthTranscendence.sy])
    have li : LinearIndependent ℂ_[p] fun i => l i ∘ A.π ∘ y := Fintype.linearIndependent_iff.2 fun c hc j => by
      have z := cocycle_sum_mul l1 c
      obtain ⟨w, hw, -⟩ := sy.2
      obtain ⟨a, a1, a2⟩ := on (x j)
      have b := (pg _ (zc _ z)).2.1 a ((hJ a).2 ⟨a1, by rw [a2, hw]; exact (w j).2⟩)
      have c1 := (z.2.2.2 1 (one_mem _) 1 (one_mem _)).2
      rw [mul_one, Pi.one_apply, one_mul, left_eq_add] at c1
      rw [show (_ ∘ A.π) ∘ y = 0 from funext fun i => by simpa using congrFun hc i, show (_ ∘ A.π) ∘ s = 0 from funext fun i => by
        simpa [st (pl_of_pm_homomorphismSpace (rp.1 i).choose_spec.choose_spec) ((hJ _).1 (cg i).1).1 (cg i).2.1] using c1] at b
      simpa [a2, fun i => show l i (x j) = _ from congrFun (l2 i).1 j, Pi.single_apply, -Fintype.sum_sum_type] using b
    have a := li.fintype_card_le_finrank
    simp at a
    omega
  have := isAlgebraic_of_gn gn
  obtain ⟨_, _, _, rfl⟩ := gn
  have ht' : Transcendental (Qb p) τ.1 := hτ ▸ ht
  have hd : dx (Qb p) L τ ≠ 0 := fun e => (exists_const_of_dx_eq_zero e).elim fun a e => ht' (e ▸ isAlgebraic_algebraMap a)
  have := exists_place (k := Qb p) (F := L)
  choose! pl hpl using fun W : X.ValuationRings => (pl_iff_exists_place_comap_eq₂ (L := L) W).1
  have ur : ∀ W : A.P, formOrder₂ (pl W) (dx (Qb p) L τ) = 0 := fun W => basePoints_aux (hpl _ W.2.1) hp (hτ ▸ mp.rc) (by rw [hτ]; exact W.2)
  have dv : ∀ ω : L, ω ≠ 0 → ∃ f : L, f ≠ 0 ∧ ∀ R : Place (Qb p) L, formOrder₂ R ω = ord R f + formOrder₂ R (dx (Qb p) L τ) := fun ω o =>
    ⟨ω / _, div_ne_zero o hd, fun R => by rw [← ordw_mul_eq_ord_add_ordw R (div_ne_zero o hd) hd, div_mul_cancel₀ _ hd]⟩
  have lw : ∀ f : L, f ≠ 0 → (∀ R : Place (Qb p) L, 0 ≤ ord R f + formOrder₂ R (dx (Qb p) L τ)) → A.Lw O f := fun f f0 m => by
    refine ⟨hL.le f.2, fun W => (i4_mem (hpl _ W.2.1) f).2 (by have := m (pl W); have := ur W; omega), fun W w w' k => ?_⟩
    have v := pl_of_pm_homomorphismSpace k
    obtain ⟨u, rfl, u0, o⟩ := exists_ord_differential_eq_ord_sub_one (hpl _ v) ht' (hτ ▸ k)
    have a := m (pl W)
    rw [← IntermediateField.coe_mul, i4_mem (hpl _ v), i4_lt (hpl _ v), ord_mul _ u0 f0]
    exact ⟨by omega, .inr (.inr (by omega))⟩
  have zr : ∀ (W : A.P) {f : L}, f ≠ 0 → 0 ≤ ord (pl W) f → (X.ev W f = 0 ↔ 1 ≤ ord (pl W) f) := fun W f f0 o => by
    rw [ev_eq_zero_iff_valuation_lt_one W.2.1 ((i4_mem (hpl _ W.2.1) _).2 o), i4_lt (hpl _ W.2.1), or_iff_right f0]
  have nh : ¬ IsHyperelliptic₂ (Qb p) L := not_hypE_of_fibre_conditions A nc hN hJ hL hτ hd (by omega) hpl ur zr
  have bs : ∀ W, ∃ f : L, f ≠ 0 ∧ A.Lw O f ∧ ord (pl W) f + formOrder₂ (pl W) (dx (Qb p) L τ) = 0 := fun W => by
    obtain ⟨ω, o, a, b⟩ := exists_regular_differential_ord_eq_zero (by omega) (pl W)
    obtain ⟨f, f0, e⟩ := dv ω o
    exact ⟨f, f0, lw f f0 fun R => e R ▸ a R, e _ ▸ b⟩
  obtain ⟨D, dt⟩ := exists_derivation_parameter_eq_one ev_holds₂ hp ht
  have z2 : ∀ (W : A.P) {f : L}, 1 ≤ ord (pl W) f → (X.ev W (D f) = 0 ↔ 2 ≤ ord (pl W) f) := fun W f o => by
    obtain ⟨c, hc⟩ := SurfaceActionLimitTower.C.exists_derivation_algebraMap_eq_dx_mul (F := L) D
    obtain ⟨a, b⟩ := ordw_dx_eq_ord_sub_one (pl W) (f := f) (by omega)
    have q := ordw_mul_eq_ord_add_ordw (pl W) (div_ne_zero a hd) hd
    rw [div_mul_cancel₀ _ hd, ur, b] at q
    have c1 : (dx (Qb p) L τ).1 * c = 1 := (hc τ).symm.trans ((congrArg D hτ).trans dt)
    rw [show D f.1 = (dx (Qb p) L f / dx (Qb p) L τ).1 from (hc f).trans (by rw [eq_inv_of_mul_eq_one_right c1, IntermediateField.coe_div, div_eq_mul_inv]; rfl), zr W (div_ne_zero a hd) (by omega)]
    omega
  intro n G T S hS sp
  obtain ⟨a, m, V, li, zs, vs, u, u0, rel⟩ := derived_relation_at_zeros_of_generic_form hp A sy.1 dt (fun W => by
    obtain ⟨f, f0, l, h2⟩ := bs W
    refine ⟨f, l, fun w w' k => ?_⟩
    have v := pl_of_pm_homomorphismSpace k
    obtain ⟨u, rfl, u0, o⟩ := exists_ord_differential_eq_ord_sub_one (hpl _ v) ht' (hτ ▸ k)
    have b := ord_mul (pl W) u0 f0
    rw [← IntermediateField.coe_mul]
    refine .inr ⟨nc W, hL.le (u * f).2, (i4_lt (hpl _ v) _).2 (.inr (by omega)), fun z m l => ?_⟩
    obtain ⟨z, rfl⟩ : ∃ z' : L, z'.1 = z := ⟨⟨z, hL.ge m⟩, rfl⟩
    rcases eq_or_ne z 0 with rfl | z0
    · simp
    have := ((i4_lt (hpl _ v) _).1 l).resolve_left z0
    rw [i4_le (hpl _ v) z0 (mul_ne_zero u0 f0)]
    omega) (fun W => by
    obtain ⟨f, f0, l, h2⟩ := bs W
    rw [ur] at h2
    exact ⟨f, l, fun e => by have := (zr W f0 (by omega)).1 e; omega⟩) n G T S hS sp
  refine ⟨a, m, V, li, zs, vs, fun j i ji => by_contra fun no => ?_⟩
  have lb : ∀ b : Fin n → Qb p, A.Lw O (∑ i, b i • G i) := fun b => (sp _).2 ((Submodule.mem_span_range_iff_exists_fun _).2 ⟨b, rfl⟩)
  have eb : ∀ l b, Fintype.linearCombination (Qb p) (fun i => X.ev (V l) (G i)) b = X.ev (V l) (∑ i, b i • G i) := fun l b =>
    (sum_smul_mem_and_eval_sum (V l).2.1 b fun i => ((sp _).2 (Submodule.subset_span ⟨i, rfl⟩)).2.1 _).2.symm
  obtain ⟨c, R, o, c1, c2, c3, c4, c5⟩ := exists_minimal_support_linear_relation (fun l => Fintype.linearCombination (Qb p) fun i => X.ev (V l) (G i)) j i ji fun b k => by_contra fun e =>
    no ⟨_, lb b, eb j b ▸ e, fun l => eb _ b ▸ k l⟩
  simp only [eb] at c1 c5
  replace c1 : ∀ H, A.Lw O H → ∑ l, c l * X.ev (V l) H = 0 := fun H k => by
    obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((sp _).1 k)
    exact c1 b
  refine not_eq_case_special_divisor_bound nh g6 (R.image fun l => pl (V l)) (pl (V o)) (fun k => ?_) (Finset.card_image_le.trans c2) fun ω ω0 r1 r2 => ?_
  · obtain ⟨l, k, e⟩ := Finset.mem_image.1 k
    obtain ⟨s, s1, s2⟩ := (comap_eq_comap_iff_exists_smul_eq (L := L) (V o) (V l)).1 (by rw [hpl _ (V l).2.1, hpl _ (V o).2.1, e])
    exact c3 (zs.2.1 o l ⟨s, (hJ s).1 s1, s2⟩ ▸ k)
  obtain ⟨f, f0, e⟩ := dv ω ω0
  simp only [Finset.forall_mem_image, e, ur, add_zero] at r1 r2 ⊢
  have l := lw f f0 r1
  have r0 : ∀ W : A.P, 0 ≤ ord (pl W) f := fun W => by have := r1 (pl W); rwa [ur, add_zero] at this
  have q := c1 f l
  rw [Finset.sum_eq_single o (fun b _ k => by
    by_cases c0 : c b = 0
    · rw [c0, zero_mul]
    · rw [(zr _ f0 (r0 _)).2 (r2 (((c4 b).1 c0).resolve_left k)), mul_zero]) (by simp), mul_eq_zero, or_iff_right ((c4 o).2 (.inl rfl))] at q
  have q1 := (zr _ f0 (r0 _)).1 q
  refine ⟨q1, fun q2 b k => ?_⟩
  have := congrFun (c5 _ (fun b => rel c c1 f l (fun b k => ((c4 b).1 k).elim (· ▸ q) fun k => (zr _ f0 (r0 _)).2 (r2 k)) _ (lb b)) fun b k =>
    ((c4 b).1 (left_ne_zero_of_mul (left_ne_zero_of_mul k))).resolve_left fun e => k (by rw [e, (z2 _ q1).2 q2, mul_zero, zero_mul])) b
  exact (z2 _ (r2 k)).1 (by simpa [u0, (c4 b).2 (.inr k)] using this)
theorem nonhyperellipticGenusSixCondition_holds : NonhyperellipticGenusSixCondition := by
  rintro p _ Y S _ h x sy ch X A tg nc rfl hN h6
  exact formInjectivity_statement_holds p X Y.odd Y.Q A ⟨⊤, Subgroup.normal_top⟩ tg (s9_i6_of_forms_separate_points p Y S _ h x sy ch X A tg nc hN h6)
theorem nonhyperellipticGenusSix_of_genericZerosParallelPair (gp2 : ProPGrothendieck.HyperbolicCurves.GenericZerosParallelPair) : ProPGrothendieck.HyperbolicCurves.NonhyperellipticGenusSixCondition := (fun _ => nonhyperellipticGenusSixCondition_holds) gp2
end ProPGrothendieck.HyperbolicCurves
