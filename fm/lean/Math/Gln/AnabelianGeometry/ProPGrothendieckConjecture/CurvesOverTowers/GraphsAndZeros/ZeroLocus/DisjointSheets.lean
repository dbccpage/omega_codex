import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.GraphsAndZeros.ZeroLocus.VanishingForms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AllIsomorphisms.Lemmas.Part01

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves Topology Metric
open scoped Pointwise Classical
variable {p : ℕ} [hp : Fact p.Prime] {X : ClosedCurveField p} {A : CurveWithCusps X} {f : X.Ω} {ε : ℝ} (p2 : p ≠ 2) (c0 : A.C = ∅) (ht : Transcendental (Qb p) f) (ft : A.J ≤ X.PointwiseFixingSubgroup {f}) (e0 : 0 < ε)
variable (A) in
def zlC (f : X.Ω) (y : ℂ_[p]) (ε : ℝ) : Prop := ∃ (κ : Type) (_ : Finite κ) (u b : κ → X.Ω) (V : κ → X.ValuationRings) (ρ : Qb p) (z : ℂ_[p]), ‖z‖ ≤ ‖ρ‖ ∧ (∀ j, A.AllClassesExpandOnSheet (u j) (V j) ρ (b j) ∧ ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X (u j) (V j) ρ (b j),
  (f ∈ W ∧ ‖X.ev W f - y‖ ≤ ε) ∧ ∀ i, W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X (u i) (V i) ρ (b i) → j = i) ∧ ∀ δ > 0, ∃ η > 0, ∀ W ∈ X.PP f Set.univ, ‖X.ev W f - y‖ < η → ∃ j, W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X (u j) (V j) ρ (b j) ∧ ‖X.ev W (u j) - z‖ ≤ δ
theorem prime_sq_mul_ne_zero_and_norm_le {r : Qb p} (h : r ≠ 0) : p ^ 2 * r ≠ 0 ∧ ‖p ^ 2 * r‖ ≤ ‖r‖ := ⟨mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)) h,
  by rw [norm_mul, ← Nat.cast_pow]; exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)⟩
include c0 in
theorem sheet_of_norm_le {t b V} {ρ r : Qb p} (h : A.IsDiscSheet₂ t V ρ b) (r0 : r ≠ 0) (l : ‖r‖ ≤ ‖ρ‖) : A.IsDiscSheet₂ t V r b := ⟨h.1, h.2.1, h.2.2.1, (Sh_and_Sp_subset_of_norm_le h.2.2.2.1 r0 l).1, by simp [c0]⟩
include p2 c0 ht ft e0
theorem zeroLocus_condition_of_algebraic (c : Qb p) : zlC A f c ε := by
  have nc : ∀ x y : Qb p, ‖(x : ℂ_[p]) - y‖ = ‖x - y‖ := fun x y => (congrArg _ (map_sub (algebraMap (Qb p) ℂ_[p]) x y).symm).trans (norm_algebraMap' ..)
  have : (A.J.subgroupOf (X.PointwiseFixingSubgroup (insert f X.ConstantField₃))).FiniteIndex := ⟨(exists_fg_intermediateField_fx_eq ev_holds₂ p2 ht (l1_le ft) (go_geo A).2).1⟩
  have R := isCosetRepresentativeSystem_out (X.PointwiseFixingSubgroup (insert f X.ConstantField₃)) A.J
  obtain ⟨⟨V₀, v⟩, tr⟩ := ((ev_holds₂ p X p2).2 f ht).2.1 c
  let S : Setoid (X.PP f {c}) := (MulAction.orbitRel A.J X.ValuationRings).comap (·.1)
  have : Finite (Quotient S) := .of_surjective (fun q => Quotient.mk S ⟨_, smul_mem_PP_of_mem_Fx_insert_Cs (inv_mem (R.1 q)) v⟩) (Quotient.ind fun W => by
    obtain ⟨s, m, o⟩ := tr _ W.2 _ v
    obtain ⟨q, a, -⟩ := R.2 s m
    exact ⟨q, Quotient.sound ⟨⟨_, a⟩, (mul_smul _ s _).trans (congrArg _ o)⟩⟩)
  choose u ρ b sh using fun j : Quotient S => ((levelsRanksParameters_holds p X p2 A).2.2.2.1 _ j.out.2.1).1
  obtain ⟨M, g, gn, jM⟩ := exists_intermediateField_genus_group_eq_fixing A
  have := isAlgebraic_of_gn gn
  have sep : ∀ i j : Quotient S, ∀ h ∈ M, h ∈ i.out.1 → h ∉ j.out.1 → ∀ᶠ r in 𝓝[≠] (0 : Qb p), ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X (u i) i.out r (b i), W ∉ PadicSimpsonCocycles.SheetPlacesOverDisc X (u j) j.out r (b j) := fun i j h m a n => by
    have k : 0 < ‖X.ev i.out h‖ + 2 := by positivity
    refine ((eventually_norm_ev_sub_ev_le_on_sheet p2 (sh i) (fun s o => mem_Fx_iff_forall_apply_eq.1 (jM.le o) _ m) a one_pos).and (eventually_norm_ev_sub_ev_le_on_sheet p2 (sh j) (fun s o => mem_Fx_iff_forall_apply_eq.1 (jM.le o) _ (inv_mem m)) (inv_mem_and_ev_inv_eq_zero_of_notMem j.out.2.1 n).1 (inv_pos.2 k))).mono fun r o W w w' => ?_
    have x := congrArg norm (place_ev_mul w.1.1 (o.1 W w).1 (o.2 W w').1)
    have y := (o.2 W w').2
    rw [(inv_mem_and_ev_inv_eq_zero_of_notMem j.out.2.1 n).2, sub_zero, ← one_div (_ + _), le_div_iff₀ k] at y
    rw [mul_inv_cancel₀ fun e : h = 0 => n (e ▸ zero_mem _), placeValue_one w.1.1, norm_one, norm_mul] at x
    have := mul_le_mul_of_nonneg_right ((norm_sub_norm_le _ _).trans (o.1 W w).2) (norm_nonneg (X.ev W h⁻¹))
    exact zero_ne_one ((mul_eq_zero_of_right _ (le_antisymm (by linarith) (norm_nonneg _))).symm.trans x.symm)
  obtain ⟨r, ⟨r1, r2⟩, r0⟩ := (((eventually_all.2 fun j => ((eventually_norm_lt_norm_of_ne_zero (ρ j)).filter_mono nhdsWithin_le_nhds).and (eventually_norm_ev_sub_ev_le_on_sheet p2 (sh j) (fun s o => (mem_Fx_insert_Cs_iff.1 (l1_le ft o)).1) j.out.2.2.1 e0)).and (eventually_all.2 fun i => eventually_all.2 fun j =>
    show ∀ᶠ r in 𝓝[≠] (0 : Qb p), ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X (u i) i.out r (b i), W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X (u j) j.out r (b j) → i = j from (em (i = j)).elim (fun e => .of_forall fun _ _ _ _ => e) fun n => by
      obtain ⟨h, o⟩ := not_forall.1 fun o : ∀ h : M, h.1 ∈ i.out.1 ↔ h.1 ∈ j.out.1 => n (((comap_eq_comap_iff_exists_smul_eq (L := M) _ _).1 (SetLike.ext o)).elim fun s a => Quotient.out_equiv_out.1 ⟨⟨s, jM.ge a.1⟩, a.2⟩)
      by_cases a : h.1 ∈ i.out.1
      · exact (sep i j h h.2 a fun k => o (iff_of_true a k)).mono fun r k W w w' => (k W w w').elim
      exact (sep j i h h.2 (by_contra fun k => o (iff_of_false a k)) a).mono fun r k W w w' => (k W w' w).elim)).and self_mem_nhdsWithin).exists
  replace sh := fun j => sheet_of_norm_le c0 (sh j) r0 ((r1 j).1 (sh j).2.2.2.1.1).le
  have i := fun j => (Sh_and_Sp_subset_of_norm_le (sh j).2.2.2.1 (prime_sq_mul_ne_zero_and_norm_le r0).1 (prime_sq_mul_ne_zero_and_norm_le r0).2).2
  refine ⟨Quotient S, inferInstance, u, b, (·.out), p ^ 2 * r, 0, norm_zero.trans_le (norm_nonneg _), fun j => ⟨(l1_holds p X p2 A _ _ _ _ (sh j)).1, fun W w => ⟨((r1 j).2 W (i j w)).imp_right fun o => by rwa [nc, ← show _ = c from j.out.2.2.2], fun k w' => r2 j k W (i j w) (i k w')⟩⟩, fun δ d => ?_⟩
  obtain ⟨σ, s0, s1⟩ := NormedField.exists_norm_lt (Qb p) (lt_min d (norm_pos_iff.2 (prime_sq_mul_ne_zero_and_norm_le r0).1))
  obtain ⟨s1, s2⟩ := lt_min_iff.1 s1
  have s3 := fun j => sheet_of_norm_le c0 (sh j) (norm_pos_iff.1 s0) (s2.le.trans (prime_sq_mul_ne_zero_and_norm_le r0).2)
  have : Nonempty (Quotient S) := ⟨⟦⟨_, v⟩⟧⟩
  choose! q k k' using fun V (m : V ∈ X.PP f {c}) => show ∃ j, A.IsDiscSheet₂ (u j) V σ (b j) ∧ PadicSimpsonCocycles.SheetPlacesOverDisc X (u j) V σ (b j) ⊆ PadicSimpsonCocycles.SheetPlacesOverDisc X (u j) j.out σ (b j) from ⟨⟦⟨V, m⟩⟧, (S.symm (Quotient.mk_out (s := S) ⟨V, m⟩)).elim fun s o => by
    have h := s3 ⟦⟨V, m⟩⟧
    have a := sheet_smul_of_normalizes h (normalizes_of_mem_group s.2)
    have y := mem_Fx_insert_Cs_iff.1 (l1_le h.2.1 s.2)
    have z := ev_smul_apply_of_fixes_c h.2.2.2.1.2.1.1.1 y.2 h.2.2.2.1.2.1.1.2.1
    rw [y.1, res_eq_one_iff_fixes_Cs.2 ((go_geo A).1 s.2), h.2.2.2.1.2.2.1 _ s.2, show s.1 • _ = V from o] at a
    exact ⟨a, fun W w => ⟨(a.2.2.1.trans h.2.2.1.symm ▸ w.1 :), w.2⟩⟩⟩
  obtain ⟨F, fs, -, o⟩ := nearbyFibres_holds p X p2 A f c _ _ _ ht ft k
  obtain ⟨η, n0, o⟩ := Metric.eventually_nhds_iff.1 o
  refine ⟨η, n0, fun W w l => ?_⟩
  obtain ⟨V, m, s, a, y⟩ := o (by rwa [dist_eq_norm, ← nc]) W ⟨w.1, w.2.1, rfl⟩
  replace y := smul_mem_sheetPlaces (s3 _).2.2.2.1 (l1_le (s3 _).2.1) (inv_mem a) (k' V (fs m) y)
  rw [inv_smul_smul] at y
  exact ⟨_, ⟨PP_mono (closedBall_subset_closedBall s2.le) y.1, y.2⟩, by simpa using (norm_ev_le_of_mem_sheet (s3 _) y).trans s1.le⟩
theorem zeroLocus_condition_of_stabilizer {g : X.Ω} (y1 : ∀ s ∈ A.J, s g = g) (y2 : ∀ s ∈ X.PointwiseFixingSubgroup (insert f X.ConstantField₃), s g = g → s ∈ A.J) (y : ℂ_[p]) : zlC A f y ε := by
  by_cases o : ∃ x, algebraMap (Qb p) ℂ_[p] x = y
  · exact o.elim fun c e => e ▸ zeroLocus_condition_of_algebraic p2 c0 ht ft e0 c
  have : (A.J.subgroupOf (X.PointwiseFixingSubgroup (insert f X.ConstantField₃))).FiniteIndex := ⟨(exists_fg_intermediateField_fx_eq ev_holds₂ p2 ht (l1_le ft) (go_geo A).2).1⟩
  have := Fintype.ofFinite (X.PointwiseFixingSubgroup (insert f X.ConstantField₃) ⧸ A.J.subgroupOf _)
  have R := isCosetRepresentativeSystem_out (X.PointwiseFixingSubgroup (insert f X.ConstantField₃)) A.J
  obtain ⟨β, b1, b2⟩ := eventually_places_over_disc_of_not_algebraic p2 ht R (l1_le ft) y1 y2 (not_exists.1 o)
  obtain ⟨η, n0, hε⟩ := Metric.eventually_nhds_iff.1 (eventually_comap.1 b2)
  obtain ⟨r, r0, r1⟩ := NormedField.exists_norm_lt (Qb p) (lt_min n0 e0)
  obtain ⟨s0, s1⟩ := prime_sq_mul_ne_zero_and_norm_le (norm_pos_iff.1 r0)
  obtain ⟨a, ha⟩ := denseRange_algebraMap_padicComplex.exists_dist_lt y (norm_pos_iff.2 s0)
  rw [dist_eq_norm] at ha
  have pp : ∀ W, ∀ x ≥ ‖p ^ 2 * r‖, W ∈ X.PP (f - X.c a) (closedBall 0 x) ↔ W ∈ X.PP f Set.univ ∧ ‖X.ev W f - y‖ ≤ x := fun W x l => by
    rw [mem_PP_sub_c_iff, mem_PP_iff₂, mem_PP_iff₂, Set.mem_preimage, mem_closedBall_zero_iff, ← norm_algebraMap' ℂ_[p], map_sub, coe_Qb_eq_algebraMap]
    exact ⟨fun h => ⟨⟨h.1, h.2.1, trivial⟩, by simpa using ultrametric_norm_sub_le₂ h.2.2 (ha.le.trans l)⟩, fun h => ⟨h.1.1, h.1.2.1, by simpa using padicComplex_norm_add_le_of_le₄ h.2 (ha.le.trans l)⟩⟩
  have tr := fun W (w : W ∈ X.PP (f - X.c a) (closedBall 0 ‖r‖)) => have o := (pp W _ s1).1 w
    hε (y := algebraMap _ _ (X.ev W f)) (dist_eq_norm _ y ▸ o.2.trans_lt (r1.trans_le (min_le_left ..))) _ rfl W ⟨o.1.1, o.1.2.1, rfl⟩
  choose V v0 sh using exists_sheet_ev_eq_zero p2 (transcendental_sub_const ht) (fixing_insert_sub_const (a := a) ▸ R) b1 (norm_pos_iff.1 r0) tr
  obtain ⟨i, i1, -⟩ := R.2 1 (one_mem _)
  have un : ∀ W ∈ X.PP (f - X.c a) (closedBall 0 ‖p ^ 2 * r‖), ∃! j, ‖X.ev W (β j) - 1‖ < 1 := fun W w => by
    obtain ⟨π, u, v⟩ := tr W (PP_mono (closedBall_subset_closedBall s1) w)
    refine (existsUnique_congr fun j => ?_).1 (u.existsUnique i)
    have := (v j i).2
    rw [b1 j _ (by simpa using i1)] at this
    exact ⟨fun e => by rwa [if_pos e] at this, fun e => by_contra fun n => by simpa [n] using ultrametric_norm_sub_lt₂ this e⟩
  refine ⟨_, inferInstance, fun _ => f - X.c a, β, V, p ^ 2 * r, y - a, ha.le, fun j => ⟨(l1_holds p X p2 A _ _ _ _ ⟨transcendental_sub_const ht, fun s m => mem_Fx_iff_forall_apply_eq.2 fun _ o => o ▸ (mem_Fx_insert_Cs_iff.1 (fixing_insert_sub_const.ge (l1_le ft m))).1, v0 j, sh j, by simp [c0]⟩).1, fun W w =>
    ⟨((pp W _ le_rfl).1 (v0 j ▸ w.1)).imp (·.2.1) (·.trans (s1.trans (r1.trans_le (min_le_right ..)).le)), fun k w' => (un W (v0 j ▸ w.1)).unique w.2 w'.2⟩⟩, fun δ d => ⟨_, lt_min d (norm_pos_iff.2 s0), fun W w l => ?_⟩⟩
  have m := (pp W _ le_rfl).2 ⟨w, (lt_min_iff.1 l).2.le⟩
  exact (un W m).imp fun j o => ⟨⟨(v0 j).symm ▸ m, o.1⟩, by rw [ev_sub_const w.1 w.2.1, coe_Qb_eq_algebraMap, map_sub]; exact (congrArg _ (sub_sub_sub_cancel_right ..)).trans_le (lt_min_iff.1 l).1.le⟩
omit ft e0 c0
theorem infinite_sheet_values_avoiding_finite {t b V ρ} (h : A.IsDiscSheet₂ t V ρ b) {Y : Set (Qb p)} (fY : Y.Finite) {δ : ℝ} (d : 0 < δ) : {z | ‖z‖ < δ ∧ ∃ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, X.ev W t = z ∧ W ∈ X.PP f Yᶜ}.Infinite := by
  refine ((infinite_of_mem_nhds (0 : Qb p) (ball_mem_nhds _ (lt_min d (norm_pos_iff.2 h.2.2.2.1.1)))).diff (mem_cofinite.1 ((eventually_all_finite (fY.insert 0)).2 fun y _ =>
    ((ev_holds₂ p X p2).2 t h.1).2.2 (f - X.c y) fun o => transcendental_sub_const ht (o ▸ isAlgebraic_zero)))).mono ?_
  rintro z ⟨m, o⟩
  obtain ⟨m, n⟩ := lt_min_iff.1 (mem_ball_zero_iff.1 m)
  obtain ⟨W, w, rfl⟩ := (h.2.2.2.1.2.2.2.1 z (by simpa [h.2.2.1] using n.le)).2.1
  have k := fun y a => (valuation_eq_one_iff_mem_and_ev_ne_zero w.1.1).1 (not_not.1 o y a W ⟨w.1.1, w.1.2.1, rfl⟩)
  have u : f ∈ W := by simpa using (k 0 (.inl rfl)).1
  exact ⟨m, W, w, rfl, w.1.1, u, fun a => (k _ (.inr a)).2 ((ev_sub_const w.1.1 u).trans (sub_self _))⟩
end ProPGrothendieck.CurvesOverTowers
