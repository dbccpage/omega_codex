import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.DiscBounds.ClearingPolesOffSheet

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω} {B : Set (Qb p)} {J J' : Subgroup X.Au} {V W : X.ValuationRings} {ρ : Qb p} {b : X.Ω} (hp : p ≠ 2)
include hp
theorem norm_eval_le_of_invariant_unit {c : AnnulusChart X} (z : c.ϖ = 0) {R : X.Ω} (f : ∀ s ∈ X.PointwiseFixingSubgroup (insert (c.τ 0) X.ConstantField₃), s R = R) (u : ∀ W ∈ c.Y, W.valuation R = 1) :
    ∀ W ∈ c.Y, ∀ U ∈ c.Y, ‖X.ev W R‖ ≤ ‖X.ev U R‖ := by
  intro W m U n
  have gm := padicSimpson_w0.gm p X hp c
  have k : ∀ w, c.LiesOverEnd w → w (c.τ 0) = 1 := fun w ⟨_, b, b0, e, l⟩ => by simpa [e.resolve_right (z ▸ b0)] using l 0
  have a := fun W m => (valuation_eq_one_iff_mem_and_ev_ne_zero m.1).1 (u W m)
  refine (((gm.1 R ‖X.ev U R‖₊).1.2 ⟨fun W m => (a W m).1, fun w e => ?_⟩) W m).2
  have := (((gm.1 R⁻¹ (w R)⁻¹).1.2 ⟨fun W m => (inv_mem_and_ev_inv m.1 (a W m).1 (a W m).2).1, fun w' e' => ?_⟩) U n).2
  · rw [(inv_mem_and_ev_inv n.1 (a U n).1 (a U n).2).2, norm_inv, NNReal.coe_inv] at this
    have h0 := norm_pos_iff.2 (a U n).2
    exact (inv_le_inv₀ h0 (inv_pos.1 ((inv_pos.2 h0).trans_le this))).1 this
  · obtain ⟨s, h, e⟩ := gm.2.2 w w' e e' ((k _ e).trans (k _ e').symm)
    rw [e, map_inv₀, f s (mem_Fx_insert_iff.2 (((mem_Hg_iff_fixes_tau_and_mem_Fx_Cs c).1 h).imp_left fun a => a 0)), map_inv₀]
theorem norm_eval_const_of_unit_on_sheet (rc : IsUnramifiedContinuousRep X t B J (n := 0) 1) (ft : J ≤ X.PointwiseFixingSubgroup {t}) (sh : IsSheetOverDisc X t B J V ρ b) {f : X.Ω} (fj : ∀ s ∈ J, s f = f)
    (fr : ∀ W ∈ X.PP t (Metric.closedBall (X.ev V t) ‖ρ‖), f ∈ W) (fu : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, X.ev W f ≠ 0) : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, ‖X.ev W f‖ = ‖X.ev V f‖ := by
  classical
  obtain ⟨c, ec, z, g⟩ := rankOnePlace_chart rc.1 (X.ev V t) sh.1 1 rankOnePlace_un1
  have h : PadicSimpsonCocycles.IsChartInSheetDisc t B J c V ρ b := ⟨sh, ft, rc, _, _, by simp, le_rfl, ec⟩
  have r0 := norm_pos_iff.2 sh.1
  have eT : c.τ 0 = X.c ρ⁻¹ * (t - X.c (X.ev V t)) := by
    rw [sub_eq_of_eq_add' ec, ← mul_assoc, ← map_mul, inv_mul_cancel₀ sh.1, map_one, one_mul]
  have Y : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, W ∈ c.Y := fun W m => by
    have a := sub_mem m.1.2.1 (c_mem_valuationSubring m.1.1 (X.ev V t))
    refine ⟨m.1.1, eT ▸ mul_mem (c_mem_valuationSubring m.1.1 _) a, by simp [z], ?_, by simp [g]⟩
    rw [eT, place_ev_c_mul m.1.1 _ a, place_ev_sub m.1.1 m.1.2.1 (c_mem_valuationSubring m.1.1 _), placeValue_const m.1.1, norm_mul, norm_inv, inv_mul_le_one₀ r0]
    exact mem_closedBall_iff_norm.1 m.1.2.2
  have f0 : f ≠ 0 := fun e => fu V sh.2.1 (e ▸ place_ev_zero sh.2.1.1.1)
  have fi := fun W m => inv_mem_and_ev_inv m.1.1 (fr W m.1) (fu W m)
  obtain ⟨q, -, -, q1, q2⟩ := exists_clearing_poles_off_sheet hp rc.1 (re_le rc ft) sh (Δ := ⊥) (inv_ne_zero f0) (by rintro _ rfl; simp) fun W m => (fi W m).1
  obtain ⟨K, hK⟩ := rankOnePlace_bd padicSimpson_w0.gm hp z (fun W (m : W ∈ c.Y) => fr W (chartPlaces_subset_placesOver_closedBall h m)) padicSimpson_w0.ev
  obtain ⟨K', hK'⟩ := rankOnePlace_bd padicSimpson_w0.gm hp z (fun W (m : W ∈ c.Y) => (q1 W (chartPlaces_subset_placesOver_closedBall h m)).2) padicSimpson_w0.ev
  obtain ⟨δ, d1, hd⟩ := exists_norm_eval_sq_sub_le_lt_one h padicSimpson_w0.gm hp
  have d0 : 0 ≤ δ := (norm_nonneg _).trans (hd V (Y V sh.2.1))
  have lim := fun K : ℝ => ((tendsto_pow_atTop_nhds_zero_of_lt_one d0 d1).mul_const K).eventually (eventually_lt_nhds (b := 1) (by simp))
  obtain ⟨n, n1, n2⟩ := ((lim K).and (lim K')).exists
  simp only [sq, ← mul_sub_one, norm_mul] at hd
  let u := (b - 1) ^ n - b ^ n * f
  have hu : ∀ W ∈ c.Y, u ∈ W ∧ (W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b → ‖X.ev W u‖ = ‖X.ev W f‖) ∧ (W ∉ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b → ‖X.ev W u‖ = 1) := fun W m => by
    have a0 := (eval_near_zero_or_one h m).1
    have a1 := sub_mem a0 W.one_mem
    have a2 := (hK W m).1
    have a3 := hd W m
    refine ⟨sub_mem (pow_mem a1 n) (mul_mem (pow_mem a0 n) a2), ?_⟩
    rw [place_ev_sub m.1 (pow_mem a1 n) (mul_mem (pow_mem a0 n) a2), place_ev_pow m.1 a1, place_ev_mul m.1 (pow_mem a0 n) a2, place_ev_pow m.1 a0, place_ev_sub m.1 a0 W.one_mem, placeValue_one m.1]
    refine ⟨fun o => ?_, fun o => ?_⟩
    · have a4 := (hK' W m).2
      rw [place_ev_mul m.1 (q1 W o.1).1 (fi W o).1, (fi W o).2, norm_mul, q2 W o, one_mul] at a4
      rw [norm_eval_eq_one_of_mem_sheet o, one_mul] at a3
      have := norm_sub_eq_one_of_norm_lt_one (a := X.ev W b ^ n) (y := (X.ev W b - 1) ^ n * (X.ev W f)⁻¹) (by rw [norm_pow, norm_eval_eq_one_of_mem_sheet o, one_pow]) (by
        rw [norm_mul, norm_pow]; exact lt_of_le_of_lt (by gcongr) n2)
      rw [← one_mul ‖X.ev W f‖, ← this, ← norm_mul, sub_mul, inv_mul_cancel_right₀ (fu W o), norm_sub_rev]
    · have a4 := norm_sub_eq_one_of_norm_lt_one norm_one ((eval_near_zero_or_one h m).2.resolve_right (mt (mem_Sp_iff_norm_ev_sub_one_lt h m).2 o))
      rw [norm_sub_rev] at a4
      rw [a4, mul_one] at a3
      exact norm_sub_eq_one_of_norm_lt_one (by rw [norm_pow, a4, one_pow]) (by rw [norm_mul, norm_pow]; exact lt_of_le_of_lt (by gcongr; exact (hK W m).2) n1)
  have fO : {v | ∃ s ∈ X.PointwiseFixingSubgroup (insert (c.τ 0) X.ConstantField₃), s u = v}.Finite := (finite_orbit_Fx_singleton padicSimpson_w0.ev hp c.tr u).subset fun _ ⟨s, a, e⟩ => ⟨s, mem_chartGroup_iff_fixes_coord.2 (mem_Fx_insert_Cs_iff.1 a).1, e⟩
  have o1 : ∀ W ∈ c.Y, ∀ v ∈ fO.toFinset, ∃ s ∈ X.PointwiseFixingSubgroup (insert (c.τ 0) X.ConstantField₃), s v = u ∧ s • W ∈ c.Y ∧ v ∈ W ∧ X.ev W v = X.ev (s • W) u := fun W m v a' => by
    obtain ⟨s, a, rfl⟩ := fO.mem_toFinset.1 a'
    have k := smul_mem_PP_of_mem_Fx_insert_Cs (inv_mem a) m
    have l : s u ∈ W := by simpa using (apply_mem_smul_valuationSubring_iff (s := s)).2 (hu _ k).1
    exact ⟨_, inv_mem a, by simp, k, l, by simpa using (ev_smul_apply_of_fixes_c m.1 (mem_Fx_insert_Cs_iff.1 (inv_mem a)).2 l).symm⟩
  have eR := fun W m => place_ev_prod m.1 fO.toFinset (fun v => v) fun v a => (o1 W m v a).choose_spec.2.2.2.1
  have cR := norm_eval_le_of_invariant_unit hp z (R := ∏ v ∈ fO.toFinset, v) (fun s m => by
    rw [map_prod]
    refine Finset.prod_equiv s.toEquiv (fun v => ?_) fun _ _ => rfl
    simp only [Set.Finite.mem_toFinset]
    exact ⟨fun ⟨g, a, e⟩ => ⟨s * g, mul_mem m a, e ▸ rfl⟩, fun ⟨g, a, e⟩ => ⟨s⁻¹ * g, mul_mem (inv_mem m) a, by simp [e]⟩⟩) fun W m =>
      (valuation_eq_one_iff_mem_and_ev_ne_zero m.1).2 ⟨prod_mem fun v a => (o1 W m v a).choose_spec.2.2.2.1, by
        rw [eR W m]
        refine Finset.prod_ne_zero_iff.2 fun v a => ?_
        obtain ⟨s, -, -, k, -, e⟩ := o1 W m v a
        rw [e, ← norm_ne_zero_iff]
        by_cases o : s • W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b
        · rw [(hu _ k).2.1 o, norm_ne_zero_iff]; exact fu _ o
        · rw [(hu _ k).2.2 o]; exact one_ne_zero⟩
  have e : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, ‖X.ev W (∏ v ∈ fO.toFinset, v)‖ = ‖X.ev W f‖ := fun W m => by
    rw [eR W (Y W m), norm_prod, Finset.prod_eq_single_of_mem u (fO.mem_toFinset.2 ⟨1, one_mem _, rfl⟩), (hu W (Y W m)).2.1 m]
    intro v a o
    obtain ⟨s, a, e', k, -, e⟩ := o1 W (Y W m) v a
    rw [e, (hu _ k).2.2 fun l => o (s.injective ?_)]
    have j := sh.2.2.2.2 s (fx_insert_eq_fx_insert_tau h ▸ a) W m l
    simp only [e', u, map_sub, map_mul, map_pow, map_one, fj s j, sh.2.2.1 s j]
  exact fun W m => by rw [← e W m, ← e V sh.2.1]; exact le_antisymm (cR _ (Y W m) _ (Y V sh.2.1)) (cR _ (Y V sh.2.1) _ (Y W m))
theorem exists_unit_removing_zeros_poles (rc : IsUnramifiedContinuousRep X t B J' (n := 0) 1) (ft : J' ≤ X.PointwiseFixingSubgroup {t}) (sh : IsSheetOverDisc X t B J V ρ b) {Δ : Subgroup X.Au} {y : X.Ω} (y0 : y ≠ 0) (fj : ∀ s ∈ J', s y = y)
    (ei : ∀ s ∈ J, ∃ a, s y = X.c a * y) (hΔ : ∀ s ∈ Δ, s t = t ∧ s • V = V ∧ s b = b ∧ s y = y) :
    ∃ R, (∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s R = R) ∧ (∀ s ∈ Δ, s R = R) ∧ ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, W.valuation (y / R) = 1 := by
  classical
  have ev := (ev_holds₂ p X hp).2 t rc.1
  let P : Qb p → ℤ → Prop := fun z k => ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, X.ev W t = z → W.valuation (y / (t - X.c z) ^ k) = 1
  have P1 : ∀ s ∈ Δ, ∀ z k, P (X.res s z) k → P z k := fun s m z k h W w e => by
    obtain ⟨a1, a2, a3, a4⟩ := hΔ s m
    have := eval_smul_and_smul_mem_sheet a1 a2 sh a3 w.1
    rw [← valuation_smul_eq_one_iff (s := s), map_div₀, map_zpow₀, map_sub, a1, a4, ← c_res_eq_apply_c]
    exact h _ (this.2.2.2 w) (e ▸ this.2.1)
  have P2 : ∀ s ∈ Δ, ∀ z, P (X.res s z) = P z := fun s m z => funext fun k => propext ⟨P1 s m z k, fun h => P1 _ (inv_mem m) _ k (by simpa using h)⟩
  have P3 : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, ∃ k, P (X.ev W t) k := fun W w => by
    obtain ⟨k, hk⟩ := order_at_unramified_place hp rc ft ⟨w.1.1, w.1.2.1, (sh.2.2.2.1 _ w.1.2.2).1⟩ fj y0
    refine ⟨k, fun U u e => ?_⟩
    obtain ⟨s, a, rfl⟩ := (ev.2.1 _).2 W ⟨w.1.1, w.1.2.1, rfl⟩ U ⟨u.1.1, u.1.2.1, e⟩
    obtain ⟨d, hd⟩ := ei s (sh.2.2.2.2 s a W w u)
    have d0 : d ≠ 0 := by rintro rfl; simp [y0] at hd
    rwa [← valuation_smul_eq_one_iff (s := s), map_div₀, map_zpow₀, map_sub, (mem_Fx_insert_Cs_iff.1 a).1, (mem_Fx_insert_Cs_iff.1 a).2, hd, mul_div_assoc, map_mul, valuation_c_eq_one u.1.1 d0, one_mul] at hk
  have fZ : {z | ¬ P z 0}.Finite := (ev.2.2 y y0).subset fun z n a => n fun W w e => by simpa using a W ⟨w.1.1, w.1.2.1, e⟩
  refine ⟨∏ z ∈ fZ.toFinset, (t - X.c z) ^ Classical.epsilon (P z), fun s a => by simp only [map_prod, map_zpow₀, map_sub, mem_Fx_insert_Cs_iff.1 a],
    fun s m => map_prod_eq_of_equivariant (fun s m z a => ?_) m fun z => by rw [map_zpow₀, map_sub, (hΔ s m).1, c_res_eq_apply_c, P2 s m], fun W w => ?_⟩
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, P2 s m]
    exact fZ.mem_toFinset.1 a
  · have o : ∀ z, z ≠ X.ev W t → W.valuation ((t - X.c z) ^ Classical.epsilon (P z)) = 1 := fun z n => by
      rw [map_zpow₀, (valuation_eq_one_iff_mem_and_ev_ne_zero w.1.1).2 ⟨sub_mem w.1.2.1 (c_mem_valuationSubring w.1.1 z), ?_⟩, one_zpow]
      rw [place_ev_sub w.1.1 w.1.2.1 (c_mem_valuationSubring w.1.1 z), placeValue_const w.1.1]
      exact sub_ne_zero.2 n.symm
    rw [map_div₀, map_prod]
    by_cases n : P (X.ev W t) 0
    · rw [Finset.prod_eq_one fun z a => o z fun e => fZ.mem_toFinset.1 a (e ▸ n)]
      simpa using n W w rfl
    · rw [Finset.prod_eq_single_of_mem _ (fZ.mem_toFinset.2 n) fun z _ => o z, ← map_div₀]
      exact Classical.epsilon_spec (P3 W w) W w rfl
omit hp in
theorem s1p_of (hR : RestrictionCompositionFormRules ∧ OrderOfZeroOfForms ∧ GaloisActionAndLayers ∧ WeightsZeroAndOne₂ ∧ GeneratorsAndCharacterOnLine) (s0 : S0) : S1' := by
  classical
  intro p _ X hp Q _ _ _ _ _ _ A N Δ V ρ b₀ sq hΔ χ lc hχ eq
  obtain ⟨⟨b, sh, hb⟩, sp, -⟩ := s0 p X hp Q A N Δ V ρ b₀ sq hΔ
  simp only [Cu.IsNearbyPlace, ← sp b sh]
  have p0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have n0 : ∀ u ∈ N.toSubgroup, χ u ≠ 0 := fun u m e => by simpa [e, p0] using (hχ u m).1
  have c1 : χ 1 = 1 := mul_left_cancel₀ (n0 1 (one_mem _)) (by rw [← (hχ 1 (one_mem _)).2 1 (one_mem _), mul_one, mul_one])
  let N' : OpenSubgroup Q :=
    { carrier := N ∩ χ ⁻¹' {1}
      one_mem' := ⟨N.one_mem, c1⟩
      mul_mem' := fun a c => ⟨N.mul_mem a.1 c.1, ((hχ _ a.1).2 _ c.1).trans (by rw [a.2, c.2, mul_one])⟩
      inv_mem' := fun a => ⟨N.inv_mem a.1, by simpa [c1, show χ _ = 1 from a.2, eq_comm] using (hχ _ a.1).2 _ (N.inv_mem a.1)⟩
      isOpen' := N.isOpen.inter (lc _) }
  have rc := co_rc0 A.mp N
  have rc' := co_rc0 A.mp N'
  have ft : co_sub A.mp N.toSubgroup ≤ X.PointwiseFixingSubgroup {A.t} := fun _ m => A.mp.ft m.1
  have ft' : co_sub A.mp N'.toSubgroup ≤ X.PointwiseFixingSubgroup {A.t} := fun _ m => A.mp.ft m.1
  have le := re_le rc ft
  have vs := sh.2.1
  have v := vs.1.1
  let E : X.Ω → Prop := fun y => ∀ g ∈ A.LayerAutomorphismSet N.toSubgroup, g y = X.c (χ (A.π g)) * y
  have E1 : ∀ y q, E y → (∀ g ∈ co_sub A.mp N.toSubgroup, g q = q) → E (q * y) := fun y q e h g m => by rw [map_mul, h g m, e g m, mul_left_comm]
  have un : ∀ (Γ : Subgroup X.Au) y, Γ ≤ Δ → y ≠ 0 → E y → (∀ s ∈ Γ, s y = y) → ∃ y, E y ∧ (∀ s ∈ Γ, s y = y) ∧ X.ev V y = 1 ∧
      (∀ W ∈ X.PP A.t (Metric.closedBall (X.ev V A.t) ‖ρ‖), y ∈ W) ∧ ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X A.t V ρ b, X.ev W y ≠ 0 := fun Γ y l y0 e f => by
    obtain ⟨R, r1, r2, r3⟩ := exists_unit_removing_zeros_poles hp (J := co_sub A.mp N.toSubgroup) rc' ft' sh (Δ := Γ) y0
      (fun s m => by rw [e s ⟨m.1, m.2.1⟩, show χ _ = 1 from m.2.2, map_one, one_mul]) (fun s m => ⟨_, e s m⟩) fun s m => ⟨(hΔ s (l m)).1, (hΔ s (l m)).2.1, hb s (l m), f s m⟩
    have f' : ∀ s ∈ Γ, s (y / R) = y / R := fun s m => by rw [map_div₀, f s m, r2 s m]
    replace r3 := fun W m => (valuation_eq_one_iff_mem_and_ev_ne_zero m.1.1).1 (r3 W m)
    obtain ⟨q, q1, q2, q3, q4⟩ := exists_clearing_poles_off_sheet hp rc.1 le sh (Δ := Γ) (x := y / R) (fun z => (r3 V vs).2 (z ▸ place_ev_zero v))
      (fun s m => ⟨(hΔ s (l m)).1, (hΔ s (l m)).2.1, hb s (l m), f' s m⟩) fun W m => (r3 W m).1
    have f'' : ∀ s ∈ Γ, s (q * (y / R)) = q * (y / R) := fun s m => by rw [map_mul, f' s m, q2 s m]
    have z : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X A.t V ρ b, X.ev W (q * (y / R)) ≠ 0 := fun W m => by
      rw [place_ev_mul m.1.1 (q3 W m.1).1 (r3 W m).1]
      exact mul_ne_zero (norm_ne_zero_iff.1 (q4 W m ▸ one_ne_zero)) (r3 W m).2
    refine ⟨X.c (X.ev V (q * (y / R)))⁻¹ * (q * (y / R)), E1 _ _ (E1 _ _ ?_ q1) fun g m => (mem_Fx_insert_Cs_iff.1 (le m)).2 _, fun s m => ?_,
      by rw [place_ev_c_mul v _ (q3 V vs.1).2, inv_mul_cancel₀ (z V vs)], fun W m => mul_mem (c_mem_valuationSubring m.1 _) (q3 W m).2, fun W m => ?_⟩
    · rw [div_eq_inv_mul]
      exact E1 _ _ e fun g m => by rw [map_inv₀, r1 g (le m)]
    · rw [map_mul, ← c_res_eq_apply_c, map_inv₀, ← ev_smul_apply_eq_res_ev v s (q3 V vs.1).2, f'' s m, (hΔ s (l m)).2.1]
    · rw [place_ev_c_mul m.1.1 _ (q3 W m.1).2]
      exact mul_ne_zero (inv_ne_zero (z V vs)) (z W m)
  obtain ⟨y, y0, e⟩ := exists_resolvent_on_sheet hp rc' le (φ := fun g => χ (A.π g)) (fun s => and_assoc.symm) (fun s m => n0 _ m.2)
    fun s m g n => by rw [A.mp.mul s m.1 g n.1, (hχ _ m.2).2 _ n.2]
  obtain ⟨y, e, -, y1, yr, -⟩ := un ⊥ y bot_le y0 e (by rintro _ rfl; rfl)
  have fO : {x | ∃ s ∈ Δ, s y = x}.Finite := (finite_orbit_Fx_singleton padicSimpson_w0.ev hp rc.1 y).subset fun _ ⟨s, a, e⟩ => ⟨s, mem_Fx_singleton_iff.2 (hΔ s a).1, e⟩
  have o : ∀ x ∈ fO.toFinset, E x ∧ x ∈ V.1 ∧ X.ev V x = 1 := fun x a => by
    obtain ⟨s, m, rfl⟩ := fO.mem_toFinset.1 a
    have a1 := ev_smul_apply_eq_res_ev v s (yr V vs.1)
    have a2 := (apply_mem_smul_valuationSubring_iff (s := s)).2 (yr V vs.1)
    rw [(hΔ s m).2.1] at a1 a2
    refine ⟨fun g n => ?_, a2, by rw [a1, y1, map_one]⟩
    have := congrArg s (e _ ((hΔ _ (inv_mem m)).2.2.2 g n))
    rw [eq _ (inv_mem m) g n, c_res_eq_apply_c, map_mul] at this
    simpa using this
  obtain ⟨y, e, f, y1, yr, yu⟩ := un Δ (∑ x ∈ fO.toFinset, x) le_rfl (fun z => by
    have := place_ev_sum v fO.toFinset (fun x => x) fun x a => (o x a).2.1
    rw [z, place_ev_zero v, Finset.sum_congr rfl fun x a => (o x a).2.2, Finset.sum_const, nsmul_one, eq_comm, Nat.cast_eq_zero] at this
    exact Finset.card_ne_zero_of_mem (fO.mem_toFinset.2 ⟨1, one_mem _, rfl⟩) this)
    (fun g n => by rw [map_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun x a => (o x a).1 g n) fun s m => by
      rw [map_sum]
      refine Finset.sum_equiv s.toEquiv (fun v => ?_) fun _ _ => rfl
      simp only [Set.Finite.mem_toFinset]
      exact ⟨fun ⟨g, a, e⟩ => ⟨s * g, mul_mem m a, e ▸ rfl⟩, fun ⟨g, a, e⟩ => ⟨s⁻¹ * g, mul_mem (inv_mem m) a, by simp [e]⟩⟩
  refine ⟨y, e, f, y1, yr, fun W m => ?_⟩
  have := norm_eval_const_of_unit_on_sheet hp rc ft sh (f := y ^ p) (fun g n => by rw [map_pow, e g n, mul_pow, ← map_pow, (hχ _ n.2).1, map_one, one_mul])
    (fun W m => pow_mem (yr W m) p) (fun W m => by rw [place_ev_pow m.1.1 (yr W m.1)]; exact pow_ne_zero _ (yu W m)) W m
  rwa [place_ev_pow m.1.1 (yr W m.1), place_ev_pow v (yr V vs.1), y1, one_pow, norm_one, norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) p0] at this
end ProPGrothendieck.HyperbolicCurves
