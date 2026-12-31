import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.GraphsAndZeros.PairsNearIdentity.IsolatedZeros

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology Polynomial
open scoped Pointwise
def FormFiniteVanishingOrder : Prop := ForallCurvesWithCusps fun _ _ _ A => ∀ e d φ, A.C = ∅ → A.IsHyperbolic₂ → IsPointOnSheet A d → IsFormSeriesOnSheet A e d φ → ¬ IsClassWithoutForm A e → ∃ j, dv φ d.z j ≠ 0
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {A A₁ : CurveWithCusps X} {t b y : X.Ω} {V : X.ValuationRings} {ρ : Qb p} {d : SheetWithZero 2 X} (hp : p ≠ 2)
include hp
theorem sheet_value_bounded_below_or_tendsto_zero (h : A.IsDiscSheet₂ t V ρ b) (f : ∀ s ∈ A.J, s y = y) (y0 : y ≠ 0) (z : ℂ_[p]) : (∃ ε > 0, ∀ᶠ x : ℂ_[p] in 𝓝 z, ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, X.ev W t = x → y ∈ W → ε < ‖X.ev W y‖) ∨
    (∃ a : Qb p, z = a) ∧ ∀ ε > 0, ∀ᶠ x : ℂ_[p] in 𝓝 z, ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, X.ev W t = x → y ∈ W ∧ ‖X.ev W y‖ < ε := by
  obtain ⟨c, n, u, e, -, w⟩ := (sheetWeierstrassFactorization_holds p X hp A.J ⟨t, b, y, V, ρ⟩ h.1 (l1_le h.2.1) (l1_cs A).2 h.2.2.2.1 f).1 y0
  let N : (Qb p)[X] := C c * ∏ a ∈ n.support, (Polynomial.X - C a) ^ (n a).toNat
  let D : (Qb p)[X] := ∏ a ∈ n.support, (Polynomial.X - C a) ^ (-n a).toNat
  have q : y * aeval t D = aeval t N * u := by
    simp only [show y = _ from e, N, D, Finsupp.prod, map_mul, map_prod, map_pow, map_sub, aeval_X, aeval_C, ← c_eq_algebraMap₂]
    rw [mul_right_comm, mul_assoc (X.c c), ← Finset.prod_mul_distrib]
    congr 2
    exact Finset.prod_congr rfl fun a _ => by rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ fun o : t - X.c a = 0 => transcendental_sub_const (a := a) h.1 (o ▸ isAlgebraic_zero)]; congr 1; omega
  have k (P : (Qb p)[X]) (a : Qb p) : ‖aeval (a : ℂ_[p]) P‖ = ‖P.eval a‖ := by rw [coe_Qb_eq_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval, norm_algebraMap']
  have E (W) (m : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b) (o : y ∈ W) : ‖X.ev W y‖ * ‖aeval (X.ev W t : ℂ_[p]) D‖ = ‖aeval (X.ev W t : ℂ_[p]) N‖ := by
    have a := aeval_mem_and_ev_aeval m.1.1 m.1.2.1
    have := congrArg (‖X.ev W ·‖) q
    simp only [place_ev_mul m.1.1 o (a D).1, place_ev_mul m.1.1 (a N).1 (w W m).1, (a _).2, norm_mul] at this
    rw [k, k, this, show ‖X.ev W u‖ = 1 by simpa using IsUltrametricDist.norm_eq_of_add_norm_lt_max (x := X.ev W u) (y := -1) ((w W m).2.1.trans_le' (by rw [sub_eq_add_neg]) |>.trans_le (by simp)), mul_one]
  have cN := (N.continuous_aeval (A := ℂ_[p])).norm
  have cD := (D.continuous_aeval (A := ℂ_[p])).norm
  by_cases o : aeval z N = 0
  · have c0 : c ≠ 0 := fun o => y0 (by simp [show y = _ from e, o])
    obtain ⟨a, -, m, l⟩ : ∃ a, ¬ n a = 0 ∧ z = algebraMap _ _ a ∧ 0 < n a := by simpa [N, c0, Finset.prod_eq_zero_iff, sub_eq_zero, and_comm (a := 0 < n _)] using o
    have d0 : 0 < ‖aeval z D‖ := norm_pos_iff.2 (by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.2 fun a' _ => by obtain rfl | r := eq_or_ne a a' <;> simp [l.le, sub_eq_zero, *])
    refine .inr ⟨⟨a, m⟩, fun ε l => (cN.continuousAt.eventually_lt (cD.const_mul ε).continuousAt (by simpa [o] using mul_pos l d0)).mono ?_⟩
    rintro _ r W m rfl
    have d1 := pos_of_mul_pos_left ((norm_nonneg _).trans_lt r |> (mul_comm ε _ ▸ ·)) l.le
    have a := aeval_mem_and_ev_aeval m.1.1 m.1.2.1
    have i := div_mem_and_ev_div m.1.1 (mul_mem (a N).1 (w W m).1) (a D).1 (by rwa [(a D).2, ← norm_pos_iff, ← k])
    rw [← q, mul_div_cancel_right₀ _ fun o => d1.ne' (by rw [k, ← (a D).2, o]; simpa using placeValue_const m.1.1 0)] at i
    exact ⟨i.1, lt_of_mul_lt_mul_right (E W m i.1 ▸ r) d1.le⟩
  · have := norm_pos_iff.2 o
    refine .inl ⟨‖aeval z N‖ / (‖aeval z D‖ + 1), by positivity, ((cD.const_mul (‖aeval z N‖ / (‖aeval z D‖ + 1))).continuousAt.eventually_lt cN.continuousAt (by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; linarith)).mono ?_⟩
    rintro _ r W m rfl i
    exact lt_of_mul_lt_mul_right (E W m i ▸ r) (norm_nonneg _)
theorem eventually_sheet_value_smul_ne (c : A.C = ∅) (k : A.IsCoveringWithSameCusps A₁) (h : A₁.IsDiscSheet₂ t V ρ b) {g} (j : g ∈ A.J) (nm : A₁.NormalisesGroupAndCusps g) (n : g ∉ A₁.J) {z : ℂ_[p]} (nz : ‖z‖ ≤ ‖ρ‖) :
    ∀ᶠ x : ℂ_[p] × ℂ_[p] in 𝓝 (z, z), ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, g • W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b → X.ev W t = x.1 → X.ev (g • W) t ≠ x.2 := by
  have le := l1_le h.2.1
  have gc (a) : g (X.c a) = X.c a := by rw [← c_res_eq_apply_c, res_eq_one_iff_fixes_Cs.2 ((l1_cs A).1 j)]; rfl
  have F {y} (f : ∀ s ∈ A₁.J, s y = y) : ∀ s ∈ A₁.J, s (g⁻¹ y) = g⁻¹ y := fun s m => by simpa using congrArg ⇑g⁻¹ (f _ ((nm.1 s).2 m))
  have G {y W} (v : IsPlaceTrivialOnConstants ℚ_[p] W) (m : g⁻¹ y ∈ W) : X.ev (g • W) y = X.ev W (g⁻¹ y) := by simpa using ev_smul_apply_of_fixes_c v gc m
  have ft := fun s m => (mem_Fx_insert_Cs_iff.1 (le (x := s) m)).1
  by_cases o : g⁻¹ t - t = 0
  · exact .of_forall fun _ W w w' => (n (h.2.2.2.1.2.2.2.2 g (mem_Fx_insert_Cs_iff.2 ⟨by simpa using congrArg g (sub_eq_zero.1 o).symm, gc⟩) W w w')).elim
  rcases sheet_value_bounded_below_or_tendsto_zero hp h (fun s m => by rw [map_sub, F ft s m, ft s m]) o z with ⟨ε, l, e⟩ | ⟨⟨a, rfl⟩, e⟩
  · filter_upwards [continuous_fst.continuousAt.eventually e, (continuous_snd.sub continuous_fst).norm.continuousAt.eventually_lt continuousAt_const (by simpa using l)] with x x1 x2 W w w' r r'
    have m := mem_smul_valuationSubring_iff_inv_apply_mem.1 w'.1.2.1
    have := x1 W w r (sub_mem m w.1.2.1)
    rw [place_ev_sub w.1.1 m w.1.2.1, ← G w.1.1 m, ← norm_algebraMap' ℂ_[p], map_sub, ← coe_Qb_eq_algebraMap, ← coe_Qb_eq_algebraMap, r, r'] at this
    exact this.not_gt x2
  have ba := h.2.2.2.1.2.2.2.1 a (by simpa [h.2.2.1] using nz)
  obtain ⟨U, u, rfl⟩ := ba.2.1
  have m : g⁻¹ t ∈ U := by simpa using add_mem ((e 1 one_pos).self_of_nhds U u rfl).1 u.1.2.1
  have q : X.ev (g • U) t = X.ev U t := by
    rw [G u.1.1 m, ← sub_eq_zero, ← place_ev_sub u.1.1 m u.1.2.1]
    exact norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε l => by simpa using ((e ε l).self_of_nhds U u rfl).2.le)
  obtain ⟨i, r | r⟩ := ba.2.2 (g • U) ⟨Pl_smul_valuationSubring u.1.1 g, mem_smul_valuationSubring_iff_inv_apply_mem.2 m, q⟩
  swap
  · obtain ⟨s, s1, s2⟩ := exists_smul_eq_of_ev_eq h.1 h.2.2.2.1 ⟨⟨Pl_smul_valuationSubring u.1.1 g, mem_smul_valuationSubring_iff_inv_apply_mem.2 m, q ▸ u.1.2.2⟩, r⟩ u q
    exact (n ((mul_mem_cancel_left s1).1 (k.1.2.2 U u.1.1 (by simp [c]) _ (mul_mem (k.1.1 s1) j) ((mul_smul ..).trans s2)))).elim
  have H {W} (v : IsPlaceTrivialOnConstants ℚ_[p] W) (m : b ∈ g • W) : X.ev W (g⁻¹ b - X.c (X.ev (g • U) b)) = X.ev (g • W) b - X.ev (g • U) b := by rw [ev_sub_const v (mem_smul_valuationSubring_iff_inv_apply_mem.1 m), G v (mem_smul_valuationSubring_iff_inv_apply_mem.1 m)]
  suffices ∀ᶠ x : ℂ_[p] in 𝓝 (X.ev U t : ℂ_[p]), ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, X.ev W t = x → ‖X.ev W (g⁻¹ b - X.c (X.ev (g • U) b))‖ < 1 from (continuous_fst.continuousAt.eventually this).mono fun x x1 W w w' l _ => by
    have := x1 W w l
    rw [H w.1.1 ((h.2.2.2.1.2.2.2.1 _ w'.1.2.2).2.2 _ ⟨w'.1.1, w'.1.2.1, rfl⟩).1] at this
    have a1 := (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt this r)
    simpa using (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt a1 ((norm_neg _).trans_lt w'.2))
  by_cases o : g⁻¹ b - X.c (X.ev (g • U) b) = 0
  · exact .of_forall fun _ W w _ => by rw [o, show X.ev W 0 = 0 by simpa using placeValue_const w.1.1 0]; simp
  rcases sheet_value_bounded_below_or_tendsto_zero hp h (fun s m => by rw [map_sub, F h.2.2.2.1.2.2.1 s m, (mem_Fx_insert_Cs_iff.1 (le m)).2]) o (X.ev U t) with ⟨ε, l, e⟩ | ⟨-, e⟩
  · exact (l.not_gt (by simpa using (e.self_of_nhds U u rfl (sub_mem (mem_smul_valuationSubring_iff_inv_apply_mem.1 i) (c_mem_valuationSubring u.1.1 _))).trans_eq (congrArg _ (H u.1.1 i)))).elim
  · exact (e 1 one_pos).mono fun x x1 W w l => (x1 W w l).2
theorem exists_smaller_sheet_same_point (h : IsPointOnSheet A d) {δ : ℝ} (l : 0 < δ) : ∃ (d₁ : SheetWithZero 2 X) (a : Qb p), IsPointOnSheet A d₁ ∧ d₁.τ 1 = d.τ 1 - X.c a ∧ d₁.z + a = d.z ∧ ∀ W ∈ d₁.P, W ∈ d.P ∧ ‖X.ev W (d.τ 1) - d.z‖ < δ := by
  obtain ⟨-, -, -, -, c, ⟨sh, -⟩, nz, -⟩ := h
  have ⟨ht, hJ, v0, sh', _⟩ := sh
  obtain ⟨r, r0, r1⟩ := NormedField.exists_norm_lt (Qb p) (lt_min l (norm_pos_iff.2 sh'.1))
  have r2 := (r1.trans_le (min_le_right ..)).le
  replace r0 := norm_pos_iff.1 r0
  have σ0 : (p : Qb p) ^ 2 * r ≠ 0 := mul_ne_zero (pow_ne_zero _ (NeZero.ne _)) r0
  have s1 : ‖(p : Qb p) ^ 2 * r‖ ≤ ‖r‖ := by rw [norm_mul, norm_pow]; exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one ..))
  obtain ⟨a, ha⟩ := denseRange_algebraMap_padicComplex.exists_dist_lt (d.z - ((p ^ 2 * r : Qb p) : ℂ_[p])) (norm_pos_iff.2 σ0)
  rw [dist_eq_norm, sub_right_comm, ← coe_Qb_eq_algebraMap] at ha
  have ns (x : Qb p) : ‖(x : ℂ_[p])‖ = ‖x‖ := UniformSpace.Completion.norm_coe _
  have z1 : ‖d.z - a‖ ≤ ‖(p : Qb p) ^ 2 * r‖ := sub_add_cancel (d.z - a) _ ▸ norm_add_le_of_norm_le_ultrametric₂ ha.le (ns _).le
  obtain ⟨U, u, v2⟩ := (sh'.2.2.2.1 a (by simpa [v0, ns] using ultrametric_norm_sub_le₂ nz (z1.trans (s1.trans r2)))).2.1
  have S := Sh_recenter sh' u r0 r2
  have Q1 W (w : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X (d.τ 1 - X.c a) U r d.b) := ((S.2 W).1 (sheetPlaces_sub_const u.1.1 u.1.2.1 ▸ w)).1
  have al : A.AllClassesExpandOnSheet (d.τ 1 - X.c a) U (p ^ 2 * r) d.b := allClassesExpand_of_sheet hp ⟨transcendental_sub_const ht, fun g m => mem_Fx_singleton_iff.2 (mem_Fx_insert_Cs_iff.1 (fixing_insert_sub_const.ge (l1_le hJ m))).1, by rw [ev_sub_const u.1.1 u.1.2.1, v2, sub_self], Sh_sub_c S.1 a,
    fun W w o => (not_mem_C_of_mem_Sp sh c (Q1 W w) o).elim⟩
  obtain ⟨τ, t1, t0, t2⟩ := exists_compatible_roots_all_orders (d.τ 1 - X.c a)
  refine ⟨⟨τ, d.b, U, p ^ 2 * r, 0, 0, 0, d.z - a⟩, a, ⟨t2, t0, rfl, rfl, not_mem_C_of_mem_Sp sh c u, show A.AllClassesExpandOnSheet (τ 1) U (p ^ 2 * r) d.b from t1 ▸ al, z1, fun o => by rw [show d.z - a = 0 from o, zero_sub, norm_neg, ns] at ha; exact ha.false⟩, t1, sub_add_cancel .., fun W w => ?_⟩
  simp only [SheetWithZero.P, t1] at w
  have x := Q1 W ((Sh_and_Sp_subset_of_norm_le (Sh_sub_c S.1 a) σ0 s1).2 w)
  have := w.1.2.2
  rw [al.1.2.2.1, mem_closedBall_zero_iff, ev_sub_const x.1.1 x.1.2.1, ← ns, UniformSpace.Completion.coe_sub] at this
  exact ⟨x, by simpa using (ultrametric_norm_sub_le₂ this z1).trans_lt (s1.trans_lt (r1.trans_le (min_le_left ..)))⟩
theorem exists_Lz_of_Pn_of_Hz (h : IsPointOnSheet A d) {e} (z : A.IsPadicClass p e) : ∃ φ, IsFormSeriesOnSheet A e d φ := by
  obtain ⟨c, φ, o⟩ := h.2.2.2.2.2.1.2 e z
  obtain rfl : c = 0 := (l1_z X.ep o.2).1.2 (k1_Z0 z h.2.2.2.2.2.1.1.2.2.2.1.2.1.1.1 h.2.2.2.2.1)
  exact ⟨φ, o⟩
theorem localForm_smul_of_conj {g} (r : X.res g = 1) (n : A.NormalisesGroupAndCusps g) {e c φ} (h : A.Lo t V ρ b (cj ℤ_[p] g⁻¹ e) c φ) : A.Lo (g t) (g • V) ρ (g b) e c φ := by
  have := l2_nat hp h n
  rwa [show (X.χ g).1 • cj ℤ_[p] g (cj ℤ_[p] g⁻¹ e) = e by ext u; simp [cj, ClosedCurveField.χ, r, mul_assoc], r, show (fun k => (1 : padicAbsGaloisGroup p) • φ k) = φ from funext fun _ => one_smul ..] at this
theorem dv_eq_zero_of_Vo_of_subset {d₀ a e φ μ} (pn : IsPointOnSheet A d₀) (pd : IsPointOnSheet A d) (t1 : d.τ 1 = d₀.τ 1 - X.c a) (z1 : d.z + a = d₀.z) (w : d.P ⊆ d₀.P) (h : IsFormSeriesOnSheet A e d φ) (v : FormVanishesToOrder A e d₀ μ) : ∀ j < μ, dv φ d.z j = 0 := fun j o => by
  obtain ⟨ψ, q⟩ := exists_Lz_of_Pn_of_Hz hp pn h.2.2.1
  rw [IsFormSeriesOnSheet, t1, ← Set.indicator_eq_self.2 fun x o => by_contra fun n => o (h.2.2.1.2.1 x n)] at h
  rw [SheetWithZero.P, t1] at w
  rw [changeCentre_key hp q ⟨⟨le_rfl, (l1_cs _).2, fun _ _ _ _ m _ => m⟩, rfl⟩ h w pd.2.2.2.2.2.2.1, z1, v ψ q j o]
theorem exists_Lz_translate_of_Lz_cj (c : A.C = ∅) {g} (r : X.res g = 1) (n : A.NormalisesGroupAndCusps g) {e φ} (pd : IsPointOnSheet A d) (h : IsFormSeriesOnSheet A (cj ℤ_[p] g⁻¹ e) d φ) : ∃ D : SheetWithZero 2 X, IsPointOnSheet A D ∧ IsFormSeriesOnSheet A e D D.φ ∧ dv D.φ D.z = dv φ d.z ∧ ∀ W, g • W ∈ D.P ↔ W ∈ d.P :=
  ⟨⟨g ∘ d.τ, g d.b, g • d.V, d.ρ, 0, 0, φ, d.z⟩, ⟨fun m o n => (map_pow ..).symm.trans (congrArg _ (pd.1 m o n)), (congrArg g pd.2.1).trans (map_one _), rfl, rfl, by simp [c],
    ⟨(localForm_smul_of_conj hp r n h).2.1, fun f o => (pd.2.2.2.2.2.1.2 _ (hom_conjAction_normalizer o (normalizes_inv n))).imp fun _ => .imp fun _ => localForm_smul_of_conj hp r n⟩, pd.2.2.2.2.2.2⟩, localForm_smul_of_conj hp r n h, rfl, fun W => by
    have := smul_mem_sheet_places_iff (W := W) pd.2.2.2.2.2.1.1.2.2.2.1 g
    rwa [r] at this⟩
theorem exists_radius_smul_near_zero_mem_level (c : A.C = ∅) (k : A.IsCoveringWithSameCusps A₁) (nm : ∀ s ∈ A.J, A₁.NormalisesGroupAndCusps s) (pn : IsPointOnSheet A₁ d) {I : Type} [Finite I] (s : I → X.Au) (j : ∀ i, s i ∈ A.J) :
    ∃ δ > 0, ∀ i W, W ∈ d.P ∧ ‖X.ev W (d.τ 1) - d.z‖ < δ → s i • W ∈ d.P ∧ ‖X.ev (s i • W) (d.τ 1) - d.z‖ < δ → s i ∈ A₁.J := by
  obtain ⟨δ, l, h⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 fun x : {x // s x ∉ A₁.J} => eventually_sheet_value_smul_ne hp c k pn.2.2.2.2.2.1.1 (j x) (nm _ (j x)) x.2 pn.2.2.2.2.2.2.1)
  exact ⟨δ, l, fun i W x y => by_contra fun n => h (y := (X.ev W (d.τ 1), X.ev (s i • W) (d.τ 1))) (by rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]; exact max_lt x.2 y.2) ⟨i, n⟩ W x.1 y.1 rfl rfl⟩
omit hp
theorem exists_distinct_coset_representatives {G : Type} [Group G] {H N : Subgroup G} (ix : N.relIndex H ≠ 0) : ∃ s : Fin (N.relIndex H) → G, (∀ i, s i ∈ H) ∧ ∀ i j, (s j)⁻¹ * s i ∈ N → i = j :=
  have : (N.subgroupOf H).FiniteIndex := ⟨ix⟩
  ⟨fun i => ((Finite.equivFin (H ⧸ N.subgroupOf H)).symm i).out, fun _ => SetLike.coe_mem _, fun i j o => ((Finite.equivFin (H ⧸ N.subgroupOf H)).symm.injective (Quotient.out_equiv_out.1 ((QuotientGroup.leftRel_apply (s := N.subgroupOf H)).2 o))).symm⟩
theorem vanishingOrderOnFibre_of_zeroCountOfForm (id : FormFiniteVanishingOrder) (zc : ZeroCountOfForm) : VanishingOrderOnFibre := by
  intro p _ X hp A r c A₁ e d₀ μ hy c0 ev k nm he nz pn vo
  have ix := relIndex_ne_zero_of_Op hp k.1
  obtain ⟨s, R, R'⟩ := exists_distinct_coset_representatives ix
  replace hy := ((levelsRanksParameters_holds p X hp A).2.1 _ k).2.1 hy
  have Z := (zc p X hp A₁ e _ c hy (k.2.trans c0) ((ev_holds p X hp A).2 r c _ ev k) he nz).2
  generalize A₁.J.relIndex A.J = n at *
  obtain ⟨δ, l, hδ⟩ := exists_radius_smul_near_zero_mem_level hp c0 k nm pn (fun x : Fin n × Fin n => (s x.2)⁻¹ * s x.1) fun x => mul_mem (inv_mem (R x.2)) (R x.1)
  obtain ⟨d, a, pd, t1, z1, w⟩ := exists_smaller_sheet_same_point hp pn l
  choose φ hφ using fun i => exists_Lz_of_Pn_of_Hz hp pd (hom_conjAction_normalizer he (nm _ (inv_mem (R i))))
  choose D P L q S using fun i => exists_Lz_translate_of_Lz_cj hp (k.2.trans c0) (res_eq_one_iff_fixes_Cs.2 ((l1_cs A).1 (R i))) (nm _ (R i)) pd (hφ i)
  choose ν n1 n2 using fun i => exists_minimal_of_wellFoundedLT _ (id p X hp A₁ e _ _ (k.2.trans c0) hy (P i) (L i) nz)
  have M (i) : μ ≤ ν i := not_lt.1 fun o => n1 i ((congrFun (q i) _).trans (dv_eq_zero_of_Vo_of_subset hp pn pd t1 z1 (fun W m => (w W m).1) (hφ i) (vo _ (inv_mem (R i))) _ o))
  rcases μ with _ | μ
  · exact zero_le
  have sh := pd.2.2.2.2.2.1.1
  have := Z n D ν fun i => ⟨⟨P i, L i, by have := M i; omega, (Vo_iff_forall_dv_eq_zero hp (L i)).2 fun j o => by_contra fun u => o.not_ge (n2 i u o.le), fun o => n1 i (o _ (L i) _ (Nat.lt_succ_self _))⟩, fun j g m W x y => by
    obtain ⟨W, rfl⟩ := MulAction.surjective (s i) W
    refine R' i j (hδ (i, j) _ (w _ (smul_mem_sheetPlaces sh.2.2.2.1 (l1_le sh.2.1) (((nm _ (inv_mem (R i))).1 g).2 m) ((S i _).1 x))) (w _ ((S j _).1 ?_)))
    rwa [← mul_smul, ← mul_smul, show s j * ((s j)⁻¹ * s i) * ((s i)⁻¹ * g * (s i)⁻¹⁻¹) = g * s i by group, mul_smul]⟩
  have u := Finset.card_nsmul_le_sum Finset.univ _ _ fun i _ => M i
  rw [Finset.card_fin, smul_eq_mul, mul_comm] at u
  exact Nat.le_of_mul_le_mul_right (u.trans this) (Nat.pos_of_ne_zero ix)
end ProPGrothendieck.CurvesOverTowers
