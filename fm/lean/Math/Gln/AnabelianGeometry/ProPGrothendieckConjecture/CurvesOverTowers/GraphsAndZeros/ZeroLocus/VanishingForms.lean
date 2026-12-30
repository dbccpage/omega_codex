import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.Graphs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.GaloisActionOnZeros.NormalSubgroupFixingZero
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.ChangeOfCentre
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.LocalExpansion.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.FewerCusps

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles Topology Metric PowerSeries
open scoped Pointwise Classical
variable {p : ℕ} [hp : Fact p.Prime]
theorem card_zeros_powerSeries_le_of_norm_coeff_eq {M : ℝ} (m : 0 < M) (T : Finset ℂ_[p]) : ∀ (f : ℂ_[p]⟦X⟧) μ, HasCoeffNormBound f M → ‖coeff μ f‖ = M → (∀ t ∈ T, ‖t‖ < 1 ∧ ∑' n, coeff n f * t ^ n = 0) → T.card ≤ μ := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert t T n ih =>
    intro f μ a b h
    obtain ⟨l, z⟩ := h t (by simp)
    obtain ⟨g, c, e⟩ := exists_eq_C_add_X_sub_C_mul a l
    rw [z, map_zero, zero_add, sub_mul] at e
    have u : ∀ j, ‖t * coeff j g‖ < M := fun j => (norm_mul_le_of_le le_rfl (c j)).trans_lt (mul_lt_of_lt_one_left m l)
    rw [e] at b h
    cases μ with
    | zero => simpa [← b] using u 0
    | succ μ =>
      rw [map_sub, coeff_succ_X_mul, coeff_C_mul] at b
      rw [Finset.card_insert_of_notMem n]
      refine Nat.succ_le_succ (ih g μ c ((c μ).eq_of_not_lt fun o => (ultrametric_norm_sub_lt₂ o (u _)).ne b) fun s k => ?_)
      obtain ⟨l', z'⟩ := h s (by simp [k])
      have q := (summable_of_norm_le_mul_pow_of_tendsto (f := fun n => coeff n g * s ^ n) (d := id) (fun n => norm_mul_le_of_le (c n) (norm_pow_le ..)) (norm_nonneg _) l' Nat.cofinite_eq_atTop.le).hasSum
      have := (((hasSum_nat_add_iff' (f := fun n => coeff n (X * g) * s ^ n) 1).1 (by simpa [pow_succ, ← mul_assoc] using q.mul_right s)).sub (q.mul_left t)).tsum_eq
      simp only [← mul_assoc, ← sub_mul, ← coeff_C_mul, ← map_sub] at this z'
      exact ⟨l', (mul_eq_zero.1 (show _ * (s - t) = 0 by linear_combination z' - this)).resolve_right (sub_ne_zero.2 (ne_of_mem_of_not_mem k n))⟩
theorem eventually_card_near_zeros_le {I : Type} [Fintype I] {φ : I → ℕ → ℂ_[p]} {ρ z : ℂ_[p]} (r0 : ρ ≠ 0) (h : ∀ i, CurvesOverTowers.Bd (φ i) ‖ρ‖) (n : ‖z‖ ≤ ‖ρ‖) {a : I → ℂ_[p]} (a1 : ∀ i, ‖a i‖ ≤ 1) {μ : ℕ} (u : ∀ j < μ, ∑ i, a i * dv (φ i) z j = 0)
    (v : ∑ i, a i * dv (φ i) z μ ≠ 0) : ∃ δ > 0, ∀ᶠ w in 𝓝 a, ∀ T : Finset ℂ_[p], (∀ y ∈ T, ‖y - z‖ < δ ∧ ∑ i, w i * dv (φ i) y 0 = 0) → T.card ≤ μ := by
  have R := norm_pos_iff.2 r0
  have K := norm_pos_iff.2 v
  obtain ⟨x, x0, x1⟩ := NormedField.exists_norm_lt ℂ_[p] (lt_min zero_lt_one (mul_pos K (pow_pos R (μ + 1))))
  obtain ⟨x1, x2⟩ := lt_min_iff.1 x1
  have c : ∀ j, ContinuousAt (fun w : I → ℂ_[p] => ∑ i, w i * dv (φ i) z j) a := fun j => Continuous.continuousAt (by fun_prop)
  have M : 0 < ‖∑ i, a i * dv (φ i) z μ‖ * ‖(x * ρ) ^ μ‖ := mul_pos K (by rw [norm_pow, norm_mul]; positivity)
  refine ⟨_, mul_pos x0 R, ((eventually_all.2 fun i => (continuous_apply i).continuousAt.eventually (closedBall_mem_nhds _ one_pos)).and (((c μ).eventually (ball_mem_nhds _ K)).and ((Finset.range μ).eventually_all.2 fun j l =>
    ((c j).mul_const ((x * ρ) ^ j)).norm.eventually_le_const (u := ‖∑ i, a i * dv (φ i) z μ‖ * ‖(x * ρ) ^ μ‖) (by simpa only [u j (Finset.mem_range.1 l), zero_mul, norm_zero] using M)))).mono fun w ⟨w1, w2, w3⟩ T k => ?_⟩
  replace w2 := IsUltrametricDist.norm_eq_of_add_norm_lt_max (x := ∑ i, w i * dv (φ i) z μ) (y := -∑ i, a i * dv (φ i) z μ) (by rw [← sub_eq_add_neg, norm_neg]; exact lt_max_of_lt_right (mem_ball_iff_norm.1 w2))
  rw [norm_neg] at w2
  have y0 := mul_ne_zero (norm_pos_iff.1 x0) r0
  rw [← T.card_image_of_injective (f := fun y => (y - z) / (x * ρ)) fun _ _ o => sub_left_injective ((div_left_inj' y0).1 o)]
  refine card_zeros_powerSeries_le_of_norm_coeff_eq M _ (mk fun j => (∑ i, w i * dv (φ i) z j) * (x * ρ) ^ j) μ (fun j => ?_) (by rw [coeff_mk, norm_mul, w2]) (Finset.forall_mem_image.2 fun y m => ⟨by rw [norm_div, norm_mul, div_lt_one (mul_pos x0 R)]; exact (k y m).1, ?_⟩)
  · rw [coeff_mk]
    obtain l | rfl | l := lt_trichotomy j μ
    · exact w3 j (Finset.mem_range.2 l)
    · rw [norm_mul, w2]
    have b : ‖(∑ i, w i * dv (φ i) z j) * ρ ^ (j + 1)‖ ≤ 1 := by
      rw [Finset.sum_mul]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
      rw [dv_eq_raK_mul_succ, mul_assoc, mul_right_comm, norm_mul, norm_mul (_ * _), ← Nat.cast_succ]
      exact mul_le_one₀ (by simpa using padicComplex_norm_add_le_of_le₄ (mem_closedBall_iff_norm.1 (w1 i)) (a1 i)) (by positivity) (mul_le_one₀ ((hasSum_taylorCoeff_mul_pow (h i) n le_rfl).2 _) (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _))
    have d := pow_le_pow_of_le_one x0.le x1.le l
    simp only [norm_mul, norm_pow, mul_pow, pow_succ] at b d x2 ⊢
    refine le_of_mul_le_mul_right ?_ R
    linarith [mul_le_mul b d (by positivity) zero_le_one, mul_le_mul_of_nonneg_left x2.le (pow_pos x0 μ).le]
  have := hasSum_sum fun i (_ : i ∈ Finset.univ) => (hasSum_derivCoeff_mul_pow (h i) R n ((k y m).1.le.trans (mul_le_of_le_one_left R.le x1.le))).mul_left (w i)
  rw [add_sub_cancel, (k y m).2] at this
  refine (tsum_congr fun j => ?_).trans this.tsum_eq
  rw [coeff_mk, mul_assoc, ← mul_pow, mul_div_cancel₀ _ y0, Finset.sum_mul]; simp only [mul_assoc]
theorem exists_formCoeff_ne_zero {φ : ℕ → ℂ_[p]} {ρ : Qb p} {z : ℂ_[p]} (r0 : ρ ≠ 0) (h : CurvesOverTowers.Bd φ ‖ρ‖) (n : ‖z‖ ≤ ‖ρ‖) (o : φ ≠ 0) : ∃ j, dv φ z j ≠ 0 := not_forall.1 fun u => o (eq_of_ser_eq_of_coeffBoundedOnRadius r0 h.2 (fun k => by simp) fun w l => by
  have : ∀ w, ‖w‖ ≤ ‖ρ‖ → ser φ w = recentredCoeff φ z 0 := fun w l => by
    rw [← sub_add_cancel w z, ← series_recentredCoeff h.2 (norm_pos_iff.2 r0) n (ultrametric_norm_sub_le₂ l n), ser, tsum_eq_single 0 fun j m => by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m
      rw [(mul_eq_zero.1 ((dv_eq_succ_mul_recentredCoeff j).symm.trans (u j))).resolve_left (Nat.cast_add_one_ne_zero j), zero_mul]]; simp
  rw [this w l, ← this 0 (by simp), ser, ser, tsum_eq_single 0 fun j m => by simp [m]]; simp [h.1])
theorem eventually_root_large_or_near_root {I : Type} [Fintype I] (P : Polynomial (MvPolynomial I ℂ_[p])) {a : I → ℂ_[p]} (h : P.map (MvPolynomial.eval a) ≠ 0) {δ : ℝ} (d : 0 < δ) :
    ∀ᶠ w in 𝓝 a, ∀ x, (P.map (MvPolynomial.eval w)).eval x = 0 → δ⁻¹ < ‖x‖ ∨ ∃ y ∈ (P.map (MvPolynomial.eval a)).roots, ‖x - y‖ < δ := by
  refine ((show Continuous fun w => ∑ n ∈ P.support, ‖MvPolynomial.eval a (P.coeff n) - MvPolynomial.eval w (P.coeff n)‖ * δ⁻¹ ^ n from continuous_finsetSum _ fun n _ => (continuous_const.sub (MvPolynomial.continuous_eval _)).norm.mul continuous_const).continuousAt.eventually_lt_const
    (u := ‖(P.map (MvPolynomial.eval a)).leadingCoeff‖ * δ ^ (P.map (MvPolynomial.eval a)).roots.card) (by simpa using mul_pos (norm_pos_iff.2 (Polynomial.leadingCoeff_ne_zero.2 h)) (pow_pos d _))).mono fun w l x e => by_contra fun o => l.not_ge ?_
  push Not at o
  refine le_trans (b := ‖(P.map (MvPolynomial.eval a)).eval x - (P.map (MvPolynomial.eval w)).eval x‖) ?_ ?_
  · rw [e, sub_zero, (IsAlgClosed.splits _).eval_eq_prod_roots, norm_mul, ← normHom_apply (Multiset.prod _), map_multiset_prod, Multiset.map_map, ← Multiset.prod_replicate, ← Multiset.map_const']
    exact mul_le_mul_of_nonneg_left (Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => d.le) o.2) (norm_nonneg _)
  simp only [Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum, ← Finset.sum_sub_distrib, ← sub_mul]
  exact norm_sum_le_of_le _ fun n _ => norm_mul_le_of_le le_rfl ((norm_pow_le ..).trans (pow_le_pow_left₀ (norm_nonneg _) o.1 n))
variable {X : ClosedCurveField p} {A : CurveWithCusps X} {t b : X.Ω} {V W : X.ValuationRings} {ρ : Qb p} {I : Type} [Fintype I] {e : I → X.Au → ℤ_[p]} (p2 : p ≠ 2) (c0 : A.C = ∅)
variable (A e) in
def zlZ (w : I → ℂ_[p]) (W : X.ValuationRings) : Prop := ∀ t V ρ b (φ : I → _), A.IsDiscSheet₂ t V ρ b → (∀ i, A.Lo t V ρ b (e i) 0 (φ i)) → W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b → ∑ i, w i * dv (φ i) (X.ev W t) 0 = 0
variable (A e) in
def zlD (a : I → ℤ_[p]) (d : SheetWithZero 2 X) (μ : ℕ) : Prop := (IsPointOnSheet A d ∧ IsFormSeriesOnSheet A (∑ i, a i • e i) d d.φ ∧ FormVanishesToOrder A (∑ i, a i • e i) d μ ∧ ¬ FormVanishesToOrder A (∑ i, a i • e i) d (μ + 1)) ∧
  ∀ᶠ w in 𝓝 (zC p ∘ a), ∀ T : Finset X.ValuationRings, (∀ W ∈ T, W ∈ d.P ∧ zlZ A e w W ∧ ∀ U ∈ T, ∀ s ∈ A.J, s • W = U → W = U) → T.card ≤ μ
include p2
theorem exists_localForm_sum {φ : I → ℕ → ℂ_[p]} (h : A.IsDiscSheet₂ t V ρ b) (u : ∀ i, A.Lo t V ρ b (e i) 0 (φ i)) (a : I → ℤ_[p]) (S : Finset I) :
    ∃ ψ, A.Lo t V ρ b (∑ i ∈ S, a i • e i) 0 ψ ∧ ∀ z, ‖z‖ ≤ ‖ρ‖ → ∀ j, dv ψ z j = ∑ i ∈ S, zC p (a i) * dv (φ i) z j := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, localExpansion_zero_of_sheet h, by simp [dv, ser]⟩
  | insert i S n ih => exact ih.elim fun ψ o => ⟨_, by simpa [n, add_comm] using l2_add p2 o.1 (u i) (a i), fun z l j => by
      rw [Finset.sum_insert n, ← o.2 z l, dv_eq_raK_mul_succ, dv_eq_raK_mul_succ, dv_eq_raK_mul_succ, taylorCoeff_add_smul (u i).1 o.1.1 l (norm_pos_iff.2 h.2.2.2.1.1)]; ring⟩
include c0
theorem localForm_residue_eq_zero {e c φ} (o : A.Lo t V ρ b e c φ) : c = 0 := (l1_z X.ep o.2).1.2 fun s m r => Hz_apply_eq_zero_of_mem_K o.2.2.1 (Subgroup.mem_sInf.2 fun H k => k.2.2 _ o.2.1.2.2.2.1.2.1.1.1 (by simp [c0]) s m r)
theorem exists_localForm_recentre (h : A.IsDiscSheet₂ t V ρ b) (w : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b) {r : Qb p} (r0 : r ≠ 0) (l : ‖r‖ ≤ ‖ρ‖) : A.AllClassesExpandOnSheet (t - X.c (X.ev W t)) W (p ^ 2 * r) b ∧ PadicSimpsonCocycles.SheetPlacesOverDisc X (t - X.c (X.ev W t)) W (p ^ 2 * r) b ⊆ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b ∧
    ∀ e φ, A.Lo t V ρ b e 0 φ → ∃ ψ, A.Lo (t - X.c (X.ev W t)) W (p ^ 2 * r) b e 0 ψ ∧ ∀ z, ‖z‖ ≤ ‖p ^ 2 * r‖ → dv ψ z = dv φ (z + X.ev W t) := by
  have al := (l1_holds p X p2 A _ _ _ _ (sheet_recentre_at_place_and_places_subset p2 h (by simp [c0]) w r0 l).2.1).1
  have i := (sheet_recentre_at_place_and_places_subset p2 h (by simp [c0]) w al.1.2.2.2.1.1 (le_trans (by rw [norm_mul, ← Nat.cast_pow]; exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)) l)).2.2
  refine ⟨al, i, fun e φ o => ?_⟩
  obtain ⟨c, ψ, k⟩ := al.2 e o.2.2.1
  obtain rfl := localForm_residue_eq_zero p2 c0 k
  exact ⟨ψ, k, fun z n => changeCentre_key p2 o (curveWithCusps_le_self A) (by rwa [Set.indicator_eq_self.2 fun s m => by_contra fun n => m (o.2.2.1.2.1 s n)]) i n⟩
theorem exists_zero_subsheet_containing_ball (he : ∀ i, A.IsPadicClass p (e i)) {a : I → ℤ_[p]} (nz : ¬ A.Lo t V ρ b (∑ i, a i • e i) 0 0) (al : A.AllClassesExpandOnSheet t V ρ b) {z : ℂ_[p]} (n : ‖z‖ ≤ ‖ρ‖) :
    ∃ d μ, ∃ δ > 0, zlD A e a d μ ∧ d.P ⊆ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b ∧ ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, ‖X.ev W t - z‖ ≤ δ → W ∈ d.P := by
  have ⟨ht, hJ, v0, sh, _⟩ := al.1
  have nc : ∀ x : Qb p, ‖(x : ℂ_[p])‖ = ‖x‖ := UniformSpace.Completion.norm_coe
  choose c φ lo using fun i => al.2 _ (he i)
  replace lo := fun i => localForm_residue_eq_zero p2 c0 (lo i) ▸ lo i
  obtain ⟨ψ, o, q⟩ := exists_localForm_sum p2 al.1 lo a Finset.univ
  have ex := exists_formCoeff_ne_zero sh.1 o.1 n fun k => nz (k ▸ o)
  obtain ⟨δ, d0, ct⟩ := eventually_card_near_zeros_le (ρ := ρ) (by simpa using sh.1) (fun i => nc ρ ▸ (lo i).1) (nc ρ ▸ n) (a := zC p ∘ a) (fun i => (norm_padicInt_to_padicComplex₂ _).trans_le (a i).norm_le_one) (fun j l => (q z n j).symm.trans (not_not.1 (Nat.find_min ex l)))
    (q z n _ ▸ Nat.find_spec ex :)
  obtain ⟨r, r0, r1⟩ := NormedField.exists_norm_lt (Qb p) (lt_min d0 (norm_pos_iff.2 sh.1))
  obtain ⟨r1, r2⟩ := lt_min_iff.1 r1
  obtain ⟨σ, hσ⟩ : ∃ σ : Qb p, p ^ 2 * r = σ := ⟨_, rfl⟩
  have s0 : 0 < ‖σ‖ := norm_pos_iff.2 (hσ ▸ mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)) (norm_pos_iff.1 r0))
  have s1 : ‖σ‖ ≤ ‖r‖ := by rw [← hσ, norm_mul, ← Nat.cast_pow]; exact mul_le_of_le_one_left r0.le (IsUltrametricDist.norm_natCast_le_one _ _)
  obtain ⟨x, ha⟩ := denseRange_algebraMap_padicComplex.exists_dist_lt (z - (σ : ℂ_[p])) s0
  rw [dist_eq_norm, sub_right_comm, ← coe_Qb_eq_algebraMap] at ha
  have z1 : ‖z - x‖ ≤ ‖σ‖ := by simpa [nc, ha.le] using IsUltrametricDist.norm_add_le_max (z - x - σ) σ
  obtain ⟨U, u, rfl⟩ := (sh.2.2.2.1 x (by rw [v0, mem_closedBall_zero_iff, ← nc]; simpa using ultrametric_norm_sub_le₂ n (z1.trans (s1.trans r2.le)))).2.1
  obtain ⟨a1, i, k⟩ := hσ ▸ exists_localForm_recentre p2 c0 al.1 u (norm_pos_iff.1 r0) r2.le
  obtain ⟨χ, k1, k2⟩ := k _ _ o
  obtain ⟨τ, t1, t0, tm⟩ := exists_compatible_roots_all_orders (t - X.c (X.ev U t))
  have vo : ∀ μ, FormVanishesToOrder A (∑ i, a i • e i) ⟨τ, b, U, σ, 0, 0, χ, z - X.ev U t⟩ μ ↔ ∀ j < μ, dv ψ z j = 0 := fun μ => by
    rw [← sub_add_cancel z (X.ev U t), ← k2 _ z1, add_sub_cancel_right]
    exact ⟨fun h => h χ (t1 ▸ k1 :), fun h _ m => (localForm_unique p2 (t1 ▸ k1 :) m).2 ▸ h⟩
  have sp : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X (t - X.c (X.ev U t)) U σ b ↔ ‖X.ev W t - z‖ ≤ ‖σ‖ := fun W w => by
    rw [sheetPlaces_sub_const u.1.1 u.1.2.1]
    have : X.ev W t ∈ closedBall (X.ev U t) ‖σ‖ ↔ ‖X.ev W t - z‖ ≤ ‖σ‖ := by
      rw [mem_closedBall_iff_norm, ← nc, coe_Qb_eq_algebraMap, map_sub, ← coe_Qb_eq_algebraMap, ← coe_Qb_eq_algebraMap]
      exact ⟨fun h => by simpa using ultrametric_norm_sub_le₂ h z1, fun h => by simpa using padicComplex_norm_add_le_of_le₄ h z1⟩
    exact ⟨fun h => this.1 h.1.2.2, fun h => ⟨⟨w.1.1, w.1.2.1, this.2 h⟩, w.2⟩⟩
  refine ⟨⟨τ, b, U, σ, 0, 0, χ, z - X.ev U t⟩, Nat.find ex, _, s0, ⟨⟨⟨tm, t0, rfl, rfl, by simp [c0], (t1 ▸ a1 :), z1, fun o => by simp [show z - X.ev U t = 0 from o, nc] at ha⟩, (t1 ▸ k1 :), (vo _).2 fun j l => not_not.1 (Nat.find_min ex l),
    fun h => Nat.find_spec ex ((vo _).1 h _ (Nat.lt_succ_self _))⟩, ct.mono fun w h T m => ?_⟩, (t1 ▸ i :), fun W w l => (t1 ▸ (sp W w).2 l :)⟩
  simp only [SheetWithZero.P, t1] at m
  rw [← Finset.card_image_of_injOn (f := fun W => (X.ev W t : ℂ_[p])) fun W w W' w' y => (exists_smul_eq_of_ev_eq ht sh (i (m W w).1) (i (m W' w').1) ((algebraMap (Qb p) ℂ_[p]).injective y)).elim fun s y => (m W w).2.2 W' w' s y.1 y.2]
  exact h _ (Finset.forall_mem_image.2 fun W w => ⟨((sp W (i (m W w).1)).1 (m W w).1).trans_lt (s1.trans_lt r1), (m W w).2.1 _ _ _ _ φ al.1 lo (i (m W w).1)⟩)
end ProPGrothendieck.CurvesOverTowers
