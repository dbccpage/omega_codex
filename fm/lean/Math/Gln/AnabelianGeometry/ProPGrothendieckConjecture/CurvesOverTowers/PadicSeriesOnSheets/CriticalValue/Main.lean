import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.CriticalValue.SeriesInversion

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal PowerSeries Topology
variable {p : ℕ} [Fact p.Prime] {φ ψ : ℕ → ℂ_[p]} {z : ℂ_[p]} {r : ℝ}
theorem hasSum_criticalValue_along_line (h : CurvesOverTowers.Bd ψ r) (hz : ‖z‖ ≤ r) (s : IsSimpleZeroOfDlogForm 0 ψ z) : ∃ δ > 0, ∀ φ, CurvesOverTowers.Bd φ r → ∃ (c : ℕ → ℂ_[p]) (M : ℝ), 0 ≤ M ∧ (∀ n, ‖c n‖ ≤ M ^ n) ∧ (∀ n : ℕ, ((n + 1) * (n + 2) : ℕ) * c (n + 2) = (-1) ^ (n + 1) * rs ψ z fun _ : Fin (n + 2) => φ) ∧
    ∀ l y, ‖l‖ ≤ 1 → ‖l‖ * M < 1 → ‖y - z‖ ≤ δ → IsSimpleZeroOfDlogForm 0 (ψ + l • φ) y → HasSum (fun n => c n * l ^ n) (ser (ψ + l • φ) y) := by
  have r0 := (norm_pos_iff.2 s.1).trans_le hz
  have s1 : ser (th ψ) z = 0 := by simpa using s.2.1
  have d0 : dv ψ z 0 = 0 := (mul_eq_zero.1 ((series_theta_eq_mul_derivCoeff h hz).symm.trans s1)).resolve_left s.1
  have d1 : dv ψ z 1 ≠ 0 := fun e => s.2.2 (by simpa [s1, e] using series_theta_theta_sub_eq_sq_mul_derivCoeff h hz)
  have zp := norm_pos_iff.2 s.1
  obtain ⟨x, x0, x1⟩ := NormedField.exists_norm_lt ℂ_[p] (lt_min one_pos (mul_pos (norm_pos_iff.2 d1) (pow_pos zp 2)))
  obtain ⟨x1, x2⟩ := lt_min_iff.1 x1
  have ρ0 : x * z ≠ 0 := mul_ne_zero (norm_pos_iff.1 x0) s.1
  have ρ1 : ‖x * z‖ ≤ r := ((norm_mul _ _).trans_le (mul_le_of_le_one_left zp.le x1.le)).trans hz
  have dn {φ : ℕ → ℂ_[p]} (h : CurvesOverTowers.Bd φ r) {t} (ht : ‖t‖ ≤ r) n : ‖dv φ z n * t ^ (n + 1)‖ ≤ 1 := by
    rw [dv_eq_raK_mul_succ, mul_right_comm, norm_mul, ← Nat.cast_add_one]; exact mul_le_one₀ ((hasSum_taylorCoeff_mul_pow h hz ht).2 _) (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)
  set u := mk fun j => dv ψ z (j + 1) with hu
  have uu : u⁻¹ * u = 1 := PowerSeries.inv_mul_cancel _ (by simpa [hu] using d1)
  have bu : HasCoeffNormBound (C (dv ψ z 1) * rescale (x * z) u⁻¹) 1 := coeffNormBound_one_of_mul_eq_one (f := C (dv ψ z 1)⁻¹ * rescale (x * z) u) (fun j => by
    rw [map_sub, coeff_C_mul, coeff_rescale, coeff_mk, coeff_one]
    cases j with
    | zero => simp [d1]; positivity
    | succ j =>
      rw [if_neg j.succ_ne_zero, sub_zero, le_div_iff₀ (by positivity), ← norm_pow, ← norm_mul, ← norm_mul, show _ * (_ * z ^ 2) = x * (x ^ j * (dv ψ z (j + 1 + 1) * z ^ (j + 1 + 1 + 1))) by field_simp; ring, norm_mul, norm_mul, norm_pow]
      exact mul_le_of_le_one_right x0.le (mul_le_one₀ (pow_le_one₀ x0.le x1.le) (norm_nonneg _) (dn h hz _))) ((div_lt_one (x0.trans x2)).2 x2) (by rw [mul_mul_mul_comm, ← map_mul, ← map_mul, uu, mul_inv_cancel₀ d1]; simp)
  generalize x * z = ρ at ρ0 ρ1 bu
  have ρp := norm_pos_iff.2 ρ0
  let K (φ : ℕ → ℂ_[p]) := rescale ρ (mk (raK φ z))
  have bK {φ} (h : CurvesOverTowers.Bd φ r) : HasCoeffNormBound (K φ) 1 := fun n => by rw [coeff_rescale, coeff_mk, mul_comm]; exact (hasSum_taylorCoeff_mul_pow h hz ρ1).2 n
  have dK φ : PowerSeries.derivative (R := _) (K φ) = C ρ * rescale ρ (mk (dv φ z)) := PowerSeries.ext fun n => by simp only [K, coeff_derivative, coeff_C_mul, coeff_rescale, coeff_mk, dv_eq_raK_mul_succ]; ring
  have bD {φ} (h : CurvesOverTowers.Bd φ r) : HasCoeffNormBound (PowerSeries.derivative (R := _) (K φ)) 1 := fun n => by rw [dK, coeff_C_mul, coeff_rescale, coeff_mk, ← mul_assoc, ← pow_succ', mul_comm]; exact dn h ρ1 n
  set Z := C (ρ ^ 2)⁻¹ * rescale ρ u⁻¹ with hZ
  have bZ : HasCoeffNormBound Z (‖(ρ ^ 2)⁻¹ * (dv ψ z 1)⁻¹‖ * 1) := by
    convert (coeffNormBound_C ((ρ ^ 2)⁻¹ * (dv ψ z 1)⁻¹)).mul bu using 1
    rw [← mul_assoc, ← map_mul, inv_mul_cancel_right₀ d1]
  have eZ : PowerSeries.derivative (R := _) (K ψ) * Z = X := by
    rw [dK, show mk (dv ψ z) = X * u from PowerSeries.ext fun n => by cases n <;> simp [d0, hu, coeff_succ_X_mul], map_mul, rescale_X]
    have a := congrArg (rescale ρ) uu
    have b := congrArg (C (R := ℂ_[p])) (inv_mul_cancel₀ (pow_ne_zero 2 ρ0))
    simp only [map_mul, map_pow, map_one] at a b
    linear_combination X * a + X * rescale ρ u * rescale ρ u⁻¹ * b
  refine ⟨‖ρ‖ / 2, half_pos ρp, fun φ k => ?_⟩
  have bg := ((bD k).mul bZ).mo (le_max_left _ 1)
  set M := max _ (1 : ℝ)
  set g := PowerSeries.derivative (R := _) (K φ) * Z with hg
  let B (f : ℂ_[p]⟦X⟧) (n : ℕ) := coeff n (f * g ^ n) - if n = 0 then 0 else coeff (n - 1) (f * PowerSeries.derivative (R := _) g * g ^ (n - 1))
  have sb {a b : ℂ_[p]} {N} (h : ‖a‖ ≤ N) (k : ‖b‖ ≤ N) : ‖a - b‖ ≤ N := sub_eq_add_neg a b ▸ (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h ((norm_neg _).trans_le k))
  have bB {f} (h : HasCoeffNormBound f 1) n : ‖B f n‖ ≤ M ^ n := sb (one_mul (M ^ n) ▸ h.mul (bg.pow n) n) (by
    cases n with
    | zero => simp
    | succ n => exact ((h.mul (h := PowerSeries.derivative (R := _) g) fun n => by rw [coeff_derivative, norm_mul, ← Nat.cast_add_one]; exact (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)).trans (bg _)).mul (bg.pow n) _).trans_eq (by ring))
  refine ⟨fun n => (-1) ^ n * (B (K ψ) n - if n = 0 then 0 else B (K φ) (n - 1)), M, bg.z, fun n => ?_, fun n => ?_, fun l y l1 l2 y1 sz => ?_⟩
  · rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact sb (bB (bK h) n) (by split_ifs; exacts [by simpa using pow_nonneg bg.z n, (bB (bK k) _).trans (pow_le_pow_right₀ (le_max_right _ _) (Nat.sub_le _ _))])
  · have a := succ_mul_coeff_mul_pow_sub_coeff_derivative (K ψ) g (n + 1)
    have b := succ_mul_coeff_mul_pow_sub_coeff_derivative (K φ) g n
    rw [show PowerSeries.derivative (R := _) (K ψ) * g ^ (n + 1 + 1) = X * (PowerSeries.derivative (R := _) (K φ) * g ^ (n + 1)) by rw [← eZ, pow_succ' g (n + 1), hg]; ring, coeff_succ_X_mul] at a
    have e : coeff n (PowerSeries.derivative (R := _) (K φ) * g ^ (n + 1)) = rs ψ z fun _ : Fin (n + 2) => φ := by
      rw [show PowerSeries.derivative (R := _) (K φ) * g ^ (n + 1) = C (ρ * (ρ * (ρ ^ 2)⁻¹) ^ (n + 1)) * rescale ρ (mk (dv φ z) ^ (n + 2) * u⁻¹ ^ (n + 1)) by simp only [hg, dK, hZ, map_mul, map_pow]; ring, coeff_C_mul, coeff_rescale, rs, Fin.prod_const,
        show ρ * (ρ ^ 2)⁻¹ = ρ⁻¹ by field_simp, inv_pow]
      field_simp; ring
    simp only [B, Nat.succ_ne_zero, if_false, Nat.add_one_sub_one]
    push_cast at a ⊢
    linear_combination (-1) ^ (n + 2) * ((n + 1) * a - (n + 2) * b - e)
  · obtain ⟨t, rfl⟩ : ∃ t, y = z + ρ * t := ⟨(y - z) / ρ, by field_simp; ring⟩
    rw [add_sub_cancel_left] at y1
    have t1 : ‖t‖ < 1 := by rw [norm_mul] at y1; nlinarith
    have t2 := (y1.trans (half_le_self ρp.le)).trans ρ1
    have t3 : ‖z + ρ * t‖ ≤ r := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hz t2)
    have L := l2_lin h k r0.le l1
    obtain ⟨G, bG, eG⟩ := exists_eq_C_add_X_sub_C_mul (bD L.1) t1
    rw [show ∑' n, _ = ρ * dv _ (z + ρ * t) 0 from (tsum_congr fun n => by rw [dK, coeff_C_mul, coeff_rescale, coeff_mk]; ring).trans ((hasSum_derivCoeff_mul_pow L.1 r0 hz t2).mul_left ρ).tsum_eq,
      (mul_eq_zero.1 ((series_theta_eq_mul_derivCoeff L.1 t3).symm.trans (by simpa using sz.2.1))).resolve_left sz.1, mul_zero, map_zero, zero_add,
      show PowerSeries.derivative (R := _) (K (ψ + l • φ)) = PowerSeries.derivative (R := _) (K ψ) + C l * PowerSeries.derivative (R := _) (K φ) from PowerSeries.ext fun n => by simp only [K, map_add, coeff_derivative, coeff_C_mul, coeff_rescale, coeff_mk, taylorCoeff_add_smul k h hz r0]; ring] at eG
    have I {φ} (k : CurvesOverTowers.Bd φ r) : HasSum (fun n => (-l) ^ n * B (K φ) n) (ser φ (z + ρ * t)) := ((tsum_congr fun n => by rw [coeff_rescale, coeff_mk]; ring).trans (hasSum_taylorCoeff_mul_pow k hz t2).1.tsum_eq : ∑' n, coeff n (K φ) * t ^ n = _) ▸
      hasSum_series_inversion bg (bK k) t1 l2 (bG.mul bZ) (by rw [hg]; linear_combination Z * eG - eZ)
    have := (I h).add ((hasSum_nat_add_iff (f := fun n => -((-l) ^ n * if n = 0 then 0 else B (K φ) (n - 1))) 1).1
      (((I k).mul_left l).congr_fun fun n => by simp; ring))
    rw [Finset.sum_range_one, if_pos rfl, mul_zero, neg_zero, add_zero, ← L.2 _ t3] at this
    exact this.congr_fun fun n => by rw [neg_pow l]; ring
theorem coeff_mem_of_frequently_hasSum_mem {E : Type} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E] [IsUltrametricDist E] (L : Submodule ℚ_[p] E) (cl : IsClosed (L : Set E)) {M : ℝ} (M0 : 0 ≤ M) (n : ℕ) : ∀ (c : ℕ → E) (N : ℝ), (∀ n, ‖c n‖ ≤ N * M ^ n) →
    (∃ᶠ i : ℕ in atTop, ∃ x ∈ L, HasSum (fun n => ((p : ℚ_[p]) ^ i) ^ n • c n) x) → c n ∈ L := by
  have T := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))
  have sh {c : ℕ → E} {i : ℕ} {x} (h : HasSum (fun n => ((p : ℚ_[p]) ^ i) ^ n • c n) x) : HasSum (fun n => ((p : ℚ_[p]) ^ i) ^ n • c (n + 1)) (((p : ℚ_[p]) ^ i)⁻¹ • (x - c 0)) := by
    simpa [smul_smul, pow_succ', NeZero.ne p] using ((hasSum_nat_add_iff' 1).2 h).const_smul ((p : ℚ_[p]) ^ i)⁻¹
  have z (c : ℕ → E) N (b : ∀ n, ‖c n‖ ≤ N * M ^ n) (h : ∃ᶠ i : ℕ in atTop, ∃ x ∈ L, HasSum (fun n => ((p : ℚ_[p]) ^ i) ^ n • c n) x) : c 0 ∈ L := cl.closure_subset (Metric.mem_closure_iff.2 fun ε e => by
    obtain ⟨i, ⟨x, m, s⟩, a, d⟩ := (h.and_eventually (((T.norm.mul_const M).eventually_le_const (by simp : _ < (1 : ℝ))).and ((T.norm.mul_const (N * M)).eventually_lt_const (by simpa using e)))).exists
    refine ⟨x, m, lt_of_le_of_lt ?_ d⟩
    rw [dist_eq_norm', ← smul_inv_smul₀ (pow_ne_zero i (NeZero.ne (p : ℚ_[p]))) (x - _), norm_smul, ← (sh s).tsum_eq]
    refine mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_tsum_le_of_forall_le fun n => ?_) (norm_nonneg _)
    rw [norm_smul, norm_pow]
    exact (mul_le_mul_of_nonneg_left (b _) (by positivity)).trans (le_of_eq_of_le (by ring) (mul_le_of_le_one_left ((norm_nonneg _).trans ((b 1).trans_eq (by ring))) (pow_le_one₀ (n := n) (by positivity) a))))
  exact n.rec z fun n ih c N b h => ih (fun n => c (n + 1)) (N * M) (fun n => (b _).trans_eq (by ring)) (h.mono fun i ⟨x, m, s⟩ => ⟨_, L.smul_mem _ (sub_mem m (z c N b h)), sh s⟩)
theorem polarization_apply_prod_eq_zero {S : Type} [CommRing S] [Algebra ℚ_[p] S] {m : ℕ} (w : Fin m → S) (f : S →ₗ[ℚ_[p]] ℚ_[p]) (k : ℕ) : ∀ x, (∃ P : MvPolynomial (Fin m) ℚ_[p], ∀ e, MvPolynomial.eval e P = f (x * (∑ i, e i • w i) ^ k)) ∧
    ((∀ e : Fin m → ℚ_[p], f (x * (∑ i, e i • w i) ^ k) = 0) → ∀ e : Fin k → Fin m → ℚ_[p], f (x * ∏ t, ∑ i, e t i • w i) = 0) := by
  induction k with
  | zero => exact fun x => ⟨⟨.C (f x), by simp⟩, fun h e => by simpa using h 0⟩
  | succ k ih =>
    refine fun x => ⟨?_, fun h e => ?_⟩
    · choose P hP using fun i => (ih (x * w i)).1
      exact ⟨∑ i, .X i * P i, fun e => by rw [pow_succ', Finset.sum_mul, Finset.mul_sum, map_sum, map_sum]; simp [hP, mul_assoc]⟩
    · rw [Fin.prod_univ_succ, ← mul_assoc]
      refine (ih _).2 (fun d => ?_) _
      have := congrArg (Polynomial.coeff · 1) (Polynomial.funext (q := 0) (p := ∑ j ∈ Finset.range (k + 1 + 1), .monomial j (f (x * ((∑ i, e 0 i • w i) ^ j * (∑ i, d i • w i) ^ (k + 1 - j) * (k + 1).choose j)))) fun l => by
        rw [Polynomial.eval_zero, ← h (l • e 0 + d), Polynomial.eval_finsetSum]
        simp only [Pi.add_apply, Pi.smul_apply, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, add_pow, Finset.mul_sum _ _ x, map_sum, Polynomial.eval_monomial, smul_pow, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, mul_comm (l ^ _)])
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range, show 1 < k + 1 + 1 by omega, if_true, pow_one, Nat.add_sub_cancel, Nat.choose_one_right] at this
      rw [← nsmul_eq_mul', mul_smul_comm, map_nsmul] at this
      simpa [Nat.cast_add_one_ne_zero, mul_assoc] using this
theorem coe_padicInt_smul_eq_mul (a : ℤ_[p]) (x : ℂ_[p]) : (a : ℚ_[p]) • x = zC p a * x := Algebra.smul_def _ _
theorem coeffBound_sum_and_derivCoeff_sum {m : ℕ} {φ : Fin m → ℕ → ℂ_[p]} (h : ∀ i, CurvesOverTowers.Bd (φ i) r) (hz : ‖z‖ ≤ r) (r0 : 0 < r) (a : Fin m → ℤ_[p]) : CurvesOverTowers.Bd (∑ i, zC p (a i) • φ i) r ∧ mk (dv (∑ i, zC p (a i) • φ i) z) = ∑ i, (a i : ℚ_[p]) • mk (dv (φ i) z) :=
  Finset.cons_induction ⟨⟨rfl, by simp⟩, by ext; simp [dv, ser]⟩ (fun i s _ k => by
    rw [Finset.sum_cons, Finset.sum_cons, add_comm, ← k.2]
    exact ⟨(l2_lin k.1 (h i) r0.le ((norm_padicInt_to_padicComplex₂ _).trans_le (a i).2)).1, PowerSeries.ext fun n => by simp [dv_eq_raK_mul_succ, taylorCoeff_add_smul (h i) k.1 hz r0, coe_padicInt_smul_eq_mul]; ring⟩) Finset.univ
theorem criticalValueLemma_holds : OnePartnerResidues := by
  intro p _ p2 ζ ζ' I g m k ψ z φ r ψ' z' φ' r' μ ν hζ hζ' ⟨b1, b2, b3, b4⟩ b' H
  obtain ⟨δ, d0, A⟩ := hasSum_criticalValue_along_line b1 b3 b4
  choose δ' d0' A' using fun j => hasSum_criticalValue_along_line (b' j).1 (b' j).2.2.1 (b' j).2.2.2
  have r0 := (norm_pos_iff.2 b4.1).trans_le b3
  have r0' j := (norm_pos_iff.2 (b' j).2.2.2.1).trans_le (b' j).2.2.1
  obtain ⟨ε, ⟨e1, e2⟩, e0⟩ := ((Eventually.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0)) ((eventually_le_nhds (lt_min d0 r0)).and (eventually_all.2 fun j => eventually_le_nhds (lt_min (d0' j) (r0' j))))).and self_mem_nhdsWithin).exists
  replace H := H ε e0
  have fx {ζ σ x} {a : ℤ_[p]} (z : IsCompatibleRootsOfUnity₃ p ζ) (k : HasKummerExponent ζ σ x a) m : σ (ζ m) = ζ m := (algebraMap (Qb p) ℂ_[p]).injective ((padicAbsGalois_smul_coe _ _).symm.trans ((smul_eq_self_of_Ka z k).2 m))
  obtain ⟨_, _, _, -, -, -, -, h0⟩ := H.self_of_nhds
  choose L cl m1 m2 using fun s => (h0 s).elim fun _ ⟨_, a, b, _⟩ => kl_L p2 hζ hζ' (fx hζ a) (fx hζ' b)
  have dg (a : Fin m → ℤ_[p]) : ∃ j, ∀ s n, (0, rs ψ z fun _ : Fin (n + 2) => ∑ i, zC p (a i) • φ i, rs (ψ' j) (z' j) fun _ : Fin (n + 2) => ∑ i, zC p (a i) • φ' j i) ∈ L s := by
    obtain ⟨j, F⟩ := frequently_exists.1 ((show Tendsto (fun i : ℕ => (p : ℤ_[p]) ^ i • a) atTop (𝓝 0) by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (PadicInt.norm_natCast_lt_one_iff.2 (dvd_refl p))).smul_const a).eventually H).frequently
    have B := (coeffBound_sum_and_derivCoeff_sum b2 b3 r0 a).1
    have B' := (coeffBound_sum_and_derivCoeff_sum (b' j).2.1 (b' j).2.2.1 (r0' j) a).1
    obtain ⟨c, M, M0, c1, c2, c3⟩ := A _ B
    obtain ⟨c', M', M0', c1', c2', c3'⟩ := A' j _ B'
    refine ⟨j, fun s n => ?_⟩
    have pu {A B : Type} [PseudoMetricSpace A] [PseudoMetricSpace B] [IsUltrametricDist A] [IsUltrametricDist B] : IsUltrametricDist (A × B) := ⟨fun a b c => (max_le_max (IsUltrametricDist.dist_triangle_max _ b.1 _) (IsUltrametricDist.dist_triangle_max _ b.2 _)).trans_eq (max_max_max_comm ..)⟩
    have := pu (A := ℂ_[p]) (B := ℂ_[p])
    have := pu (A := ℚ_[p]) (B := ℂ_[p] × ℂ_[p])
    let α : ℕ → ℤ_[p] := fun n => if n = 0 then μ s j else if n = 1 then ∑ i, a i * ν s j i else 0
    have := coeff_mem_of_frequently_hasSum_mem (L s) (cl s) (M := 1 + M + M') (by positivity) (n + 2) (fun n => (α n, c n, c' n)) 1 (fun n => le_of_le_of_eq (max_le ((α n).2.trans (one_le_pow₀ (by linarith)))
      (max_le ((c1 n).trans (by gcongr; linarith)) ((c1' n).trans (by gcongr; linarith)))) (one_mul _).symm) ((F.and_eventually (((tendsto_prime_pow_zero (p := p)).norm.eventually_le_const (by simp : _ < (1 : ℝ))).and ((((tendsto_prime_pow_zero (p := p)).norm.mul_const M).eventually_lt_const (by simp : _ < (1 : ℝ))).and
        (((tendsto_prime_pow_zero (p := p)).norm.mul_const M').eventually_lt_const (by simp : _ < (1 : ℝ)))))).mono fun i ⟨⟨y, y', n1, n2, s1, s2, q⟩, l1, l2, l3⟩ => by
      obtain ⟨u, u', k1, k2, e⟩ := q s
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_pow, map_natCast, mul_smul, ← Finset.smul_sum, mul_assoc, ← Finset.mul_sum] at s1 s2 k1 k2 e
      have nr {y z : ℂ_[p]} {r} (a : ‖y - z‖ ≤ r) (b : ‖z‖ ≤ r) : ‖y‖ ≤ r := sub_add_cancel y z ▸ (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
      refine ⟨_, m2 s _ _ u u' (norm_ser_le_inv_of_bound (l2_lin b1 B r0.le l1).1 (nr (n1.trans (e1.trans (min_le_right _ _))) b3)) (norm_ser_le_inv_of_bound (l2_lin (b' j).1 B' (r0' j).le l1).1 (nr (n2.trans ((e2 j).trans (min_le_right _ _))) (b' j).2.2.1)) k1 k2, HasSum.prodMk ?_ (HasSum.prodMk ?_ ?_)⟩
      · convert hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) (s := Finset.range 2) fun n q => ?_
        · simp [e, α, Finset.sum_range_succ]
        · simp [α, show n ≠ 0 ∧ n ≠ 1 by simp at q; omega]
      · simpa [Algebra.smul_def (A := ℂ_[p]), mul_comm] using c3 _ y l1 l2 (n1.trans (e1.trans (min_le_left _ _))) s1
      · simpa [Algebra.smul_def (A := ℂ_[p]), mul_comm] using c3' _ y' l1 l3 (n2.trans ((e2 j).trans (min_le_left _ _))) s2)
    have := (L s).smul_mem ((-1) ^ (n + 1) * ((n + 1) * (n + 2) : ℕ)) this
    simpa [α, Algebra.smul_def (A := ℂ_[p]), -Nat.cast_mul, mul_assoc, c2, c2', ← mul_assoc (_ ^ _) (_ ^ _), ← mul_pow] using this
  let w j i := (mk (dv (φ i) z), mk (dv (φ' j i) (z' j)))
  let x j := ((mk fun i => dv ψ z (i + 1))⁻¹, (mk fun i => dv (ψ' j) (z' j) (i + 1))⁻¹)
  let Λ n : ℂ_[p]⟦X⟧ × ℂ_[p]⟦X⟧ →ₗ[ℚ_[p]] ℚ_[p] × ℂ_[p] × ℂ_[p] := LinearMap.inr _ _ _ ∘ₗ ((coeff n).prodMap (coeff n)).restrictScalars ℚ_[p]
  have ev j n (a : Fin (n + 2) → Fin m → ℤ_[p]) : (0, rs ψ z fun t => ∑ i, zC p (a t i) • φ i, rs (ψ' j) (z' j) fun t => ∑ i, zC p (a t i) • φ' j i) = Λ n (x j ^ (n + 1) * ∏ t, ∑ i, (a t i : ℚ_[p]) • w j i) := by
    simp [rs, (coeffBound_sum_and_derivCoeff_sum b2 b3 r0 _).2, (coeffBound_sum_and_derivCoeff_sum (b' j).2.1 (b' j).2.2.1 (r0' j) _).2, Λ, w, x, Prod.fst_prod, Prod.snd_prod, Prod.fst_sum, Prod.snd_sum, mul_comm]
  by_contra! ne
  choose s n a ne using ne
  choose f f1 f2 using fun j => Submodule.exists_dual_map_eq_bot_of_notMem (mt (m1 (s j) _ _).1 (ne j)) inferInstance
  choose P hP using fun j => (polarization_apply_prod_eq_zero (w j) (f j ∘ₗ Λ (n j)) (n j + 2) (x j ^ (n j + 1))).1
  obtain ⟨j, -, e⟩ := Finset.prod_eq_zero_iff.1 (MvPolynomial.funext_set (p := ∏ j, P j) (q := 0) (fun _ => Set.range ((↑) : ℤ_[p] → ℚ_[p])) (fun _ => Set.infinite_range_of_injective (α := ℤ_[p]) Subtype.val_injective) fun e m => by
    choose b hb using fun i => m i trivial
    obtain ⟨j, q⟩ := dg b
    rw [map_prod, map_zero]
    refine Finset.prod_eq_zero (Finset.mem_univ j) ((hP j e).trans ((f2 j).le ⟨_, q (s j) (n j), ?_⟩))
    rw [ev j (n j) fun _ => b, Fin.prod_const]; simp only [hb]; rfl)
  exact f1 j (ev j _ _ ▸ (polarization_apply_prod_eq_zero (w j) (f j ∘ₗ Λ (n j)) _ _).2 (fun d => by rw [← hP, e, map_zero]) _)
end ProPGrothendieck.CurvesOverTowers
