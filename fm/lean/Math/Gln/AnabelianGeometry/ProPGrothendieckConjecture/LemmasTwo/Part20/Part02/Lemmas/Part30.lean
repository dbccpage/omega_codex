import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Reduction.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.PairsFixingZeros.PerturbedSheet
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.CharacterAndRepresentation

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
open Filter Topology ProPGrothendieck.CurvesOverTowers ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal NormedSpace PadicInt
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {A : CurveWithCusps X}
theorem exists_pow_dvd_imp_of_eventually_nhds_zero {m : ℕ} {P : (Fin m → ℤ_[p]) → Prop} (h : ∀ᶠ c in 𝓝 0, P c) : ∃ n : ℕ, ∀ c, (∀ t, (p : ℤ_[p]) ^ n ∣ c t) → P c := by
  obtain ⟨ε, o, k⟩ := Metric.eventually_nhds_iff.1 h
  obtain ⟨n, l⟩ := exists_pow_neg_lt p o
  refine ⟨n, fun c d => k ?_⟩
  rw [dist_zero_right]
  exact (pi_norm_lt_iff o).2 fun t => ((norm_le_pow_iff_mem_span_pow (c t) n).2 (Ideal.mem_span_singleton.2 (d t))).trans_lt l
theorem nm_inv_mul {g u : X.Au} (h : A.NormalisesGroupAndCusps g) (j : u ∈ A.J) : A.NormalisesGroupAndCusps (u⁻¹ * g) :=
  ⟨fun s => by
    rw [show u⁻¹ * g * s * (u⁻¹ * g)⁻¹ = u⁻¹ * (g * s * g⁻¹) * u by group, mul_mem_cancel_right j, mul_mem_cancel_left (inv_mem j), h.1],
   fun V => by rw [mul_smul, (normalizes_of_mem_group (inv_mem j)).2, h.2]⟩
theorem res_smul_coeff_eq (hp : p ≠ 2) {g u : X.Au} {d : SheetWithZero 2 X} {b ψ} (G : AutomorphismAuxCondition A g) (j : u ∈ A.J) (bs : d.FixesPlaceAndRoots (u⁻¹ * g)) (L : IsFormSeriesOnSheet A b d ψ) (k : ℕ) : X.res g • ψ k = ψ k := by
  have hb : A.IsPadicClass p b := L.2.2.1
  have rt : X.res (u⁻¹ * g) = X.res g := by rw [map_mul, map_inv, res_eq_one_of_mem_J j, inv_one, one_mul]
  have χ1 : X.χ (u⁻¹ * g) = 1 := chi_eq_one_iff_fixes_zeta.2 fun m => by rw [← c_res_eq_apply_c, rt, G.2.2.1]
  have c1 : cj ℤ_[p] (u⁻¹ * g) b = b := (k1_C b).mul_mem (inv_mem (curveGroup_le_of_class hb j)) (show g ∈ k1_C b from G.2.2.2 b hb)
  have N := (l2_holds p X hp A _ _ _ _ _ _ _ L).2.2.2.1 _ (nm_inv_mul G.1 j)
  rw [bs.2 1, bs.1, χ1, c1, Units.val_one, one_smul, rt] at N
  exact (congrFun (localForm_unique hp L N).2 k).symm
theorem pow_dvd_sub_exponent_of_norm_sub_le (hp : p ≠ 2) {ζ : ℕ → Qb p} (z : IsCompatibleRootsOfUnity₃ p ζ) {σ : padicAbsGaloisGroup p} {T T₀ : ℂ_[p]} {a b : ℤ_[p]} {k : ℕ} (h₀ : ‖T₀‖ ≤ (p : ℝ)⁻¹) (n : ‖T - T₀‖ ≤ ((p : ℝ) ^ (k + 1))⁻¹)
    (x : HasKummerExponent ζ σ (exp T) a) (y : HasKummerExponent ζ σ (exp T₀) b) : (p : ℤ_[p]) ^ k ∣ a - b := by
  have p1 := k1_p1 (p := p)
  have P0 : (0 : ℝ) < (p : ℝ) ^ (k + 1) := by positivity
  have s : ‖T - T₀‖ ≤ (p : ℝ)⁻¹ := n.trans (inv_anti₀ (by positivity) (le_self_pow₀ p1.le (Nat.succ_ne_zero k)))
  have q := k1_q hp z x y
  have e : exp T / exp T₀ = exp (T - T₀) := by
    rw [div_eq_iff y.1, ← ((ex_holds₂ p ℂ_[p] hp norm_one.le).1 _ _ s h₀).2.2 (.all _ _), sub_add_cancel]
  rw [e] at q
  refine (((kummerExponentsExist_holds p hp p).2 ζ z σ _).2 _ 0 q).2.2.1 rfl k ?_
  rw [exp_norm ex_holds₂ hp norm_one.le s]
  have := mul_le_mul_of_nonneg_right n P0.le
  rwa [inv_mul_cancel₀ P0.ne'] at this
theorem valuesVaryContinuously_holds : ValuesVaryContinuously := by
  intro p _ X hp A η e r d I _ g x k zη zf H
  rcases isEmpty_or_nonempty (Fin r) with em | ⟨⟨i₀⟩⟩
  · exact ⟨0, fun e' _ _ => ⟨fun i => isEmptyElim i, fun i => isEmptyElim i, fun i => isEmptyElim i⟩⟩
  have he : A.IsPadicClass p e := (Lz_and_norm_le_and_Sz_of_Zo hp (zf i₀).1).1.2.2.1
  obtain ⟨⟨m, E, -, sp⟩, -⟩ := smallTowerSecondLemma_holds p X hp A
  have hE : ∀ t, A.IsPadicClass p (E t) := fun t => (sp _).2 (Submodule.subset_span ⟨t, rfl⟩)
  choose Φ hΦ using fun i t => exists_Lz_of_Zo (zf i).1 (hE t)
  have p1 := k1_p1 (p := p)
  have p0 : (0 : ℝ) < p := one_pos.trans p1
  have ct : ∀ i, ∃ δ > 0, ∀ y, ‖y - (d i).z‖ ≤ δ → ‖ser (d i).φ y - ser (d i).φ (d i).z‖ ≤ ((p : ℝ) ^ (k + 1))⁻¹ := fun i => by
    obtain ⟨L, n, -⟩ := Lz_and_norm_le_and_Sz_of_Zo hp (zf i).1
    have r0 : 0 < ‖(d i).ρ‖ := norm_pos_iff.2 L.2.1.2.2.2.1.1
    have c : ContinuousAt (ser (d i).φ) (d i).z := (analyticAt_hnS (R := p * ‖(d i).ρ‖) L.1 (n.trans_lt (lt_mul_of_one_lt_left r0 p1))).continuousAt
    obtain ⟨δ, δ0, hδ⟩ := Metric.continuousAt_iff.1 c ((p : ℝ) ^ (k + 1))⁻¹ (by positivity)
    refine ⟨δ / 2, half_pos δ0, fun y hy => ?_⟩
    have := hδ (x := y) (by rw [dist_eq_norm]; linarith)
    rw [dist_eq_norm] at this
    exact this.le
  choose δ δ0 hδ using ct
  obtain ⟨n, hn⟩ := exists_pow_dvd_imp_of_eventually_nhds_zero (eventually_all.2 fun i => Vl_perturbed_sheet hp (zf i).1 (hΦ i) (δ0 i))
  refine ⟨max n k, fun e' he' dv => ?_⟩
  obtain ⟨b, hb, eb⟩ := exists_eq_pow_smul_mem_classModule ((baM A).sub_mem he' he : e' - e ∈ baM A) (m := max n k) dv
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((sp b).1 hb)
  obtain ⟨a, ha⟩ : ∃ a : Fin m → ℤ_[p], a = fun t => (p : ℤ_[p]) ^ max n k * c t := ⟨_, rfl⟩
  have an : ∀ t, (p : ℤ_[p]) ^ n ∣ a t := fun t => ha ▸ (pow_dvd_pow _ (le_max_left _ _)).mul_right _
  have ak : ∀ t, (p : ℤ_[p]) ^ k ∣ a t := fun t => ha ▸ (pow_dvd_pow _ (le_max_right _ _)).mul_right _
  obtain rfl : e' = e + ∑ t, a t • E t := by
    rw [← sub_eq_iff_eq_add', eb, ← hc, Finset.smul_sum, ha]
    exact Finset.sum_congr rfl fun t _ => smul_smul _ _ _
  choose y y1 y2 y3 y4 using hn a an
  refine ⟨fun i => sheetWithSeriesAndZero (d i) ((d i).φ + ∑ t, zC p (a t) • Φ i t) (y i), fun i => ⟨y3 i, (zf i).2⟩, fun i s => ?_⟩
  obtain ⟨u, hu, α, α', α'', bs, kα, kα', -, hx, -⟩ := (H s).2 i
  obtain ⟨L, nz, -⟩ := Lz_and_norm_le_and_Sz_of_Zo hp (zf i).1
  have G : fixesDataAtZero X.ζ (d i).φ (Φ i) (d i).z (X.res (g s)) :=
    ⟨(H s).1.2.1, (H s).1.2.2.1, res_smul_coeff_eq hp (H s).1 hu bs L, fun t => res_smul_coeff_eq hp (H s).1 hu bs (hΦ i t), (smul_eq_self_of_Ka X.ep kα).1⟩
  obtain ⟨v, kv, vl⟩ := y4 i (g s) G
  refine ⟨_, vl u hu bs η zη, ?_⟩
  rw [hx, (zf i).1.2.1, zero_mul, sub_zero, show (e + ∑ t, a t • E t) u - v - (e u - α') = (∑ t, a t • E t) u - (v - α') by simp only [Pi.add_apply]; ring]
  have ny : ‖y i‖ ≤ ‖(d i).ρ‖ := (Lz_and_norm_le_and_Sz_of_Zo hp (y3 i)).2.1
  have r0 : 0 < ‖(d i).ρ‖ := norm_pos_iff.2 L.2.1.2.2.2.1.1
  refine dvd_sub ?_ (pow_dvd_sub_exponent_of_norm_sub_le hp X.ep (norm_ser_le_inv L.1 nz) ?_ kv kα')
  · rw [Finset.sum_apply]
    exact Finset.dvd_sum fun t _ => (ak t).mul_right _
  have S : ser ((d i).φ + ∑ t, zC p (a t) • Φ i t) (y i) = ser (d i).φ (y i) + ∑ t, zC p (a t) * ser (Φ i t) (y i) :=
    hnS_add_sum_smul (R := p * ‖(d i).ρ‖) L.1 (fun t => (hΦ i t).1) (ny.trans_lt (lt_mul_of_one_lt_left r0 p1)) fun t => zC p (a t)
  rw [S, add_sub_right_comm]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hδ i _ (y1 i)) (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun t _ => ?_))
  rw [_root_.norm_mul, k1_nz, pow_succ, _root_.mul_inv]
  refine mul_le_mul ?_ (norm_ser_le_inv (hΦ i t).1 ny) (norm_nonneg _) (by positivity)
  have := (norm_le_pow_iff_mem_span_pow (a t) k).2 (Ideal.mem_span_singleton.2 (ak t))
  rwa [zpow_neg, zpow_natCast] at this
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
