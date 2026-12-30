import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.Graphs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.MainTheorems.AllIsomorphisms

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal NormedSpace Topology
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {A : CurveWithCusps X} {e : X.Au → ℤ_[p]} {d : SheetWithZero 2 X} {m μ : ℕ} {E : Fin m → X.Au → ℤ_[p]} {Φ : Fin m → ℕ → ℂ_[p]} {Q : Subgroup X.Au}
theorem zero_family_single {k} {d : Fin k → SheetWithZero 2 X} {μ} (h : HasZerosOfExactOrders A e d μ) (i) : HasZerosOfExactOrders A e ![d i] ![μ i] := fun j => by
  obtain rfl := Subsingleton.elim j 0
  exact ⟨(h i).1, fun _ _ _ _ _ _ => Subsingleton.elim _ _⟩
variable (hp : p ≠ 2)
include hp
theorem Vo_iff_forall_dv_eq_zero {ψ} (L : IsFormSeriesOnSheet A e d ψ) : FormVanishesToOrder A e d μ ↔ ∀ j < μ, dv ψ d.z j = 0 := ⟨fun h => h ψ L, fun h _ l => (localForm_unique hp L l).2 ▸ h⟩
theorem dv_eq_zero_and_ne_zero_of_Zm (h : HasZerosOfExactOrders A e ![d] ![μ]) : (∀ j < μ, dv d.φ d.z j = 0) ∧ dv d.φ d.z μ ≠ 0 :=
  have ⟨_, L, _, a, b⟩ := (h 0).1
  ⟨a _ L, fun q => b ((Vo_iff_forall_dv_eq_zero hp L).2 fun j l => (Nat.lt_succ_iff_lt_or_eq.1 l).elim (a _ L j) fun e => e ▸ q)⟩
theorem eventually_smul_zero_eq_of_smul_coeff_eq (h : HasZerosOfExactOrders A e ![d] ![μ]) : ∀ᶠ σ in 𝓝 (1 : padicAbsGaloisGroup p), (∀ k, σ • d.φ k = d.φ k) → σ • d.z = d.z := by
  obtain ⟨a, c⟩ := dv_eq_zero_and_ne_zero_of_Zm hp h
  obtain ⟨⟨-, -, -, -, -, -, n, z0⟩, ⟨B, -⟩, m0, -⟩ : IsPointOnSheet A d ∧ IsFormSeriesOnSheet A e d d.φ ∧ μ ≠ 0 ∧ _ := (h 0).1
  have zp := norm_pos_iff.2 z0
  filter_upwards [(((continuous_padicAbsGalois_orbit d.z).sub continuous_const).norm.tendsto' 1 0 (norm_eq_zero.2 (sub_eq_zero.2 (instMulSemiringActionAbsGaloisPadicComplex.one_smul d.z)))).eventually_lt_const (lt_min zp (mul_pos (norm_pos_iff.2 c) (pow_pos zp (μ + 2))))] with σ l f
  have n' : ‖σ • d.z‖ = ‖d.z‖ := norm_padicAbsGalois_smul σ _
  have q := l2_act σ (coeffBound_theta_of_nonneg B (norm_nonneg _)) n
  rw [funext fun k => show σ • th d.φ k = th d.φ k by rw [th, padicComplex_galois_smul_mul₂, f, padicAbsGalois_smul_def, map_natCast], series_theta_eq_mul_derivCoeff B n, a 0 m0.bot_lt, mul_zero, padicAbsGalois_smul_def, map_zero, series_theta_eq_mul_derivCoeff B (n'.trans_le n)] at q
  replace q := (mul_eq_zero.1 q.symm).resolve_left (norm_pos_iff.1 (n' ▸ zp))
  obtain ⟨t, ht⟩ : ∃ t, σ • d.z = d.z + t := ⟨_, (add_sub_cancel _ _).symm⟩
  replace l : ‖σ • d.z - d.z‖ < _ := l
  rw [ht] at q l ⊢
  rw [add_sub_cancel_left, lt_min_iff] at l
  by_contra t0
  have tp : 0 < ‖t‖ := norm_pos_iff.2 fun x => t0 (by rw [x, add_zero])
  have s := (hasSum_nat_add_iff' (μ + 1)).2 (hasSum_derivCoeff_mul_pow B (zp.trans_le n) n (l.1.le.trans n))
  rw [q, Finset.sum_range_succ, Finset.sum_eq_zero fun j k => by rw [a j (Finset.mem_range.1 k), zero_mul], zero_add, zero_sub] at s
  have := s.tsum_eq ▸ IsUltrametricDist.norm_tsum_le_of_forall_le (f := fun j => dv d.φ d.z (j + (μ + 1)) * t ^ (j + (μ + 1))) (C := ‖t‖ * ‖t‖ ^ μ / ‖d.z‖ ^ (μ + 2)) fun j => by
    have b := mul_le_one₀ ((hasSum_taylorCoeff_mul_pow B n n).2 (j + (μ + 1) + 1)) (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one ℂ_[p] (j + (μ + 1) + 1))
    rw [← norm_mul, mul_right_comm, Nat.cast_add_one, ← dv_eq_raK_mul_succ, norm_mul, norm_pow] at b
    rw [le_div_iff₀ (by positivity), norm_mul, norm_pow]
    calc _ = ‖dv d.φ d.z (j + (μ + 1))‖ * (‖t‖ ^ j * ‖d.z‖ ^ (μ + 2)) * (‖t‖ * ‖t‖ ^ μ) := by ring
      _ ≤ ‖dv d.φ d.z (j + (μ + 1))‖ * (‖d.z‖ ^ j * ‖d.z‖ ^ (μ + 2)) * (‖t‖ * ‖t‖ ^ μ) := by gcongr; exact l.1.le
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (by rwa [← pow_add])
  rw [norm_neg, norm_mul, norm_pow, le_div_iff₀ (by positivity), mul_right_comm] at this
  exact l.2.not_ge (le_of_mul_le_mul_right this (by positivity))
omit hp in
theorem eventually_exists_geometric_mul_stabilizer (nr : HyperbolicCurves.HoldsNearIdentity₃ X fun s => X.res s ∈ Q.map X.res → s ∈ Q) (nm : ∀ g ∈ Q, X.res g = 1 → g ∈ A.J) {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) {P : X.Au → Prop} (h : HyperbolicCurves.HoldsNearIdentity₃ X P) :
    ∀ᶠ σ in 𝓝 (1 : padicAbsGaloisGroup p), ∀ s ∈ Q, X.res s = σ → ∃ j ∈ A.J, ∃ t, P t ∧ t • V = V ∧ s = j * t := by
  obtain ⟨S, f, b⟩ := (eventually_nearIdentityFilter_of_near nr).and (eventually_nearIdentityFilter_of_near h)
  obtain ⟨W, hW⟩ := exists_openSubgroup_res_lift_stabilizer v f
  filter_upwards [W.mem_nhds_one] with σ w s m e
  obtain ⟨t, ht, tV, tr⟩ := hW _ w
  exact ⟨_, nm _ (mul_mem m (inv_mem ((b t ht).1 ⟨s, m, e.trans tr.symm⟩))) (by simp [e, tr]), t, (b t ht).2, tV, (inv_mul_cancel_right s t).symm⟩
theorem eventually_isInertiaFixingClasses (vn : ValuesAndVerticesAtZero) (nr : HyperbolicCurves.HoldsNearIdentity₃ X fun s => X.res s ∈ Q.map X.res → s ∈ Q) (nm : ∀ g ∈ Q, X.res g = 1 → g ∈ A.J) (h : HasZerosOfExactOrders A e ![d] ![μ]) (g : ∀ i, IsFormSeriesOnSheet A (E i) d (Φ i)) :
    ∀ᶠ σ in 𝓝 (1 : padicAbsGaloisGroup p), ∀ s ∈ Q, X.res s = σ → IsInertiaFixingClasses A e (l := 2) 0 s → (∀ i, cj ℤ_[p] s (E i) = E i) → fixesDataAtZero X.ζ d.φ Φ d.z σ ∧ ∃ w ∈ A.J, d.FixesPlaceAndRoots (w⁻¹ * s) := by
  obtain ⟨η, zη⟩ := (kummerExponentsExist_holds p hp 2).1
  have L : IsFormSeriesOnSheet A e d d.φ := (h 0).1.2.1
  filter_upwards [eventually_exists_geometric_mul_stabilizer nr nm L.2.1.2.2.2.1.2.1.1.1 ((eventually_nearIdentityFilter_of_near (vn p X hp A η e d μ zη h).1.1).and (eventually_nearIdentityFilter_apply_eq (d.τ 1))), eventually_smul_zero_eq_of_smul_coeff_eq hp h] with σ a iso s m q iw fE
  obtain ⟨j, k, t, ⟨b, ft⟩, tV, rfl⟩ := a s m q
  have it := Iw_mul_left L.2.2.1 (l2_h0 (pure_le_nhds 0)) (inv_mem k) iw
  rw [inv_mul_cancel_left] at it
  rw [map_mul, res_eq_one_of_mem_J k, one_mul] at q
  subst q
  have z := iso (b it).1
  obtain ⟨x, u, hu, -, -, -, bs, -⟩ := (b it).2 z
  refine ⟨⟨it.2.1, it.2.2.1, (b it).1, fun i => ?_, z⟩, j * u, mul_mem k hu, by rwa [show (j * u)⁻¹ * (j * t) = u⁻¹ * t by group]⟩
  have N := l2_nat hp (g i) it.1
  rw [ft, tV, chi_eq_one_iff_fixes_zeta.2 fun m => by rw [← c_res_eq_apply_c, it.2.2.1], show cj ℤ_[p] t (E i) = E i by rw [← inv_mul_cancel_left j t, cj_mul₂, fE, cj_eq_self_of_mem_J (g i).2.2.1 (inv_mem k)], Units.val_one, one_smul] at N
  exact congrFun (localForm_unique hp N (g i)).2
theorem isolatedZero_of_Zm_of_Iw (vn : ValuesAndVerticesAtZero) {η : ℕ → Qb p} (zη : IsCompatibleRootsOfUnity₃ 2 η) (h : HasZerosOfExactOrders A e ![d] ![μ]) {g : X.Au} (iw : ∀ n, IsInertiaFixingClasses A e (l := 2) 0 (g ^ n)) {x y} (v : HasValuesAtZero A η e 0 d g x 0) (n : ℕ) (w : HasValuesAtZero A η e 0 d (g ^ (n + 1)) y 0) : y = (n + 1) * x := by
  have V := (vn p X hp A η e d μ zη h).1.2
  refine (V _ _ _ _ (iw _) (iw _) w ?_).2 rfl
  clear w
  induction n with
  | zero => simpa using v
  | succ n ih =>
    have := (V _ _ _ _ (iw (n + 1)) (by simpa using iw 1) ih v).1
    rw [pow_succ]; convert this using 1; push_cast; ring
omit hp in
theorem exists_bounded_series_galois_fixed_value : ∃ (ψ : ℕ → ℂ_[p]) (z : ℂ_[p]), CurvesOverTowers.Bd ψ (p : ℝ)⁻¹ ∧ ‖z‖ ≤ (p : ℝ)⁻¹ ∧ IsSimpleZeroOfDlogForm 0 ψ z ∧ ∀ σ : padicAbsGaloisGroup p, σ • ser ψ z = ser ψ z := by
  have s (a : ℕ → ℂ_[p]) (h : ∀ k, a (k + 3) = 0) : ser a p = a 0 + a 1 * p + a 2 * p ^ 2 := by
    rw [ser, tsum_eq_sum (s := Finset.range 3) fun k m => by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 (mt Finset.mem_range.2 m)); rw [h, zero_mul]]; simp [Finset.sum_range_succ]
  refine ⟨fun k => ((if k = 1 then -2 * p else if k = 2 then 1 else 0 : ℤ) : ℂ_[p]), p, ⟨by simp, fun k => by rw [mul_inv_cancel₀ (NeZero.ne _), one_pow, mul_one]; exact IsUltrametricDist.norm_intCast_le_one _ _⟩, padicComplex_norm_prime₄.le, ⟨NeZero.ne _, ?_, ?_⟩, fun σ => ?_⟩
  · rw [s _ fun k => by simp [th]]; simp [th]; ring
  · rw [s _ fun k => by simp [th], show _ + _ = (2 * p ^ 2 : ℂ_[p]) by simp [th]; ring]; simp [NeZero.ne p]
  · rw [s _ fun k => by simp, padicAbsGalois_smul_def]; simp only [map_add, map_mul, map_pow, map_intCast, map_natCast]
theorem nearIdentity_side (lm : SimpleZerosLiftsValues) (h : HasZerosOfExactOrders A e ![d] ![μ]) (g : ∀ i, IsFormSeriesOnSheet A (E i) d (Φ i)) (fx : μ ≠ 1 → ∀ i, FormVanishesToOrder A (E i) d μ) : ∃ (ψ : _) (z : _) (Ψ : Fin m → _) (r : ℝ) (α : padicAbsGaloisGroup p → ℤ_[p]) (β : padicAbsGaloisGroup p → Fin m → ℤ_[p]),
    (CurvesOverTowers.Bd ψ r ∧ (∀ i, CurvesOverTowers.Bd (Ψ i) r) ∧ ‖z‖ ≤ r ∧ IsSimpleZeroOfDlogForm 0 ψ z) ∧ (∀ n (a : Fin (n + 2) → Fin m → ℤ_[p]), (rs ψ z fun t => ∑ i, zC p (a t i) • Ψ i) = if μ = 1 then rs d.φ d.z fun t => ∑ i, zC p (a t i) • Φ i else 0) ∧
    ∀ δ > 0, ∀ᶠ a : Fin m → ℤ_[p] in 𝓝 0, ∃ y y₁, ‖y - z‖ ≤ δ ∧ IsSimpleZeroOfDlogForm 0 (ψ + ∑ i, zC p (a i) • Ψ i) y ∧ (μ ≠ 1 → y₁ = d.z) ∧ HasZerosOfExactOrders A (e + ∑ i, a i • E i) ![sheetWithSeriesAndZero d (d.φ + ∑ i, zC p (a i) • Φ i) y₁] ![μ] ∧
      ∀ s, fixesDataAtZero X.ζ d.φ Φ d.z (X.res s) → ∃ u, HasKummerExponent X.ζ (X.res s) (exp (ser (ψ + ∑ i, zC p (a i) • Ψ i) y)) u ∧ ∀ w ∈ A.J, d.FixesPlaceAndRoots (w⁻¹ * s) → ∀ η, IsCompatibleRootsOfUnity₃ 2 η →
        HasValuesAtZero A η (e + ∑ i, a i • E i) 0 (sheetWithSeriesAndZero d (d.φ + ∑ i, zC p (a i) • Φ i) y₁) s ((e + ∑ i, a i • E i) w - (u + α (X.res s) + ∑ i, a i * β (X.res s) i)) 0 := by
  by_cases o : μ = 1
  · subst o
    have z := ((lm p X hp A).1 e d).1 h
    obtain ⟨L, n, sz⟩ := Lz_and_norm_le_and_Sz_of_Zo hp z
    exact ⟨d.φ, d.z, Φ, _, 0, 0, ⟨L.1, fun i => (g i).1, n, sz⟩, fun _ _ => rfl, fun δ d0 => (Vl_perturbed_sheet hp z g d0).mono fun a ⟨y, a1, a2, a3, a4⟩ => ⟨y, y, a1, a2, fun x => (x rfl).elim, ((lm p X hp A).1 _ _).2 a3, by simpa using a4⟩⟩
  obtain ⟨ψ, z, B, n, sz, f⟩ := exists_bounded_series_galois_fixed_value (p := p)
  obtain ⟨a0, c⟩ := dv_eq_zero_and_ne_zero_of_Zm hp h
  obtain ⟨pn, L, m0, -⟩ : IsPointOnSheet A d ∧ IsFormSeriesOnSheet A e d d.φ ∧ μ ≠ 0 ∧ _ := (h 0).1
  have ⟨_, _, c0, cl0, _, _, nz, z0⟩ := pn
  have r0 := (norm_pos_iff.2 z0).trans_le nz
  have ex {σ : padicAbsGaloisGroup p} (G : ∀ n, σ (X.ζ n) = X.ζ n) {v : ℂ_[p]} (n : ‖v‖ ≤ (p : ℝ)⁻¹) (q : σ • v = v) : ∃ u : ℤ_[p], HasKummerExponent X.ζ σ (exp v) u :=
    k1_ex hp X.ep G (exp_unit ex_holds₂ hp norm_one.le n).ne_zero ((act_exp ex_holds₂ hp norm_one.le norm_padicAbsGalois_smul σ n).trans (congrArg exp q))
  have fs {σ : padicAbsGaloisGroup p} {φ} (B : CurvesOverTowers.Bd φ ‖d.ρ‖) (a : ∀ k, σ • φ k = φ k) (b : σ • d.z = d.z) : σ • ser φ d.z = ser φ d.z := (l2_act σ B nz).trans (by rw [b, funext a])
  choose! u0 h0 using fun σ (G : fixesDataAtZero X.ζ d.φ Φ d.z σ) => ex G.2.1 (norm_ser_le_inv_of_bound B n) (f σ)
  choose! u1 h1 using fun σ (G : fixesDataAtZero X.ζ d.φ Φ d.z σ) => ex G.2.1 (norm_ser_le_inv_of_bound L.1 nz) (fs L.1 G.2.2.1 G.2.2.2.2)
  choose! β h2 using fun σ (G : fixesDataAtZero X.ζ d.φ Φ d.z σ) i => ex G.2.1 (norm_ser_le_inv_of_bound (g i).1 nz) (fs (g i).1 (G.2.2.2.1 i) G.2.2.2.2)
  have dl (a : Fin m → ℤ_[p]) j : dv (d.φ + ∑ i, zC p (a i) • Φ i) d.z j = dv d.φ d.z j + ∑ i, zC p (a i) * dv (Φ i) d.z j := by
    have S := coeffBound_sum_and_derivCoeff_sum (fun i => (g i).1) nz r0 a
    rw [← one_smul ℂ_[p] (Finset.sum _ _), dv_eq_raK_mul_succ, taylorCoeff_add_smul S.1 L.1 nz r0, one_mul, add_mul, ← dv_eq_raK_mul_succ, ← dv_eq_raK_mul_succ]
    simpa [coe_padicInt_smul_eq_mul] using congrArg (PowerSeries.coeff j) S.2
  refine ⟨ψ, z, 0, _, u1 - u0, β, ⟨B, fun _ => ⟨rfl, by simp⟩, n, sz⟩, fun n a => by simp [o, rs, show PowerSeries.mk (dv (0 : ℕ → ℂ_[p]) z) = 0 by ext; simp [dv, ser]], fun δ d0 => ?_⟩
  have T : Tendsto (fun a : Fin m → ℤ_[p] => dv d.φ d.z μ + ∑ i, zC p (a i) * dv (Φ i) d.z μ) (𝓝 0) (𝓝 (dv d.φ d.z μ)) := by
    simpa using (tendsto_finsetSum Finset.univ fun i _ => (tendsto_zC_zero.comp ((continuous_apply i).tendsto' (0 : Fin m → ℤ_[p]) _ rfl)).mul_const (dv (Φ i) d.z μ)).const_add (dv d.φ d.z μ)
  filter_upwards [T.eventually_ne c] with a ne
  have La := Lz_add_sum_smul hp L g a
  refine ⟨z, d.z, by simpa using d0.le, by simpa using sz, fun _ => rfl, fun i => ?_, fun s G => ⟨u0 _, by simpa using h0 _ G, fun w hw bs η zη => ?_⟩⟩
  · obtain rfl := Subsingleton.elim i 0
    exact ⟨⟨pn, La, m0, (Vo_iff_forall_dv_eq_zero hp (d := d) La).2 fun j l => by simp [dl, a0 j l, fun i => fx o i _ (g i) j l], fun q => ne (dl a μ ▸ q _ La μ μ.lt_succ_self)⟩, fun _ _ _ _ _ _ => Subsingleton.elim _ _⟩
  · obtain ⟨a1, k1⟩ := k1_ex hp X.ep G.2.1 z0 G.2.2.2.2
    obtain ⟨a2, k2⟩ := k1_ex hp zη (fun n => inertia_fixes_root_of_unity_of_not_dvd G.1 (prime_not_dvd_prime_pow_of_ne hp.symm n) (zη n).1.pow_eq_one) z0 G.2.2.2.2
    refine ⟨w, hw, a1, u1 (X.res s) + ∑ i, a i * β (X.res s) i, a2, bs, k1, ?_, k2, by show _ = _ - d.c * a1 - _; rw [c0]; simp, by show _ = _ - d.cl * a2; rw [cl0]; simp⟩
    obtain ⟨F, κ, -, -, K⟩ := kl_g hp X.ep G.2.1
    obtain ⟨m1, e1⟩ := (K _ _ (norm_ser_le_inv_of_bound L.1 nz)).1 (h1 _ G)
    choose m2 e2 using fun i => (K _ _ (norm_ser_le_inv_of_bound (g i).1 nz)).1 (h2 _ G i)
    have : ser (d.φ + ∑ i, zC p (a i) • Φ i) d.z = ((⟨_, m1⟩ + ∑ i, (a i : ℚ_[p]) • ⟨_, m2 i⟩ : F) : ℂ_[p]) := HasSum.tsum_eq (by
      simpa [add_mul, Finset.sum_mul, mul_assoc, Finset.sum_apply, coe_padicInt_smul_eq_mul, ser] using (summable_coeff_mul_pow_of_bound L.1 nz).hasSum.add (hasSum_sum fun i (_ : i ∈ Finset.univ) => (summable_coeff_mul_pow_of_bound (g i).1 nz).hasSum.mul_left (zC p (a i))))
    exact (K _ _ (norm_ser_le_inv_of_bound La.1 nz)).2 ⟨Set.mem_of_eq_of_mem this (Subtype.prop _), (congrArg κ (Subtype.ext this)).trans (by simp only [map_add, map_sum, map_smul, e1, e2]; simp)⟩
end ProPGrothendieck.CurvesOverTowers
