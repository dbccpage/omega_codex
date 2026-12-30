import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.FormalGeometry.GhostComponents.BoxEstimates
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.Jets.TaylorCoefficientHeight

open Filter Topology Matrix Fintype NumberField
noncomputable section
namespace TranscendenceDegreeOne.E
open PeriodBoundConeSystems Classical MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
open MumfordTateTateForms (slotwiseTensorAction)
open MvPowerSeries (coeff)
variable {p n m k r : ℕ} [Fact p.Prime] {x y : Fin n → ℂ_[p]}
def integralSeriesEval₂ (hx : ∀ i, ‖x i‖ < 1) : IntS p n →+* ℂ_[p] := (discSeriesEval hx).comp (Subring.inclusion integralSeries_le_polyGrowthRing)
theorem norm_integralSeriesEval_le_one (hx : ∀ i, ‖x i‖ < 1) (F : IntS p n) : ‖integralSeriesEval₂ hx F‖ ≤ 1 := norm_seriesSum_le_of_coeff_bound (ρ := 1) one_pos.le (fun i => (hx i).le) fun d => by simpa using F.2 d
abbrev fr' (y : Fin n → ℂ_[p]) (r : ℕ) (x : Fin n → ℂ_[p]) (i : Fin n) := (y i + x i) ^ p ^ r - y i
def SL (p n : ℕ) [Fact p.Prime] (A : ℕ) : AddSubgroup (PS n ℂ_[p]) where
  carrier := {F | ∀ β : Fin n →₀ ℕ, ‖coeff β F‖ ≤ (β.degree + 2) ^ A}
  zero_mem' _ := by simp; positivity
  add_mem' a b β := by rw [map_add]; exact gg_add (a β) (b β)
  neg_mem' a β := by rw [map_neg, norm_neg]; exact a β
theorem SL_zero {F} (h : F ∈ IntS p n) : F ∈ SL p n 0 := fun β => by simpa using h β
theorem SL_fil : MumfordTateTateForms.AW.Fil (SL p n) := ⟨fun _ _ l _ h β => (h β).trans (pow_le_pow_right₀ (by linarith [β.degree.cast_nonneg (α := ℝ)]) l), SL_zero (one_mem _),
  fun i j F a G b β => by
    rw [MvPowerSeries.coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun y m => ?_
    have e : y.1.degree + y.2.degree = β.degree := by rw [← map_add]; congr 1; simpa using m
    rw [norm_mul, pow_add]
    exact mul_le_mul ((a _).trans (by gcongr; omega)) ((b _).trans (by gcongr; omega)) (norm_nonneg _) (by positivity)⟩
theorem tensorPower_mem_growthFiltration {A} {J : Matrix (Fin m) (Fin m) (PS n ℂ_[p])} (a : ∀ i j, J i j ∈ SL p n A) {v : (Fin k → Fin m) → PS n ℂ_[p]} (b : ∀ t, v t ∈ IntS p n) (t) :
    slotwiseTensorAction (fun _ => J) v t ∈ SL p n (A * k) := sum_mem fun s _ => SL_fil.2.2 _ 0 _ (by
  have : ∀ u : Finset (Fin k), ∏ i ∈ u, J (t i) (s i) ∈ SL p n (A * u.card) := fun u => by
    induction u using Finset.induction_on with
    | empty => exact SL_fil.2.1
    | insert i u c d => rw [Finset.prod_insert c, Finset.card_insert_of_notMem c, mul_comm (J _ _), Nat.mul_succ]; exact SL_fil.2.2 _ _ _ d _ (a _ _)
  simpa using this Finset.univ) _ (SL_zero (b s))
theorem mem_polyGrowthRing_of_growthFiltration {A F} (h : F ∈ SL p n A) : F ∈ GRg p n := mem_polyGrowthRing_iff.2 ⟨1, A, fun d => by simpa using h d⟩
theorem gg_dvd {a : AnalyticFunctionsDef1 p} (h : ‖a.1‖ ≤ (p : ℝ)⁻¹) : a ∈ Ideal.span {(p : AnalyticFunctionsDef1 p)} :=
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  Ideal.mem_span_singleton.2 ⟨⟨a.1 / p, show ‖_‖ ≤ 1 by rw [norm_div, norm_prime_padicComplex₂₁]; exact div_le_one_of_le₀ h (by positivity)⟩, Subtype.ext (mul_div_cancel₀ _ p0).symm⟩
theorem gg_dvd' {a : AnalyticFunctionsDef1 p} {w} (h : a ∈ Ideal.span {(p : AnalyticFunctionsDef1 p)} ^ w) : ‖a.1‖ ≤ (p : ℝ)⁻¹ ^ w := by
  rw [Ideal.span_singleton_pow] at h
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 h
  exact norm_mul_le_of_norm_le_one₃ (a := c.1) (b := (p : ℂ_[p]) ^ w) c.2 (by rw [norm_pow, norm_prime_padicComplex₂₁])
theorem norm_coeff_le_of_values_on_small_discs {A w e μ M M' : ℕ} (hy : ∀ i, (y i, y i) ∈ Frb p r) {f h : (Fin k → Fin m) → PS n ℂ_[p]} (hf : ∀ t, f t ∈ SL p n A) (G : Matrix (Fin m) (Fin m) (IntS p n))
    (c : IntS p n) (eq : slotwiseTensorAction (fun _ => G.map (IntS p n).subtype) h = c.1 • f) (dt : ∀ (x : Fin n → ℂ_[p]) (hx : ∀ i, ‖x i‖ < 1), (p : ℝ)⁻¹ ^ e ≤ ‖integralSeriesEval₂ hx G.det‖)
    (pt : ∀ ρ B : ℝ, (p : ℝ)⁻¹ ≤ ρ → 0 ≤ B → (∀ x : Fin n → ℂ_[p], (∀ i, ‖x i‖ ≤ ρ) → ∀ t, ‖sm x (f t)‖ ≤ B) → ∀ (x : Fin n → ℂ_[p]) (hx : ∀ i, ‖x i‖ < 1), (∀ i, ‖x i‖ ≤ ρ) → ∀ t,
      ‖slotwiseTensorAction (fun _ => G.map (integralSeriesEval₂ hx)) (fun t => sm (fr' y r x) (f t)) t - integralSeriesEval₂ hx c * sm x (f t)‖ ≤ (p : ℝ)⁻¹ ^ μ * B)
    (hμ : (w + 1) * A + 1 + e * k + w ≤ μ) (a : 4 ^ A ≤ p) (b : 3 * (n + 1) ≤ p) (rw' : r < w) (l : M' + (4 * A + 2 * w + 2) ≤ M) (l' : M ≤ p) (t)
    (P : MvPolynomial (Fin n) ℂ_[p]) (hP : ∀ γ, ‖P.coeff γ‖ ≤ 1 ∧ ((∀ i, γ i < M) → P.coeff γ = coeff γ (f t))) (β : Fin n →₀ ℕ) (hβ : ∀ i, β i < p ^ r * M') :
    ‖coeff β (h t - P.aeval (eta y r))‖ ≤ ((p : ℝ) ^ w)⁻¹ := by
  have q := one_lt_cast_prime_real₂ (p := p)
  have q0 := (Fact.out : p.Prime).pos
  have dg : ∀ (γ : Fin n →₀ ℕ) s, (∀ i, γ i ≤ s) → γ.degree ≤ n * s := fun γ s h => by simpa [Finsupp.degree_eq_sum] using Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => h i
  obtain ⟨L, hL⟩ : ∃ L, L = (n + 1) * p ^ w := ⟨_, rfl⟩
  have L0 : L ≠ 0 := by rw [hL]; positivity
  obtain ⟨ϖ, w0, w1, wL⟩ := exists_norm_pow_eq_inv_prime p L0
  have pl : (p : ℝ)⁻¹ ≤ ‖ϖ‖ := wL ▸ pow_le_of_le_one (norm_nonneg _) w1.le L0
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (p : ℝ)⁻¹ ^ μ * p ^ ((w + 1) * A) := ⟨_, rfl⟩
  have ε0 : 0 < ε := by rw [hε]; positivity
  have pt := pt ‖ϖ‖ (p ^ ((w + 1) * A)) pl (by positivity) fun x hx t => norm_seriesSum_le_of_coeff_bound (by positivity) hx fun d => by
    refine (mul_le_mul_of_nonneg_right (hf t d) (by positivity)).trans ((add_two_pow_mul_pow_le L0 (norm_nonneg _) w1.le wL (by
      exact_mod_cast (Nat.pow_le_pow_left (by norm_num) A).trans a) _).trans ?_)
    rw [pow_mul]; gcongr
    exact_mod_cast (show 3 * L ≤ p ^ (w + 1) by rw [hL, ← mul_assoc, pow_succ']; gcongr)
  obtain ⟨D, c1, c2⟩ := ((eventually_all.2 fun t => eventually_norm_seriesSum_sub_truncation_le (mem_polyGrowthRing_of_growthFiltration (hf t)) (norm_nonneg _) w1 ε0).and (eventually_gt_atTop (n * M))).exists
  have ei := fun i => integralSeries_le_polyGrowthRing (eta_int (r := r) (fun i => (mem_frobeniusPairs_iff.1 (hy i)).1) i)
  let H : (Fin k → Fin m) → GRg p n := fun t => ⟨_, (aeval_mem_polyGrowthRing_and_seriesSum (x := 0) (by simp) ei (ct D (f t))).1⟩
  let E : (Fin k → Fin m) → GRg p n := fun t => slotwiseTensorAction (fun _ => G.map (Subring.inclusion integralSeries_le_polyGrowthRing)) H t - ⟨c, integralSeries_le_polyGrowthRing c.2⟩ * ⟨f t, mem_polyGrowthRing_of_growthFiltration (hf t)⟩
  have E1 : (fun t => (E t).1) = slotwiseTensorAction (fun _ => G.map (IntS p n).subtype) ((fun t => (H t).1) - h) := by
    rw [slot_power_sub, eq]; funext t
    exact congrArg (· - c.1 * f t) (map_slot_power _ H (GRg p n).subtype t)
  have E2 : ∀ t, (E t).1 ∈ SmallUpToDegree p n L ⟨ε * p, by positivity⟩ := fun t γ l => by
    have := gauss_norm_coeff_mul_pow_le_of_values_le (E t).2 w0 w1 (B := ε) (fun x hx => by
      have hx' := fun i => (hx i).trans_lt w1
      have z : sm x (E t).1 = slotwiseTensorAction (fun _ => G.map (integralSeriesEval₂ hx')) (fun t => (ct D (f t)).eval (fr' y r x)) t - integralSeriesEval₂ hx' c * sm x (f t) := by
        refine ((discSeriesEval hx').map_sub _ _).trans (congrArg₂ _ ((map_slot_power _ H _ t).trans ?_) ((discSeriesEval hx').map_mul _ _))
        refine congrFun (congrArg₂ (fun u v => slotwiseTensorAction (fun _ => u) v) rfl (funext fun t => (aeval_mem_polyGrowthRing_and_seriesSum hx' ei _).2.trans ?_)) t
        simp only [series_sum_eta_eq_add_pow_sub hx']
      have := padicComplex_norm_sub_le (hε ▸ pt x hx' hx t) (norm_slot_power_le (A := G.map (integralSeriesEval₂ hx')) ε0.le (fun i j => norm_integralSeriesEval_le_one hx' _)
        (v := (fun t => sm (fr' y r x) (f t)) - fun t => (ct D (f t)).eval (fr' y r x)) (fun t => c1 t _ fun i => norm_le_of_mem_frobenius_pairs (add_pow_sub_mem_frobeniusPairs (hx' i).le (hy i)) (hx i) pl) t)
      rw [slot_power_sub, Pi.sub_apply, sub_sub_sub_cancel_left] at this
      rwa [z]) γ
    have u : (p : ℝ)⁻¹ ≤ ‖ϖ‖ ^ γ.degree := wL ▸ pow_le_pow_of_le_one (norm_nonneg _) w1.le l
    change _ ≤ ε * p
    rw [← div_le_iff₀ (by positivity), div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left u (norm_nonneg _)).trans this
  have u := series_without_small_values p n G.det.1 _ (by positivity) G.det.2 dt
  have u0 : MvPowerSeries.constantCoeff G.det.1 ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) ((dt 0 (by simp)).trans_eq (congrArg _ (series_sum_zero_eq_coeff_zero _))))
  have u1 : .C ((p : ℂ_[p]) ^ e) * G.det.1⁻¹ ∈ IntS p n := fun γ => by
    rw [MvPowerSeries.coeff_C_mul, norm_mul, norm_pow, norm_prime_padicComplex₂₁]
    exact (mul_le_mul_of_nonneg_left (u γ) (by positivity)).trans_eq (mul_inv_cancel₀ (by positivity))
  have v := slot_power_mem ((.C ((p : ℂ_[p]) ^ e) * G.det.1⁻¹ : PS n ℂ_[p]) • G.adjugate.map (IntS p n).subtype) _ _ (fun i j => mul_mem u1 (G.adjugate i j).2) E2 t β
    (hL ▸ (dg β (p ^ w) fun i => (hβ i).le.trans ((Nat.mul_le_mul_left _ (show M' ≤ p by omega)).trans (Nat.pow_le_pow_right (j := w) (i := r + 1) q0 rw'))).trans (by gcongr; omega))
  have g : (G.det • (1 : Matrix (Fin m) (Fin m) (IntS p n))).map (IntS p n).subtype = G.det.1 • 1 := by ext1 i j; by_cases z : i = j <;> simp [z, one_apply]
  rw [E1, ← slot_power_mul, Matrix.smul_mul, ← Matrix.map_mul, adjugate_mul, g, smul_smul, mul_assoc, MvPowerSeries.inv_mul_cancel _ u0, mul_one, tensorPower_smul_matrix, slot_power_one, Pi.smul_apply,
    ← map_pow, smul_eq_mul, MvPowerSeries.coeff_C_mul, norm_mul, norm_pow, norm_pow, norm_prime_padicComplex₂₁, ← pow_mul, Pi.sub_apply] at v
  have v : ‖coeff β ((H t).1 - h t)‖ ≤ ((p : ℝ) ^ w)⁻¹ := by
    refine le_of_mul_le_mul_left (v.trans ?_) (show 0 < (p : ℝ)⁻¹ ^ (e * k) by positivity)
    change ε * p ≤ _
    rw [hε, inv_pow, inv_pow, mul_assoc, ← pow_succ, ← mul_inv, ← pow_add, inv_mul_le_iff₀ (by positivity), le_mul_inv_iff₀ (by positivity), ← pow_add]
    exact pow_le_pow_right₀ q.le (by omega)
  have := padicComplex_norm_sub_le (eta_box hy a (by omega) l l' (ct D (f t) - P) (fun γ z => by
      rw [MvPolynomial.coeff_sub, coeff_degreeTruncation, if_pos ((dg γ M fun i => (z i).le).trans_lt c2), (hP γ).2 z, sub_self]) (fun γ => by
      rw [MvPolynomial.coeff_sub, coeff_degreeTruncation]
      exact padicComplex_norm_sub_le (by split_ifs; exacts [hf t γ, by simp; positivity]) ((hP γ).1.trans (one_le_pow₀ (by linarith [γ.degree.cast_nonneg (α := ℝ)])))) β hβ) v
  rwa [← map_sub, map_sub (MvPolynomial.aeval _), sub_sub_sub_cancel_left] at this
variable {K : IntermediateField ℚ ℂ}
theorem far_int [FiniteDimensional ℚ K] (x : K) : Far fun v : Plc K => ∀ L : Lcl v, x ∈ L.O := by
  obtain ⟨d, d0, h⟩ := MumfordTateTateForms.LU.exists_denominator_of_isAlgebraic (MumfordTateTateForms.LU.isAlgebraic_of_mem_finiteDimensional x.2)
  filter_upwards [eventually_gt_atTop d] with q l v e L
  refine (L.mem x).2 ⟨⟨d * x, (isIntegral_algebraMap_iff (A := K) (B := ℂ)).1 (by simpa using h)⟩, d, fun z => v.max.ne_top ?_, rfl⟩
  obtain ⟨a, b, c⟩ := ((Nat.coprime_of_lt_prime d0 (e ▸ l) v.p.2).cast (R := 𝓞 K))
  exact (Ideal.eq_top_iff_one _).2 (c ▸ add_mem (v.I.mul_mem_left _ v.mem) (v.I.mul_mem_left _ z))
theorem Lcl.frb {v : Plc K} (L : Lcl v) (x : L.O) (r) : (L.io (x.1 : K), L.io (x.1 : K)) ∈ Frb v.p.1 r := by
  obtain ⟨a, c, e⟩ := L.int x 1
  have p0 : (v.p.1 : ℤ) ≠ 0 := Nat.cast_ne_zero.2 v.p.2.ne_zero
  let j : L.O →+* ℂ_[v.p.1] := (L.io.comp (algebraMap K ℂ)).comp L.O.subtype
  have z : x = ((a % v.p.1).toNat : ℕ) + (c + (a / v.p.1 : ℤ)) * v.p.1 := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg a p0), Int.emod_def]; push_cast; linear_combination e
  have l : ‖j (c + (a / v.p.1 : ℤ)) * v.p.1‖ ≤ (v.p.1 : ℝ)⁻¹ := norm_mul_le_of_norm_le_one₃ ((L.io_le _).1 (c + (a / v.p.1 : ℤ)).2) norm_prime_padicComplex₂₁.le
  change (j x, j x) ∈ _
  rw [z, map_add, map_mul, map_natCast, map_natCast]
  exact pair_add_mem (natCast_mem (Frb v.p.1 r) _) (mem_frobeniusPairs_of_norm_le_inv l l)

end TranscendenceDegreeOne.E
