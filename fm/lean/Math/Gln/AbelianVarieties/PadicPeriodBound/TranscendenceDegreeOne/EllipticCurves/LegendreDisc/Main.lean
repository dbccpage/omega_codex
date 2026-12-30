import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreDisc.TensorTransport
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreDisc.CoefficientBound

open Complex Matrix MvPowerSeries
noncomputable section
namespace MumfordTateTateForms.LG
open Raw MumfordTateTateForms.GP

theorem Raw.Fam.iteratedPartialDeriv_section {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {z} (f : Φ.Fam l) (hz : z ∈ Φ.T) {F : Fn n}
    (hF : AnalyticOnNhd ℂ F Φ.T) (ν) : ∀ᶠ ξ in nhds 0, partialDerivAt ν (F ∘ Φ.sec z) ξ = partialDerivAt ν (F ∘ Φ.sec (Φ.sec z ξ)) 0 := by
  filter_upwards [f.sec_mem hz, (f.chart.2 z hz).1.eventually_analyticAt, (f.chart.2 z hz).2.2.eventually_nhds] with ξ hτ an ev
  obtain ⟨an', e', ev'⟩ := f.chart.2 _ hτ
  have dy := (f.chart.1 _ hτ).differentiableAt
  have key : ∀ (s : (Fin n → ℂ) → Fin n → ℂ) w c, DifferentiableAt ℂ s w → s w = Φ.sec z ξ → (∀ᶠ u in nhds w, Φ.y (s u) = c + u) →
      (∀ v, fderiv ℂ Φ.y (Φ.sec z ξ) (fderiv ℂ s w v) = v) ∧ partialDerivAt ν (F ∘ s) w = fderiv ℂ F (Φ.sec z ξ) (fderiv ℂ s w (Pi.single ν 1)) :=
    fun s w c ds e h => ⟨fun v => by
      have := fderiv_comp w (e ▸ dy) ds
      rw [Filter.EventuallyEq.fderiv_eq (f₁ := Φ.y ∘ s) h, fderiv_const_add, fderiv_fun_id, e] at this
      exact (congrArg (· v) this).symm, by rw [partialDerivAt, fderiv_comp w (e ▸ (hF _ hτ).differentiableAt) ds, e]; rfl⟩
  obtain ⟨a, b⟩ := key _ _ _ an.differentiableAt rfl ev
  obtain ⟨a', b'⟩ := key _ _ _ an'.differentiableAt e' ev'
  have inj : Function.Injective (fderiv ℂ Φ.y (Φ.sec z ξ)).toLinearMap := LinearMap.injective_iff_surjective.2 fun v => ⟨_, a v⟩
  rw [b, b', inj ((a _).trans (a' _).symm)]

variable {l : ℕ} {Φ : Raw BaseSubfield₂ 1 1} {z : Fin 1 → ℂ}
def discSignMatrix (i j : Fin 2) : ℚ := if i = j then 1 else -1
theorem Leg.coef (L : Leg l Φ z) (m : ℕ) (i j : Fin 2) :
    coeff (Finsupp.single 0 m) (Φ.ser z fun y => (Φ.per y * (Φ.per z)⁻¹) i j) = (discSignMatrix i j * (co m).2 i j : ℚ) := by
  have f := L.fam
  have hz := L.mem
  let P := fun i j : Fin 2 => (⟨_, f.mem_analyticSubring_of_analyticAt hz (f.an.2.1 i j z hz)⟩ : Φ.AnalyticSubring z)
  let y : Φ.AnalyticSubring z := ⟨_, f.mem_analyticSubring_of_analyticAt hz (analyticAt_pi_iff.1 (f.chart.1 z hz) 0)⟩
  have hy : Φ.serHom z y = X 0 - 1 := (f.ser_y hz 0).trans (by rw [L.y_eq, map_neg, map_one]; ring)
  have ode : ∀ i j, 2 * (X 0 - 1) * (X 0 - 1 - 1) * pderiv (R := ℂ) 0 (Φ.serHom z (P i j)) =
      Φ.serHom z (![-y * P 0 j - P 1 j, y * P 0 j + y * P 1 j] i) := fun i j => by
    have : Φ.serHom z (2 * y * (y - 1)) = 2 * (X 0 - 1) * (X 0 - 1 - 1) := by simp only [map_mul, map_sub, map_ofNat, map_one, hy]
    rw [← this]
    refine (congrArg _ (taylorSeries_partialDeriv_eq_pderiv (P i j).2 0)).symm.trans ((taylorSeries_mul₄ (2 * y * (y - 1)).2 (analyticAt_partialDeriv₂ (P i j).2 0)).symm.trans (taylorSeries_congr₂ ?_))
    filter_upwards [f.sec_mem hz, f.iteratedPartialDeriv_section hz (f.an.2.1 i j) 0] with ξ hτ e
    refine (congrArg _ e).trans ((L.conn _ hτ i j).trans ?_)
    fin_cases i <;> simp [Matrix.mul_apply, P, y, sub_eq_add_neg]
  set J := fun i j : Fin 2 => Φ.ser z fun y => (Φ.per y * (Φ.per z)⁻¹) i j
  have hJ : ∀ i j, J i j = Φ.serHom z (P i 0) * C ((Φ.per z)⁻¹ 0 j) + Φ.serHom z (P i 1) * C ((Φ.per z)⁻¹ 1 j) := fun i j => by
    have k : ∀ c, Φ.serHom z ⟨fun _ => c, analyticAt_const⟩ = C c := ser_const
    rw [← k, ← k, ← map_mul, ← map_mul, ← map_add]
    exact congrArg (Φ.ser z) (funext fun y => Matrix.mul_apply.trans (Fin.sum_univ_two _))
  have od : ∀ j, (C 4 * pderiv (R := ℂ) 0 (J 0 j) = C 6 * (X 0 * pderiv (R := ℂ) 0 (J 0 j)) - C 2 * (X 0 * (X 0 * pderiv (R := ℂ) 0 (J 0 j))) +
        (J 0 j - X 0 * J 0 j - J 1 j)) ∧
      C 4 * pderiv (R := ℂ) 0 (J 1 j) = C 6 * (X 0 * pderiv (R := ℂ) 0 (J 1 j)) - C 2 * (X 0 * (X 0 * pderiv (R := ℂ) 0 (J 1 j))) +
        (X 0 * J 0 j - J 0 j + X 0 * J 1 j - J 1 j) := fun j => by
    have a := ode 0 0; have b := ode 0 1; have c := ode 1 0; have d := ode 1 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, map_add, map_mul, map_neg, hy] at a b c d
    simp only [hJ, map_add, Derivation.leibniz, pderiv_C, smul_eq_mul, map_ofNat]
    exact ⟨by linear_combination C ((Φ.per z)⁻¹ 0 j) * a + C ((Φ.per z)⁻¹ 1 j) * b,
      by linear_combination C ((Φ.per z)⁻¹ 0 j) * c + C ((Φ.per z)⁻¹ 1 j) * d⟩
  have x0 : ∀ F : MvPowerSeries (Fin 1) ℂ, coeff (Finsupp.single 0 0) (X 0 * F) = 0 := fun F => by simp
  have x1 : ∀ (F : MvPowerSeries (Fin 1) ℂ) (m : ℕ), coeff (Finsupp.single 0 (m + 1)) (X 0 * F) = coeff (Finsupp.single 0 m) F := fun F m => by
    rw [add_comm, Finsupp.single_add, X_def, coeff_add_monomial_mul, one_mul]
  have d0 : ∀ (F : MvPowerSeries (Fin 1) ℂ) (m : ℕ), coeff (Finsupp.single 0 m) (pderiv (R := ℂ) 0 F) = (m + 1) * coeff (Finsupp.single 0 (m + 1)) F :=
    fun F m => by rw [coeff_pderiv, Finsupp.single_add]; simp [mul_comm]
  have d1 : ∀ (F : MvPowerSeries (Fin 1) ℂ) (m : ℕ), coeff (Finsupp.single 0 m) (X 0 * pderiv (R := ℂ) 0 F) = m * coeff (Finsupp.single 0 m) F :=
    fun F m => by cases m; · simp
                  · rw [x1, d0]; push_cast; rfl
  have d2 : ∀ (F : MvPowerSeries (Fin 1) ℂ) (m : ℕ), coeff (Finsupp.single 0 m) (X 0 * (X 0 * pderiv (R := ℂ) 0 F)) =
      ((m : ℂ) - 1) * coeff (Finsupp.single (0 : Fin 1) m) (X 0 * F) :=
    fun F m => by cases m; · simp
                  · rw [x1, x1, d1]; push_cast; ring
  suffices ∀ i, coeff (Finsupp.single (0 : Fin 1) m) (X 0 * J i j) = ((discSignMatrix i j * (co m).1 i j : ℚ) : ℂ) ∧
    coeff (Finsupp.single 0 m) (J i j) = (discSignMatrix i j * (co m).2 i j : ℚ) from (this i).2
  induction m with
  | zero =>
    refine fun i => ⟨by simp [co], ?_⟩
    rw [Finsupp.single_zero]
    refine (taylorCoeff_zero₄ _).trans ?_
    rw [Function.comp, (f.chart.2 z hz).2.1, mul_nonsing_inv _ (f.per_unit hz)]
    fin_cases i <;> fin_cases j <;> simp [co, discSignMatrix]
  | succ m ih =>
    refine fun i => ⟨(x1 _ _).trans (ih i).2, ?_⟩
    have a := congrArg (coeff (Finsupp.single 0 m)) (od j).1
    have b := congrArg (coeff (Finsupp.single 0 m)) (od j).2
    simp only [map_add, map_sub, coeff_C_mul, d0, d1, d2, ih] at a b
    have : (m + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero m
    rw [reductionCoeff_succ]
    clear_value J
    clear * - a b this
    fin_cases i <;> fin_cases j <;> simp [discSignMatrix, -Finsupp.single_add] at a b ⊢ <;> field_simp
    exacts [by linear_combination a, by linear_combination a, by linear_combination b, by linear_combination b]

theorem minus_one_disc_transport : MinusOneDiscTransport := by
  intro l p hp Φ z io L hl
  have f := L.fam
  have hz := L.mem
  have p2 : p ≠ 2 := fun h => hl (h ▸ dvd_mul_right _ _)
  have nq : ∀ q : ℚ, io q = algebraMap ℚ_[p] ℂ_[p] q := fun q => by simp
  have n2 : ‖(2 : ℚ_[p])‖ = 1 := by
    simpa using Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hp.out Nat.prime_two).2 p2)
  have sl : Φ.Slow io 2 z := fun d i j => by
    rw [Finsupp.unique_single d]
    refine (congrArg (fun w => ‖io w‖) (L.coef _ i j)).trans_le ?_
    have := entry_size_le_pow p2 (d default) i j
    rw [nq, norm_algebraMap', discSignMatrix, Finsupp.degree_single]
    split_ifs <;> simpa using this
  refine ⟨⟨L.b_eq ▸ hl, fun i => by rw [Subsingleton.elim i 0, L.y_eq]; simp, ?_, 2, sl⟩, fun x hx => ?_⟩
  · have := nq 2
    rw [L.d_eq]; simp only [map_mul, map_sub, map_one, MvPolynomial.aeval_X, L.y_eq, map_neg]
    rw [← n2, ← norm_algebraMap' ℂ_[p] (2 : ℚ_[p]), map_ofNat, ← norm_neg]; congr 1; ring
  have ex : ∀ i, algebraMap ℚ_[p] ℂ_[p] x - io (Φ.y z i) = algebraMap ℚ_[p] ℂ_[p] (x + 1) := fun i => by
    rw [Subsingleton.elim i 0, L.y_eq]; simp
  have nr : Φ.Near io z fun _ => algebraMap _ _ x := fun i => by rw [ex, norm_algebraMap']; exact hx
  have sm : ∀ a b, Summable fun i => (((co i).2 a b : ℚ) : ℚ_[p]) * (x + 1) ^ i := fun a b => by
    have k := fun j => summable_pow_mul_geometric_of_norm_lt_one j (r := ‖x + 1‖) (by simpa using hx)
    refine .of_norm_bounded ((k 2).add (((k 1).add (k 0)).mul_left 4)) fun i => ?_
    rw [norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_right (entry_size_le_pow p2 i a b) (by positivity)).trans_eq (by ring)
  let J : M2 ℚ_[p] := Matrix.of fun a b => ∑' i, (((co i).2 a b : ℚ) : ℚ_[p]) * (x + 1) ^ i
  have vJ : ∀ i j : Fin 2, Φ.val io z (fun _ => algebraMap _ _ x) (fun y => (Φ.per y * (Φ.per z)⁻¹) i j) =
      discSignMatrix i j * algebraMap _ _ (J i j) := fun i j => by
    have := (((sm i j).hasSum.map (algebraMap ℚ_[p] ℂ_[p]) (continuous_algebraMap _ _)).mul_left (discSignMatrix i j : ℂ_[p])).tsum_eq
    refine Eq.trans ?_ this
    rw [val, ← (⟨Finsupp.single 0, fun d => d 0, fun _ => by simp, fun d => (Finsupp.unique_single d).symm⟩ : ℕ ≃ (Fin 1 →₀ ℕ)).tsum_eq]
    refine tsum_congr fun m => ?_
    simp only [Equiv.coe_fn_mk, ex]
    rw [L.coef]; simp [mul_assoc]
  refine ⟨J, fun a b => (sm a b).hasSum, ?_, ?_⟩
  · have dt : ∀ τ ∈ Φ.T, (Φ.per τ).det = (2 * Real.pi * I)⁻¹ ^ 2 * (2 * Real.pi * I * Φ.E 0 1) := fun τ hτ => by
      obtain ⟨Θ, -, hE, hP, hη, -⟩ := f.klein τ hτ
      have := Θ.leg (Pi.single 0 1) (Pi.single 1 1)
      rw [hE, hP, hη] at this
      rw [per, det_smul]; congr 1
      refine (det_fin_two _).trans ?_
      change Φ.P τ 0 0 * Φ.η τ 0 1 - Φ.P τ 0 1 * Φ.η τ 0 0 = _
      simp [IntMatrixBilinearForm, dotProduct] at this
      linear_combination this
    let G := fun i j => (⟨_, f.period_frame_mem_admissible hz sl i j⟩ : Φ.SlowGrowthSubring io z)
    have : valHom nr (G 0 0 * G 1 1 - G 0 1 * G 1 0) = valHom nr 1 := by
      change Φ.val io z _ _ = Φ.val io z _ _
      rw [val_eq, val_eq, f.ser_congr hz (G := (1 : Φ.SlowGrowthSubring io z))]
      intro τ hτ
      have : (Φ.per τ * (Φ.per z)⁻¹).det = 1 := by
        rw [det_mul, dt τ hτ, ← dt z hz, ← det_mul, mul_nonsing_inv _ (f.per_unit hz), det_one]
      exact (det_fin_two _).symm.trans this
    have v : ∀ i j, valHom nr (G i j) = _ := vJ
    simp only [map_sub, map_mul, map_one, v] at this
    refine (algebraMap ℚ_[p] ℂ_[p]).injective ?_
    rw [det_fin_two]; simpa [discSignMatrix] using this
  · obtain ⟨u, u2, hu⟩ := L.dR_eq
    refine ⟨io u, by rw [← map_pow, u2]; simp, fun s => ?_⟩
    rw [(f.value_deRham_eq_tensorPower hz sl nr e₀ s).2, slotwiseTensorAction]
    simp only [of_apply, hu]
    refine (Fintype.sum_equiv (finTwoArrowEquiv (Fin 2)) _ (fun b => discSignMatrix (s 0) b.1 * algebraMap _ _ (J (s 0) b.1) *
      (discSignMatrix (s 1) b.2 * algebraMap _ _ (J (s 1) b.2)) * io (if b.1 = b.2 then 0 else u)) fun b => ?_).trans ?_
    · rw [← vJ, ← vJ]; exact congrArg (· * _) (Fin.prod_univ_two _)
    · generalize s 0 = a, s 1 = b
      generalize J = J
      fin_cases a <;> fin_cases b <;> simp [Fintype.sum_prod_type, discSignMatrix, Matrix.mul_apply, vecMul, dotProduct] <;> ring

end MumfordTateTateForms.LG
