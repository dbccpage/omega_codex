import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.NodeJets
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreDisc.TensorTransport
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionTower.ValueHomomorphism

open Filter Topology Matrix NumberField
noncomputable section
namespace TranscendenceDegreeOne.E
open PeriodBoundConeSystems Classical MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
open MvPowerSeries (coeff)
open MumfordTateTateForms (slotwiseTensorAction)
variable {K₀ : IntermediateField ℚ ℂ} {n g l p : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}

theorem gm_bdd (k : ℕ) {σ : ℝ} (a : 0 ≤ σ) (b : σ < 1) : ∃ B ≥ (1 : ℝ), ∀ t : ℕ, (t + 2 : ℝ) ^ k * σ ^ t ≤ B := by
  obtain ⟨B, h⟩ := (tendsto_add_two_pow_mul_pow_zero k a b).bddAbove_range
  exact ⟨max 1 B, le_max_left _ _, fun t => (h ⟨t, rfl⟩).trans (le_max_right _ _)⟩
theorem gm_tail (k n : ℕ) {ρ P : ℝ} (a : 0 ≤ ρ) (b : ρ < 1) (hP : 0 < P) : ∃ C : ℕ, ∀ M r t : ℕ, C * (r + lb M) ≤ t → (t + n * M + 2 : ℝ) ^ k * ρ ^ t ≤ (P ^ r)⁻¹ := by
  obtain ⟨σ, s0, rfl⟩ : ∃ σ, 0 ≤ σ ∧ ρ = σ * σ := ⟨√ρ, Real.sqrt_nonneg _, (Real.mul_self_sqrt a).symm⟩
  have s1 : σ < 1 := by nlinarith
  obtain ⟨B, B1, hB⟩ := gm_bdd k s0 s1
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = B * (n + 1) ^ k := ⟨_, rfl⟩
  have U1 : 1 ≤ U := hU ▸ one_le_mul_of_one_le_of_one_le B1 (one_le_pow₀ (by linarith [n.cast_nonneg (α := ℝ)]))
  obtain ⟨C, hC⟩ := exists_pow_lt_of_lt_one (x := min P⁻¹ (U * 4 ^ k)⁻¹) (by positivity) s1
  refine ⟨C, fun M r t h => ?_⟩
  have l1 : lb M ≠ 0 := (Nat.log_pos one_lt_two (by omega)).ne'
  have m : (M + 2 : ℝ) ≤ 4 ^ lb M := by
    have := (Nat.lt_pow_succ_log_self one_lt_two (M + 2)).le.trans (Nat.pow_le_pow_right two_pos (show _ ≤ 2 * lb M by unfold lb at *; omega))
    rw [pow_mul] at this; exact_mod_cast this
  have e1 : (t + n * M + 2 : ℝ) ≤ (t + 2) * ((n + 1) * 4 ^ lb M) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left m (by positivity)) (by positivity))
    have : (0 : ℝ) ≤ t * (n * M + 2 * n + M + 1) + n * M + n + M := by positivity
    nlinarith [n.cast_nonneg (α := ℝ), M.cast_nonneg (α := ℝ)]
  have e2 : σ ^ t ≤ P⁻¹ ^ r * (U * 4 ^ k)⁻¹ ^ lb M := by
    refine (pow_le_pow_of_le_one s0 s1.le h).trans ?_
    rw [pow_mul, pow_add]
    gcongr
    exacts [(lt_min_iff.1 hC).1.le, (lt_min_iff.1 hC).2.le]
  calc _ ≤ ((t + 2) * ((n + 1) * 4 ^ lb M)) ^ k * (σ * σ) ^ t := by gcongr
    _ = (t + 2) ^ k * σ ^ t * (n + 1) ^ k * (4 ^ k) ^ lb M * σ ^ t := by rw [pow_right_comm]; simp only [mul_pow]; ring
    _ ≤ B * (n + 1) ^ k * (4 ^ k) ^ lb M * (P⁻¹ ^ r * (U * 4 ^ k)⁻¹ ^ lb M) := by gcongr ?_ * _ * _ * ?_; exact hB t
    _ ≤ U ^ lb M * (4 ^ k) ^ lb M * (P⁻¹ ^ r * (U * 4 ^ k)⁻¹ ^ lb M) := by rw [← hU]; gcongr; exact le_self_pow₀ U1 l1
    _ = _ := by rw [← mul_pow, mul_left_comm, ← mul_pow, mul_inv_cancel₀ (by positivity), one_pow, mul_one, inv_pow]
theorem hasSlowGrowth_iff_polynomialGrowth {F : PS n ℂ_[p]} : HasSlowGrowth F ↔ HasPolynomialGrowthCoeff F := ⟨fun ⟨C, h⟩ => ⟨1, C, fun d => (h d).trans_eq (one_mul _).symm⟩, fun ⟨B, C, h⟩ => by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt B one_lt_two
  refine ⟨k + C, fun d => (h d).trans ?_⟩
  rw [pow_add]
  gcongr
  exact hk.le.trans (pow_le_pow_left₀ two_pos.le (le_add_of_nonneg_left (Nat.cast_nonneg _)) _)⟩
theorem gm_fac (β : Fin n →₀ ℕ) : ∏ i, (β i).factorial ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ => Nat.factorial_ne_zero _
theorem gm_fac_add (a b : Fin n →₀ ℕ) : ∏ i, ((a + b) i).factorial = (∏ i, ((a + b) i).choose (a i)) * ((∏ i, (a i).factorial) * ∏ i, (b i).factorial) := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finsupp.add_apply, add_comm, mul_comm (a i).factorial, ← mul_assoc, Nat.add_choose_mul_factorial_mul_factorial]

variable (h : Φ.Fam l) (io : ℂ →+* ℂ_[p]) (z : Φ.T) {x : Fin n → ℂ_[p]}
theorem norm_coeff_dividedDeriv_le {f} (hf : f ∈ AnalyticFunctionRing h) (β γ) : ‖io (coeff γ (Φ.ser z (ext Φ (dy Φ β f)))) / (∏ i, (β i).factorial : ℕ)‖ ≤ ‖io (coeff (γ + β) (Φ.ser z (ext Φ f)))‖ := by
  have := congrFun (coordinateDeriv_coordinateDeriv h γ β hf) z
  rw [coordDeriv_eq_factorial_mul_coeff, coordDeriv_eq_factorial_mul_coeff, gm_fac_add, mul_left_comm, Nat.cast_mul, mul_assoc] at this
  rw [mul_left_cancel₀ (Nat.cast_ne_zero.2 (gm_fac γ)) this, map_mul, map_natCast, Nat.cast_mul, mul_right_comm, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 (gm_fac β)), norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)
theorem norm_val_derivative_div_factorial_le {f} (hf : f ∈ AnalyticFunctionRing h) (β) {ρ ε : ℝ} (a : 0 ≤ ρ) (b : ∀ i, ‖x i - io (Φ.y z i)‖ ≤ ρ) (e : 0 ≤ ε)
    (k : ∀ γ, ‖io (coeff (γ + β) (Φ.ser z (ext Φ f)))‖ * ρ ^ γ.degree ≤ ε) : ‖Φ.val io z x (ext Φ (dy Φ β f)) / (∏ i, (β i).factorial : ℕ)‖ ≤ ε := by
  rw [Raw.val, ← tsum_div_const]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg e fun γ => le_trans ?_ (k γ)
  rw [mul_div_right_comm, norm_mul]
  exact mul_le_mul (norm_coeff_dividedDeriv_le h io z hf β γ) (norm_prod_pow_le_pow_degree a b γ) (norm_nonneg _) (norm_nonneg _)
variable (p n) in
def TruncationSeriesSubring : Subring (PS n ℂ_[p]) := (exists_subring_hasPolynomialGrowthCoeff ℂ_[p] n).choose
theorem mem_growthSubring_iff {F} : F ∈ TruncationSeriesSubring n p ↔ HasPolynomialGrowthCoeff F := (exists_subring_hasPolynomialGrowthCoeff _ _).choose_spec.1 _
def OkF : Subring (BaseFunction Φ) := ((TruncationSeriesSubring n p).comap ((MvPowerSeries.map io).comp (MumfordTateTateForms.LG.serHom h z))).map (AnalyticFunctionRing h).subtype
variable {h io z}
theorem mem_polyGrowthFunctions_iff {f} : f ∈ OkF h io z ↔ f ∈ AnalyticFunctionRing h ∧ HasPolynomialGrowthCoeff ((Φ.ser z (ext Φ f)).map io) :=
  ⟨fun ⟨a, k, e⟩ => e ▸ ⟨a.2, mem_growthSubring_iff.1 k⟩, fun k => ⟨⟨f, k.1⟩, mem_growthSubring_iff.2 k.2, rfl⟩⟩
theorem gm_split (k : ℕ) (a b : Fin n →₀ ℕ) : ((a + b).degree + 2 : ℝ) ^ k ≤ (b.degree + 2) ^ k * (a.degree + 2) ^ k := by
  rw [← mul_pow, map_add, Nat.cast_add]
  gcongr
  nlinarith [a.degree.cast_nonneg (α := ℝ), b.degree.cast_nonneg (α := ℝ)]
def gD (β : Fin n →₀ ℕ) (f : OkF h io z) : OkF h io z := ⟨dy Φ β f, by
  obtain ⟨a, b⟩ := mem_polyGrowthFunctions_iff.1 f.2
  obtain ⟨k, b⟩ := hasSlowGrowth_iff_polynomialGrowth.2 b
  refine mem_polyGrowthFunctions_iff.2 ⟨coordDeriv_mem_analyticSubring h β a, (β.degree + 2) ^ k, k, fun γ => le_trans ?_ (((norm_coeff_dividedDeriv_le h io z a β γ).trans (b _)).trans (gm_split k γ β))⟩
  rw [norm_div]
  exact le_div_self (norm_nonneg _) (norm_pos_iff.2 (Nat.cast_ne_zero.2 (gm_fac β))) (IsUltrametricDist.norm_natCast_le_one _ _)⟩
theorem const_mem_polyGrowthFunctions (c) : cst Φ c ∈ OkF h io z := mem_polyGrowthFunctions_iff.2 ⟨const_mem_analyticSubring h c, by rw [ser_cst h, MvPowerSeries.map_C]; exact hasPolynomialGrowthCoeff_C _⟩
theorem coordinate_mem_polyGrowthFunctions (i) : yy Φ i ∈ OkF h io z := mem_polyGrowthFunctions_iff.2 ⟨coordinate_mem_analyticFunctionRing h i, by
  rw [chartSeries_coordinate h, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X]; exact hasPolynomialGrowthCoeff_add (hasPolynomialGrowthCoeff_C _) (hasPolynomialGrowthCoeff_X _)⟩
def gC : ℂ →+* OkF h io z := (cst Φ).codRestrict _ const_mem_polyGrowthFunctions
def gS : OkF h io z →+* PS n ℂ := (MumfordTateTateForms.LG.serHom h z).comp (Subring.inclusion fun _ k => (mem_polyGrowthFunctions_iff.1 k).1)
theorem series_hom_eq_ser (f : OkF h io z) : gS f = Φ.ser z (ext Φ f) := rfl
variable (hx : Φ.Near io z x)
def gV : OkF h io z →+* ℂ_[p] := RingHom.mk'
  { toFun f := sm (fun i => x i - io (Φ.y z i)) ((gS f).map io)
    map_one' := by rw [map_one, map_one]; exact sm_const₂ _ 1
    map_mul' a b := by rw [map_mul, map_mul]; exact sm_mul hx (mem_polyGrowthFunctions_iff.1 a.2).2 (mem_polyGrowthFunctions_iff.1 b.2).2 }
  fun a b => by
    show sm _ _ = _
    rw [map_add, map_add]; exact sm_add hx (mem_polyGrowthFunctions_iff.1 a.2).2 (mem_polyGrowthFunctions_iff.1 b.2).2
theorem value_hom_eq_val (f : OkF h io z) : gV hx f = Φ.val io z x (ext Φ f) := rfl
theorem growthValue_C (c) : gV (h := h) hx (gC c) = io c := val_cst h io z.2 x c
def gTf (f : OkF h io z) : PS n ℂ_[p] := fun β => gV hx (gD β f) / (∏ i, (β i).factorial : ℕ)
theorem coeff_growthTaylorSeries (f : OkF h io z) (β) : coeff β (gTf hx f) = gV hx (gD β f) / (∏ i, (β i).factorial : ℕ) := rfl
theorem growthDeriv_zero (f : OkF h io z) : gD 0 f = f := Subtype.ext (coordDeriv_index_zero h _)
theorem growthTaylorSeries_C (c) : gTf (h := h) hx (gC c) = .C (io c) := by
  ext β
  rw [coeff_growthTaylorSeries, MvPowerSeries.coeff_C]
  split_ifs with e
  · simp [e, growthDeriv_zero, growthValue_C]
  · rw [show gD β (gC c) = 0 from Subtype.ext (coordDeriv_const_of_ne_zero h e c)]; simp
theorem polynomialGrowth_growthTaylorSeries (f : OkF h io z) : HasPolynomialGrowthCoeff (gTf hx f) := by
  obtain ⟨a, b⟩ := mem_polyGrowthFunctions_iff.1 f.2
  obtain ⟨k, b⟩ := hasSlowGrowth_iff_polynomialGrowth.2 b
  obtain ⟨ρ, r0, r1, r⟩ := exists_radius_lt_one_norm_le hx
  obtain ⟨B, B1, hB⟩ := gm_bdd k r0 r1
  refine ⟨B, k, fun β => norm_val_derivative_div_factorial_le h io z a β r0 r (by positivity) fun γ =>
    (mul_le_mul_of_nonneg_right ((b _).trans (gm_split k γ β)) (by positivity)).trans ?_⟩
  rw [mul_assoc, mul_comm B]
  exact mul_le_mul_of_nonneg_left (hB _) (by positivity)
def gT : OkF h io z →+* PS n ℂ_[p] := RingHom.mk'
  { toFun := gTf hx
    map_one' := by simpa using growthTaylorSeries_C (h := h) hx 1
    map_mul' f f' := by
      ext β
      have : gD β (f * f') = ∑ y ∈ Finset.HasAntidiagonal.antidiagonal β, (∏ i, (β i).choose (y.1 i)) • (gD y.1 f * gD y.2 f') :=
        Subtype.ext ((coordDeriv_mul_leibniz h β (mem_polyGrowthFunctions_iff.1 f.2).1 (mem_polyGrowthFunctions_iff.1 f'.2).1).trans (by rw [AddSubmonoidClass.coe_finsetSum]; rfl))
      rw [MvPowerSeries.coeff_mul, coeff_growthTaylorSeries, this, map_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y k => ?_
      obtain rfl := Finset.HasAntidiagonal.mem_antidiagonal.1 k
      have q := gm_fac (y.1 + y.2)
      rw [gm_fac_add] at q
      rw [coeff_growthTaylorSeries, coeff_growthTaylorSeries, gm_fac_add, map_nsmul, nsmul_eq_mul, map_mul, Nat.cast_mul, Nat.cast_mul,
        mul_div_mul_left _ _ (Nat.cast_ne_zero.2 (left_ne_zero_of_mul q)), mul_div_mul_comm] }
  fun f f' => by
    ext β
    have : gD β (f + f') = gD β f + gD β f' := Subtype.ext (coordDeriv_add h β (mem_polyGrowthFunctions_iff.1 f.2).1 (mem_polyGrowthFunctions_iff.1 f'.2).1)
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, coeff_growthTaylorSeries, this, map_add, add_div]
theorem growthTaylorHom_C (c) : gT (h := h) hx (gC c) = .C (io c) := growthTaylorSeries_C hx c
theorem growthTaylorHom_coordinate (i) : gT (h := h) hx ⟨_, coordinate_mem_polyGrowthFunctions i⟩ = .C (x i) + .X i := by
  ext β
  refine (coeff_growthTaylorSeries hx _ β).trans ?_
  rcases eq_or_ne β 0 with rfl | e
  · simpa [growthDeriv_zero, value_hom_eq_val] using value_extendZero_coordinate h io z.2 x i
  · have : gD β ⟨_, coordinate_mem_polyGrowthFunctions (h := h) (io := io) (z := z) i⟩ = gC ((∏ i, (β i).factorial : ℕ) * coeff β (.X i)) := Subtype.ext (funext fun τ => by
      refine (coordDeriv_eq_factorial_mul_coeff β _ τ).trans ?_
      rw [chartSeries_coordinate h, map_add, MvPowerSeries.coeff_C, if_neg e, zero_add]; rfl)
    rw [this, growthValue_C, map_mul, map_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (gm_fac β)), map_add, MvPowerSeries.coeff_C, if_neg e, zero_add,
      ← MvPowerSeries.coeff_map, MvPowerSeries.map_X]
include h hx in
theorem gm_cut (F : Fn n) (a : AnalyticOnNhd ℂ F Φ.T) (b : HasSlowGrowth ((Φ.ser z F).map io)) : ∃ C : ℕ, ∀ (M r : ℕ) (P : MvPolynomial (Fin n) ℂ) (β : Fin n →₀ ℕ),
    (∀ γ, coeff γ (pat (Φ.y z) P) = if ∀ i, γ i < M then coeff γ (Φ.ser z F) else 0) → (∀ i, β i + C * (r + lb M) ≤ M) →
    ‖coeff β (pat x (P.map io) - taylorSeriesAt₂ Φ io z x F)‖ ≤ ((p : ℝ) ^ r)⁻¹ := by
  let f : OkF h io z := ⟨fun τ => F τ, mem_polyGrowthFunctions_iff.2 ⟨isAnalytic_restrict h a, by rw [ser_res h F z.2]; exact hasSlowGrowth_iff_polynomialGrowth.1 b⟩⟩
  let π : MvPolynomial (Fin n) ℂ →+* OkF h io z := MvPolynomial.eval₂Hom gC fun i => ⟨_, coordinate_mem_polyGrowthFunctions i⟩
  have e1 : gS.comp π = (pat (Φ.y z)).toRingHom := MvPolynomial.ringHom_ext (fun c => by simp only [π, pat]; simp; exact ser_cst h c z)
    fun i => by simp only [π, pat]; simp; exact chartSeries_coordinate h i z
  have e2 : (gT hx).comp π = (pat x).toRingHom.comp (MvPolynomial.map io) := MvPolynomial.ringHom_ext (fun c => by simp only [π, pat]; simp; exact growthTaylorHom_C hx c)
    fun i => by simp only [π, pat]; simp; exact growthTaylorHom_coordinate hx i
  obtain ⟨k, b⟩ := b
  obtain ⟨ρ, r0, r1, r⟩ := exists_radius_lt_one_norm_le hx
  obtain ⟨C, hC⟩ := gm_tail k n (P := p) r0 r1 (by exact_mod_cast (Fact.out : p.Prime).pos)
  refine ⟨C, fun M s P β c q => ?_⟩
  have : pat x (P.map io) - taylorSeriesAt₂ Φ io z x F = gT hx (π P - f) := by rw [map_sub]; exact congrArg (· - _) (DFunLike.congr_fun e2 P).symm
  rw [this]
  refine norm_val_derivative_div_factorial_le h io z (mem_polyGrowthFunctions_iff.1 (π P - f).2).1 β r0 r (by positivity) fun γ => ?_
  rw [← series_hom_eq_ser, map_sub, show gS (π P) = pat (Φ.y z) P from DFunLike.congr_fun e1 P, show gS f = Φ.ser z F from ser_res h F z.2, map_sub, c]
  split_ifs with w
  · simp
  obtain ⟨i, w⟩ := not_forall.1 w
  rw [zero_sub, map_neg, norm_neg]
  refine le_trans (mul_le_mul_of_nonneg_right ((b _).trans ?_) (by positivity)) (hC M s γ.degree (by
    have := q i; have := Finsupp.le_degree i γ; rw [Finsupp.add_apply] at w; omega))
  have : β.degree ≤ n * M := by
    rw [Finsupp.degree_eq_sum]
    simpa using Finset.sum_le_card_nsmul Finset.univ β M fun i _ => (Nat.le_add_right _ _).trans (q i)
  rw [map_add, Nat.cast_add]
  gcongr
  exact_mod_cast this

end TranscendenceDegreeOne.E
