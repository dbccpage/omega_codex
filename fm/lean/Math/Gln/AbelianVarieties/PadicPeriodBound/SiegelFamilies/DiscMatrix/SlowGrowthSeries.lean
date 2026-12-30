import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.SeriesEvaluation

open MvPowerSeries Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.S
variable {F : Type} [NormedField F] [IsUltrametricDist F] {n : ℕ}

def SlowGrowthSeriesRing (F : Type) [NormedField F] [IsUltrametricDist F] (n : ℕ) : Subring (MvPowerSeries (Fin n) F) where
  carrier := {f | HasPolynomialGrowthCoeff f}
  mul_mem' := fun ha hb => hasPolynomialGrowthCoeff_mul ha hb
  one_mem' := hasPolynomialGrowthCoeff_one
  add_mem' := fun ha hb => hasPolynomialGrowthCoeff_add ha hb
  zero_mem' := hasPolynomialGrowthCoeff_zero
  neg_mem' := fun ha => hasPolynomialGrowthCoeff_neg ha

theorem hasPolynomialGrowthCoeff_pderiv {f : MvPowerSeries (Fin n) F} (hf : HasPolynomialGrowthCoeff f) (k : Fin n) : HasPolynomialGrowthCoeff (pderiv (R := F) k f) := by
  obtain ⟨B, c, h⟩ := hf
  have hB := growth_const_nonneg_of_coeff_le h
  refine ⟨B * 2 ^ c, c, fun d => ?_⟩
  have e : coeff d (pderiv (R := F) k f) = coeff (d + Finsupp.single k 1) f * ((d k + 1 : ℕ) : F) := by
    rw [coeff_pderiv]; push_cast; ring
  rw [e, norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one F _)).trans ((h _).trans ?_)
  rw [mul_assoc, ← mul_pow, map_add, Finsupp.degree_single]
  have := Nat.cast_nonneg (α := ℝ) d.degree
  gcongr
  push_cast; linarith

variable {B : Type} [NormedCommRing B] [NormedAlgebra F B] [NormOneClass B]
def mo (b : Fin n → B) (d : Fin n →₀ ℕ) : B := ∏ i, b i ^ d i
def ev (b : Fin n → B) (f : MvPowerSeries (Fin n) F) : B := ∑' d, coeff d f • mo b d

theorem placeFilter_or_monomial_le (b : Fin n → B) (d : Fin n →₀ ℕ) : ‖mo b d‖ ≤ ‖b‖ ^ d.degree := by
  rw [Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  exact (Finset.norm_prod_le _ _).trans (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
    fun i _ => (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm b i) _))
omit [NormOneClass B] in
theorem monomial_exponent_add (b : Fin n → B) (d e) : mo b (d + e) = mo b d * mo b e := by
  simp [mo, pow_add, Finset.prod_mul_distrib]
omit [NormOneClass B] [IsUltrametricDist F] in
theorem ev_C (b : Fin n → B) (c : F) : ev b (C c) = algebraMap F B c := by
  classical
  unfold ev
  rw [tsum_eq_single 0 (fun d hd => by rw [coeff_C, if_neg hd, zero_smul])]
  simp [mo, Algebra.algebraMap_eq_smul_one]
omit [NormOneClass B] [IsUltrametricDist F] in
theorem ev_X (b : Fin n → B) (i) : ev b (X i : MvPowerSeries (Fin n) F) = b i := by
  classical
  unfold ev
  rw [tsum_eq_single (Finsupp.single i 1) (fun d hd => by rw [coeff_X, if_neg hd, zero_smul])]
  rw [coeff_X, if_pos rfl, one_smul, mo, Finset.prod_eq_single i (fun j _ hj => by simp [Finsupp.single_apply, Ne.symm hj]) (by simp)]
  simp

variable [IsUltrametricDist B] [CompleteSpace B] {b : Fin n → B} {f g : MvPowerSeries (Fin n) F}
theorem summable_coeff_smul_monomial_of_polynomialGrowth (hb : ‖b‖ < 1) (hf : HasPolynomialGrowthCoeff f) : Summable fun d => coeff d f • mo b d := by
  obtain ⟨A, k, h⟩ := hf
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  have ht : Tendsto (fun d : Fin n →₀ ℕ => A * ((d.degree : ℝ) + 2) ^ k * ‖b‖ ^ d.degree) cofinite (𝓝 0) := by
    have := ((tendsto_add_two_pow_mul_pow_zero k (norm_nonneg b) hb).comp (tendsto_finsupp_degree_cofinite_atTop₂ (n := n))).const_mul A
    rw [mul_zero] at this
    refine this.congr fun d => ?_
    simp only [Function.comp_apply]
    ring
  refine squeeze_zero_norm (fun d => ?_) ht
  rw [norm_smul]
  exact mul_le_mul (h d) (placeFilter_or_monomial_le b d) (norm_nonneg _) (mul_nonneg (growth_const_nonneg_of_coeff_le h) (by positivity))

theorem ev_add (hb : ‖b‖ < 1) (hf : HasPolynomialGrowthCoeff f) (hg : HasPolynomialGrowthCoeff g) : ev b (f + g) = ev b f + ev b g := by
  unfold ev
  rw [← (summable_coeff_smul_monomial_of_polynomialGrowth hb hf).tsum_add (summable_coeff_smul_monomial_of_polynomialGrowth hb hg)]
  exact tsum_congr fun d => by rw [map_add, add_smul]

theorem summable_on_prod_of_summable {α β : Type} {u : α → B} {v : β → B} (hu : Summable u) (hv : Summable v) :
    Summable fun p : α × β => u p.1 * v p.2 := by
  letI : NonarchimedeanRing B :=
    { (inferInstance : IsTopologicalRing B) with
      is_nonarchimedean := NonarchimedeanAddGroup.is_nonarchimedean }
  exact hu.mul_of_nonarchimedean hv

set_option maxHeartbeats 1000000 in
theorem ev_mul (hb : ‖b‖ < 1) (hf : HasPolynomialGrowthCoeff f) (hg : HasPolynomialGrowthCoeff g) : ev b (f * g) = ev b f * ev b g := by
  have h1 := summable_coeff_smul_monomial_of_polynomialGrowth hb hf
  have h2 := summable_coeff_smul_monomial_of_polynomialGrowth hb hg
  have key := h1.tsum_mul_tsum_eq_tsum_sum_antidiagonal h2 (summable_on_prod_of_summable h1 h2)
  refine (tsum_congr fun d => ?_).trans key.symm
  rw [coeff_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp, monomial_exponent_add, smul_mul_smul_comm]

def evH (hb : ‖b‖ < 1) : SlowGrowthSeriesRing F n →+* B where
  toFun f := ev b f.1
  map_one' := by simpa using ev_C (F := F) b 1
  map_mul' f g := ev_mul hb f.2 g.2
  map_zero' := by simpa using ev_C (F := F) b 0
  map_add' f g := ev_add hb f.2 g.2

omit [CompleteSpace B] [IsUltrametricDist F] in
theorem ev_le (hb : ‖b‖ < 1) {r : ℝ} (h : ∀ d, ‖coeff d f‖ ≤ r) : ‖ev b f‖ ≤ r :=
  IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (h 0)) fun d => by
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((placeFilter_or_monomial_le b d).trans (pow_le_one₀ (norm_nonneg _) hb.le))).trans (h d)

theorem ev_near (hb : ‖b‖ < 1) (h : ∀ d, ‖coeff d f‖ ≤ 1) : ‖ev b f - algebraMap F B (coeff 0 f)‖ ≤ ‖b‖ := by
  classical
  have hf : HasPolynomialGrowthCoeff f := ⟨1, 0, fun d => by simpa using h d⟩
  rw [ev, (summable_coeff_smul_monomial_of_polynomialGrowth hb hf).tsum_eq_add_tsum_ite 0]
  have : coeff 0 f • mo b 0 = algebraMap F B (coeff 0 f) := by simp [mo, Algebra.algebraMap_eq_smul_one]
  rw [this, add_sub_cancel_left]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg b) fun d => ?_
  split_ifs with hd
  · simp
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h d)).trans ((placeFilter_or_monomial_le b d).trans
    (pow_le_of_le_one (norm_nonneg _) hb.le fun h0 => hd ((Finsupp.degree_eq_zero_iff d).1 h0)))

theorem ev_map {B' : Type} [NormedCommRing B'] [NormedAlgebra F B'] (φ : B →ₐ[F] B') (hφ : Continuous φ) (hb : ‖b‖ < 1) (hf : HasPolynomialGrowthCoeff f) :
    φ (ev b f) = ev (φ ∘ b) f := by
  have := ((summable_coeff_smul_monomial_of_polynomialGrowth hb hf).hasSum.map φ hφ).tsum_eq
  refine this.symm.trans (tsum_congr fun d => ?_)
  simp [mo]

theorem chain_poly {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (δ : Derivation R A A) (b : Fin n → A) (p : MvPolynomial (Fin n) R) :
    δ (MvPolynomial.aeval b p) = ∑ ν, MvPolynomial.aeval b (MvPolynomial.pderiv ν p) * δ (b ν) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, Derivation.leibniz, hp, MvPolynomial.aeval_X, smul_eq_mul, map_add, add_mul, Finset.sum_add_distrib,
      MvPolynomial.pderiv_X, Finset.mul_sum, mul_assoc]
    congr 1
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj, Ne.symm hj]) (by simp)]
    simp

theorem ev_chain (δ : Derivation F B B) (hδ : Continuous δ) (hb : ‖b‖ < 1) (hf : HasPolynomialGrowthCoeff f) :
    δ (ev b f) = ∑ ν, ev b (pderiv (R := F) ν f) * δ (b ν) := by
  classical
  have h1 := (summable_coeff_smul_monomial_of_polynomialGrowth hb hf).hasSum.map δ hδ
  have h2 : ∀ ν, HasSum (fun d : Fin n →₀ ℕ => (coeff d f * (d ν : F)) • mo b (d - Finsupp.single ν 1) * δ (b ν))
      (ev b (pderiv (R := F) ν f) * δ (b ν)) := fun ν => by
    refine HasSum.mul_right _ ?_
    rw [← (add_left_injective (Finsupp.single ν 1)).hasSum_iff]
    · have e : ((fun d : Fin n →₀ ℕ => (coeff d f * (d ν : F)) • mo b (d - Finsupp.single ν 1)) ∘ fun x => x + Finsupp.single ν 1) =
          fun d => coeff d (pderiv (R := F) ν f) • mo b d := by
        ext d
        have : coeff d (pderiv (R := F) ν f) = coeff (d + Finsupp.single ν 1) f * ((d ν + 1 : ℕ) : F) := by
          rw [coeff_pderiv]; push_cast; ring
        simp only [Function.comp_apply, add_tsub_cancel_right, this, Finsupp.add_apply, Finsupp.single_eq_same]
      rw [e]; exact (summable_coeff_smul_monomial_of_polynomialGrowth hb (hasPolynomialGrowthCoeff_pderiv hf ν)).hasSum
    · intro d hd
      have : d ν = 0 := by
        by_contra h0
        exact hd ⟨d - Finsupp.single ν 1, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (by omega))⟩
      simp [this]
  refine h1.unique ?_
  convert hasSum_sum (s := Finset.univ) fun ν _ => h2 ν using 1
  ext d
  have m : ∀ (e : Fin n →₀ ℕ) (c : F), c • mo b e = MvPolynomial.aeval b (MvPolynomial.monomial e c) := fun e c => by
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Algebra.smul_def, mo]
  simp only [Function.comp_apply, m, chain_poly, MvPolynomial.pderiv_monomial]

end MumfordTateTateForms.LG.LevelRing.S
