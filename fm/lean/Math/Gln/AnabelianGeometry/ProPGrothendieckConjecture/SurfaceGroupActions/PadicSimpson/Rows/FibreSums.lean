import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.SeriesCocycles.PowerSeriesIdentity
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence PowerSeries
variable {p h : ℕ} [Fact p.Prime] {α : Ix h → ℂ_[p]} {n : ℕ} {z : ℂ_[p]} {u : Ix h → ℂ_[p]}

theorem bd_q {x : ℂ_[p]} (hx : ‖x‖ ≤ 1) (n : ℕ) : Bd ((p : ℝ) ^ (n + 1)) 1 (ex ((p : ℂ_[p]) ^ (n + 2) * x)) := by
  have h1 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine series_bounded_expSeries Fact.out mp_norm_p (by positivity) (le_trans (le_of_eq ?_) hx)
  rw [norm_mul, norm_pow, mp_norm_p, inv_pow]; field_simp; ring
theorem prime_pow_lt_prime_pow_succ (n : ℕ) : (p : ℝ) ^ n < (p : ℝ) ^ (n + 1) :=
  pow_lt_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt) (by omega)
theorem mpB_ex_prime_pow_mul {x : ℂ_[p]} (hx : ‖x‖ ≤ 1) (n : ℕ) : MpB ((p : ℝ) ^ n) (ex ((p : ℂ_[p]) ^ (n + 2) * x)) := overconvergent_of_bound (bd_q hx n) (prime_pow_lt_prime_pow_succ n)
theorem sv_ex_eq_pow_of_ov (hu : IsExponentialRootPoint α n z u) (i : Ix h) : sv (ex ((p : ℂ_[p]) ^ (n + 2) * α i)) z = u i ^ p ^ (n + 2) := by
  rw [mp_ex, hu.2 i]; congr 1; ring
theorem norm_le_one_of_ov (hα : ‖α‖ ≤ 1) (hu : IsExponentialRootPoint α n z u) (i : Ix h) : ‖u i‖ ≤ 1 := by
  have := mp_le (bd_q ((norm_le_pi_norm α i).trans hα) n) (hu.1.trans (prime_pow_lt_prime_pow_succ n).le)
  rw [sv_ex_eq_pow_of_ov hu, norm_pow] at this
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) (pow_pos (Fact.out : p.Prime).pos _).ne').1 this
theorem sv_ex_sum_eq_prod_pow_of_ov (hα : ‖α‖ ≤ 1) (hu : IsExponentialRootPoint α n z u) (b : Ix h → ℕ) :
    sv (ex ((p : ℂ_[p]) ^ (n + 2) * ∑ i, (b i : ℂ_[p]) * α i)) z = (∏ i, u i ^ b i) ^ p ^ (n + 2) := by
  have e : ex ((p : ℂ_[p]) ^ (n + 2) * ∑ i, (b i : ℂ_[p]) * α i) = ∏ i, ex ((p : ℂ_[p]) ^ (n + 2) * α i) ^ b i := by
    rw [Finset.mul_sum, expSeries_sum₂]
    exact Finset.prod_congr rfl fun i _ => by rw [expSeries_pow]; congr 1; ring
  have k := fun i => mpB_ex_prime_pow_mul ((norm_le_pi_norm α i).trans hα) n
  rw [e, seriesValue_prod hu.1 _ fun i _ => boundedBeyondRadius_pow (by positivity) (k i) _, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ => by rw [seriesValue_pow hu.1 (k i), sv_ex_eq_pow_of_ov hu, ← pow_mul, ← pow_mul, mul_comm]
theorem sv_ex_neg_sum_mul_prod_pow_eq_one_of_ov (hα : ‖α‖ ≤ 1) (hu : IsExponentialRootPoint α n z u) (b : Ix h → ℕ) :
    sv (ex ((p : ℂ_[p]) ^ (n + 2) * -∑ i, (b i : ℂ_[p]) * α i)) z * (∏ i, u i ^ b i) ^ p ^ (n + 2) = 1 := by
  rw [← sv_ex_sum_eq_prod_pow_of_ov hα hu, ← seriesValue_mul₂ hu.1 (mpB_ex_prime_pow_mul (by rw [norm_neg]; exact norm_pairing_sum_le_one hα b) n) (mpB_ex_prime_pow_mul (norm_pairing_sum_le_one hα b) n),
    mul_neg, expSeries_neg_mul, mp_one]
theorem pow_card_mul_average_eq_sum_div_monomial (n : ℕ) (u : Ix h → ℂ_[p]) (E : (Ix h → ℕ) → ℂ_[p]) : ((p : ℂ_[p]) ^ (n + 2)) ^ Fintype.card (Ix h) * iv n u E =
    ∑ b ∈ Fintype.piFinset fun _ : Ix h => Finset.range (p ^ (n + 2)), E b / ∏ i, u i ^ b i := by
  have e : Fintype.card (Ix h) = 2 * h := by simp [two_mul]
  have := prime_pow_pow_card_ne_zero (C := ℂ_[p]) (h := h) (Fact.out : p.Prime) (n + 2)
  rw [e] at this ⊢
  rw [iv, mul_div_cancel₀ _ this]
  refine Finset.sum_bij (fun a _ i => (a i : ℕ)) (fun a _ => by simp) (fun a _ b _ e => funext fun i => Fin.ext (congrFun e i)) (fun b hb => ?_) fun _ _ => rfl
  exact ⟨fun i => ⟨b i, by simpa using Fintype.mem_piFinset.1 hb i⟩, Finset.mem_univ _, rfl⟩
variable [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]] {F G : (Ix h → SeriesGrowthTranscendence.Ab) → PowerSeries ℂ_[p]} {φ ψ : (Ix h → ℂ_[p]) → ℂ_[p]}
theorem prod_twist_pow_eq_monomialCharacter_mul (ζ : Ix h → SeriesGrowthTranscendence.Ab) (u : Ix h → ℂ_[p]) (b : Ix h → ℕ) :
    ∏ i, (algebraMap SeriesGrowthTranscendence.Ab ℂ_[p] (ζ i) * u i) ^ b i = monomialCharacter ℂ_[p] b ζ * ∏ i, u i ^ b i := by
  simp [monomialCharacter, mul_pow, Finset.prod_mul_distrib]
theorem ov_mul_of_mem_To (hu : IsExponentialRootPoint α n z u) {ζ : Ix h → SeriesGrowthTranscendence.Ab} (hζ : ζ ∈ PrimePowerTorsionTuples p (n + 2)) : IsExponentialRootPoint α n z fun i => algebraMap SeriesGrowthTranscendence.Ab ℂ_[p] (ζ i) * u i :=
  ⟨hu.1, fun i => by rw [mul_pow, ← map_pow, hζ i, map_one, one_mul, hu.2 i]⟩
theorem monomialCharacter_inv (b : Ix h → ℕ) (ζ : Ix h → SeriesGrowthTranscendence.Ab) : monomialCharacter ℂ_[p] b ζ⁻¹ = (monomialCharacter ℂ_[p] b ζ)⁻¹ := by
  simp [monomialCharacter]
def RgS (α : Ix h → ℂ_[p]) (n : ℕ) (G : (Ix h → SeriesGrowthTranscendence.Ab) → PowerSeries ℂ_[p]) (ψ : (Ix h → ℂ_[p]) → ℂ_[p]) : Prop :=
  ∀ a, MpB ((p : ℝ) ^ n) (tr p α n a G) ∧ ∀ z u, IsExponentialRootPoint α n z u → sv (tr p α n a G) z =
    ∑ ζ ∈ (torsion_tuples_finite (h := h) (Fact.out : p.Prime) (n + 2)).toFinset, monomialCharacter ℂ_[p] a ζ * (∏ i, u i ^ a i) * ψ fun i => algebraMap SeriesGrowthTranscendence.Ab ℂ_[p] (ζ i) * u i
theorem fibreSumCompatible_one (hα : ‖α‖ ≤ 1) (n : ℕ) : RgS α n 1 1 := fun a => by
  simp only [tr_eq_expSeries_mul_sum (Fact.out : p.Prime), Pi.one_apply, ← Finset.sum_smul, mul_one, ← Finset.sum_mul, mul_smul_comm]
  by_cases hd : ∀ i, p ^ (n + 2) ∣ a i
  · choose b hb using hd
    have : ∑ i, (a i : ℂ_[p]) * α i = (p : ℂ_[p]) ^ (n + 2) * ∑ i, (b i : ℂ_[p]) * α i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hb i]; push_cast; ring
    rw [this]
    refine ⟨boundedBeyondRadius_smul _ (mpB_ex_prime_pow_mul (norm_pairing_sum_le_one hα b) n), fun z u hu => ?_⟩
    rw [mp_smul, sv_ex_sum_eq_prod_pow_of_ov hα hu, ← Finset.prod_pow]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by rw [hb i, mul_comm, pow_mul]
  · obtain ⟨i, hi⟩ := not_forall.1 hd
    rw [orth_to Fact.out _ a i hi, zero_smul]
    exact ⟨boundedBeyondRadius_zero, fun z u _ => by rw [mp_zero, zero_mul]⟩
theorem fibreSumCompatible_mul (hα : ‖α‖ ≤ 1) (hF : IsGermFamilyOf α F φ) (hG : RgS α n G ψ) : RgS α n (F * G) (φ * ψ) := fun a => by
  have hp : p.Prime := Fact.out
  have N0 := prime_pow_pow_card_ne_zero (C := ℂ_[p]) (h := h) hp (n + 2)
  have e := tr_mul_eq_convolution hp α n a F G
  have r0 : (0 : ℝ) ≤ (p : ℝ) ^ n := by positivity
  have k1 := fun b : Ix h → ℕ => mpB_ex_prime_pow_mul (x := -∑ i, (b i : ℂ_[p]) * α i) (by rw [norm_neg]; exact norm_pairing_sum_le_one hα b) n
  have k2 := fun b : Ix h → ℕ => boundedBeyondRadius_mul r0 ((hF n).1 b) (hG (a + (p ^ (n + 2) - 1) • b)).1
  refine ⟨?_, fun z u hu => mul_left_cancel₀ N0 ?_⟩
  · rw [← inv_smul_smul₀ N0 (tr p α n a (F * G)), e]
    exact boundedBeyondRadius_smul _ (boundedBeyondRadius_sum r0 _ fun b _ => boundedBeyondRadius_mul r0 (k1 b) (k2 b))
  rw [← mp_smul, e, seriesValue_sum hu.1 _ fun b _ => boundedBeyondRadius_mul r0 (k1 b) (k2 b), Finset.mul_sum]
  simp only [seriesValue_mul₂ hu.1 (k1 _) (k2 _), seriesValue_mul₂ hu.1 ((hF n).1 _) (hG _).1, (hG _).2 z u hu, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ζ hζ => ?_
  have hζ' : ζ ∈ PrimePowerTorsionTuples p (n + 2) := by simpa using hζ
  rw [Pi.mul_apply, mul_left_comm, ← mul_assoc _ (φ _), (hF n).2 z _ (ov_mul_of_mem_To hu hζ'), pow_card_mul_average_eq_sum_div_monomial, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h1 := sv_ex_neg_sum_mul_prod_pow_eq_one_of_ov hα hu b
  have h2 : ∏ i, u i ^ (a + (p ^ (n + 2) - 1) • b) i = (∏ i, u i ^ a i) * (∏ i, u i ^ b i) ^ (p ^ (n + 2) - 1) := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [Pi.add_apply, pow_add, Pi.smul_apply, smul_eq_mul, mul_comm _ (b i), pow_mul]
  rw [← Nat.sub_add_cancel (pow_pos hp.pos (n + 2)), pow_succ (∏ i, u i ^ b i), ← mul_assoc] at h1
  rw [prod_twist_pow_eq_monomialCharacter_mul, h2, monomialCharacter_add, ← monomialCharacter_inv₂ hp b hζ', monomialCharacter_inv, div_eq_mul_inv, mul_inv, ← eq_inv_of_mul_eq_one_left h1]
  ring
theorem fibreSumCompatible_pow (hα : ‖α‖ ≤ 1) (hF : IsGermFamilyOf α F φ) (n k : ℕ) : RgS α n (F ^ k) (φ ^ k) := by
  induction k with
  | zero => exact fibreSumCompatible_one hα n
  | succ k ih => rw [pow_succ', pow_succ']; exact fibreSumCompatible_mul hα hF ih
theorem growth_bound_of_isGermFamilyOf (hα : ‖α‖ ≤ 1) (hF : IsGermFamilyOf α F φ) (n : ℕ) (M : ℝ) (H : ∀ z u, IsExponentialRootPoint α n z u → ‖φ u‖ ≤ M) : GermsBoundedOnDisc p α 1 n M F := fun a k => by
  have hp : p.Prime := Fact.out
  obtain ⟨⟨R, hR, N, B⟩, hv⟩ := fibreSumCompatible_pow hα hF n k a
  have e : ‖((p : ℂ_[p])⁻¹) ^ n‖ = (p : ℝ) ^ n := by rw [norm_pow, norm_inv, mp_norm_p, inv_inv]
  rw [← e]
  refine mp_max B (e.trans_lt hR) fun z hz => ?_
  choose u hu using fun i => IsAlgClosed.exists_pow_nat_eq (NormedSpace.exp ((p : ℂ_[p]) ^ (n + 2) * z * α i)) (pow_pos hp.pos (n + 2))
  have o : IsExponentialRootPoint α n z u := ⟨hz.trans e.le, hu⟩
  have M0 := (norm_nonneg _).trans (H z u o)
  rw [hv z u o]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun ζ hζ => ?_
  have hζ' : ζ ∈ PrimePowerTorsionTuples p (n + 2) := by simpa using hζ
  rw [norm_mul, norm_mul, norm_monomialCharacter hp a hζ', one_mul, Pi.pow_apply, norm_pow, norm_prod]
  refine mul_le_mul (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_)
    (pow_le_pow_left₀ (norm_nonneg _) (H z _ (ov_mul_of_mem_To o hζ')) k) (by positivity) zero_le_one
  rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_le_one_of_ov hα o i)
theorem germFamily_bounded_and_seriesValue_eq (hα : ‖α‖ ≤ 1) (hF : IsGermFamilyOf α F φ) (m : ℕ) {ζ : Ix h → SeriesGrowthTranscendence.Ab} (hm : ζ ∈ PrimePowerTorsionTuples p m) : (∃ M, Bd (p : ℝ)⁻¹ M (F ζ)) ∧
    ∀ z, ‖z‖ < (p : ℝ)⁻¹ → sv (F ζ) z = φ fun i => algebraMap _ _ (ζ i) * NormedSpace.exp (z * α i) := by
  have hp : p.Prime := Fact.out
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have r0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have r1 : (p : ℝ)⁻¹ ≤ p ^ m := (inv_le_one_of_one_le₀ h1).trans (one_le_pow₀ h1)
  have hζ : ζ ∈ PrimePowerTorsionTuples p (m + 2) := fun i => by rw [pow_add, pow_mul, hm i, one_pow]
  have N0 := prime_pow_pow_card_ne_zero (C := ℂ_[p]) (h := h) hp (m + 2)
  have e := finite_fourier_inversion_torsion hp (m + 2) F hζ
  simp only [character_sum_eq_expSeries_mul_tr hp α] at e
  have k0 : ∀ x : ℂ_[p], ‖x‖ ≤ 1 → Bd (p : ℝ)⁻¹ 1 (ex x) := fun x hx =>
    series_bounded_expSeries hp mp_norm_p r0 (by rw [inv_mul_cancel_right₀ (by positivity)]; exact hx)
  have k1 := fun b : Ix h → ℕ => k0 (-∑ i, (b i : ℂ_[p]) * α i) (by rw [norm_neg]; exact norm_pairing_sum_le_one hα b)
  have k2 : ∀ b, ∃ M, Bd (p : ℝ)⁻¹ M (tr p α m b F) := fun b => by
    obtain ⟨R, hR, M, B⟩ := (hF m).1 b
    exact ⟨M, series_bounded_mono B r0 (r1.trans hR.le) le_rfl⟩
  choose M hM using k2
  have k3 := fun b => bd_smul_le (norm_monomialCharacter (C := ℂ_[p]) hp b (torsion_tuple_inv_mem hζ)).le (bd_one_mul r0 (k1 b) (hM b))
  refine ⟨⟨_, bd_unsmul (M := ∑ b ∈ Fintype.piFinset fun _ : Ix h => Finset.range (p ^ (m + 2)), M b) N0 ?_⟩, fun z hz => mul_left_cancel₀ N0 ?_⟩
  · rw [e]
    exact series_bounded_sum _ _ r0 (Finset.sum_nonneg fun b _ => nonneg_of_series_bounded (hM b)) fun b hb =>
      series_bounded_mono (k3 b) r0 le_rfl (Finset.single_le_sum (fun b _ => nonneg_of_series_bounded (hM b)) hb)
  have k4 := fun i => overconvergent_of_bound (k0 _ ((norm_le_pi_norm α i).trans hα)) hz
  have o : IsExponentialRootPoint α m z fun i => NormedSpace.exp (z * α i) := ⟨hz.le.trans r1, fun i => by
    beta_reduce; rw [← mp_ex (α i) z, ← seriesValue_pow le_rfl (k4 i), expSeries_pow, mp_ex]; congr 1; push_cast; ring⟩
  rw [← mp_smul, e, seriesValue_sum le_rfl _ fun b _ => overconvergent_of_bound (k3 b) hz, (hF m).2 z _ (ov_mul_of_mem_To o hζ), pow_card_mul_average_eq_sum_div_monomial]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h2 : sv (ex (-∑ i, (b i : ℂ_[p]) * α i)) z * ∏ i, NormedSpace.exp (z * α i) ^ b i = 1 := by
    rw [← mp_one z, ← expSeries_neg_mul (∑ i, (b i : ℂ_[p]) * α i), mp_mul (k1 b) (k0 _ (norm_pairing_sum_le_one hα b)) hz, expSeries_sum₂]
    simp only [← expSeries_pow]
    rw [seriesValue_prod le_rfl _ fun i _ => boundedBeyondRadius_pow (norm_nonneg _) (k4 i) _]
    simp only [seriesValue_pow le_rfl (k4 _), mp_ex (α _)]
  rw [mp_smul, mp_mul (k1 b) (hM b) hz, prod_twist_pow_eq_monomialCharacter_mul, monomialCharacter_inv, eq_inv_of_mul_eq_one_left h2]
  ring
theorem row_fibre_sums_holds : GermFamilyStatement := fun _ _ _ _ _ _ _ _ hα hF => ⟨growth_bound_of_isGermFamilyOf hα hF, fun m _ => germFamily_bounded_and_seriesValue_eq hα hF m⟩
theorem row_fibre_sums_of_base : W0 → PowerSeriesValueBounds → GermFamilyStatement := fun _ _ => row_fibre_sums_holds
end ProPGrothendieck.PadicSimpsonCocycles
