import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.DirichletMeanWeights
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.Separation.PrimePowerMeans

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletMeans GeneralLinearForms.Main.Top
open GeneralLinearForms.ProductsFromTransfers (HasResidueDegreeOne)

theorem deg_prime (w : Pl ℚ) : (Ideal.absNorm w.asIdeal).Prime ∧ ∀ n : ℕ, (n : 𝓞 ℚ) ∈ w.asIdeal ↔ Ideal.absNorm w.asIdeal ∣ n := by
  obtain ⟨e, he⟩ := rational_places_aux_one
  obtain ⟨p, rfl⟩ := e.surjective w
  rw [(he p).1]
  exact ⟨p.2, fun n => ((he p).2 n).1⟩

theorem rat_place_eq_of_prime_mem (p : Nat.Primes) (w w' : Pl ℚ) (h : ((p : ℕ) : 𝓞 ℚ) ∈ w.asIdeal) (h' : ((p : ℕ) : 𝓞 ℚ) ∈ w'.asIdeal) : w = w' := by
  obtain ⟨e, he⟩ := rational_places_aux_one
  obtain ⟨a, rfl⟩ := e.surjective w
  obtain ⟨b, rfl⟩ := e.surjective w'
  have ha := (Nat.prime_dvd_prime_iff_eq a.2 p.2).1 (((he a).2 p).1.1 h)
  have hb := (Nat.prime_dvd_prime_iff_eq b.2 p.2).1 (((he b).2 p).1.1 h')
  rw [show a = b from Subtype.ext (ha.trans hb.symm)]

variable {k : Type} [Field k] [NumberField k]

theorem deg_under (n : ℕ) (v : Pl k) : (n : 𝓞 k) ∈ v.asIdeal ↔ (n : 𝓞 ℚ) ∈ (v.under (𝓞 ℚ)).asIdeal := by
  show _ ↔ algebraMap (𝓞 ℚ) (𝓞 k) n ∈ v.asIdeal
  rw [map_natCast]

theorem log_mul_inv_le_of_sq_le (p x : ℝ) (hp : 0 < p) (h : p ^ 2 ≤ x) : Real.log x * x ^ (-1 : ℝ) ≤ 4 * p ^ (-(3 / 2) : ℝ) := by
  have h0 : 0 < x := lt_of_lt_of_le (by positivity) h
  have h1 := Real.log_le_rpow_div h0.le (show (0 : ℝ) < 1 / 4 by norm_num)
  have h2 : x ^ (-(3 / 4) : ℝ) = x ^ ((1 / 4) : ℝ) * x ^ (-1 : ℝ) := by
    rw [← Real.rpow_add h0]; norm_num
  have h3 : x ^ (-(3 / 4) : ℝ) ≤ p ^ (-(3 / 2) : ℝ) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) h (by norm_num)).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]; norm_num
  calc _ ≤ _ := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg h0.le _)
    _ = 4 * x ^ (-(3 / 4) : ℝ) := by rw [h2]; ring
    _ ≤ _ := by linarith

theorem deg_small (φ : Pl k → ℂ) (h : Bd φ) (z : ∀ v, HasResidueDegreeOne ℚ v → φ v = 0) : HasDirichletMean₂ φ 0 := by
  obtain ⟨C, hC⟩ := h
  have hb : Summable fun m : ℕ => |C| * (4 * (m : ℝ) ^ (-(3 / 2) : ℝ)) :=
    ((Real.summable_nat_rpow.2 (by norm_num)).mul_left 4).mul_left _
  refine hasDirichletMean_zero_of_summable (Proofs₂.SeparationPrimePowerMeans.sm k (fun v => Ideal.absNorm (v.under (𝓞 ℚ)).asIdeal) (fun v => (deg_prime _).1)
    (fun v => (deg_under _ v).2 (((deg_prime _).2 _).2 dvd_rfl)) _ hb (fun m => by positivity) _
    (fun v => mul_nonneg (norm_nonneg _) (dirichletMeanWeight_nonneg 1 v)) fun v => ?_)
  by_cases hv : HasResidueDegreeOne ℚ v
  · rw [z v hv, norm_zero, zero_mul]; positivity
  · refine mul_le_mul ((hC v).trans (le_abs_self C)) ?_ (dirichletMeanWeight_nonneg 1 v) (abs_nonneg C)
    obtain ⟨f0, e⟩ := (numberFieldPlaces_aux_holds ℚ k).2.2 v
    have h2 := (numberFieldPlaces_residueCard_holds ℚ).1 (v.under (𝓞 ℚ))
    refine log_mul_inv_le_of_sq_le (q (v.under (𝓞 ℚ))) (q v) (by linarith) ?_
    rw [e]
    refine pow_le_pow_right₀ (by linarith) ?_
    unfold HasResidueDegreeOne at hv
    omega

theorem s_deg : St_deg := by
  intro _ k _ _
  have pt := s_RecurrencesAndSeparation_St_pt ℚ k
  have fs := fun w => (s_RecurrencesAndSeparation_St_fs ℚ k w).1
  refine ⟨fun v => ⟨?_, pt.2.2.1 v, fun h => ?_⟩, fun p w h v => ?_, fun w => ⟨(fs w).toFinset, ?_, by simp⟩, fun P h => ?_, fun P h => ?_,
    fun P h => ?_, fun φ h z => ?_, ?_⟩
  · rw [primeDegreeK, (pt.2.1 v).1, ArithmeticFunction.cardFactors_apply_prime_pow (deg_prime _).1]
  · rw [(pt.2.1 v).1, show v.asIdeal.inertiaDeg (𝓞 ℚ) = 1 from h, pow_one]
    exact (deg_prime _).1
  · rw [deg_under]
    exact ⟨fun h' => rat_place_eq_of_prime_mem p _ _ h' h, fun e => e ▸ h⟩
  · refine Proofs₂.SeparationPrimePowerMeans.cnt k _ (deg_prime w).1 _ fun v hv => ?_
    rw [deg_under, show v.under (𝓞 ℚ) = w by simpa using hv]
    exact ((deg_prime _).2 _).2 dvd_rfl
  · obtain ⟨e, he⟩ := rational_places_aux_one
    filter_upwards [e.injective.tendsto_cofinite.eventually h] with p hp w hw
    rwa [rat_place_eq_of_prime_mem p w (e p) hw (((he p).2 p).1.2 dvd_rfl)]
  · exact (Tendsto.cofinite_of_finite_preimage_singleton (f := fun v : Pl k => v.under (𝓞 ℚ)) fun w => fs w).eventually h
  · refine eventually_cofinite.2 (((eventually_cofinite.1 h).image fun v => v.under (𝓞 ℚ)).subset fun w hw => ?_)
    simp only [Set.mem_setOf_eq, not_forall] at hw
    obtain ⟨v, e, hv⟩ := hw
    exact ⟨v, hv, e⟩
  · have e : φ =ᶠ[cofinite] fun v => if HasResidueDegreeOne ℚ v then 0 else φ v := z.mono fun v hv => by
      by_cases h1 : HasResidueDegreeOne ℚ v
      · simp [h1, hv h1]
      · simp [h1]
    exact hasDirichletMean_congr_cofinite (bounded_congr_cofinite h e) e.symm (deg_small _ (bounded_congr_cofinite h e) fun v hv => if_pos hv)
  · exact frequently_cofinite_iff_infinite.2 ((infinitely_many_prime_norm_places k).mono fun v hv => pt.2.2.1 v hv)

end GeneralLinearForms.LanglandsGroupStatements
