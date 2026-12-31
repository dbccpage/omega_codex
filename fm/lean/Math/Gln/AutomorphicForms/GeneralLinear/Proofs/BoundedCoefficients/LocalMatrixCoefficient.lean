import Gln.AutomorphicForms.GeneralLinear.Proofs.BoundedCoefficients.RayGrowth
import Gln.AutomorphicForms.GeneralLinear.Proofs.FiniteTemperedness.Coefficients.OpenStabilizer
import Gln.AutomorphicForms.GeneralLinear.Proofs.HarishChandraFunction.SquareIntegrableCoefficients
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LaurentExpansion.DeterminantUnit

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal NNReal Topology Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.BoundedCoefficients_end
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.BoundedCoefficients
open GeneralLinearForms.GodementJacquet.MatrixCoefficientContinuity (MatrixCoefficientIntegrand matrixCoefficientIntegrand_mk continuous_matrixCoefficientIntegrand)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem cj (A : AdeleComponentProperties k) (v : Pl k) : Continuous (finitePlaceEmbedding v : _ → G k n) := Continuous.units_map _ (by
  show Continuous fun g : Matrix (Fin n) (Fin n) (v.adicCompletion k) => (1 + (g - 1).map (ev v) : Matrix (Fin n) (Fin n) (Ad k))
  exact continuous_const.fun_add ((continuous_id.fun_sub continuous_const).matrix_map (A.cont.2.2 v).2))

variable [AdeleTopologyProperties k]
def cf (v : Pl k) (ψ : G k n → ℂ) (h : GL (Fin n) (v.adicCompletion k)) : ℂ := ip (fun g => ψ (g * finitePlaceEmbedding v h)) ψ

variable (ipT : ClassAdmissibility.ClassInnerProductProperties) (clX : ClassAdmissibility.ClassRightTranslate) {v : Pl k} {f : Form k} {ψ : G k f.n → ℂ} (hψ : InCuspidalClass f ψ)
include ipT hψ

theorem norm_matrixCoeff_inv (h) : ‖cf v ψ h⁻¹‖ = ‖cf v ψ h‖ := by
  rw [cf, cf, (ipT k f ψ ψ hψ hψ).2.1, map_inv, inv_inv, ← norm_conj, ip, ip, ← integral_conj]
  simp [mul_comm]

theorem sum_mul_matrixCoeff_eq_inner {ι : Type} (s : Finset ι) (a : ι → ℂ) (x : ι → GL (Fin f.n) (v.adicCompletion k)) :
    ∑ i ∈ s, a i * cf v ψ (x i) = ip (fun g => ∑ i ∈ s, a i * ψ (g * finitePlaceEmbedding v (x i))) ψ := by
  simp only [cf, ip, ← integral_const_mul, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ fun i _ => ((ipT k f ψ ψ hψ hψ).1 _).const_mul _]

include clX in
theorem matrixCoeff_mul_left_of_fixed (x h) (hx : ∀ g, ψ (g * finitePlaceEmbedding v x) = ψ g) : cf v ψ (x * h) = cf v ψ h := by
  have := (ipT k f _ ψ (clX k f ψ (finitePlaceEmbedding v h) hψ) hψ).2.1 (finitePlaceEmbedding v x)
  have e : (fun g => ψ (g * (finitePlaceEmbedding v x)⁻¹)) = ψ := funext fun g => by rw [← hx, inv_mul_cancel_right]
  rw [e] at this
  simpa only [cf, map_mul, mul_assoc] using this

include clX in
theorem step (bas : St_bas) (hm : St_mat) (hr : IwahoriForms.St_res) {i : ℕ} (hi : i ≤ f.n) {c : ℂ} (hU : IsUOperatorEigenfunction v i ψ c) :
    ∃ ϖ, Unif v ϖ ∧ ∀ j : ℕ, ‖c‖ ^ j * ‖ip ψ ψ‖ = (q v ^ (i * (f.n - i))) ^ j * ‖cf v ψ (blockScalarDiagonal i (ϖ ^ j))‖ := by
  obtain ⟨-, hu, ϖ, hϖ, h⟩ := hU
  obtain ⟨r0, r1, -⟩ := hr k v
  let _ := Fintype.ofFinite (𝓞 k ⧸ v.asIdeal)
  have hq := TorusLaurentExpansion.q_gt v
  have w1 : ‖ϖ.val‖ ≤ 1 := by rw [TorusLaurentExpansion.nrm_unif bas v hϖ]; exact inv_le_one_of_one_le₀ hq.le
  have cd : (Fintype.card (Blk f.n i → 𝓞 k ⧸ v.asIdeal) : ℝ) = q v ^ (i * (f.n - i)) := by
    rw [Fintype.card_fun, card_blk hi, q, Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]; simp
  refine ⟨ϖ, hϖ, fun j => ?_⟩
  induction j with
  | zero =>
    have : (blockScalarDiagonal i (ϖ ^ 0) : GL (Fin f.n) _) = 1 := Units.ext (by simp [blockScalarDiagonal])
    rw [this]; simp [cf]
  | succ j ih =>
    have e := sum_mul_matrixCoeff_eq_inner ipT hψ Finset.univ (fun _ => 1) fun b : Blk f.n i → 𝓞 k ⧸ v.asIdeal => blockScalarDiagonal i (ϖ ^ j) * (uni (fun p => algebraMap (𝓞 k) _ (b p).out) * blockScalarDiagonal i ϖ)
    have e1 : ∀ b : Blk f.n i → 𝓞 k ⧸ v.asIdeal, cf v ψ (blockScalarDiagonal i (ϖ ^ j) * (uni (fun p => algebraMap (𝓞 k) _ (b p).out) * blockScalarDiagonal i ϖ)) = cf v ψ (blockScalarDiagonal i (ϖ ^ (j + 1))) := fun b => by
      rw [← mul_assoc, blockScalar_mul_blockUnipotent, mul_assoc, pow_succ ϖ, TorusLaurentExpansion.partialScalar_mul₅ hm]
      refine matrixCoeff_mul_left_of_fixed ipT clX hψ _ _ (hu fun p => ⟨_, ((bas k).nrm v _).1.1 ?_⟩)
      rw [norm_mul, Units.val_pow_eq_pow_val, norm_pow]
      exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) w1) (norm_nonneg _) (r1 _)
    have e2 := sum_mul_matrixCoeff_eq_inner ipT hψ (Finset.univ : Finset Unit) (fun _ => c) fun _ => blockScalarDiagonal i (ϖ ^ j)
    have e3 := fun g => h (g * finitePlaceEmbedding v (blockScalarDiagonal i (ϖ ^ j)))
    simp only [finsum_eq_sum_of_fintype] at e3
    simp only [e1, one_mul, map_mul (finitePlaceEmbedding v) (blockScalarDiagonal i (ϖ ^ j)), ← mul_assoc _ (finitePlaceEmbedding v (blockScalarDiagonal i (ϖ ^ j))), e3, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at e
    simp only [Finset.univ_unique, Finset.sum_singleton] at e2
    have e4 := congrArg norm (e.trans e2.symm)
    rw [norm_mul, norm_mul, Complex.norm_natCast, cd] at e4
    rw [pow_succ', mul_assoc, ih, pow_succ, mul_assoc, e4]; ring

omit ipT hψ

theorem main : BoundedCoefficients.ExistsFinitePlaceXiFunction → BoundedCoefficients.St_coef → ClassAdmissibility.ClassInnerProductProperties → ClassAdmissibility.ClassRightTranslate → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → IwahoriForms.St_res → LocalZetaFunction.LevelIffLocalLevel → ConverseTheoremPreliminaries.SliceMeasureIntegration → KernelsHeckeCharacters.St_sa2 → GodementJacquet.St_coef → BoundedCoefficients.St_end := by
  intro xiQ coef ipT clX bas cmp mat res levj slz sa2 hcoef k _ _ _ v m δ φ₀ hφ ψ δ0 hP hψ
  obtain ⟨Ξ, hΞ⟩ := xiQ k v m
  have C := cmp k (m + 1)
  have hB := coef k v m δ φ₀ hφ ψ Ξ (cf v ψ) δ0 hP hψ hΞ (fun μ h => by
    have inj : Function.Injective (finitePlaceEmbedding v : GL (Fin (m + 1)) _ → G k (m + 1)) := fun a b h => by rw [← (C.jF v a).2.1, h, (C.jF v b).2.1]
    have e : ∀ g, ∑ x ∈ μ.support, μ x * ψ (g * finitePlaceEmbedding v x) = 0 := fun g => by
      have := congrFun h g
      unfold LocalZetaFunction.aJ act at this
      rwa [Finsupp.sum_mapDomain_index_inj inj] at this
    refine (sum_mul_matrixCoeff_eq_inner ipT hψ μ.support μ fun x => x).trans ?_
    simp only [e, ip, zero_mul, integral_zero]) (by
    obtain ⟨H, oH, hH⟩ := FiniteTemperedness_coef.stab (v := v) bas cmp levj hψ 1
    filter_upwards [oH.mem_nhds H.one_mem] with x hx h
    exact matrixCoeff_mul_left_of_fixed ipT clX hψ x h fun g => by simpa using hH x hx 1 g)
  refine ⟨fun hδ => ?_, fun i c i0 hi hU => ?_⟩
  · obtain ⟨μ, c, hμ1, hμ2, hμ⟩ := HarishChandraFunction_l2c.prob slz sa2 k (m + 1) m.succ_pos
    obtain ⟨l, hl1, hl2, -⟩ := hcoef k (m + 1) ψ μ hψ.1 hμ1 hμ2
    refine ⟨μ, hμ1, hμ2, fun ν hν p hp => ?_⟩
    have d1 : 0 < 1 - 2 * δ := by linarith
    rw [div_lt_iff₀ d1] at hp
    have p0 : 0 < p := by by_contra hn; nlinarith
    have e1 : p * ((p * (1 - 2 * δ) - 2) / (4 * p)) = (p * (1 - 2 * δ) - 2) / 4 := by field_simp
    have e0 : 0 < (p * (1 - 2 * δ) - 2) / (4 * p) := div_pos (by linarith) (by linarith)
    generalize (p * (1 - 2 * δ) - 2) / (4 * p) = ε at e0 e1
    have hL := hΞ.lp p (δ + ε) (by linarith) (by by_contra hn; nlinarith) (by nlinarith) ν hν
    obtain ⟨B, hC⟩ := hB (δ + ε) (by linarith)
    have : BorelSpace (GeneralLinearGroup.det : GL (Fin (m + 1)) (v.adicCompletion k) →* _).ker := ⟨rfl⟩
    have e : ∀ h : G k (m + 1), ∫ y, ψ (y.out⁻¹ * h) * star (ψ y.out⁻¹) ∂μ = c * ip (fun g => ψ (g * h)) ψ := fun h => by
      have := hμ (MatrixCoefficientIntegrand ψ h) (continuous_matrixCoefficientIntegrand hψ.1 h)
      simp only [matrixCoefficientIntegrand_mk hψ.1, inv_inv] at this
      exact this
    refine hL.of_le_mul (c := |c| * |B|) ?_ (ae_of_all _ fun h => ?_)
    · simp only [← hl1]
      exact (hl2.comp ((cj (bas k) v).comp continuous_subtype_val)).aestronglyMeasurable
    · rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc, Real.norm_eq_abs, ← abs_mul, Nat.cast_one, one_mul]
      exact mul_le_mul_of_nonneg_left ((hC h.1).trans (le_abs_self _)) (abs_nonneg _)
  have hi' : i ≤ m + 1 := by omega
  obtain ⟨ϖ, hϖ, hs⟩ := step ipT clX hψ bas mat res hi' hU
  have hq := TorusLaurentExpansion.q_gt v
  have q0 : 0 < q v := by linarith
  have A0 := norm_pos_iff.2 (ipT k _ ψ ψ hψ hψ).2.2
  have nw : ∀ j : ℕ, ‖(ϖ ^ j).val‖ = (q v ^ j)⁻¹ := fun j => by rw [Units.val_pow_eq_pow_val, norm_pow, TorusLaurentExpansion.nrm_unif bas v hϖ, inv_pow]
  have nw' : ∀ j : ℕ, ‖(ϖ ^ j)⁻¹.val‖ = q v ^ j := fun j => by rw [Units.val_inv_eq_inv_val, norm_inv, nw, inv_inv]
  have q1 : ∀ j : ℕ, 1 ≤ q v ^ j := fun j => one_le_pow₀ hq.le
  have dd : ∀ z : (v.adicCompletion k)ˣ, (blockScalarDiagonal i z : GL (Fin (m + 1)) _) = dg (td (m + 1) i z) := (mat _ _).dg.2.2.1 i
  have pw : ∀ (j : ℕ) (x : ℝ), ((q v ^ j)⁻¹) ^ x = (q v ^ (-x)) ^ j := fun j x => by
    rw [← inv_pow, ← Real.rpow_pow_comm (by positivity), Real.inv_rpow q0.le, Real.rpow_neg q0.le]
  have b1 := ray hΞ.p _ (N := (i * (m + 1 - i) : ℕ)) (s := i) (c := ‖c‖) δ0 hB q0 A0 (fun j => td (m + 1) i (ϖ ^ j)) 1 (fun j => by
      rw [← pw, ← nw, ← dh_td_eq_norm_rpow hi']; rfl) (fun j => (nd_dg_td_le hi' (ϖ ^ j) le_rfl (by rw [nw]; exact inv_le_one_of_one_le₀ (q1 j))).trans (le_of_eq (by
      rw [nw, one_pow, inv_pow, one_div, inv_inv, Real.rpow_natCast, pow_right_comm])))
    fun j => by rw [Real.rpow_natCast, ← dd]; exact hs j
  have b2 := ray hΞ.p _ (N := (i * (m + 1 - i) : ℕ)) (s := (m + 1 - i : ℕ)) (c := ‖c‖) δ0 hB q0 A0 (fun j => td (m + 1) i (ϖ ^ j)⁻¹) Fin.revPerm (fun j => by
      rw [← pw, ← nw, ← dh_td_inv_rev_eq_norm_rpow hi']) (fun j => (nd_dg_td_le hi' (ϖ ^ j)⁻¹ (q1 j) (nw' j).le).trans (le_of_eq (by
      rw [nw', Real.rpow_natCast, pow_right_comm _ (m + 1 - i), pow_sub₀ _ (by positivity) hi', div_eq_mul_inv])))
    fun j => by
      have : (blockScalarDiagonal i (ϖ ^ j)⁻¹ : GL (Fin (m + 1)) _) = (blockScalarDiagonal i (ϖ ^ j))⁻¹ := Units.ext rfl
      rw [Real.rpow_natCast, ← dd, this, norm_matrixCoeff_inv ipT hψ]; exact hs j
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul q0.le, ← Real.rpow_add q0, one_div, inv_mul_eq_div]
  rcases min_choice i (m + 1 - i) with h | h <;> rw [h]
  exacts [b1, b2]

end GeneralLinearForms.Proofs₂.BoundedCoefficients_end
