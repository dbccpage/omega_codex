import Gln.ForMathlib.NumberTheory.NumberField.IdealCount
import Gln.ForMathlib.NumberTheory.NumberField.IdealFactorization
import Gln.ForMathlib.NumberTheory.HeckeCharacter.Defs
import Gln.ForMathlib.NumberTheory.LSeries.EulerProductMonomials

noncomputable section
namespace HeckeLFunction
open NumberField IsDedekindDomain AlgebraicNumberTheory AnalyticNumberTheory
open HeckeCharacter
open scoped Classical nonZeroDivisors

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [NumberField K]

theorem summable_absNorm_rpow_neg (σ : ℝ) (hσ : 1 < σ) :
    Summable fun J : Ideal (𝓞 K) => (Ideal.absNorm J : ℝ) ^ (-σ) := by
  have h : Summable fun I : (Ideal (𝓞 K))⁰ => (Ideal.absNorm I.1 : ℝ) ^ (-σ) :=
    (summable_and_tsum_absNorm_rpow_eq_dedekindZeta σ hσ).1
  refine (Subtype.val_injective.summable_iff fun J hJ => ?_).1 h
  have : J = 0 := by
    by_contra h0
    exact hJ ⟨⟨J, mem_nonZeroDivisors_iff_ne_zero.2 h0⟩, rfl⟩
  simp [this, Real.zero_rpow (by linarith : -σ ≠ 0)]

theorem norm_mul_absNorm_cpow_neg_lt_one (v : NonzeroPrime K) {c s : ℂ} (hc : ‖c‖ ≤ 1) (hs : 1 < s.re) :
    ‖c * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ < 1 := by
  have h2 : (2 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := two_le_primeNorm v
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by exact_mod_cast (lt_of_lt_of_le two_pos h2)), Complex.neg_re]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) hc)
    (Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith))

theorem one_sub_mul_absNorm_cpow_neg_ne_zero (v : NonzeroPrime K) {c s : ℂ} (hc : ‖c‖ ≤ 1) (hs : 1 < s.re) :
    1 - c * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) ≠ 0 := fun h =>
  (norm_mul_absNorm_cpow_neg_lt_one v hc hs).ne (by rw [← sub_eq_zero.1 h, norm_one])

def idealTerm (ψ : Ideal (𝓞 K) →*₀ ℂ) (s : ℂ) : Ideal (𝓞 K) →*₀ ℂ where
  toFun J := ψ J * (Ideal.absNorm J : ℂ) ^ (-s)
  map_zero' := by rw [map_zero, zero_mul]
  map_one' := by rw [map_one, map_one, Nat.cast_one, Complex.one_cpow, one_mul]
  map_mul' A B := by
    rw [map_mul, map_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    ring

theorem idealTerm_apply (ψ : Ideal (𝓞 K) →*₀ ℂ) (s : ℂ) (J : Ideal (𝓞 K)) :
    idealTerm ψ s J = ψ J * (Ideal.absNorm J : ℂ) ^ (-s) := rfl

theorem norm_idealTerm_le (ψ : Ideal (𝓞 K) →*₀ ℂ) (h : ∀ J, ‖ψ J‖ ≤ 1) {s : ℂ} {σ : ℝ} (hσ : 1 < σ)
    (hs : σ ≤ s.re) (J : Ideal (𝓞 K)) : ‖idealTerm ψ s J‖ ≤ (Ideal.absNorm J : ℝ) ^ (-σ) := by
  rcases eq_or_ne J 0 with rfl | hJ
  · rw [map_zero, norm_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hn : 0 < Ideal.absNorm J := absNorm_pos_of_ne_bot hJ
  rw [idealTerm_apply, norm_mul, Complex.norm_natCast_cpow_of_pos hn, Complex.neg_re]
  refine (mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (h J)).trans ?_
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)

theorem summable_norm_idealTerm (ψ : Ideal (𝓞 K) →*₀ ℂ) (h : ∀ J, ‖ψ J‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    Summable fun J => ‖idealTerm ψ s J‖ :=
  (summable_absNorm_rpow_neg s.re hs).of_nonneg_of_le (fun _ => norm_nonneg _) fun J => norm_idealTerm_le ψ h hs le_rfl J

theorem hasSum_LSeries_normCoeff (ψ : Ideal (𝓞 K) →*₀ ℂ) (h : ∀ J, ‖ψ J‖ ≤ 1) (s : ℂ) (hs : 1 < s.re) :
    LSeriesSummable (normCoeff ψ) s ∧
      HasSum (fun J : Ideal (𝓞 K) => ψ J * (Ideal.absNorm J : ℂ) ^ (-s)) (LSeries (normCoeff ψ) s) := by
  have hsum := (summable_norm_idealTerm ψ h hs).of_norm.hasSum
  have h2 := hasSum_normCoeff_mul (g := fun n => (n : ℂ) ^ (-s)) hsum
  simp only [← LSeries.term_def₀ (normCoeff_zero ψ)] at h2
  exact ⟨h2.summable, by rwa [LSeries, h2.tsum_eq]⟩

theorem hasProd_idealTerm_and_norm_inv_le (ψ : Ideal (𝓞 K) →*₀ ℂ) (h : ∀ J, ‖ψ J‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v : NonzeroPrime K => (1 - idealTerm ψ s v.asIdeal)⁻¹) (LSeries (normCoeff ψ) s) ∧ LSeries (normCoeff ψ) s ≠ 0 ∧
      ‖(LSeries (normCoeff ψ) s)⁻¹‖ ≤ Real.exp (∑' v : NonzeroPrime K, ‖idealTerm ψ s v.asIdeal‖) := by
  have hm : ∀ f, expMonomial (fun v : NonzeroPrime K => idealTerm ψ s v.asIdeal) f = idealTerm ψ s (idealOfExponents f) := fun f => by
    simp [expMonomial, idealOfExponents, map_finsuppProd]
  have hS : Summable fun f => ‖expMonomial (fun v : NonzeroPrime K => idealTerm ψ s v.asIdeal) f‖ :=
    ((summable_norm_idealTerm ψ h hs).comp_injective idealOfExponents_injective).congr fun f => by simp [hm]
  have e : ∑' f, expMonomial (fun v : NonzeroPrime K => idealTerm ψ s v.asIdeal) f = LSeries (normCoeff ψ) s := by
    simp only [hm]
    rw [idealOfExponents_injective.tsum_eq, ← (hasSum_LSeries_normCoeff ψ h s hs).2.tsum_eq]
    · rfl
    intro J hJ
    exact (exists_eq_idealOfExponents J fun e => hJ (by rw [e, map_zero])).imp fun _ => Eq.symm
  exact e ▸ hasProd_tsum_expMonomial _ hS

theorem hasProd_LSeries_normCoeff (ψ : Ideal (𝓞 K) →*₀ ℂ) (h : ∀ J, ‖ψ J‖ ≤ 1) (s : ℂ) (hs : 1 < s.re) :
    HasProd (fun v : NonzeroPrime K => (1 - ψ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹) (LSeries (normCoeff ψ) s) ∧ LSeries (normCoeff ψ) s ≠ 0 :=
  have e := hasProd_idealTerm_and_norm_inv_le ψ h hs
  ⟨e.1, e.2.1⟩

theorem exists_bounds_LSeries_normCoeff (σ : ℝ) (hσ : 1 < σ) : ∃ C : ℝ, 0 < C ∧ ∀ ψ : Ideal (𝓞 K) →*₀ ℂ, (∀ J, ‖ψ J‖ ≤ 1) → ∀ s : ℂ, σ ≤ s.re →
    C⁻¹ ≤ ‖LSeries (normCoeff ψ) s‖ ∧ ‖LSeries (normCoeff ψ) s‖ ≤ C := by
  have hS := summable_absNorm_rpow_neg (K := K) σ hσ
  refine ⟨Real.exp (∑' J : Ideal (𝓞 K), (Ideal.absNorm J : ℝ) ^ (-σ)), Real.exp_pos _, fun ψ h s hs => ⟨?_, ?_⟩⟩
  · obtain ⟨-, hne, hb⟩ := hasProd_idealTerm_and_norm_inv_le ψ h (hσ.trans_le hs)
    rw [norm_inv] at hb
    rw [inv_le_comm₀ (Real.exp_pos _) (norm_pos_iff.2 hne)]
    refine hb.trans (Real.exp_le_exp.2 ?_)
    exact Summable.tsum_le_tsum_of_inj _ (fun v w hvw => HeightOneSpectrum.ext hvw)
      (fun J _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) (fun v => norm_idealTerm_le ψ h hσ hs _)
      ((summable_norm_idealTerm ψ h (hσ.trans_le hs)).comp_injective fun v w hvw => HeightOneSpectrum.ext hvw) hS
  · exact (((hasSum_LSeries_normCoeff ψ h s (hσ.trans_le hs)).2.tsum_eq).symm ▸ tsum_of_norm_bounded hS.hasSum
      fun J => norm_idealTerm_le ψ h hσ hs J).trans (by linarith [Real.add_one_le_exp (∑' J : Ideal (𝓞 K), (Ideal.absNorm J : ℝ) ^ (-σ))])

theorem LSeries_normCoeff_eq_mul_prod_of_eq_on_coprime {m : Ideal (𝓞 K)} {ψ ψ' : Ideal (𝓞 K) →*₀ ℂ} (hm : m ≠ ⊥)
    (hb : ∀ J, ‖ψ J‖ ≤ 1) (hb' : ∀ J, ‖ψ' J‖ ≤ 1) (h0 : ∀ J, ¬ IsCoprime J m → ψ J = 0)
    (h : ∀ J, IsCoprime J m → ψ' J = ψ J) (s : ℂ) (hs : 1 < s.re) :
    LSeries (normCoeff ψ) s = LSeries (normCoeff ψ') s *
      ∏ v ∈ (Ideal.finite_factors hm).toFinset, (1 - ψ' v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := by
  set S := (Ideal.finite_factors hm).toFinset with hS
  set g : NonzeroPrime K → ℂ := fun v => if v ∈ S then 1 - ψ' v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) else 1
  have hg : HasProd g (∏ v ∈ S, g v) := hasProd_prod_of_ne_finset_one fun v hv => if_neg hv
  rw [← Finset.prod_congr rfl fun v (hv : v ∈ S) => show g v = _ from if_pos hv]
  refine (hasProd_LSeries_normCoeff ψ hb s hs).1.unique ?_
  convert! ((hasProd_LSeries_normCoeff ψ' hb' s hs).1).mul hg using 2 with v
  simp only [g, hS, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  split_ifs with hv
  · simp [h0 _ fun hc => (isCoprime_asIdeal_iff_not_dvd v m).1 hc hv,
      inv_mul_cancel₀ (one_sub_mul_absNorm_cpow_neg_ne_zero v (hb' _) hs)]
  · rw [mul_one, h _ ((isCoprime_asIdeal_iff_not_dvd v m).2 hv)]

end HeckeLFunction
