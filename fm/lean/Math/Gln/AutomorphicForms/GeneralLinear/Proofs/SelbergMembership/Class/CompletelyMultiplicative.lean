import Gln.AutomorphicForms.GeneralLinear.SelbergClass.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.DirichletConvolution.ConvolutionBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SelbergMembership_cls
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SelbergMembership

open ArithmeticFunction Nat.Primes EulerProduct LSeries

def cm (z : ℕ → ℂ) : ℕ →*₀ ℂ where
  toFun n := if n = 0 then 0 else (n.primeFactorsList.map z).prod
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [if_neg (mul_ne_zero hm hn), if_neg hm, if_neg hn, ((Nat.perm_primeFactorsList_mul hm hn).map z).prod_eq, List.map_append, List.prod_append]

lemma cm_p (z : ℕ → ℂ) {p : ℕ} (hp : p.Prime) : cm z p = z p := by
  show (if p = 0 then 0 else (p.primeFactorsList.map z).prod) = z p
  rw [if_neg hp.ne_zero, Nat.primeFactorsList_prime hp]; simp

lemma norm_prod_map_le_one (z : ℕ → ℂ) (hz : ∀ p, ‖z p‖ ≤ 1) (l : List ℕ) : ‖(l.map z).prod‖ ≤ 1 := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.prod_cons, norm_mul]; exact mul_le_one₀ (hz a) (norm_nonneg _) ih

lemma cm_le (z : ℕ → ℂ) (hz : ∀ p, ‖z p‖ ≤ 1) (n : ℕ) : ‖cm z n‖ ≤ 1 := by
  show ‖if n = 0 then 0 else (n.primeFactorsList.map z).prod‖ ≤ 1
  split_ifs
  · simp
  · exact norm_prod_map_le_one z hz _

variable (χ : ℕ →*₀ ℂ) (hχ : ∀ n, ‖χ n‖ ≤ 1) {s : ℂ}

def sm (hs : s ≠ 0) : ℕ →*₀ ℂ where
  toFun n := χ n * (n : ℂ) ^ (-s)
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by
    have := (riemannZetaSummandHom hs).map_mul m n
    simp only [riemannZetaSummandHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk] at this
    rw [this, map_mul]; ring

include hχ in
lemma summable_norm_summand (hs : 1 < s.re) : Summable fun n => ‖sm χ (ne_zero_of_one_lt_re hs) n‖ := by
  refine (summable_riemannZetaSummand hs).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  show ‖χ n * (n : ℂ) ^ (-s)‖ ≤ ‖(n : ℂ) ^ (-s)‖
  rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hχ n)

lemma tsum_summand_eq_LSeries (hs : 1 < s.re) : ∑' n, sm χ (ne_zero_of_one_lt_re hs) n = LSeries χ s := by
  refine tsum_congr fun n => ?_
  show χ n * (n : ℂ) ^ (-s) = _
  rw [LSeries.term_of_ne_zero' (ne_zero_of_one_lt_re hs), cpow_neg, div_eq_mul_inv]

include hχ in
lemma cm_prod (hs : 1 < s.re) : HasProd (fun p : Nat.Primes => (1 - χ p * (p : ℂ) ^ (-s))⁻¹) (LSeries χ s) := by
  rw [← tsum_summand_eq_LSeries χ hs]
  have := eulerProduct_completely_multiplicative_hasProd (f := sm χ (ne_zero_of_one_lt_re hs)) (summable_norm_summand χ hχ hs)
  exact this

include hχ in
lemma b_le (n : ℕ) : ‖χ n * Λ n / Real.log n‖ ≤ 1 := by
  rw [norm_div, norm_mul, norm_real, norm_real, Real.norm_of_nonneg vonMangoldt_nonneg, Real.norm_of_nonneg (Real.log_natCast_nonneg n)]
  refine div_le_one_of_le₀ ?_ (Real.log_natCast_nonneg n)
  exact (mul_le_of_le_one_left vonMangoldt_nonneg (hχ n)).trans vonMangoldt_le_log

include hχ in
lemma cm_log (hs : 1 < s.re) :
    ∑' p : Nat.Primes, -log (1 - χ p * p ^ (-s)) = LSeries (fun n ↦ χ n * Λ n / Real.log n) s := by
  have hpow_le (p : Nat.Primes) : ‖χ p * (p : ℂ) ^ (-s)‖ < 1 := by
    grw [norm_mul, hχ, norm_natCast_cpow_of_pos (mod_cast p.prop.pos), neg_re, one_mul]
    apply Real.rpow_lt_one_of_one_lt_of_neg (mod_cast p.prop.one_lt) (by linarith)
  rw [tsum_congr (fun p ↦ (hasSum_taylorSeries_neg_log' (hpow_le p)).tsum_eq.symm),
    LSeries_def₀ (by simp)]
  let f : ℕ → ℂ := fun n ↦ χ n * Λ n / Real.log n * ((n : ℂ) ^ (-s))
  calc
    _ = ∑' (p : Nat.Primes) (k : ℕ), (χ (p ^ (k + 1)) * ((p ^ (k + 1) : ℕ) : ℂ) ^ (-s)) *
          Λ (p ^ (k + 1)) / Real.log (p ^ (k + 1)) := by
      refine tsum_congr fun p ↦ tsum_congr fun k ↦ ?_
      have : Complex.log p ≠ 0 := mod_cast p.prop.log_ne_zero
      simp [mul_pow, ← cpow_nat_mul, ← natCast_cpow_natCast_mul, vonMangoldt_apply_pow,
        vonMangoldt_apply_prime p.2, field]
    _ = ∑' n : {n : ℕ // IsPrimePow n}, f n := by
      rw [← tsum_primes_pow_eq]
      · exact tsum_congr fun p ↦ tsum_congr fun k ↦ (by unfold f; simp; ring)
      · apply Summable.comp_injective _ Subtype.coe_injective (f := f)
        refine Summable.of_norm_bounded (summable_riemannZetaSummand hs) fun n => ?_
        show ‖χ n * Λ n / Real.log n * ((n : ℂ) ^ (-s))‖ ≤ ‖(n : ℂ) ^ (-s)‖
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (b_le χ hχ n)
    _ = _ := by
      simp only [div_eq_mul_inv _ (_ ^ _), ← cpow_neg]
      suffices (Function.support f) ⊆ {n | IsPrimePow n} from
        tsum_subtype_eq_of_support_subset this
      intro n hn
      contrapose! hn
      simp [f, vonMangoldt_eq_zero_iff.mpr hn]

include hχ in
lemma cm_exp (hs : 1 < s.re) : exp (LSeries (fun n ↦ χ n * Λ n / Real.log n) s) = LSeries χ s := by
  rw [← cm_log χ hχ hs, ← tsum_summand_eq_LSeries χ hs]
  have := exp_tsum_primes_log_eq_tsum (f := sm χ (ne_zero_of_one_lt_re hs)) (summable_norm_summand χ hχ hs)
  exact this

end GeneralLinearForms.Proofs₂.SelbergMembership_cls
