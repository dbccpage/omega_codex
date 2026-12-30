import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.RamanujanTau
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RiemannHypothesis.CompletionZeros
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.Main
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Theorem
import Gln.GaussianModel.AllRanks.Main

open Complex CongruenceSubgroup ModularForm RamanujanSelberg
open UpperHalfPlane hiding I
open scoped MatrixGroups Real

noncomputable section
namespace GeneralLinearForms.Examples₂.Ends
open GeneralLinearForms.SatakeSystemBackground RamanujanDeltaProperties

theorem natSqrt_mul (a b : ℕ) : rt (a * b) = rt a * rt b := by simp [rt]
theorem natSqrt_sq (a : ℕ) : rt a ^ 2 = a := by rw [rt, ← ofReal_pow, Real.sq_sqrt a.cast_nonneg]; simp
theorem natSqrt_ne_zero {a : ℕ} (h : a ≠ 0) : rt a ≠ 0 := fun e => h (by simpa [e] using (natSqrt_sq a).symm)

theorem zero : normalisedTau 0 = 0 := by simp [normalisedTau, tau_zero]
theorem one : normalisedTau 1 = 1 := by simp [normalisedTau, tau_one, rt]

variable {p : ℕ} (hp : p.Prime)
include hp

theorem first {n : ℕ} (h : ¬p ∣ n) : normalisedTau (p * n) = normalisedTau p * normalisedTau n := by
  have := s_tau.2.2 p n hp
  simp only [h, ite_false, add_zero] at this
  simp only [normalisedTau, natSqrt_mul, ← this]; ring

theorem second (n : ℕ) : normalisedTau (p * (p * n)) = normalisedTau p * normalisedTau (p * n) - normalisedTau n := by
  have := s_tau.2.2 p (p * n) hp
  simp only [dvd_mul_right, ite_true, Nat.mul_div_cancel_left _ hp.pos, ← natSqrt_sq p] at this
  have h := natSqrt_ne_zero hp.ne_zero
  simp only [normalisedTau, natSqrt_mul, eq_sub_of_add_eq this.symm, mul_pow, div_mul_eq_div_div]
  generalize rt n ^ 11 = r
  simp only [div_eq_mul_inv _ r]
  field_simp

theorem step (j n : ℕ) : normalisedTau (p ^ (j + 2) * n) = normalisedTau p * normalisedTau (p ^ (j + 1) * n) - normalisedTau (p ^ j * n) := by
  rw [show p ^ (j + 2) * n = p * (p * (p ^ j * n)) by ring, show p ^ (j + 1) * n = p * (p ^ j * n) by ring, second hp]

theorem step' (j : ℕ) : normalisedTau (p ^ (j + 2)) = normalisedTau p * normalisedTau (p ^ (j + 1)) - normalisedTau (p ^ j) := by simpa using step hp j 1

theorem pow_mul' {n : ℕ} (h : ¬p ∣ n) (j : ℕ) : normalisedTau (p ^ j * n) = normalisedTau (p ^ j) * normalisedTau n := by
  induction j using Nat.twoStepInduction with
  | zero => simp [one]
  | one => simpa using first hp h
  | more j a b => rw [step hp, step' hp, a, b]; ring

theorem pow_le (u : ∀ z ∈ two (normalisedTau p) 1, ‖z‖ = 1) (j : ℕ) : ‖normalisedTau (p ^ j)‖ ≤ j + 1 := by
  obtain ⟨α, β, a, b, h⟩ := exists_two (normalisedTau p) 1
  have hα := u α (by simp [h])
  have hβ := u β (by simp [h])
  have key (j : ℕ) : normalisedTau (p ^ (j + 1)) = α * normalisedTau (p ^ j) + β ^ (j + 1) := by
    induction j with
    | zero => simp [one, a]
    | succ j ih => rw [step' hp, ← a]; linear_combination β * ih + normalisedTau (p ^ j) * b
  induction j with
  | zero => simp [one]
  | succ j ih =>
    rw [key]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow, hα, hβ, one_pow]; push_cast; linarith

theorem loc_eq {x S : ℂ} (h : HasSum (fun j => normalisedTau (p ^ j) * x ^ j) S) : S = (eulerFactorPolynomial (two (normalisedTau p) 1) x)⁻¹ := by
  obtain ⟨α, β, a, b, e⟩ := exists_two (normalisedTau p) 1
  have h1 := (hasSum_nat_add_iff' 1).2 h
  have h2 := (hasSum_nat_add_iff' 2).2 h
  have h3 := (h1.mul_left (normalisedTau p * x)).sub (h.mul_left (x ^ 2))
  have h4 := h2.unique (by convert h3 using 2 with j; rw [step' hp]; ring)
  simp [Finset.sum_range_succ, one] at h4
  refine eq_inv_of_mul_eq_one_left ?_
  simp only [e, eulerFactorPolynomial, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton]
  linear_combination h4 - S * x * a + S * x ^ 2 * b

omit hp

theorem mul {a b : ℕ} (h : a.Coprime b) : normalisedTau (a * b) = normalisedTau a * normalisedTau b := by
  induction a using Nat.recOnPrimePow with
  | zero => simp [zero]
  | one => simp [one]
  | prime_pow_mul a p n hp ha hn ih =>
    have hb : ¬p ∣ b := (hp.coprime_iff_not_dvd).1 (h.coprime_dvd_left ((dvd_pow_self p hn.ne').mul_right a))
    rw [mul_assoc, pow_mul' hp (by simp [hp.dvd_mul, ha, hb]), pow_mul' hp ha, ih h.coprime_mul_left, mul_assoc]

theorem le (u : ∀ p : ℕ, p.Prime → ∀ z ∈ two (normalisedTau p) 1, ‖z‖ = 1) (n : ℕ) : ‖normalisedTau n‖ ≤ n.divisors.card := by
  induction n using Nat.recOnPrimePow with
  | zero => simp [zero]
  | one => simp [one]
  | prime_pow_mul a p n hp ha hn ih =>
    rw [pow_mul' hp ha, Nat.Coprime.card_divisors_mul ((hp.coprime_iff_not_dvd.2 ha).pow_left n), Nat.divisors_prime_pow hp, norm_mul]
    simp only [Finset.card_map, Finset.card_range]
    push_cast
    exact mul_le_mul (pow_le hp (u p hp) n) ih (norm_nonneg _) (by positivity)

theorem pos : (0 : ℤ) < 12 := by norm_num

theorem hasSum_L {s : ℂ} (hs : 2 < s.re) : HasSum (fun n : ℕ => normalisedTau n * (n : ℂ) ^ (-s)) (L pos CuspForm.discriminant (s + 11 / 2)) := by
  have := CuspForm.hasSum_L pos CuspForm.discriminant (s := s + 11 / 2) (by norm_num; linarith)
  rw [Subgroup.strictWidthInfty_SL2Z, ofReal_one, one_cpow, one_mul] at this
  convert this using 2 with n
  change _ = tau n / _
  obtain rfl | hn := eq_or_ne n 0
  · simp [zero, tau_zero]
  have : (n : ℂ) ^ (11 / 2 : ℂ) = rt n ^ 11 := by
    rw [rt, Real.sqrt_eq_rpow, ofReal_cpow n.cast_nonneg, ← cpow_nat_mul]; norm_num
  rw [cpow_add _ _ (by exact_mod_cast hn), this, cpow_neg, normalisedTau]; ring

theorem hasProd_L {s : ℂ} (hs : 2 < s.re) :
    HasProd (fun p : Nat.Primes => (eulerFactorPolynomial (two (normalisedTau p) 1) (((p : ℕ) : ℂ) ^ (-s)))⁻¹) (L pos CuspForm.discriminant (s + 11 / 2)) := by
  have h := hasSum_L hs
  have := EulerProduct.eulerProduct_hasProd (f := fun n : ℕ => normalisedTau n * (n : ℂ) ^ (-s)) (by simp [one])
    (fun {a b} c => by rw [mul c, Nat.cast_mul, natCast_mul_natCast_cpow]; ring) (summable_norm_iff.2 h.summable) (by simp [zero])
  rw [h.tsum_eq] at this
  convert this using 2 with p
  refine (loc_eq p.2 ?_).symm
  convert (h.summable.comp_injective (Nat.pow_right_injective p.2.two_le)).hasSum using 2 with j
  · simp only [Function.comp, Nat.cast_pow, ← natCast_cpow_natCast_mul, cpow_nat_mul]
  · rfl

theorem symm (s : ℂ) : Λ pos CuspForm.discriminant (12 - s) = Λ pos CuspForm.discriminant s := by
  have h := (weakFEPair pos CuspForm.discriminant).functional_equation s
  rw [(CuspForm.isStrongFEPair pos _).symm_Λ_eq] at h
  have e : (weakFEPair pos CuspForm.discriminant).g = fun t : ℝ => CuspForm.discriminant (ofComplex (I * t)) :=
    funext fun t => congrFun discriminant_S_invariant _
  have i : I ^ (12 : ℤ) = 1 := by rw [show (12 : ℤ) = 4 * 3 from rfl, zpow_mul]; norm_cast; simp
  rw [e, ← CuspForm.Λ_eq_mellin pos, weakFEPair_ε, weakFEPair_k, i, one_smul] at h
  simpa [Λ] using h

variable {φ : G ℚ 2 → ℂ} (hc : RamanujanSelberg.IsCuspForm φ) (hφ : ∀ v, Sat v φ (delta v))
include hc hφ

theorem unit (p : ℕ) (hp : p.Prime) : ∀ z ∈ two (normalisedTau p) 1, ‖z‖ = 1 := by
  obtain ⟨e, he⟩ := Main.Top.rational_places_aux_one
  have := (GeneralLinearForms.main.1.2 ℚ).1 ⟨2, two_pos, φ, hc⟩ _ _ (hφ (e ⟨p, hp⟩))
  have n : nm (e ⟨p, hp⟩) = p := (he ⟨p, hp⟩).1
  exact (congrArg (fun m => ∀ z ∈ two (normalisedTau m) 1, ‖z‖ = 1) n).mp this

theorem ne_zero {s : ℂ} (hs : 6 < s.re) : Λ pos CuspForm.discriminant s ≠ 0 := fun z => by
  obtain ⟨e, he⟩ := Main.Top.rational_places_aux_one
  obtain ⟨T, H, -, h2, h3, h4⟩ := Link.H.right FormsOfAllRanks.Main.riemannHypothesis FormsOfAllRanks.Main.rankOne (GeneralLinearForms.main.1.2 ℚ).1
    ⟨2, two_pos, φ, hc⟩ ∅ delta fun v _ => hφ v
  have d : Differentiable ℂ fun s => L pos CuspForm.discriminant (s + 11 / 2) :=
    (CuspForm.differentiable_L pos _).comp (differentiable_id.add_const _)
  have r : (s - 11 / 2).re = s.re - 11 / 2 := by norm_num
  have := Link.G.idt (d.mul (Link.G.pol_diff T)).differentiableOn h2 (fun s hs => by
    refine ((div_eq_iff (Link.G.pol_ne T (by linarith))).1 ((h4 s (by linarith)).unique ?_)).symm
    rw [← (e.trans (Equiv.subtypeUnivEquiv (Finset.notMem_empty)).symm).hasProd_iff]
    convert hasProd_L hs using 2 with p
    change (eulerFactorPolynomial (two (normalisedTau (nm (e p))) 1) ((((nm (e p) : ℕ) : ℝ) : ℂ) ^ (-s)))⁻¹ = _
    rw [nm, (he p).1, ofReal_natCast]) (s := s - 11 / 2) (by rw [r]; linarith)
  refine h3 (s - 11 / 2) (by rw [r]; linarith) ?_
  rw [← this, Pi.mul_apply, sub_add_cancel, L, z, zero_mul, zero_mul]

end GeneralLinearForms.Examples₂.Ends

namespace GeneralLinearForms.Examples₂
open Ends

theorem s_ends (h : ∃ φ, IsAdelisation (1 : DirichletCharacter ℂ 1) normalisedTau (11 / 2) 12 ModularForm.discriminant φ) : St_ends := by
  obtain ⟨φ, h⟩ := h
  have hφ (v : Pl ℚ) : Sat v φ (delta v) :=
    (h.sat v _ (by simpa [nm] using v.isPrime.ne_top)).2 (by rw [MulChar.one_apply (isUnit_of_subsingleton _), delta])
  refine ⟨s_tau.2.1, fun n => ?_, fun s z => ?_, ?_⟩
  · obtain rfl | hn := eq_or_ne n 0
    · simp [RamanujanDeltaProperties.tau_zero]
    have := le (unit h.cusp hφ) n
    rwa [normalisedTau, norm_div, norm_pow, rt, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ (by positivity)] at this
  · by_contra hs
    rcases lt_or_gt_of_ne hs with hs | hs
    · exact ne_zero h.cusp hφ (s := 12 - s) (by norm_num; linarith) ((symm s).trans z)
    · exact ne_zero h.cusp hφ hs z
  · obtain ⟨f, -, hf⟩ := s_tau.1
    have := Link.ST.joinTwo.1.holomorphic 1 one_pos 1 11 f tau hf (.inl rfl)
    exact ⟨this.1, fun _ => this.2 rfl⟩

end GeneralLinearForms.Examples₂
