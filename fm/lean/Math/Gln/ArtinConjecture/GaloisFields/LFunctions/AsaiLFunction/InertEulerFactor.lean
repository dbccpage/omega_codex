import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.AsaiPeriodHypotheses
import Gln.ArtinConjecture.GaloisFields.LFunctions.AsaiLFunction.LogarithmicSeries
set_option autoImplicit false
set_option maxHeartbeats 800000
open Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.AsaiEulerFactor
open ArtinGalois.AW ArtinGalois.AW.Places

def ep (B : ArtinGalois.AW.Base) (v : B.V) (m : ℕ+) : B.P := ⟨(v, false, m), fun h => absurd h Bool.false_ne_true⟩

theorem primePowerIndex_injective (B : ArtinGalois.AW.Base) (v : B.V) : Function.Injective (ep B v) := by
  intro m1 m2 h
  simpa [ep] using congrArg (fun p : B.P => p.1.2.2) h

theorem mem_range_ep_of_not_split (B : ArtinGalois.AW.Base) (v : B.V) (hv : ¬ B.split v) (p : B.P) (hp : pl p = v) :
    p ∈ Set.range (ep B v) := by
  obtain ⟨⟨w, b, m⟩, h⟩ := p
  simp only [pl] at hp
  subst hp
  cases b with
  | false => exact ⟨m, rfl⟩
  | true => exact absurd (h rfl) hv

theorem fib_zero (B : ArtinGalois.AW.Base) (v : B.V) (hv : ¬ B.split v) (a : B.P → ℂ) (p : B.P)
    (hp : p ∉ Set.range (ep B v)) : ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.fib B v a p = 0 := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.fib
  rw [if_neg (fun h => hp (mem_range_ep_of_not_split B v hv p h))]

theorem bar_primePowerIndex (B : ArtinGalois.AW.Base) (v : B.V) (hv : ¬ B.split v) (m : ℕ+) : bar (ep B v m) = ep B v m := by
  unfold bar
  exact dif_neg hv

theorem mu_primePowerIndex (B : ArtinGalois.AW.Base) (v : B.V) (hv : ¬ B.split v) (m : ℕ+) :
    mu (ep B v m) = if Odd (m : ℕ) then 1 else 0 := by
  show (if ¬ B.split v ∧ Odd (m : ℕ) then (1 : ℂ) else 0) = _
  simp [hv]

def T1 {N : ℕ} (y : Fin N → ℂ) (n : ℕ) : ℂ := if Odd n then (∑ i, y i ^ n) / n else 0
def T2 {N : ℕ} (y : Fin N → ℂ) (n : ℕ) : ℂ := (∑ i, y i ^ n) ^ 2 / n

theorem div_mul_pow_div_eq_of_mul_self_eq (S r t n : ℂ) (hr : r * r = n) (hr0 : r ≠ 0) (ht : t ≠ 0) (k : ℕ) :
    S / (r * t ^ k) / r = S / t ^ k / n := by
  rw [← hr]; field_simp

theorem div_mul_pow_mul_self_eq_sq_div (S r t n : ℂ) (hr : r * r = n) (hr0 : r ≠ 0) (ht : t ≠ 0) (k : ℕ) :
    S / (r * t ^ k) * (S / (r * t ^ k)) = (S / t ^ k) ^ 2 / n := by
  rw [← hr]; field_simp

theorem pnat_of {f : ℕ → ℂ} {A : ℂ} (h : HasSum f A) (h0 : f 0 = 0) : HasSum (fun m : ℕ+ => f m) A := by
  rw [hasSum_pnat_iff, h0, add_zero]; exact h

end ArtinGaloisProofs.AsaiEulerFactor

open ArtinGaloisProofs.AsaiEulerFactor ArtinGalois.AW ArtinGalois.AW.Places

theorem ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.asEuler_holds : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.AsEuler := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.AsEuler
  intro B v hv hq N α hα a ha
  set s : ℝ := Real.sqrt (B.q v) with hs_def
  have hq0 : (0 : ℝ) ≤ B.q v := Nat.cast_nonneg _
  have hs1 : 1 < s := by
    rw [hs_def, Real.lt_sqrt (by norm_num)]
    have : (2 : ℝ) ≤ B.q v := by exact_mod_cast hq
    linarith
  have hs0 : (s : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; linarith
  set y : Fin N → ℂ := fun i => α i / (s : ℂ) with hy_def
  have hy : ∀ i, ‖y i‖ < 1 := by
    intro i
    simp only [hy_def, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : (0 : ℝ) < s)]
    rw [div_lt_one (by linarith)]
    linarith [hα i]
  obtain ⟨A1, A2, h1, h2, he⟩ := key y hy
  have hsm : ∀ m : ℕ, Real.sqrt ((m : ℝ) * ((B.q v ^ m : ℕ) : ℝ)) = Real.sqrt m * s ^ m := by
    intro m
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Nat.cast_pow, hs_def]
    congr 1
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow, Real.mul_self_sqrt hq0]
  have hae : ∀ m : ℕ+, ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.fib B v a (ep B v m) =
      (∑ i, α i ^ (m : ℕ)) / ((Real.sqrt (m : ℕ) : ℂ) * (s : ℂ) ^ (m : ℕ)) := by
    intro m
    unfold ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.fib
    rw [if_pos (show pl (ep B v m) = v from rfl), ha _ rfl]
    show (∑ i, α i ^ (m : ℕ)) / ((Real.sqrt (((m : ℕ) : ℝ) * ((B.q v ^ (m : ℕ) : ℕ) : ℝ)) : ℝ) : ℂ) = _
    rw [hsm]; push_cast; ring
  have hm0 : ∀ m : ℕ+, (Real.sqrt (m : ℕ) : ℂ) ≠ 0 := by
    intro m
    rw [Ne, Complex.ofReal_eq_zero, Real.sqrt_eq_zero (Nat.cast_nonneg _)]
    exact_mod_cast m.ne_zero
  have hmm : ∀ m : ℕ+, (Real.sqrt (m : ℕ) : ℂ) * (Real.sqrt (m : ℕ) : ℂ) = ((m : ℕ) : ℂ) := by
    intro m
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; simp
  have hyp : ∀ (n : ℕ), ∑ i, y i ^ n = (∑ i, α i ^ n) / (s : ℂ) ^ n := by
    intro n; simp only [hy_def, div_pow, Finset.sum_div]
  have H1 : HasSum (fun p : B.P => mu p * ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.fib B v a p / (Real.sqrt (deg p) : ℂ)) A1 := by
    refine ((primePowerIndex_injective B v).hasSum_iff (fun p hp => by rw [fib_zero B v hv a p hp]; simp)).mp ?_
    have h1' : HasSum (fun m : ℕ+ => T1 y m) A1 := pnat_of h1 (by simp [T1])
    have hf : (fun p : B.P => mu p * ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.fib B v a p / (Real.sqrt (deg p) : ℂ)) ∘ ep B v =
        fun m : ℕ+ => T1 y m := by
      funext m
      show mu (ep B v m) * ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.fib B v a (ep B v m) / (Real.sqrt ((m : ℕ) : ℝ) : ℂ) = _
      rw [mu_primePowerIndex B v hv, hae]
      unfold T1
      split_ifs
      · rw [one_mul, div_mul_pow_div_eq_of_mul_self_eq _ _ _ _ (hmm m) (hm0 m) hs0, hyp]
      · simp
    rw [hf]; exact h1'
  have H2 : HasSum (fun p : B.P => ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.fib B v a p * ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.fib B v a (bar p)) A2 := by
    refine ((primePowerIndex_injective B v).hasSum_iff (fun p hp => by rw [fib_zero B v hv a p hp]; simp)).mp ?_
    have h2' : HasSum (fun m : ℕ+ => T2 y m) A2 := pnat_of h2 (by simp [T2])
    have hf : (fun p : B.P => ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.fib B v a p * ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.fib B v a (bar p)) ∘ ep B v =
        fun m : ℕ+ => T2 y m := by
      funext m
      show ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.fib B v a (ep B v m) * ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.fib B v a (bar (ep B v m)) = _
      rw [bar_primePowerIndex B v hv, hae]
      unfold T2
      rw [div_mul_pow_mul_self_eq_sq_div _ _ _ _ (hmm m) (hm0 m) hs0, hyp]
    rw [hf]; exact h2'
  unfold ArtinGalois.AsaiFamilyMasses.Apm pr
  rw [H1.tsum_eq, H2.tsum_eq]
  simp only [Units.val_one, Int.cast_one, one_mul]
  rw [he]
  congr 1
  refine Finset.prod_congr rfl fun p _ => ?_
  have hs2 : (s : ℂ) * s = (B.q v : ℂ) := by
    rw [← Complex.ofReal_mul, hs_def, Real.mul_self_sqrt hq0]; simp
  rw [hy_def]
  simp only
  rw [div_mul_div_comm, hs2]
