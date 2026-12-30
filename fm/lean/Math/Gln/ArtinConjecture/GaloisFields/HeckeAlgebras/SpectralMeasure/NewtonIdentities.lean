import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralMeasure.SatakeParameters
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Filter MeasureTheory Topology
open scoped Classical ENNReal InnerProductSpace
noncomputable section
namespace ArtinGaloisProofs.HeckeSpectralMeasurePair
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis

def pw (r : ℕ) (e : ℕ → ℂ) (k : ℕ) : ℂ :=
  if h : k = 0 then (r : ℂ) else
    (-1) ^ (k + 1) * k * e k - ∑ i : Fin (k - 1), (-1) ^ (i.1 + 1) * e (i.1 + 1) * pw r e (k - (i.1 + 1))
termination_by k
decreasing_by omega

theorem continuous_powerSumOfElementary (r : ℕ) (k : ℕ) : Continuous fun e : ℕ → ℂ => pw r e k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have : (fun e : ℕ → ℂ => pw r e 0) = fun _ => (r : ℂ) := funext fun e => by rw [pw]; simp
      rw [this]; exact continuous_const
    · have : (fun e : ℕ → ℂ => pw r e k) = fun e => (-1) ^ (k + 1) * k * e k -
          ∑ i : Fin (k - 1), (-1) ^ (i.1 + 1) * e (i.1 + 1) * pw r e (k - (i.1 + 1)) :=
        funext fun e => by rw [pw, dif_neg hk.ne']
      rw [this]
      refine (continuous_const.mul (continuous_apply k)).sub (continuous_finset_sum _ fun i _ => ?_)
      exact (continuous_const.mul (continuous_apply _)).mul (ih _ (by omega))

theorem pw_esymm_eq_sum_pow {r : ℕ} (s : Fin r → ℂ) (k : ℕ) :
    pw r (fun j => (Finset.univ.val.map s).esymm j) k = ∑ i, s i ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [pw]; simp
    rw [pw, dif_neg hk.ne']
    have N := congrArg (MvPolynomial.aeval s) (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin r) ℂ k hk)
    simp only [map_sub, map_mul, map_pow, map_neg, map_one, map_natCast, map_sum,
      MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.psum, MvPolynomial.aeval_X] at N
    rw [N]
    congr 1
    symm
    refine Finset.sum_bij' (fun a ha => (⟨a.1 - 1, by
        simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Set.mem_Ioo] at ha; omega⟩ : Fin (k - 1)))
      (fun i _ => ((i.1 + 1, k - (i.1 + 1)) : ℕ × ℕ)) (fun a ha => Finset.mem_univ _) (fun i _ => ?_) (fun a ha => ?_)
      (fun i _ => ?_) (fun a ha => ?_)
    · simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Set.mem_Ioo]
      have := i.2; omega
    · simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Set.mem_Ioo] at ha
      ext <;> simp <;> omega
    · ext; simp
    · simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Set.mem_Ioo] at ha
      have e1 : a.1 - 1 + 1 = a.1 := by omega
      have e2 : k - a.1 = a.2 := by omega
      simp only [e1, e2]
      rw [ih a.2 (by omega)]

end ArtinGaloisProofs.HeckeSpectralMeasurePair
