import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.TorusWeights.TopWeightExists
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open Matrix
open scoped Kronecker
noncomputable section
namespace ArtinGaloisProofs.pipar
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGaloisProofs.TorusLaurentCharacters UnitaryTraceFormula.WeylCharacterFormula₂
open scoped Classical

theorem exists_weight_basis_highest_lowest {n d : ℕ} {l : Fin n → ℤ} {ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ} (h : DefiniteUnitaryGroup.IsHighestWeightRep l ξ) :
    ∃ (P P' : Matrix (Fin d) (Fin d) ℂ) (x : Fin d → Fin n → ℤ) (k0 k1 : Fin d),
      P * P' = 1 ∧ P' * P = 1 ∧
      (∀ k (f : Fin n → ℤ), Antitone f → pr (x k) f ≤ pr (x k0) f ∧ pr (x k1) f ≤ pr (x k) f) ∧
      (∀ (g : GL (Fin n) ℂ) (y : Fin n → ℂ), g.val = diagonal y →
        ξ g * P = P * diagonal fun k => ∏ i, y i ^ x k i) ∧
      x k0 = l ∧ x k1 = l ∘ Fin.rev := by
  obtain ⟨P, P', x, k0, hPP, hP'P, hk0, hdom, -, -, htor⟩ := basis_ex h
  have hD : ∀ (g : GL (Fin n) ℂ) (y : Fin n → ℂ), g.val = diagonal y →
      P' * ξ g * P = diagonal fun k => ∏ i, y i ^ x k i := fun g y e => by
    rw [Matrix.mul_assoc, htor g y e, ← Matrix.mul_assoc, hP'P, Matrix.one_mul]
  set M := P' * ξ (wG n) * P with hM
  have hW2 : ξ (wG n) * ξ (wG n) = 1 := by
    have := congrArg ξ (wG_mul_self n); rwa [map_mul, map_one] at this
  have hMM : M * M = 1 := by
    calc M * M = P' * (ξ (wG n) * (P * P') * ξ (wG n)) * P := by simp only [hM, Matrix.mul_assoc]
      _ = 1 := by rw [hPP, Matrix.mul_one, hW2, Matrix.mul_one, hP'P]
  have hcomm : ∀ t : Fin n → ℂˣ, (diagonal fun k => ∏ i, ((t i : ℂˣ) : ℂ) ^ x k i) * M =
      M * diagonal fun k => ∏ i, (((t ∘ Fin.rev) i : ℂˣ) : ℂ) ^ x k i := by
    intro t
    have e1 : ξ (dgU t) * ξ (wG n) = ξ (wG n) * ξ (dgU (t ∘ Fin.rev)) := by
      rw [← map_mul, ← map_mul, ← wG_mul_dgU_mul_wG, ← mul_assoc, ← mul_assoc, wG_mul_self, one_mul]
    rw [← hD (dgU t) _ (val_diagonalUnit t), ← hD (dgU (t ∘ Fin.rev)) _ (val_diagonalUnit _)]
    calc P' * ξ (dgU t) * P * M = P' * (ξ (dgU t) * (P * P') * ξ (wG n)) * P := by
          simp only [hM, Matrix.mul_assoc]
      _ = P' * (ξ (wG n) * (P * P') * ξ (dgU (t ∘ Fin.rev))) * P := by
          rw [hPP, Matrix.mul_one, Matrix.mul_one, e1]
      _ = M * (P' * ξ (dgU (t ∘ Fin.rev)) * P) := by simp only [hM, Matrix.mul_assoc]
  have key : ∀ k, ∃ m, x m = x k ∘ Fin.rev := by
    intro k
    have h1 : (M * M) k k = 1 := by rw [hMM, one_apply_eq]
    obtain ⟨m, hm⟩ : ∃ m, M m k ≠ 0 := by
      by_contra hc; push Not at hc
      rw [mul_apply, Finset.sum_eq_zero (fun m _ => by rw [hc m, mul_zero])] at h1
      exact zero_ne_one h1
    refine ⟨m, funext fun c => ?_⟩
    have := congrFun (congrFun (hcomm (Function.update (fun _ => (1 : ℂˣ)) c u2)) m) k
    rw [diagonal_mul, mul_diagonal, chi_single] at this
    have e2 : ∏ i, ((((Function.update (fun _ => (1 : ℂˣ)) c u2) ∘ Fin.rev) i : ℂˣ) : ℂ) ^ x k i
        = (2 : ℂ) ^ x k (Fin.rev c) := by
      have : (Function.update (fun _ => (1 : ℂˣ)) c u2) ∘ Fin.rev = Function.update (fun _ => (1 : ℂˣ)) (Fin.rev c) u2 := by
        funext i
        by_cases hi : i = Fin.rev c
        · subst hi; simp
        · have : Fin.rev i ≠ c := fun h => hi (by rw [← h, Fin.rev_rev])
          simp [Function.update_of_ne hi, Function.update_of_ne this]
      rw [this, chi_single]
    rw [e2, mul_comm] at this
    exact two_zpow_inj (mul_left_cancel₀ hm this)
  obtain ⟨k1, hk1⟩ := key k0
  refine ⟨P, P', x, k0, k1, hPP, hP'P, fun k f hf => ⟨by rw [hk0]; exact hdom k f hf, ?_⟩, htor, hk0, by rw [hk1, hk0]⟩
  obtain ⟨m, hm⟩ := key k
  have hf' : Antitone fun i => -f (Fin.rev i) := fun a b hab => neg_le_neg (hf (Fin.rev_le_rev.2 hab))
  have := hdom m _ hf'
  have hk1' : x k0 = x k1 ∘ Fin.rev := by rw [hk1]; funext i; simp
  rw [← hk0, hm, hk1'] at this
  have e3 : ∀ z : Fin n → ℤ, pr (z ∘ Fin.rev) (fun i => -f (Fin.rev i)) = - pr z f := fun z => by
    rw [← pr_comp_rev z f]; unfold pr; rw [← Finset.sum_neg_distrib]; simp
  rw [e3, e3] at this
  linarith

end ArtinGaloisProofs.pipar
