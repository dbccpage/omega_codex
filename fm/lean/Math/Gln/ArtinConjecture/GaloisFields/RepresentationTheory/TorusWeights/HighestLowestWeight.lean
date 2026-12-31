import Gln.Functoriality.SmallRank.RepresentationTheory.WeylCharacterFormula.StableSubspaces
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.TorusLaurentCharacters
open UnitaryTraceFormula.WeylCharacterFormula₂

def reversalMatrix₇ (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a b => if a = Fin.rev b then 1 else 0

theorem wM_mul_apply (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) : (reversalMatrix₇ n * M) a b = M (Fin.rev a) b := by
  simp only [reversalMatrix₇, mul_apply, of_apply]
  rw [Finset.sum_eq_single (Fin.rev a)]
  · simp
  · intro c _ hc; rw [if_neg]; · simp
    intro h; exact hc (by rw [h, Fin.rev_rev])
  · simp

theorem mul_longestElement_apply (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) : (M * reversalMatrix₇ n) a b = M a (Fin.rev b) := by
  simp only [reversalMatrix₇, mul_apply, of_apply]
  rw [Finset.sum_eq_single (Fin.rev b)]
  · simp
  · intro c _ hc; rw [if_neg hc]; simp
  · simp

theorem wM_mul_self (n : ℕ) : reversalMatrix₇ n * reversalMatrix₇ n = 1 := by
  ext a b; rw [wM_mul_apply]; simp [reversalMatrix₇, one_apply, Fin.rev_eq_iff]

def wG (n : ℕ) : GL (Fin n) ℂ := ⟨reversalMatrix₇ n, reversalMatrix₇ n, wM_mul_self n, wM_mul_self n⟩

theorem w_diag (n : ℕ) (y : Fin n → ℂ) : reversalMatrix₇ n * diagonal y * reversalMatrix₇ n = diagonal (y ∘ Fin.rev) := by
  ext a b; rw [mul_longestElement_apply, wM_mul_apply]; simp [diagonal_apply, Fin.rev_inj]


def dgU {n : ℕ} (t : Fin n → ℂˣ) : GL (Fin n) ℂ :=
  ⟨diagonal fun i => (t i : ℂ), diagonal fun i => ((t i)⁻¹ : ℂˣ), by simp [diagonal_mul_diagonal],
    by simp [diagonal_mul_diagonal]⟩

theorem val_diagonalUnit {n : ℕ} (t : Fin n → ℂˣ) : (dgU t).val = diagonal fun i => (t i : ℂ) := rfl

theorem wG_mul_self (n : ℕ) : wG n * wG n = 1 := Units.ext (wM_mul_self n)

theorem wG_mul_dgU_mul_wG {n : ℕ} (t : Fin n → ℂˣ) : wG n * dgU t * wG n = dgU (t ∘ Fin.rev) := by
  apply Units.ext; simp only [Units.val_mul]; exact w_diag n _

def u2 : ℂˣ := Units.mk0 2 two_ne_zero

theorem two_zpow_inj {a b : ℤ} (h : (2 : ℂ) ^ a = (2 : ℂ) ^ b) : a = b := by
  have h1 : (((2 : ℝ) ^ a : ℝ) : ℂ) = (((2 : ℝ) ^ b : ℝ) : ℂ) := by push_cast; exact h
  have h2 : ((2 : ℝ) ^ a : ℝ) = (2 : ℝ) ^ b := by exact_mod_cast h1
  exact (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective h2

theorem chi_single {n : ℕ} (x : Fin n → ℤ) (c : Fin n) :
    ∏ i, ((Function.update (fun _ => (1 : ℂˣ)) c u2 i : ℂˣ) : ℂ) ^ x i = (2 : ℂ) ^ x c := by
  rw [Finset.prod_eq_single c]
  · simp [u2]
  · intro b _ hb; simp [Function.update_of_ne hb]
  · simp

theorem pr_comp_rev {n : ℕ} (x f : Fin n → ℤ) : pr (x ∘ Fin.rev) (fun i => f (Fin.rev i)) = pr x f := by
  unfold pr
  exact Fintype.sum_equiv Fin.revPerm _ _ (fun i => by simp)

theorem low_ex {n d : ℕ} {l : Fin n → ℤ} {ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ} (h : DefiniteUnitaryGroup.IsHighestWeightRep l ξ) :
    ∃ (P P' : Matrix (Fin d) (Fin d) ℂ) (x : Fin d → Fin n → ℤ) (k0 k1 : Fin d),
      P * P' = 1 ∧ P' * P = 1 ∧
      (∀ k (f : Fin n → ℤ), Antitone f → pr (x k) f ≤ pr (x k0) f ∧ pr (x k1) f ≤ pr (x k) f) ∧
      ∀ (g : GL (Fin n) ℂ) (y : Fin n → ℂ), g.val = diagonal y →
        ξ g * P = P * diagonal fun k => ∏ i, y i ^ x k i := by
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
  refine ⟨P, P', x, k0, k1, hPP, hP'P, fun k f hf => ⟨by rw [hk0]; exact hdom k f hf, ?_⟩, htor⟩
  obtain ⟨m, hm⟩ := key k
  have hf' : Antitone fun i => -f (Fin.rev i) := fun a b hab => neg_le_neg (hf (Fin.rev_le_rev.2 hab))
  have := hdom m _ hf'
  have hk1' : x k0 = x k1 ∘ Fin.rev := by rw [hk1]; funext i; simp
  rw [← hk0, hm, hk1'] at this
  have e3 : ∀ z : Fin n → ℤ, pr (z ∘ Fin.rev) (fun i => -f (Fin.rev i)) = - pr z f := fun z => by
    rw [← pr_comp_rev z f]; unfold pr; rw [← Finset.sum_neg_distrib]; simp
  rw [e3, e3] at this
  linarith

end ArtinGaloisProofs.TorusLaurentCharacters
