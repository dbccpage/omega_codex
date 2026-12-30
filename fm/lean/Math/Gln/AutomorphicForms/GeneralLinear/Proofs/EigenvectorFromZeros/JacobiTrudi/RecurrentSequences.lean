import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.JacobiTrudi
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SpectralTheory.JointEigenvectors

open Polynomial Module

namespace GeneralLinearForms.Proofs₂.JacobiTrudiGrowth

theorem scal (ρ₀ ρ : ℝ) (h0 : 0 ≤ ρ₀) (h1 : ρ₀ < ρ) (b : ℂ) (hb : ‖b‖ ≤ ρ₀) (y : ℕ → ℂ) (K : ℝ)
    (hy : ∀ n, ‖y (n+1) - b * y n‖ ≤ K * ρ ^ n) : ∃ K' : ℝ, ∀ n, ‖y n‖ ≤ K' * ρ ^ n := by
  have hρ : 0 < ρ := lt_of_le_of_lt h0 h1
  have hd : 0 < ρ - ρ₀ := sub_pos.mpr h1
  refine ⟨‖y 0‖ + |K| / (ρ - ρ₀), fun n => ?_⟩
  set K' := ‖y 0‖ + |K| / (ρ - ρ₀) with hK'
  have hK0 : 0 ≤ K' := by positivity
  have hKK : K ≤ K' * (ρ - ρ₀) := by
    have h3 : |K| / (ρ - ρ₀) * (ρ - ρ₀) = |K| := div_mul_cancel₀ _ hd.ne'
    have h2 : 0 ≤ ‖y 0‖ * (ρ - ρ₀) := by positivity
    rw [hK', add_mul, h3]; linarith [le_abs_self K]
  induction n with
  | zero =>
    have : 0 ≤ |K| / (ρ - ρ₀) := by positivity
    simp only [pow_zero, mul_one, hK']; linarith
  | succ n ih =>
    have hp : 0 < ρ ^ n := pow_pos hρ n
    calc ‖y (n+1)‖ = ‖(y (n+1) - b * y n) + b * y n‖ := by rw [sub_add_cancel]
      _ ≤ ‖y (n+1) - b * y n‖ + ‖b‖ * ‖y n‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul]
      _ ≤ K * ρ^n + ρ₀ * (K' * ρ^n) := add_le_add (hy n) (mul_le_mul hb ih (norm_nonneg _) h0)
      _ ≤ K' * (ρ - ρ₀) * ρ^n + ρ₀ * (K' * ρ^n) := by gcongr
      _ = K' * ρ^(n+1) := by ring

theorem growth_bound {W : Type} [AddCommGroup W] [Module ℂ W] (f : End ℂ W) (ρ₀ ρ : ℝ) (h0 : 0 ≤ ρ₀) (h1 : ρ₀ < ρ)
    (L : W →ₗ[ℂ] ℂ) (s : Multiset ℂ) : (∀ b ∈ s, ‖b‖ ≤ ρ₀) →
    ∀ w, aeval f ((s.map (fun b => X - C b)).prod) w = 0 → ∃ K : ℝ, ∀ n, ‖L ((f^n) w)‖ ≤ K * ρ^n := by
  induction s using Multiset.induction_on with
  | empty => intro _ w hw; simp at hw; exact ⟨0, fun n => by simp [hw]⟩
  | cons b s ih =>
    intro hs w hw
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm, map_mul, Module.End.mul_apply] at hw
    obtain ⟨K, hK⟩ := ih (fun c hc => hs c (Multiset.mem_cons_of_mem hc)) _ hw
    refine scal ρ₀ ρ h0 h1 b (hs b (Multiset.mem_cons_self _ _)) (fun n => L ((f^n) w)) K fun n => ?_
    have : L ((f^(n+1)) w) - b * L ((f^n) w) = L ((f^n) (aeval f (X - C b) w)) := by
      simp [pow_succ, map_sub, Module.End.mul_apply]
    show ‖L ((f^(n+1)) w) - b * L ((f^n) w)‖ ≤ _
    rw [this]; exact hK n

theorem exists_norm_apply_pow_le_of_eigenvalue_le {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (f : End ℂ W) (ρ₀ ρ : ℝ)
    (h0 : 0 ≤ ρ₀) (h1 : ρ₀ < ρ) (he : ∀ b, f.HasEigenvalue b → ‖b‖ ≤ ρ₀) (L : W →ₗ[ℂ] ℂ) (w : W) :
    ∃ K : ℝ, ∀ n, ‖L ((f^n) w)‖ ≤ K * ρ^n := by
  refine growth_bound f ρ₀ ρ h0 h1 L (minpoly ℂ f).roots
    (fun b hb => he b (Module.End.hasEigenvalue_of_isRoot (isRoot_of_mem_roots hb))) w ?_
  rw [← (IsAlgClosed.splits (minpoly ℂ f)).eq_prod_roots_of_monic
    (minpoly.monic (Algebra.IsIntegral.isIntegral f)), minpoly.aeval]; rfl

variable {E : Type} [AddCommGroup E] [Module ℂ E] (J : ℕ) (T : ℕ → End ℂ E)

def AlternatingRecurrentSequences : Submodule ℂ (ℕ → E) where
  carrier := {x | ∀ n, ∑ i ∈ Finset.range (J+1), ((-1:ℂ)^i) • T i (x (n+J-i)) = 0}
  add_mem' := by
    intro a b ha hb n
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
    rw [ha n, hb n, add_zero]
  zero_mem' := by intro n; simp
  smul_mem' := by
    intro c a ha n
    simp only [Pi.smul_apply, map_smul]
    simp_rw [smul_comm _ c]
    rw [← Finset.smul_sum, ha n, smul_zero]

def sh : End ℂ (ℕ → E) where
  toFun x := fun n => x (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sh_mem : ∀ x ∈ AlternatingRecurrentSequences J T, sh x ∈ AlternatingRecurrentSequences J T := by
  intro x hx n
  rw [← hx (n + 1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have : n + J - i + 1 = n + 1 + J - i := by have := Finset.mem_range.mp hi; omega
  show _ • T i (x (n + J - i + 1)) = _
  rw [this]

def S : End ℂ (AlternatingRecurrentSequences J T) := sh.restrict (sh_mem J T)

theorem S_pow (n : ℕ) : ∀ (x : AlternatingRecurrentSequences J T) (m : ℕ), (((S J T)^n) x).1 m = x.1 (m + n) := by
  induction n with
  | zero => intro x m; rfl
  | succ n ih =>
    intro x m
    rw [pow_succ, Module.End.mul_apply, ih]
    show x.1 (m + n + 1) = _
    rfl

theorem zero_of (hT : T 0 = 1) (x : ℕ → E) (hx : x ∈ AlternatingRecurrentSequences J T) (h : ∀ j < J, x j = 0) : ∀ n, x n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < J
    · exact h n hn
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + J := ⟨n - J, by omega⟩
      have := hx m
      rw [Finset.sum_range_succ', Finset.sum_eq_zero] at this
      · simpa [hT] using this
      · intro i hi
        rw [ih (m + J - (i + 1)) (by have := Finset.mem_range.mp hi; omega)]; simp

theorem fin [FiniteDimensional ℂ E] (hT : T 0 = 1) : FiniteDimensional ℂ (AlternatingRecurrentSequences J T) := by
  let r : AlternatingRecurrentSequences J T →ₗ[ℂ] (Fin J → E) :=
    { toFun := fun x j => x.1 j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  refine FiniteDimensional.of_injective r ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  refine Subtype.ext (funext (zero_of J T hT x.1 x.2 fun j hj => ?_))
  exact congrFun hx ⟨j, hj⟩

end GeneralLinearForms.Proofs₂.JacobiTrudiGrowth
