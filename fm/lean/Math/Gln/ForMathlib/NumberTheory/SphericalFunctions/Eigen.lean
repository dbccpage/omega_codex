import Gln.ForMathlib.NumberTheory.SphericalFunctions.Cosets
import Gln.ForMathlib.NumberTheory.SphericalFunctions.HeckeAlgebra
import Gln.ForMathlib.NumberTheory.SphericalFunctions.Laurent
import Gln.ForMathlib.NumberTheory.SphericalFunctions.Recursion

open Finset Matrix MvPolynomial

namespace Science.SphericalFunctions

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] {n : ℕ} {ϖ : Kˣ}

variable [Finite (IsLocalRing.ResidueField R)] {A : Type*} [CommRing A] [Algebra ℂ A]

omit [Finite (IsLocalRing.ResidueField R)] in
theorem sqrtCard_sq :
    sqrtCard R ^ 2 = Nat.card (IsLocalRing.ResidueField R) := by
  rw [sqrtCard, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

theorem sqrtCard_ne_zero : sqrtCard R ≠ 0 := fun h => by
  have := sqrtCard_sq (R := R)
  rw [h, zero_pow two_ne_zero] at this
  exact Nat.card_pos.ne' (by exact_mod_cast this.symm)

omit [Algebra ℂ A] in
theorem heckeOperator_mul_left {W : GL (Fin n) K → A} (a x : GL (Fin n) K) {u : GL (Fin n) K}
    {c : A} (h : ∀ g, W (u * g) = c * W g) :
    heckeOperator (maximalCompact R K n) a W (u * x) =
      c * heckeOperator (maximalCompact R K n) a W x := by
  unfold heckeOperator
  rw [finsum_mem_eq_finite_toFinset_sum _ (finite_orbit a),
    finsum_mem_eq_finite_toFinset_sum _ (finite_orbit a), mul_sum]
  simp only [mul_assoc, h]

theorem heckeOperator_torus_iff (hϖ : IsUniformizer R ϖ) {W : GL (Fin n) K → A}
    (hK : ∀ k ∈ maximalCompact R K n, ∀ g, W (g * k) = W g) {l : Fin n → ℤ}
    (hN : ∀ u ∈ upperUnipotent K n, u ∈ maximalCompact R K n → ∀ g,
      W (torus ϖ l * u * g) = W (torus ϖ l * g)) {r : ℕ} (hr : r ≤ n) (e : A) :
    heckeOperator (maximalCompact R K n) (torus ϖ fun i => if (i : ℕ) < r then 1 else 0) W
      (torus ϖ l) = sqrtCard R ^ (r * (n - r)) • (e * W (torus ϖ l)) ↔
    e * sqrtCard R ^ twoRho l • W (torus ϖ l) = ∑ S ∈ powersetCard r univ,
      sqrtCard R ^ twoRho (l + fun i => if i ∈ S then 1 else 0) •
        W (torus ϖ (l + fun i => if i ∈ S then 1 else 0)) := by
  have hs := sqrtCard_ne_zero (R := R)
  rw [heckeOperator_fundamental hϖ hK hN hr, eq_comm,
    ← smul_right_inj (zpow_ne_zero (twoRho l - (r * (n - r) : ℕ)) hs), smul_smul, smul_sum,
    ← zpow_natCast, ← zpow_add₀ hs, sub_add_cancel, mul_smul_comm]
  refine Eq.congr_right (sum_congr rfl fun S hS => ?_)
  have := twoRho_indicator S
  rw [(mem_powersetCard.1 hS).2] at this
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.cast_pow, ← sqrtCard_sq, ← pow_mul,
    ← zpow_natCast, ← zpow_add₀ hs, torus_add, twoRho_add]
  congr 2
  push_cast at this ⊢
  omega

theorem torus_value (hϖ : IsUniformizer R ϖ) {z : Fin n → Aˣ} {W : GL (Fin n) K → A} {τ : ℝ}
    (hτ : 0 ≤ τ) (hK : ∀ k ∈ maximalCompact R K n, ∀ g, W (g * k) = W g)
    (hN : ∀ l, Antitone l → ∀ u ∈ upperUnipotent K n, u ∈ maximalCompact R K n → ∀ g,
      W (torus ϖ l * u * g) = W (torus ϖ l * g))
    (hswap : ∀ (m : Fin n → ℤ) (i j : Fin n), j.val = i.val + 1 → m j = m i + 1 →
      W (torus ϖ m) = (τ * sqrtCard R ^ 2) • W (torus ϖ (m ∘ Equiv.swap i j)))
    (he : IsHeckeEigenfunction R ϖ z W) {l : Fin n → ℤ} (hl : Antitone l) :
    qFactorial (algebraMap ℂ A τ) n * sqrtCard R ^ twoRho l • W (torus ϖ l) =
      symmetrizeLaurent (algebraMap ℂ A τ) l z * W 1 := by
  have hs := sqrtCard_ne_zero (R := R)
  rw [← sub_eq_zero]
  refine eq_zero_of_pieri (D := fun l => qFactorial (algebraMap ℂ A τ) n *
    sqrtCard R ^ twoRho l • W (torus ϖ l) - symmetrizeLaurent (algebraMap ℂ A τ) l z * W 1)
    (e := fun r => eval (fun i => (z i : A)) (esymm (Fin n) A r)) hτ ?_ ?_ ?_ ?_ hl
  · have hu : powersetCard n (univ : Finset (Fin n)) = {univ} := by
      simpa using powersetCard_self (univ : Finset (Fin n))
    simp only [esymm, hu, sum_singleton, map_prod, eval_X]
    exact IsUnit.prod_iff.2 fun i _ => (z i).isUnit
  · intro m i j hij hm
    rw [hswap m i j hij hm, symmetrizeLaurent_swap _ z hij hm, twoRho_comp_swap hij hm,
      zpow_add₀ hs, smul_sub, smul_smul, ← mul_smul_comm, smul_smul, mul_assoc (algebraMap ℂ A τ),
      ← Algebra.smul_def]
    congr 3
    rw [zpow_ofNat]
    ring
  · intro l hl r h1 hr
    rw [sum_sub_distrib, ← mul_sum, ← sum_mul, ← esymm_mul_symmetrizeLaurent,
      ← (heckeOperator_torus_iff hϖ hK (hN l hl) hr _).1 (he r h1 hr _)]
    ring
  · simp [symmetrizeLaurent_zero, twoRho_zero, torus_zero]

omit [Finite (IsLocalRing.ResidueField R)] [IsDomain R] [IsDiscreteValuationRing R] in
theorem torus_conj_mem_maximalCompact (hϖ : IsUniformizer R ϖ) {l : Fin n → ℤ} (hl : Antitone l)
    {u : GL (Fin n) K} (hu : u ∈ upperUnipotent K n) (hk : u ∈ maximalCompact R K n) :
    torus ϖ l * u * (torus ϖ l)⁻¹ ∈ maximalCompact R K n := by
  rw [mem_maximalCompact_iff_of_mem_upperUnipotent (torus_conj_mem l hu)]
  intro i j
  rw [torus_conj_apply]
  rcases le_or_gt i j with h | h
  · exact mul_mem ((hϖ.zpow_mem_range_iff _).2 (sub_nonneg.2 (hl h)))
      (((mem_maximalCompact_iff u).1 hk).1 i j)
  · rw [hu.1 h, mul_zero]
    exact zero_mem _

end Science.SphericalFunctions
