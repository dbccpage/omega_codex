import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.SecondOperator.StableRow

noncomputable section
namespace ProPGrothendieck.SO.A.U
open PowerSeries Matrix ProPGrothendieck.SO.P ProPGrothendieck.SO.F
open scoped Classical
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {h : ℕ}
theorem fs_gb' {I : Type} [Fintype I] [d : DecidableEq I] {α β : k} (a0' : α ≠ 0) (A : Matrix I I (PolynomialPowerSeries k⟦X⟧)) (h : ∀ a b i n, cf i (n + 1) 0 (A a b) = 0) : ∃ (μ : I → k) (g : Matrix I I (PolynomialPowerSeries k⟦X⟧)), IsUnit g ∧ (∀ a b, D0 α β (g a b) - (A * g) a b = μ b • g a b) ∧
    ∀ n : ℕ, ∑ b, (-μ b) ^ n = ((A.map (cf 0 0 0)) ^ n).trace := by
  have : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst this
  exact exists_diagonalizing_gauge_power_traces a0' A h
theorem fs_hi {κ e : k} (k0 : κ ≠ 0) (φ : k →+ ℝ) (f1 : φ κ = 1) (ξ : Fin h ⊕ Fin h → PolynomialPowerSeries k⟦X⟧) (A : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) (PolynomialPowerSeries k⟦X⟧))
    (o1 : ∀ a b i m, cf i (m + 1) 0 (A a b) = 0) (o1' : ∀ a i m, cf i (m + 1) 0 (ξ a) = 0) (o2 : fs_th κ (2 * κ) A ξ = 0) (o4 : ∀ z, SurfaceGroupOuterActions.mu ξ z = 0 → SurfaceGroupOuterActions.mu ξ (fs_th κ (2 * κ) A z) = 0)
    (x0 : ∀ a, cf 0 0 0 (ξ a) = 0) (x1 : cf 1 0 0 ∘ ξ ≠ 0) (a1 : cf 0 0 1 ∘ ξ ≠ 0) (c2 : ∀ u v, SurfaceGroupOuterActions.mu (c0 A *ᵥ u) v + SurfaceGroupOuterActions.mu u (c0 A *ᵥ v) = e * SurfaceGroupOuterActions.mu u v) :
    ∃ (μ : Fin h ⊕ Fin h → k) (g G : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) (PolynomialPowerSeries k⟦X⟧)) (η : Fin h ⊕ Fin h → PolynomialPowerSeries k⟦X⟧), g * G = 1 ∧ G * g = 1 ∧ (∀ a b, D0 κ (2 * κ) (g a b) - (A * g) a b = μ b • g a b) ∧
      (∀ n : ℕ, ∑ b, (-μ b) ^ n = (c0 A ^ n).trace) ∧ g *ᵥ η = ξ ∧ (∀ b, D0 κ (2 * κ) (η b) = -μ b • η b) ∧ (∃ b, cf 1 0 0 (η b) ≠ 0) ∧ (∃ b, cf 0 0 1 (η b) ≠ 0) ∧ ∀ b, φ e ≤ φ (-μ b) → SurfaceGroupOuterActions.mu ξ (g · b) = 0 := by
  obtain ⟨μ, g, u, hg, tr⟩ := fs_gb' (β := 2 * κ) k0 A o1
  have tg := connection_mulVec_gauge hg
  obtain ⟨G, gG⟩ := u.exists_right_inv
  have Gg' : G * g = 1 := mul_eq_one_comm.1 gG
  have Gg : ∀ y, G *ᵥ (g *ᵥ y) = y := fun y => by rw [mulVec_mulVec, Gg', one_mulVec]
  have gg : ∀ y, g *ᵥ (G *ᵥ y) = y := fun y => by rw [mulVec_mulVec, gG, one_mulVec]
  have mr : ∀ y, SurfaceGroupOuterActions.mu ξ (g *ᵥ y) = (mv ξ ᵥ* g) ⬝ᵥ y := fun y => (mu_eq_dotProduct ..).trans (dotProduct_mulVec ..)
  have dv : ∀ y q, mv ξ ᵥ* g = y • q → ∃ ζ, ξ = (y : PolynomialPowerSeries k⟦X⟧) • ζ := fun y q o => by
    have := congrArg (· ᵥ* G) o
    simp only [vecMul_vecMul, gG, vecMul_one, smul_vecMul] at this
    exact ⟨-mv (q ᵥ* G), funext fun a => a.rec (fun a => by simpa [mv] using congrFun this (.inr a)) fun a => by simpa [mv, neg_eq_iff_eq_neg] using congrFun this (.inl a)⟩
  obtain ⟨y, q, ω, r1, r2⟩ := fs_st (β := 2 * κ) k0 μ (ρ := mv ξ ᵥ* g) (fun o => (dv 0 0 (by simp [o])).elim fun ζ e => x1 (funext fun a => by simp [e])) fun y o => by
    rw [← mr] at o ⊢
    exact tg y ▸ o4 _ o
  obtain ⟨ζ, hζ⟩ := dv y q r1
  obtain ⟨η, hη⟩ : ∃ η, η = G *ᵥ ξ := ⟨_, rfl⟩
  have gη : g *ᵥ η = ξ := hη ▸ gg _
  have η1 : ∀ b, D0 κ (2 * κ) (η b) = -μ b • η b := fun b => by
    have := congrArg (G *ᵥ ·) ((tg η).symm.trans (gη ▸ o2))
    simp only [Gg, mulVec_zero] at this
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left (congrFun this b)
  have η0 : ∀ b, cf 0 0 0 (η b) = 0 := fun b => by simp [hη, mulVec, dotProduct, (g1_c _ _).1, x0]
  have hb : ∃ b, cf 1 0 0 (η b) ≠ 0 := by_contra fun o => x1 (funext fun a => by rw [← gη]; simp [mulVec, dotProduct, (g1_c _ _).2.1, η0, not_exists_not.1 o])
  have hc : ∃ b, cf 0 0 1 (η b) ≠ 0 := by_contra fun o => a1 (funext fun a => by rw [← gη]; simp [mulVec, dotProduct, (g1_c _ _).2.2, η0, not_exists_not.1 o])
  have y0 : cf 0 0 0 y ≠ 0 := fun z => by
    obtain ⟨b, hb⟩ := hb
    obtain ⟨c, hc⟩ := hc
    have e : ∀ b, η b = y * (G *ᵥ ζ) b := fun b => by rw [hη, hζ, mulVec_smul]; rfl
    have u := (weight_eq_of_euler_eigenvector_coeff_ne_zero (η1 b) hb).1
    rw [e, (g1_c _ _).2.1, z, zero_mul, zero_add] at hb
    rw [e, (g1_c _ _).2.2, z, zero_mul, zero_add] at hc
    have v := (weight_eq_of_euler_eigenvector_coeff_ne_zero (η1 b) (i := 0) (m := 0) (j := 1) (by rw [e, (g1_c _ _).2.2, z, zero_mul, zero_add]; exact mul_ne_zero (left_ne_zero_of_mul hc) (right_ne_zero_of_mul hb))).1
    exact k0 (by push_cast at u v; linear_combination v - u)
  obtain ⟨a, ha⟩ := Function.ne_iff.1 x1
  have yl : ∀ i m, cf i (m + 1) 0 y = 0 := fun i m => by
    have := Polynomial.natDegree_le_of_dvd (show coeff 0 y ∣ coeff 0 (ξ a) by simp [hζ]) fun o => ha (by simp only [Function.comp, cf, o]; simp)
    rw [cf, Polynomial.coeff_eq_zero_of_natDegree_lt (this.trans_lt (Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun l o => ?_))), map_zero]
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt o)
    exact PowerSeries.ext fun i => o1' a i l
  obtain rfl : ω = -e := by
    let z : Fin h ⊕ Fin h → PolynomialPowerSeries k⟦X⟧ := Pi.single a.swap 1
    have z0 : ∀ i n b, cf i (n + 1) 0 (z b) = 0 := fun i n b => by by_cases o : b = a.swap <;> simp [z, o, cf, Polynomial.coeff_one]
    have m1 : ∀ w, cf 1 0 0 (SurfaceGroupOuterActions.mu ξ w) = SurfaceGroupOuterActions.mu (cf 1 0 0 ∘ ξ) (cf 0 0 0 ∘ w) := fun w => by simp [SurfaceGroupOuterActions.mu, (g1_c _ _).2.1, x0]
    have m2 : SurfaceGroupOuterActions.mu ξ z = y * q ⬝ᵥ (G *ᵥ z) := by rw [← smul_eq_mul, ← smul_dotProduct, ← r1, ← mr, gg]
    have m3 : D0 κ (2 * κ) (SurfaceGroupOuterActions.mu ξ z) = D0 κ (2 * κ) y * q ⬝ᵥ (G *ᵥ z) + SurfaceGroupOuterActions.mu ξ (fs_th κ (2 * κ) A z) - ω • SurfaceGroupOuterActions.mu ξ z := by
      rw [m2, ← gg z, tg, mr, r1, Gg, D0_mul, smul_dotProduct, ← a0_eq_D0 (_ ⬝ᵥ _)]
      simp only [dotProduct, map_sum, a0_eq_D0, D0_mul, r2, Finset.mul_sum, smul_eq_mul, add_sub_assoc, ← Finset.sum_sub_distrib, Algebra.smul_def, map_sub]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)
    have m4 : cf 0 0 0 (q ⬝ᵥ (G *ᵥ z)) = 0 := (mul_eq_zero.1 (by rw [← (g1_c _ _).1, ← m2]; simp [SurfaceGroupOuterActions.mu, (g1_c _ _).1, x0])).resolve_left y0
    have m5 : cf 1 1 0 (SurfaceGroupOuterActions.mu ξ z) = 0 := by simp [SurfaceGroupOuterActions.mu, polynomialPowerSeries_coeff_mul, Finset.Nat.antidiagonal_succ, z0, show ∀ i b, cf i 1 0 (ξ b) = 0 from fun i b => o1' b i 0]
    have m6 : c0 A *ᵥ (cf 1 0 0 ∘ ξ) = κ • (cf 1 0 0 ∘ ξ) := funext fun b => by
      have := congrArg (cf 1 0 0) (congrFun o2 b)
      simp only [fs_th, Pi.sub_apply, Function.comp, polynomialPowerSeries_coeff_sub, cf_D0_eq_weight_mul_add, mulVec, dotProduct, polynomialPowerSeries_coeff_sum, (g1_c _ _).2.1, x0, o1' b 1 0, Pi.zero_apply, polynomialPowerSeries_coeff_zero, map_apply, Pi.smul_apply, smul_eq_mul, mul_zero, add_zero] at this ⊢
      linear_combination -this
    have m7 : cf 0 0 0 ∘ fs_th κ (2 * κ) A z = -(c0 A *ᵥ (cf 0 0 0 ∘ z)) := funext fun b => by simp [fs_th, mulVec, dotProduct, (g1_c _ _).1, z0]
    have m8 : SurfaceGroupOuterActions.mu (cf 1 0 0 ∘ ξ) (cf 0 0 0 ∘ z) ≠ 0 := by
      rw [← m1, mu_eq_dotProduct, dotProduct_single, mul_one]
      cases a <;> simpa [mv] using ha
    have := congrArg (cf 1 0 0) m3
    have c := c2 (cf 1 0 0 ∘ ξ) (cf 0 0 0 ∘ z)
    rw [polynomialPowerSeries_coeff_sub, polynomialPowerSeries_coeff_add, polynomialPowerSeries_coeff_smul, cf_D0_eq_weight_mul_add, (g1_c _ _).2.1, cf_D0_eq_weight_mul_add, yl, m4, m5, m1, m1, m7, symplectic_form_neg_right] at this
    rw [m6, symplectic_form_smul_left] at c
    exact mul_right_cancel₀ m8 (by linear_combination this - c)
  refine ⟨μ, g, G, η, gG, Gg', hg, tr, gη, η1, hb, hc, fun b hφ => ?_⟩
  have e1 : SurfaceGroupOuterActions.mu ξ (g · b) = y * q b := (mu_eq_dotProduct ..).trans (congrFun r1 b)
  rw [e1, show q b = 0 from polynomialPowerSeries_coeff_ext fun i n j => by_contra fun o => ?_, mul_zero]
  rw [polynomialPowerSeries_coeff_zero] at o
  obtain ⟨w, rfl⟩ := weight_eq_of_euler_eigenvector_coeff_ne_zero (r2 b) o
  have w1 : φ ((i : k) * κ) = i := by rw [← nsmul_eq_mul, map_nsmul, f1, nsmul_eq_mul, mul_one]
  have w2 : φ ((j : k) * (2 * κ)) = 2 * j := by rw [← nsmul_eq_mul, map_nsmul, two_mul, map_add, f1, nsmul_eq_mul]; ring
  have w3 := congrArg φ w
  rw [map_add, w1, w2, sub_neg_eq_add, map_add] at w3
  rw [map_neg] at hφ
  have i0 := Nat.cast_nonneg (α := ℝ) i
  have j0 := Nat.cast_nonneg (α := ℝ) j
  obtain rfl : i = 0 := Nat.cast_eq_zero.1 (show (i : ℝ) = 0 by linarith)
  obtain rfl : j = 0 := Nat.cast_eq_zero.1 (show (j : ℝ) = 0 by linarith)
  exact o ((mul_eq_zero.1 (by rw [← (g1_c _ _).1, ← e1]; simp [SurfaceGroupOuterActions.mu, (g1_c _ _).1, x0])).resolve_left y0)
end ProPGrothendieck.SO.A.U
