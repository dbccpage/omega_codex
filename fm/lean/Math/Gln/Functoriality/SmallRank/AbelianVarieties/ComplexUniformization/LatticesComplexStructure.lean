import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ThetaFunctions
section
open Complex
open scoped Matrix
noncomputable section
namespace UnitaryShimuraModels.Un
variable {g g' : ℕ}
theorem lat_zero {Γ : Submodule ℤ (Fin g → ℂ)} (hΓ : UnitarySimilitudeShimura.IsLat Γ) {z : Fin g → ℂ}
    (h : ∀ n : ℕ, 0 < n → ∃ w ∈ Γ, n • w = z) : z = 0 := by
  obtain ⟨b, rfl⟩ := hΓ
  refine b.ext_elem fun i => ?_
  have key : ∀ n : ℕ, 0 < n → ∃ m : ℤ, (n : ℝ) * m = b.repr z i := fun n hn => by
    obtain ⟨w, hw, rfl⟩ := h n hn
    obtain ⟨m, hm⟩ := (b.mem_span_iff_repr_mem ℤ w).1 hw i
    exact ⟨m, by rw [map_nsmul, Finsupp.smul_apply, ← hm]; simp⟩
  obtain ⟨n, hn⟩ := exists_nat_gt |b.repr z i|
  have hn0 : 0 < n := by exact_mod_cast (abs_nonneg _).trans_lt hn
  obtain ⟨m, hm⟩ := key n hn0
  have : m = 0 := by
    by_contra c
    have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs c
    rw [← hm, abs_mul, Nat.abs_cast] at hn
    nlinarith [(Nat.cast_pos (α := ℝ)).2 hn0]
  simp [← hm, this]
theorem add_zero {Γ : Submodule ℤ (Fin g → ℂ)} (hΓ : UnitarySimilitudeShimura.IsLat Γ) {M : Type} [AddCommGroup M] [Module ℚ M]
    (f : M →+ (Fin g → ℂ)) (h : ∀ y, f y ∈ Γ) (y : M) : f y = 0 :=
  lat_zero hΓ fun n hn => ⟨f ((n : ℚ)⁻¹ • y), h _, by
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]⟩
theorem lat_span {Γ : Submodule ℤ (Fin g → ℂ)} (hΓ : UnitarySimilitudeShimura.IsLat Γ) {S : Submodule ℝ (Fin g → ℂ)}
    (h : ∀ z ∈ Γ, z ∈ S) (z) : z ∈ S := by
  obtain ⟨b, rfl⟩ := hΓ
  have : ⊤ ≤ S := b.span_eq.ge.trans (Submodule.span_le.2 (by
    rintro _ ⟨i, rfl⟩; exact h _ (Submodule.subset_span ⟨i, rfl⟩)))
  exact this trivial
theorem lat_ext {Γ : Submodule ℤ (Fin g → ℂ)} (hΓ : UnitarySimilitudeShimura.IsLat Γ) {M : Type} [AddCommGroup M] [Module ℝ M]
    {f f' : (Fin g → ℂ) →ₗ[ℝ] M} (h : ∀ z ∈ Γ, f z = f' z) : f = f' :=
  LinearMap.ext (lat_span hΓ (S := LinearMap.eqLocus f f') h)
theorem lat_ext₂ {Γ : Submodule ℤ (Fin g → ℂ)} (hΓ : UnitarySimilitudeShimura.IsLat Γ)
    {E E' : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ} (h : ∀ z ∈ Γ, ∀ w ∈ Γ, E z w = E' z w) : E = E' :=
  lat_ext hΓ fun z hz => lat_ext hΓ (h z hz)
theorem real_zero {x : ℝ} (h : ∀ n : ℕ, 0 < n → ∃ m : ℤ, (n : ℝ) * m = x) : x = 0 := by
  obtain ⟨n, hn⟩ := exists_nat_gt |x|
  have hn0 : 0 < n := by exact_mod_cast (abs_nonneg _).trans_lt hn
  obtain ⟨m, hm⟩ := h n hn0
  have : m = 0 := by
    by_contra c
    have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs c
    rw [← hm, abs_mul, Nat.abs_cast] at hn
    nlinarith [(Nat.cast_pos (α := ℝ)).2 hn0]
  simp [← hm, this]
theorem exp_eq {x y : ℝ} (h : exp (2 * Real.pi * I * x) = exp (2 * Real.pi * I * y)) : ∃ m : ℤ, x - y = m := by
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨m, ?_⟩
  have : (2 * Real.pi * I) * ((x - y : ℝ) : ℂ) = (2 * Real.pi * I) * m := by push_cast; linear_combination hm
  exact_mod_cast mul_left_cancel₀ Complex.two_pi_I_ne_zero this
theorem skew {E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ} (h : ∀ v, E v v = 0) (v w) : E v w = -E w v := by
  have := h (v + w)
  simp only [map_add, LinearMap.add_apply, h] at this
  linarith
theorem nondeg {Γ : Submodule ℤ (Fin g → ℂ)} {E} (h : UnitarySimilitudeShimura.RForm Γ E) {z : Fin g → ℂ} (hz : ∀ w, E w z = 0) : z = 0 := by
  by_contra c
  exact (h.2 z c).ne' (hz _)
theorem J_eq {H : Type} [AddCommGroup H] [Module ℝ H] (E : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (nd : ∀ z, (∀ w, E w z = 0) → z = 0)
    (S J J' : Module.End ℝ H) (r : ℝ) (hr : r ≠ 0) (hS : S * S = -(r ^ 2) • 1) (hJ : J * J = -1) (hJ' : J' * J' = -1)
    (c : S * J = J * S) (c' : S * J' = J' * S) (sS : ∀ z w, E (S z) w = -E z (S w))
    (sJ : ∀ z w, E (J z) w = -E z (J w)) (sJ' : ∀ z w, E (J' z) w = -E z (J' w))
    (hk : ∀ z, S z + r • J z = 0 ↔ S z + r • J' z = 0) : J = J' := by
  have sq : ∀ K : Module.End ℝ H, K * K = -1 → S * K = K * S → (S + r • K) * ((S + r • K) - 2 • S) = 0 := by
    intro K h1 h2
    have : (S + r • K) * ((S + r • K) - 2 • S) = -(S * S) + r • (S * K) - r • (K * S) + (r * r) • (K * K) := by
      simp only [two_smul, mul_sub, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
      abel
    rw [this, hS, h1, h2, sq]; simp
  set P := S + r • J
  set P' := S + r • J'
  have sP : ∀ z w, E (P z) w = -E z (P w) := fun z w => by simp [P, sS, sJ]; ring
  have sP' : ∀ z w, E (P' z) w = -E z (P' w) := fun z w => by simp [P', sS, sJ']; ring
  have q := sq J hJ c
  have q' := sq J' hJ' c'
  have e1 : ∀ z, P (P' z - 2 • S z) = 0 := fun z => (hk _).2 (LinearMap.congr_fun q' z)
  have e2 : ∀ z, P' (P z - 2 • S z) = 0 := fun z => (hk _).1 (LinearMap.congr_fun q z)
  have e3 : ∀ z, P (P z - 2 • S z) = 0 := fun z => LinearMap.congr_fun q z
  have cP : ∀ z, P (S z) = S (P z) := fun z => by
    have : S (J z) = J (S z) := LinearMap.congr_fun c z
    simp [P, this]
  have cP' : ∀ z, P' (S z) = S (P' z) := fun z => by
    have : S (J' z) = J' (S z) := LinearMap.congr_fun c' z
    simp [P', this]
  have e4 : ∀ z, P (P' z) = P (P z) := fun z => by
    have a := e1 z; have b := e3 z
    rw [map_sub, sub_eq_zero] at a b; rw [a, b]
  have e5 : ∀ z, P' (P z) = P (P z) := fun z => by
    rw [← sub_eq_zero]
    refine nd _ fun w => ?_
    have a := sP' w (P z); have b := sP (P' w) z; have a' := sP w (P z); have b' := sP (P w) z
    rw [e4] at b
    rw [map_sub]; linarith
  have e6 : ∀ z, S (P z - P' z) = 0 := fun z => by
    have a := e2 z; have b := e3 z
    rw [map_sub, e5, map_nsmul, cP', sub_eq_zero] at a
    rw [map_sub, map_nsmul, cP, sub_eq_zero, a] at b
    have : (2 : ℝ) • S (P' z) = (2 : ℝ) • S (P z) := by simpa [two_smul] using b
    rw [map_sub, smul_right_injective _ two_ne_zero this, sub_self]
  ext z
  have a : S (S (P z - P' z)) = -(r ^ 2) • (P z - P' z) := LinearMap.congr_fun hS _
  rw [e6, map_zero, eq_comm, smul_eq_zero, neg_eq_zero, sub_eq_zero] at a
  have b := a.resolve_left (pow_ne_zero 2 hr)
  simpa [P, P', hr] using smul_right_injective _ hr (add_left_cancel (b : S z + r • J z = S z + r • J' z))
end UnitaryShimuraModels.Un
end
end
section
open Complex
open scoped Matrix ComplexConjugate ComplexOrder
noncomputable section
namespace UnitaryShimuraModels.Ui
open Un
variable {g : ℕ}
theorem cplx (T T' : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ)) (h1 : ∀ z, T (T' z) = z) (h2 : ∀ z, T' (T z) = z)
    (A A' : Module.End ℂ (Fin g → ℂ)) (α : ℂ) (hα : α.im ≠ 0)
    (hA : ∀ z, A' (A' z) = (2 * α.re) • A' z - (normSq α) • z) (hT : ∀ z, T (A' z) = A (T z))
    (E E' : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ) (J : ∀ v w, E (I • v) (I • w) = E v w)
    (J' : ∀ v w, E' (I • v) (I • w) = E' v w) (nd : ∀ z, (∀ w, E' w z = 0) → z = 0) (ρ : ℝ) (hρ : ρ ≠ 0)
    (hE : ∀ z w, E (T z) (T w) = ρ * E' z w) (adj : ∀ z w, E' (A' z) w = 2 * α.re * E' z w - E' z (A' w))
    (hk : ∀ z, A' z - conj α • z = 0 ↔ A (T z) - conj α • T z = 0) :
    ∃ T₀ : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ), ∀ z, T₀ z = T z := by
  let K : Module.End ℝ (Fin g → ℂ) := (I • (1 : Module.End ℂ (Fin g → ℂ))).restrictScalars ℝ
  have hK : ∀ z, K z = I • z := fun z => rfl
  have II : ∀ z : Fin g → ℂ, I • I • z = -z := fun z => by rw [smul_smul, I_mul_I, neg_one_smul]
  have sk : ∀ F : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ, (∀ v w, F (I • v) (I • w) = F v w) →
      ∀ v w, F (I • v) w = -F v (I • w) := fun F h v w => by
    rw [← h (I • v) w, II]; simp
  have hT' : ∀ z, T' (A z) = A' (T' z) := fun z => by rw [← h1 z, ← hT, h2, h2]
  have ra : ∀ (r : ℝ) z, A' (r • z) = r • A' z := fun r z => A'.map_smul_of_tower r z
  have cj : ∀ z : Fin g → ℂ, conj α • z = α.re • z - α.im • I • z := fun z => by
    ext i; simp [Complex.ext_iff]; ring
  have key := J_eq E' nd (A'.restrictScalars ℝ - α.re • 1) K (T' ∘ₗ K ∘ₗ T) α.im hα
    (by
      refine LinearMap.ext fun z => ?_
      simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.restrictScalars_apply, LinearMap.smul_apply,
        Module.End.one_apply, map_sub, ra, hA, normSq_apply]
      module)
    (LinearMap.ext fun z => II z)
    (LinearMap.ext fun z => by simp [hK, h1, II, h2])
    (LinearMap.ext fun z => by simp [hK, smul_sub, smul_comm I α.re])
    (LinearMap.ext fun z => by simp [hK, hT, ← hT', smul_sub, smul_comm I α.re])
    (fun z w => by simp [adj]; ring) (sk E' J')
    (fun z w => mul_left_cancel₀ hρ (by
      rw [mul_neg, ← hE, ← hE]
      simp only [LinearMap.comp_apply, h1, hK]
      exact sk E J _ _))
    (fun z => by
      have a : (A'.restrictScalars ℝ - α.re • 1 : Module.End ℝ _) z + α.im • K z = A' z - conj α • z := by
        simp only [cj, hK, LinearMap.sub_apply, LinearMap.restrictScalars_apply, LinearMap.smul_apply,
          Module.End.one_apply]; abel
      have b : (A'.restrictScalars ℝ - α.re • 1 : Module.End ℝ _) z + α.im • (T' ∘ₗ K ∘ₗ T) z =
          T' (A (T z) - conj α • T z) := by
        simp only [cj, hK, LinearMap.sub_apply, LinearMap.restrictScalars_apply, LinearMap.smul_apply,
          Module.End.one_apply, LinearMap.comp_apply, map_sub, map_smul, hT', h2]; abel
      rw [a, b, hk]
      exact ⟨fun h => by rw [h, map_zero], fun h => by rw [← h1 (_ - _), h, map_zero]⟩)
  have TI : ∀ z, T (I • z) = I • T z := fun z => by
    have : K z = T' (K (T z)) := LinearMap.congr_fun key z
    rw [← hK, this, h1, hK]
  have sm : ∀ (a : ℂ) (z : Fin g → ℂ), a • z = a.re • z + a.im • I • z := fun a z => by
    ext i; simp [Complex.ext_iff]; ring
  exact ⟨⟨T.toAddHom, fun a z => by
    change T _ = a • T z
    rw [sm a z, sm a (T z), map_add, map_smul, map_smul, TI]⟩, fun z => rfl⟩
theorem prop_of {N : ℕ} {v a : Fin N → ℂ} (hv : v ≠ 0) (h : ∀ y, star v ⬝ᵥ y = 0 → star a ⬝ᵥ y = 0) :
    ∃ l : ℂ, a = l • v := by
  have n : star v ⬝ᵥ v ≠ 0 := fun e => hv (dotProduct_star_self_eq_zero.1 e)
  refine ⟨(star v ⬝ᵥ a) / (star v ⬝ᵥ v), ?_⟩
  set l := (star v ⬝ᵥ a) / (star v ⬝ᵥ v) with hl
  have h0 : star v ⬝ᵥ (a - l • v) = 0 := by
    rw [dotProduct_sub, dotProduct_smul, hl, smul_eq_mul, div_mul_cancel₀ _ n, sub_self]
  rw [← sub_eq_zero, ← dotProduct_star_self_eq_zero]
  calc star (a - l • v) ⬝ᵥ (a - l • v) = star a ⬝ᵥ (a - l • v) - star l • (star v ⬝ᵥ (a - l • v)) := by
        rw [← smul_dotProduct, ← sub_dotProduct, ← star_smul, ← star_sub]
    _ = 0 := by rw [h _ h0, h0]; simp
end UnitaryShimuraModels.Ui
end
end
