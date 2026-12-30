import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part01.Lemmas.Part33

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open Module Function Polynomial ProPGrothendieck.AbsoluteGenusZero.N

section geo
variable {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]

theorem t4_geo (N : ℕ) (hN : 0 < N) (δ : End k V) (hΦ : aeval δ (cyclotomic N ℤ) = 0) (e : ℕ) :
    ∑ κ ∈ Finset.range N, δ ^ (e * κ) = if N ∣ e then (N : k) • 1 else 0 := by
  have h1 : δ ^ N = 1 := by
    obtain ⟨c, hc⟩ := cyclotomic.dvd_X_pow_sub_one N ℤ
    have := congrArg (aeval δ) hc
    rw [map_mul, hΦ, zero_mul, map_sub, map_pow, aeval_X, map_one] at this
    exact sub_eq_zero.1 this
  split_ifs with h
  · obtain ⟨c, rfl⟩ := h
    have : ∀ κ ∈ Finset.range N, δ ^ (N * c * κ) = 1 := fun κ _ => by
      rw [mul_assoc, pow_mul, h1, one_pow]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
  · have hμ := Complex.isPrimitiveRoot_exp N hN.ne'
    have hd : cyclotomic N ℚ ∣ ∑ κ ∈ Finset.range N, (X : ℚ[X]) ^ (e * κ) := by
      rw [cyclotomic_eq_minpoly_rat hμ hN]
      refine minpoly.dvd ℚ _ ?_
      simp only [map_sum, map_pow, aeval_X, pow_mul]
      have hne : Complex.exp (2 * Real.pi * Complex.I / N) ^ e - 1 ≠ 0 := fun h0 =>
        h ((hμ.pow_eq_one_iff_dvd e).1 (sub_eq_zero.1 h0))
      refine (mul_eq_zero.1 ?_).resolve_right hne
      rw [geom_sum_mul, ← pow_mul, mul_comm e, pow_mul, hμ.pow_eq_one, one_pow, sub_self]
    have hd' := Polynomial.map_dvd (algebraMap ℚ k) hd
    rw [map_cyclotomic] at hd'
    obtain ⟨c, hc⟩ := hd'
    have := congrArg (aeval δ) hc
    have hk : aeval δ (cyclotomic N k) = 0 := by
      rw [← map_cyclotomic N (algebraMap ℤ k), aeval_map_algebraMap, hΦ]
    rw [map_mul, hk, zero_mul] at this
    simpa [Polynomial.map_sum, Polynomial.map_pow] using this

theorem t4_dvd (N y α : ℕ) (hα : α < N) : N ∣ y + (N - α) ↔ α = y % N := by
  have hy := Nat.div_add_mod y N
  have hlt := Nat.mod_lt y (by omega : 0 < N)
  constructor
  · intro h
    have h1 : y + (N - α) = N * (y / N) + (y % N + (N - α)) := by omega
    rw [h1] at h
    have h2 := (Nat.dvd_add_right (Dvd.intro _ rfl)).1 h
    have := Nat.eq_of_dvd_of_lt_two_mul (by omega) h2 (by omega)
    omega
  · rintro rfl
    refine ⟨y / N + 1, ?_⟩
    rw [Nat.mul_succ]
    omega

theorem t4_avg (N : ℕ) (hN : 0 < N) (δ : End k V) (hΦ : aeval δ (cyclotomic N ℤ) = 0)
    (A : Finset ℕ) (y : ℕ) :
    ∑ z : Fin N × Fin N, (if (z.1 : ℕ) ∈ A then (N : k)⁻¹ else 0) • δ ^ ((y + (N - z.1)) * z.2) =
      if y % N ∈ A then 1 else 0 := by
  have hN0 : (N : k) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  rw [Fintype.sum_prod_type]
  have h1 : ∀ α : Fin N, ∑ κ : Fin N, (if (α : ℕ) ∈ A then (N : k)⁻¹ else 0) •
      δ ^ ((y + (N - α)) * κ) = if (α : ℕ) = y % N then (if y % N ∈ A then 1 else 0) else 0 := by
    intro α
    rw [← Finset.smul_sum, Fin.sum_univ_eq_sum_range (fun κ => δ ^ ((y + (N - α)) * κ)) N,
      t4_geo N hN δ hΦ]
    simp only [t4_dvd N y α α.2]
    by_cases h2 : (α : ℕ) = y % N
    · rw [if_pos h2, if_pos h2, h2]
      split_ifs
      · rw [smul_smul, inv_mul_cancel₀ hN0, one_smul]
      · rw [zero_smul]
    · rw [if_neg h2, if_neg h2, smul_zero]
  rw [Finset.sum_congr rfl fun α _ => h1 α,
    Finset.sum_eq_single (⟨y % N, Nat.mod_lt y hN⟩ : Fin N) (fun α _ hα => if_neg fun e =>
      hα (Fin.ext e)) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
end geo

section
variable {p : ℕ} [Fact p.Prime] {E M V : Type} [AddCommGroup E] [Module ℚ_[p] E] [AddCommGroup M]
  [Module ℚ_[p] M] [AddCommGroup V] [Module ℚ_[p] V]

theorem t4_int (R : M →ₗ[ℚ_[p]] V) (f : End ℚ_[p] M) (f' : End ℚ_[p] V) (h : R ∘ₗ f = f' ∘ₗ R)
    (K : ℕ) (v : M) : R ((f ^ K) v) = (f' ^ K) (R v) := by
  induction K generalizing v with
  | zero => rfl
  | succ K ih =>
    rw [pow_succ, pow_succ, End.mul_apply, End.mul_apply, ih]
    exact congrArg _ (LinearMap.congr_fun h v)

theorem t4_term (R : M →ₗ[ℚ_[p]] V) (d s : End ℚ_[p] M) (δ ς : End ℚ_[p] V)
    (hd : R ∘ₗ d = δ ∘ₗ R) (hs : R ∘ₗ s = ς ∘ₗ R) (t : (End ℚ_[p] E)ˣ) (x : ℕ)
    (L : Set (V →ₗ[ℚ_[p]] E)) (hL : ∀ j ∈ L, j ∘ₗ δ ∈ L ∧ j ∘ₗ ς = t.1 ∘ₗ j ∘ₗ δ ^ x)
    (j : V →ₗ[ℚ_[p]] E) (hj : j ∈ L) (K l : ℕ) :
    (t⁻¹ ^ K).1 ∘ₗ (j ∘ₗ R) ∘ₗ (s ^ K * d ^ l) = j ∘ₗ (δ ^ (x * K + l)) ∘ₗ R := by
  have hδ : ∀ (a : ℕ), ∀ j ∈ L, j ∘ₗ δ ^ a ∈ L := by
    intro a
    induction a with
    | zero => intro j hj; exact hj
    | succ a ih => intro j hj; rw [pow_succ']; exact ih _ (hL j hj).1
  have hς : ∀ (K : ℕ), ∀ j ∈ L, ∀ v, j ((ς ^ K) v) = (t ^ K).1 (j ((δ ^ (x * K)) v)) := by
    intro K
    induction K with
    | zero => intro j _ v; rfl
    | succ K ih =>
      intro j hj v
      have h1 := LinearMap.congr_fun (hL j hj).2 ((ς ^ K) v)
      have h2 := ih _ (hδ x j hj) v
      simp only [LinearMap.comp_apply] at h1 h2
      rw [pow_succ', End.mul_apply, h1, h2, pow_succ', Units.val_mul, End.mul_apply, Nat.mul_succ,
        add_comm, pow_add, End.mul_apply]
  have hu : ∀ w, (t⁻¹ ^ K).1 ((t ^ K).1 w) = w := fun w => by
    have : (t⁻¹ ^ K * t ^ K : (End ℚ_[p] E)ˣ) = 1 := by rw [inv_pow, inv_mul_cancel]
    exact LinearMap.congr_fun (congrArg Units.val this) w
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, End.mul_apply]
  rw [t4_int R s ς hs, t4_int R d δ hd, hς K j hj, hu, pow_add, End.mul_apply]

def t4G {N : ℕ} (ϖ : End ℚ_[p] M) (c : Fin N → RationalSubfieldOfPadics p) (T : Fin N → End ℚ_[p] E)
    (U : Fin N → End ℚ_[p] M) : Submodule ℚ_[p] (M →ₗ[ℚ_[p]] E) where
  carrier := {j | j ∘ₗ ϖ = ∑ i, c i • T i ∘ₗ j ∘ₗ U i}
  add_mem' := fun {x y} hx hy => by
    have hx' : x ∘ₗ ϖ = ∑ i, c i • T i ∘ₗ x ∘ₗ U i := hx
    have hy' : y ∘ₗ ϖ = ∑ i, c i • T i ∘ₗ y ∘ₗ U i := hy
    change (x + y) ∘ₗ ϖ = ∑ i, c i • T i ∘ₗ (x + y) ∘ₗ U i
    simp only [LinearMap.add_comp, LinearMap.comp_add, smul_add, Finset.sum_add_distrib, hx', hy']
  zero_mem' := by simp
  smul_mem' := fun a x hx => by
    have hx' : x ∘ₗ ϖ = ∑ i, c i • T i ∘ₗ x ∘ₗ U i := hx
    change (a • x) ∘ₗ ϖ = ∑ i, c i • T i ∘ₗ (a • x) ∘ₗ U i
    simp only [LinearMap.smul_comp, LinearMap.comp_smul, hx', Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
end
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
