import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace FiniteOrbitPowers

variable {L : Type} [Field L] (φ : L ≃+* L)

theorem iter_add (n : ℕ) (x y : L) : (⇑φ)^[n] (x + y) = (⇑φ)^[n] x + (⇑φ)^[n] y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, map_add, ih]

theorem iter_mul (n : ℕ) (x y : L) : (⇑φ)^[n] (x * y) = (⇑φ)^[n] x * (⇑φ)^[n] y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, map_mul, ih]

theorem iter_cong {x : L} {M a b : ℕ} (hx : (⇑φ)^[M] x = x) (h : a % M = b % M) :
    (⇑φ)^[a] x = (⇑φ)^[b] x := by
  have hP : Function.IsPeriodicPt (⇑φ) M x := hx
  rw [← hP.iterate_mod_apply a, ← hP.iterate_mod_apply b, h]

theorem iter_per {x : L} {M : ℕ} (hx : (⇑φ)^[M] x = x) (b : ℕ) :
    (⇑φ)^[M] ((⇑φ)^[b] x) = (⇑φ)^[b] x := by
  rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hx]

variable (hP : ∀ x : L, ∃ N, 1 ≤ N ∧ (⇑φ)^[N] x = x)

def per (x : L) : ℕ := Classical.choose (hP x)

theorem per_spec (x : L) : 1 ≤ per φ hP x ∧ (⇑φ)^[per φ hP x] x = x := Classical.choose_spec (hP x)

def trF (J : ℕ → ℕ) (x : L) : L := (⇑φ)^[J (per φ hP x)] x

variable {J : ℕ → ℕ} (hJ : ∀ N M, 1 ≤ N → 1 ≤ M → N ∣ M → J M % N = J N % N)
include hJ

theorem orbitwisePower_eq_iterate {x : L} {M : ℕ} (hM : 1 ≤ M) (hx : (⇑φ)^[M] x = x) : trF φ hP J x = (⇑φ)^[J M] x := by
  obtain ⟨hN, hNx⟩ := per_spec φ hP x
  have hNM : 1 ≤ per φ hP x * M := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have h1 := hJ _ _ hN hNM (dvd_mul_right _ M)
  have h2 := hJ _ _ hM hNM (dvd_mul_left M _)
  unfold trF
  exact (iter_cong φ hNx h1.symm).trans (iter_cong φ hx h2)

omit hJ in
theorem iterate_period_mul_period_fixes (x y : L) : 1 ≤ per φ hP x * per φ hP y ∧ (⇑φ)^[per φ hP x * per φ hP y] x = x ∧
    (⇑φ)^[per φ hP x * per φ hP y] y = y := by
  obtain ⟨hx1, hx2⟩ := per_spec φ hP x
  obtain ⟨hy1, hy2⟩ := per_spec φ hP y
  have hx : Function.IsPeriodicPt (⇑φ) (per φ hP x) x := hx2
  have hy : Function.IsPeriodicPt (⇑φ) (per φ hP y) y := hy2
  exact ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), hx.mul_const _,
    hy.const_mul _⟩

def trH : L →+* L where
  toFun := trF φ hP J
  map_one' := by
    rw [orbitwisePower_eq_iterate φ hP hJ le_rfl (map_one φ)]
    exact Function.iterate_fixed (map_one φ) _
  map_zero' := by
    rw [orbitwisePower_eq_iterate φ hP hJ le_rfl (map_zero φ)]
    exact Function.iterate_fixed (map_zero φ) _
  map_add' x y := by
    obtain ⟨h1, hx, hy⟩ := iterate_period_mul_period_fixes φ hP x y
    have hs : (⇑φ)^[per φ hP x * per φ hP y] (x + y) = x + y := by rw [iter_add, hx, hy]
    rw [orbitwisePower_eq_iterate φ hP hJ h1 hs, orbitwisePower_eq_iterate φ hP hJ h1 hx, orbitwisePower_eq_iterate φ hP hJ h1 hy, iter_add]
  map_mul' x y := by
    obtain ⟨h1, hx, hy⟩ := iterate_period_mul_period_fixes φ hP x y
    have hs : (⇑φ)^[per φ hP x * per φ hP y] (x * y) = x * y := by rw [iter_mul, hx, hy]
    rw [orbitwisePower_eq_iterate φ hP hJ h1 hs, orbitwisePower_eq_iterate φ hP hJ h1 hx, orbitwisePower_eq_iterate φ hP hJ h1 hy, iter_mul]

theorem orbitwisePowerHom_surjective : Function.Surjective (trH φ hP hJ) := by
  intro y
  obtain ⟨hM, hy⟩ := per_spec φ hP y
  set M := per φ hP y
  refine ⟨(⇑φ)^[M - J M % M] y, ?_⟩
  show trF φ hP J _ = y
  rw [orbitwisePower_eq_iterate φ hP hJ hM (iter_per φ hy _), ← Function.iterate_add_apply]
  have hd : M ∣ J M + (M - J M % M) := by
    have e : J M + (M - J M % M) = (J M - J M % M) + M := by
      have := Nat.mod_le (J M) M
      have := Nat.mod_lt (J M) (show 0 < M by omega)
      omega
    rw [e]
    exact dvd_add (Nat.dvd_sub_mod (J M)) (dvd_refl M)
  have h0 : (J M + (M - J M % M)) % M = 0 % M := by
    rw [Nat.zero_mod]
    exact Nat.mod_eq_zero_of_dvd hd
  rw [iter_cong φ hy h0]
  rfl

def trE : L ≃+* L := RingEquiv.ofBijective (trH φ hP hJ) ⟨(trH φ hP hJ).injective, orbitwisePowerHom_surjective φ hP hJ⟩

theorem orbitwisePowerEquiv_eq_iterate {x : L} {M : ℕ} (hM : 1 ≤ M) (hx : (⇑φ)^[M] x = x) : trE φ hP hJ x = (⇑φ)^[J M] x :=
  orbitwisePower_eq_iterate φ hP hJ hM hx

theorem exists_iterate_orbitwisePowerEquiv_eq (x : L) (m : ℕ) : ∃ k, (⇑(trE φ hP hJ))^[m] x = (⇑φ)^[k] x := by
  obtain ⟨hM, hx⟩ := per_spec φ hP x
  induction m with
  | zero => exact ⟨0, rfl⟩
  | succ m ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨J (per φ hP x) + k, ?_⟩
    rw [Function.iterate_succ_apply', hk, orbitwisePowerEquiv_eq_iterate φ hP hJ hM (iter_per φ hx k), Function.iterate_add_apply]

theorem finite_orbit_orbitwisePowerEquiv (x : L) : {y | ∃ m : ℕ, (⇑(trE φ hP hJ))^[m] x = y}.Finite := by
  obtain ⟨hM, hx⟩ := per_spec φ hP x
  refine (Set.finite_range (fun i : Fin (per φ hP x) => (⇑φ)^[i] x)).subset ?_
  rintro y ⟨m, rfl⟩
  obtain ⟨k, hk⟩ := exists_iterate_orbitwisePowerEquiv_eq φ hP hJ x m
  refine ⟨⟨k % per φ hP x, Nat.mod_lt _ (by omega)⟩, ?_⟩
  rw [hk]
  exact iter_cong φ hx (Nat.mod_mod _ _)

end FiniteOrbitPowers
end G
end PadicSections
