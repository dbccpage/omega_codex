import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DualSelmerFiniteLayers
open IsLocalRing PowerSeries

theorem eq_zero_of_X_pow_dvd {R : Type} [Semiring R] {d : PowerSeries R} (h : ∀ N, (X : PowerSeries R) ^ N ∣ d) :
    d = 0 := by
  ext m
  simpa using (PowerSeries.X_pow_dvd_iff.mp (h (m + 1))) m (Nat.lt_succ_self m)

def invPart {R : Type} [CommRing R] (T : PowerSeries R) : ℕ → PowerSeries R
  | 0 => 0
  | N + 1 => invPart T N + C (coeff N (X - invPart T N)) * T ^ N

theorem invPart_eq {R : Type} [CommRing R] (T : PowerSeries R) (N : ℕ) :
    invPart T N = ∑ k ∈ Finset.range N, C (coeff k (X - invPart T k)) * T ^ k := by
  induction N with
  | zero => simp [invPart]
  | succ N ih => rw [Finset.sum_range_succ, ← ih]; rfl

theorem X_pow_dvd_invPart {R : Type} [CommRing R] (T : PowerSeries R) (h0 : constantCoeff T = 0)
    (h1 : coeff 1 T = 1) (N : ℕ) : (X : PowerSeries R) ^ N ∣ X - invPart T N := by
  obtain ⟨v, hv⟩ := (PowerSeries.X_dvd_iff).mpr h0
  have hv0 : constantCoeff v = 1 := by
    rw [← h1, hv, ← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_succ_X_mul]
  induction N with
  | zero => simp
  | succ N ih =>
    obtain ⟨q, hq⟩ := ih
    have hc : coeff N (X - invPart T N) = constantCoeff q := by
      rw [hq, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply]
    have e : X - invPart T (N + 1) = X ^ N * (q - C (constantCoeff q) * v ^ N) := by
      have hT : T ^ N = X ^ N * v ^ N := by rw [hv, mul_pow]
      rw [show invPart T (N + 1) = invPart T N + C (coeff N (X - invPart T N)) * T ^ N from rfl, hc, hT]
      rw [mul_sub, ← hq]; ring
    obtain ⟨w, hw⟩ := (PowerSeries.X_dvd_iff (φ := q - C (constantCoeff q) * v ^ N)).mpr (by simp [hv0])
    rw [e, hw, pow_succ]
    exact mul_dvd_mul_left _ (dvd_mul_right _ _)

variable {k : Type} [Field k]

theorem X_dvd_of_mem {R : Type} [CommRing R] [IsLocalRing R] (f : R →+* PowerSeries k) [IsLocalHom f] {r : R}
    (hr : r ∈ maximalIdeal R) : (X : PowerSeries k) ∣ f r := by
  rw [PowerSeries.X_dvd_iff]
  by_contra h
  have hu : IsUnit (f r) := PowerSeries.isUnit_iff_constantCoeff.mpr (Ne.isUnit h)
  exact (mem_maximalIdeal r).mp hr (isUnit_of_map_unit f r hu)

theorem X_pow_dvd_of_mem {R : Type} [CommRing R] [IsLocalRing R] (f : R →+* PowerSeries k) [IsLocalHom f] (N : ℕ)
    {r : R} (hr : r ∈ maximalIdeal R ^ N) : (X : PowerSeries k) ^ N ∣ f r := by
  have h1 : Ideal.map f (maximalIdeal R) ≤ Ideal.span {X} := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    exact Ideal.mem_span_singleton.mpr (X_dvd_of_mem f hx)
  have h2 : Ideal.map f (maximalIdeal R ^ N) ≤ Ideal.span {(X : PowerSeries k) ^ N} := by
    rw [Ideal.map_pow, ← Ideal.span_singleton_pow]
    exact Ideal.pow_right_mono h1 N
  exact Ideal.mem_span_singleton.mp (h2 (Ideal.mem_map_of_mem f hr))

theorem exists_lim {R : Type} [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (f : R →+* PowerSeries k) [IsLocalHom f] (ξ : R) (hξ : ξ ∈ maximalIdeal R) (c : ℕ → R) :
    ∃ b : R, ∀ N, (X : PowerSeries k) ^ N ∣ f b - ∑ i ∈ Finset.range N, f (c i) * f ξ ^ i := by
  set s : ℕ → R := fun N => ∑ i ∈ Finset.range N, c i * ξ ^ i with hs
  have hI : ∀ m : ℕ, (maximalIdeal R ^ m • ⊤ : Submodule R R) = (maximalIdeal R ^ m : Ideal R) := fun m => by
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
  have cau : ∀ m n, m ≤ n → s n - s m ∈ maximalIdeal R ^ m := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      have : s (n + 1) - s m = (s n - s m) + c n * ξ ^ n := by
        simp only [hs, Finset.sum_range_succ]; ring
      rw [this]
      exact Ideal.add_mem _ ih (Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right hmn (Ideal.pow_mem_pow hξ n)))
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (IsAdicComplete.toIsPrecomplete (I := maximalIdeal R) (M := R))
    (f := s) (fun {m n} hmn => by
      rw [SModEq.sub_mem, hI]
      have := neg_mem (cau m n hmn)
      simpa using this)
  refine ⟨L, fun N => ?_⟩
  have hN : L - s N ∈ maximalIdeal R ^ N := by
    have := (SModEq.sub_mem.mp (hL N)); rw [hI] at this
    simpa using neg_mem this
  have := X_pow_dvd_of_mem f N hN
  simpa [hs, map_sub, map_sum, map_mul, map_pow] using this

theorem X_pow_dvd_sub_sum {R : Type} [CommRing R] (Y : PowerSeries R) (N : ℕ) :
    (X : PowerSeries R) ^ N ∣ Y - ∑ i ∈ Finset.range N, C (coeff i Y) * X ^ i := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro m hm
  simp [Finset.mem_range.mpr hm]

section
variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) k]

theorem mem_max_of_map {R : Type} [CommRing R] [IsLocalRing R] (f : R →+* PowerSeries k) {T : PowerSeries (ZMod p)}
    (h0 : constantCoeff T = 0) {r : R} (hr : f r = PowerSeries.map (algebraMap (ZMod p) k) T) :
    r ∈ maximalIdeal R := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have := hu.map f
  rw [hr, PowerSeries.isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    coeff_zero_eq_constantCoeff_apply, h0, map_zero] at this
  exact not_isUnit_zero this

theorem map_val_cast {R : Type} [CommRing R] (f : R →+* PowerSeries k) (z : ZMod p) :
    f ((z.val : ℕ) : R) = PowerSeries.map (algebraMap (ZMod p) k) (C z) := by
  have h : algebraMap (ZMod p) k z = ((z.val : ℕ) : k) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    exact map_natCast _ _
  rw [map_natCast, PowerSeries.map_C, h, map_natCast]

theorem exists_preimage {R : Type} [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (f : R →+* PowerSeries k) [IsLocalHom f] (T : PowerSeries (ZMod p)) (h0 : constantCoeff T = 0)
    (h1 : coeff 1 T = 1) (a : R) (ha : f a = PowerSeries.map (algebraMap (ZMod p) k) T)
    (Y : PowerSeries (ZMod p)) : ∃ b : R, f b = PowerSeries.map (algebraMap (ZMod p) k) Y := by
  obtain ⟨b₀, hb₀⟩ := exists_lim f a (mem_max_of_map f h0 ha)
    (fun i => (((coeff i (X - invPart T i)).val : ℕ) : R))
  have hX : f b₀ = X := by
    rw [← sub_eq_zero]
    refine eq_zero_of_X_pow_dvd fun N => ?_
    have e1 := hb₀ N
    have e3 : ∑ i ∈ Finset.range N, f (((coeff i (X - invPart T i)).val : ℕ) : R) * f a ^ i =
        (PowerSeries.map (algebraMap (ZMod p) k)) (invPart T N) := by
      rw [invPart_eq, map_sum]
      simp only [map_val_cast, ha, map_mul, map_pow]
    rw [e3] at e1
    have e2 : (X : PowerSeries k) ^ N ∣ X - (PowerSeries.map (algebraMap (ZMod p) k)) (invPart T N) := by
      have := map_dvd (PowerSeries.map (algebraMap (ZMod p) k)) (X_pow_dvd_invPart T h0 h1 N)
      rwa [map_pow, map_sub, PowerSeries.map_X] at this
    have := dvd_sub e1 e2
    rwa [sub_sub_sub_cancel_right] at this
  have hb₀m : b₀ ∈ maximalIdeal R := mem_max_of_map f (T := (X : PowerSeries (ZMod p)))
    (by rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_X]) (by rw [hX, PowerSeries.map_X])
  obtain ⟨b, hb⟩ := exists_lim f b₀ hb₀m (fun i => (((coeff i Y).val : ℕ) : R))
  refine ⟨b, ?_⟩
  rw [← sub_eq_zero]
  refine eq_zero_of_X_pow_dvd fun N => ?_
  have e1 := hb N
  have e3 : ∑ i ∈ Finset.range N, f (((coeff i Y).val : ℕ) : R) * f b₀ ^ i =
      (PowerSeries.map (algebraMap (ZMod p) k)) (∑ i ∈ Finset.range N, C (coeff i Y) * X ^ i) := by
    simp only [map_val_cast, hX, map_sum, map_mul, map_pow, PowerSeries.map_X]
  rw [e3] at e1
  have e2 : (X : PowerSeries k) ^ N ∣ (PowerSeries.map (algebraMap (ZMod p) k)) Y - (PowerSeries.map (algebraMap (ZMod p) k)) (∑ i ∈ Finset.range N, C (coeff i Y) * X ^ i) := by
    have := map_dvd (PowerSeries.map (algebraMap (ZMod p) k)) (X_pow_dvd_sub_sum Y N)
    rwa [map_pow, map_sub, PowerSeries.map_X] at this
  have := dvd_sub e1 e2
  rwa [sub_sub_sub_cancel_right] at this

end

end ArtinAllFieldsProofs.DualSelmerFiniteLayers
