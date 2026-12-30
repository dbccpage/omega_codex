import Mathlib
namespace ArtinSoluble.R.Nine
open Polynomial IsLocalRing

variable {A : Type} [CommRing A]

theorem dvd_of_C_dvd_C_mul {f g : A} {F : PowerSeries A} {k : ℕ} (hF : IsUnit (PowerSeries.coeff k F))
    (h : PowerSeries.C g ∣ PowerSeries.C f * F) : g ∣ f := by
  obtain ⟨G, hG⟩ := h
  have := congrArg (PowerSeries.coeff k) hG
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at this
  exact hF.dvd_mul_right.mp ⟨_, this⟩

theorem mem_span_of_dvd_aeval {f g : A[X]} {e : A} (he : e * e = 1)
    (h : aeval (PowerSeries.C e * (1 + PowerSeries.X) : PowerSeries A) f ∣
      aeval (PowerSeries.C e * (1 + PowerSeries.X) : PowerSeries A) g) (k : ℕ) :
    ∃ a b : A[X], g = f * a + (X - C e) ^ k * b := by
  obtain ⟨G, hG⟩ := h
  have key : ∀ q : A[X], aeval (PowerSeries.C e * (1 + PowerSeries.X) : PowerSeries A) q =
      ((q.comp (C e * (1 + X)) : A[X]) : PowerSeries A) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, add_comp, hp, hq, Polynomial.coe_add]
    | monomial n a => simp [← C_mul_X_pow_eq_monomial]
  rw [key, key] at hG
  have h1 : (X : A[X]) ^ k ∣ g.comp (C e * (1 + X)) - f.comp (C e * (1 + X)) * PowerSeries.trunc k G := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [← Polynomial.coeff_coe, Polynomial.coe_sub, Polynomial.coe_mul, hG, ← mul_sub]
    refine PowerSeries.X_pow_dvd_iff.mp (Dvd.dvd.mul_left ?_ _) d hd
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    simp [PowerSeries.coeff_trunc, hm]
  obtain ⟨b, hb⟩ := h1
  have hee : (C e * C e : A[X]) = 1 := by rw [← C_mul, he, C_1]
  have hc : (C e * (1 + X) : A[X]).comp (C e * (X - C e)) = X := by
    simp only [mul_comp, C_comp, add_comp, one_comp, X_comp]
    linear_combination (X - C e) * hee
  have := congrArg (fun q => q.comp (C e * (X - C e))) hb
  simp only [sub_comp, mul_comp (f.comp _), mul_comp (X ^ k), comp_assoc, hc, comp_X, X_pow_comp] at this
  refine ⟨(PowerSeries.trunc k G).comp (C e * (X - C e)), C e ^ k * b.comp (C e * (X - C e)), ?_⟩
  rw [mul_pow] at this
  linear_combination this

theorem eq_of_dvd_branches [IsLocalRing A] [IsNoetherianRing A] (h2 : IsUnit (2 : A))
    {f g : A[X]} {e : A} (he : e = 1 ∨ e = -1) {a b : ℕ}
    (hlead : IsUnit f.leadingCoeff) (hg : g.natDegree ≤ f.natDegree) (hf0 : f.coeff 0 = 1) (hg0 : g.coeff 0 = 1)
    (hres : f.map (residue A) ∣ (1 - X) ^ a * (1 - C (residue A e) * X) ^ b)
    (h : ∀ e' : A, e' = 1 ∨ e' = e → aeval (PowerSeries.C e' * (1 + PowerSeries.X) : PowerSeries A) f ∣
      aeval (PowerSeries.C e' * (1 + PowerSeries.X) : PowerSeries A) g) : g = f := by
  have hee : e * e = 1 := by rcases he with rfl | rfl <;> simp
  obtain ⟨r, hres⟩ := hres
  obtain ⟨r, rfl⟩ := Polynomial.map_surjective _ residue_surjective r
  suffices hd : f ∣ g by
    obtain ⟨q, rfl⟩ := hd
    have hq0 : q.coeff 0 = 1 := by simpa [hf0] using hg0
    have hq : q ≠ 0 := by rintro rfl; simp at hq0
    rw [natDegree_mul' (by rw [Ne, hlead.mul_right_eq_zero]; exact leadingCoeff_ne_zero.mpr hq)] at hg
    rw [eq_C_of_natDegree_eq_zero (show q.natDegree = 0 by omega), hq0]; simp
  have : Module.Finite A (AdjoinRoot f) := by
    have hm := monic_of_isUnit_leadingCoeff_inv_smul hlead
    have hi : IsIntegral A (AdjoinRoot.root f) := ⟨_, hm, by
      rw [← aeval_def, Units.smul_def, map_smul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, smul_zero]⟩
    have := hi.fg_adjoin_singleton
    rw [AdjoinRoot.adjoinRoot_eq_top] at this
    exact ⟨this⟩
  set x := AdjoinRoot.root f with hx
  set I : Ideal (AdjoinRoot f) := (maximalIdeal A).map (algebraMap A _) with hI
  have hnil : (1 - x) ^ a * (1 - algebraMap A _ e * x) ^ b ∈ I := by
    have : (1 - X) ^ a * (1 - C e * X) ^ b - f * r ∈ (maximalIdeal A).map (C : A →+* A[X]) := by
      rw [← ker_residue, ← ker_mapRingHom, RingHom.mem_ker]
      simp [hres]
    have := Ideal.mem_map_of_mem (AdjoinRoot.mk f) this
    rw [Ideal.map_map] at this
    simp only [map_sub, map_mul, map_pow, map_one, AdjoinRoot.mk_self, zero_mul, sub_zero] at this
    exact this
  have hdv : ∀ e' : A, e' = 1 ∨ e' = e → ∀ k, (x - algebraMap A _ e') ^ k ∣ AdjoinRoot.mk f g := by
    intro e' he' k
    obtain ⟨u, v, huv⟩ := mem_span_of_dvd_aeval (by rcases he' with rfl | rfl <;> simp [hee]) (h e' he') k
    exact ⟨AdjoinRoot.mk f v, by rw [huv]; simp [hx]⟩
  have hall : ∀ k, ((1 - x) ^ a * (1 - algebraMap A _ e * x) ^ b) ^ k ∣ AdjoinRoot.mk f g := by
    intro k
    have h1 : ∀ k, (1 - x) ^ k ∣ AdjoinRoot.mk f g := fun k =>
      (pow_dvd_pow_of_dvd ⟨-1, by simp⟩ k).trans (hdv 1 (.inl rfl) k)
    rcases he with rfl | rfl
    · rw [map_one, one_mul, ← pow_add, ← pow_mul]; exact h1 _
    · rw [mul_pow, ← pow_mul, ← pow_mul]
      refine IsCoprime.mul_dvd (IsCoprime.pow ?_) (h1 _)
        ((pow_dvd_pow_of_dvd ⟨1, by simp [add_comm]⟩ _).trans (hdv (-1) (.inr rfl) _))
      obtain ⟨y, hy⟩ := (h2.map (algebraMap A (AdjoinRoot f))).exists_left_inv
      rw [map_ofNat] at hy
      exact ⟨y, y, by rw [map_neg, map_one]; linear_combination hy⟩
  rw [← AdjoinRoot.mk_eq_zero, ← Submodule.mem_bot A,
    ← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := AdjoinRoot f) (maximalIdeal A) (maximalIdeal.isMaximal A).ne_top,
    Submodule.mem_iInf]
  intro k
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.map_pow]
  exact Ideal.mem_of_dvd _ (hall k) (Ideal.pow_mem_pow hnil k)

end ArtinSoluble.R.Nine
