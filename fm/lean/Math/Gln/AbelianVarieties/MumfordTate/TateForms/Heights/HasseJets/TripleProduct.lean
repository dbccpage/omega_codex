import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.HasseJets.JetOrder
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.HasseJets.PolynomialLength
import Gln.AbelianVarieties.MumfordTate.TateForms.Assembly.AbelianFamily.ArithmeticLemmas

open MvPolynomial
noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG (Low)

theorem ringHom_map_aeval_int₄ {I R S : Type*} [CommRing R] [CommRing S] [iR : Algebra ℤ R] [iS : Algebra ℤ S]
    (ψ : R →+* S) (x : I → R)
    (F : MvPolynomial I ℤ) : ψ (aeval x F) = aeval (fun i => ψ (x i)) F := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C]
    exact RingHom.congr_fun (RingHom.ext_int (ψ.comp (algebraMap ℤ R)) (algebraMap ℤ S)) a
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem ringHom_map_aeval_int_of_eq {I R S : Type*} [CommRing R] [CommRing S] [iR : Algebra ℤ R] [iS : Algebra ℤ S]
    (ψ : R →+* S) (x : I → R) (y : I → S) (h : ∀ i, ψ (x i) = y i) (F : MvPolynomial I ℤ) :
    ψ (aeval x F) = aeval y F := by
  rw [ringHom_map_aeval_int₄, show (fun i => ψ (x i)) = y from funext h]

theorem aeval_int_congr {I S : Type*} [CommRing S] [iS : Algebra ℤ S] (x y : I → S)
    (F : MvPolynomial I ℤ) (h : ∀ i, x i = y i) : aeval x F = aeval y F := by
  rw [funext h]

theorem algHom_map_aeval_int {I K R S : Type*} [CommRing K] [CommRing R] [CommRing S] [Algebra K R]
    [Algebra K S] [iR : Algebra ℤ R] [iS : Algebra ℤ S] (ψ : R →ₐ[K] S) (x : I → R) (F : MvPolynomial I ℤ) :
    ψ (aeval x F) = aeval (fun i => ψ (x i)) F :=
  ringHom_map_aeval_int₄ ψ.toRingHom x F

theorem low_of_low_of_le {V : Type} {s s' : ℕ} {F : MvPolynomial V ℤ} (h : Low s F) (hs : s ≤ s') :
    Low s' F :=
  ⟨h.1.trans hs, fun μ => (h.2 μ).trans (pow_le_pow_right₀ (by norm_num) hs)⟩

theorem low_zero₂ {V : Type} (s : ℕ) : Low s (0 : MvPolynomial V ℤ) :=
  ⟨by simp, fun μ => by simp⟩

theorem low_C_two_pow {V : Type} {s m : ℕ} (h : m ≤ s) : Low s (C (2 ^ m) : MvPolynomial V ℤ) := by
  classical
  refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, fun μ => ?_⟩
  rw [coeff_C]
  split_ifs
  · rw [abs_of_nonneg (by positivity)]; exact pow_le_pow_right₀ (by norm_num) h
  · simp

theorem low_one₂ {V : Type} (s : ℕ) : Low s (1 : MvPolynomial V ℤ) := by
  simpa using low_C_two_pow (V := V) (Nat.zero_le s)

theorem low_X_pow₂ {V : Type} {s m : ℕ} (v : V) (h : m ≤ s) : Low s (X v ^ m : MvPolynomial V ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X_pow]; exact h, fun μ => ?_⟩
  rw [coeff_X_pow]
  split_ifs
  · simpa using one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 2)
  · simp

theorem low_X₂ {V : Type} {s : ℕ} (v : V) (h : 1 ≤ s) : Low s (X v : MvPolynomial V ℤ) := by
  simpa using low_X_pow₂ v h

theorem exists_one_le_low {V : Type} (h : MvPolynomial V ℤ) : ∃ s, 1 ≤ s ∧ Low s h := by
  refine ⟨h.totalDegree + ∑ μ ∈ h.support, (h.coeff μ).natAbs + 1, by omega, by omega, fun μ => ?_⟩
  have h1 : (h.coeff μ).natAbs ≤ ∑ μ ∈ h.support, (h.coeff μ).natAbs := by
    by_cases hμ : μ ∈ h.support
    · exact Finset.single_le_sum (f := fun μ => (h.coeff μ).natAbs) (fun _ _ => Nat.zero_le _) hμ
    · rw [mem_support_iff, not_not] at hμ
      simp [hμ]
  have h2 : (h.coeff μ).natAbs < 2 ^ (h.totalDegree + ∑ μ ∈ h.support, (h.coeff μ).natAbs + 1) :=
    lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h2.le

theorem exists_X_pow_sub_mul_eq_sub_pow_mul (d : ℕ) : ∃ Q Q' : MvPolynomial Bool ℤ,
    X true ^ (2 * d) - X false ^ d * Q = (X false - X true) ^ d * Q' := by
  have hE : (X true : MvPolynomial Bool ℤ) ∈ Ideal.span {X false} ⊔ Ideal.span {X false - X true} := by
    have h : (X false - (X false - X true) : MvPolynomial Bool ℤ) ∈
        Ideal.span {X false} ⊔ Ideal.span {X false - X true} :=
      Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.subset_span rfl))
        (Ideal.mem_sup_right (Ideal.subset_span rfl))
    rwa [sub_sub_cancel] at h
  have h2 := Ideal.sup_pow_add_le_pow_sup_pow (n := d) (m := d) (Ideal.pow_mem_pow hE (d + d))
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow] at h2
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp h2
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  obtain ⟨q', rfl⟩ := Ideal.mem_span_singleton'.mp hz
  refine ⟨q, q', ?_⟩
  rw [two_mul, ← hyz]; ring

theorem pow_sub_mul_aeval_eq_sub_pow_mul_aeval {R : Type*} [CommRing R] [iR : Algebra ℤ R] (d : ℕ) (Q Q' : MvPolynomial Bool ℤ)
    (hQ : X true ^ (2 * d) - X false ^ d * Q = (X false - X true) ^ d * Q') (e o : R) :
    e ^ (2 * d) - o ^ d * aeval (fun b => cond b e o) Q = (o - e) ^ d * aeval (fun b => cond b e o) Q' := by
  have := congrArg (aeval (R := ℤ) (fun b => cond b e o)) hQ
  simpa using this

theorem aeval_congr_of_degreeOf_eq_zero {V A ι : Type} [CommRing A] [iA : Algebra ℤ A] (W : ι → V) (g : MvPolynomial V ℤ)
    (hg : ∀ i, g.degreeOf (W i) = 0) (x x' : V → A) (h : ∀ u, u ∉ Set.range W → x u = x' u) :
    aeval x g = aeval x' g := by
  rw [aeval_def, aeval_def]
  apply eval₂_congr
  intro i c hi hc
  apply h
  rintro ⟨j, rfl⟩
  have := monomial_le_degreeOf (W j) (mem_support_iff.mpr hc)
  rw [hg j] at this
  exact (Finsupp.mem_support_iff.mp hi) (by omega)

theorem exists_low_mul_mul (V : Type) [Fintype V] : ∃ C3 : ℕ, ∀ (s : ℕ) (F1 F2 F3 : MvPolynomial V ℤ), 0 < s →
    Low s F1 → Low s F2 → Low s F3 → Low (C3 * s) (F1 * F2 * F3) := by
  obtain ⟨C3, h⟩ := (lowProperty_holds V (Fin 3)).1 (X 0 * X 1 * X 2)
  refine ⟨C3, fun s F1 F2 F3 hs h1 h2 h3 => ?_⟩
  have := h s ![F1, F2, F3] hs (by intro i; fin_cases i <;> assumption)
  simpa using this

end MumfordTateTateForms.LU
