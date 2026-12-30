import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
open PowerSeries
variable {K : Type} [Field K]

private def sr (B : Multiset K) : K⟦X⟧ := mk fun m => if m = 0 then 0 else DoubleCosetMass.ps B m

private lemma sr_add (A B : Multiset K) : sr (A + B) = sr A + sr B := by
  ext m
  by_cases h : m = 0 <;> simp [sr, DoubleCosetMass.ps, h]

private lemma sr_one (r : K) (hr : r ≠ 0) : (X - C r) * sr {r⁻¹} = -X := by
  ext m
  rw [sub_mul, map_sub, coeff_C_mul]
  rcases m with _ | _ | m
  · simp [sr]
  · rw [coeff_succ_X_mul]; simp [sr, DoubleCosetMass.ps, hr]
  · rw [coeff_succ_X_mul]
    have : r * r⁻¹ ^ (m + 1 + 1) = r⁻¹ ^ (m + 1) := by
      rw [pow_succ' _ (m + 1), ← mul_assoc, mul_inv_cancel₀ hr, one_mul]
    simp only [sr, DoubleCosetMass.ps, coeff_mk, Nat.succ_ne_zero, if_false, Multiset.map_singleton,
      Multiset.sum_singleton, this, sub_self, map_neg, coeff_X]
    simp

private lemma derivative_prod_X_sub_C_eq_neg_mul (s : Multiset K) (hs : 0 ∉ s) :
    X * CompatibilityTheory.PowerSeries.derivative K (((s.map fun r => Polynomial.X - Polynomial.C r).prod : Polynomial K) : K⟦X⟧) =
      -(((s.map fun r => Polynomial.X - Polynomial.C r).prod : Polynomial K) : K⟦X⟧) * sr (s.map (·⁻¹)) := by
  induction s using Multiset.induction_on with
  | empty =>
    have : sr (0 : Multiset K) = 0 := by ext m; simp [sr, DoubleCosetMass.ps]
    simp [this]
  | cons r s ih =>
    rw [Multiset.mem_cons, not_or] at hs
    have h1 := ih hs.2
    have h2 := sr_one r (Ne.symm hs.1)
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, ← Multiset.singleton_add, sr_add,
      Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C,
      Derivation.leibniz, map_sub, derivative_X, derivative_C]
    generalize (((s.map fun r => Polynomial.X - Polynomial.C r).prod : Polynomial K) : K⟦X⟧) = F at *
    simp only [smul_eq_mul]
    linear_combination (X - C r) * h1 + F * h2

private lemma ld [IsAlgClosed K] (P : Polynomial K) (h : P.eval 0 ≠ 0) :
    X * CompatibilityTheory.PowerSeries.derivative K (P : K⟦X⟧) = -(P : K⟦X⟧) * sr (P.roots.map (·⁻¹)) := by
  have h0 : (0 : K) ∉ P.roots := fun h' => h (Polynomial.isRoot_of_mem_roots h')
  have h1 := derivative_prod_X_sub_C_eq_neg_mul _ h0
  have h2 := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := P))
  generalize P.roots = s at *
  generalize P.leadingCoeff = a at *
  subst h2
  rw [Polynomial.coe_mul, Polynomial.coe_C, Derivation.leibniz, derivative_C]
  simp only [smul_eq_mul]
  linear_combination C a * h1

private lemma mem_inv (P : Polynomial K) (h : P.eval 0 ≠ 0) (b : K) :
    b ∈ P.roots.map (·⁻¹) ↔ P.eval b⁻¹ = 0 := by
  have hP : P ≠ 0 := by rintro rfl; simp at h
  rw [Multiset.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [inv_inv]; exact Polynomial.isRoot_of_mem_roots ha
  · intro hb
    exact ⟨b⁻¹, (Polynomial.mem_roots hP).2 hb, inv_inv b⟩

private lemma per (p : ℕ → K) (q : K) (e : ℕ) (hq : q ≠ 0) (hp : ∀ d, p (d + e) = p d) :
    (mk fun d => q ^ d * p d : K⟦X⟧) * (X ^ e - C (q⁻¹ ^ e)) =
      -(C (q⁻¹ ^ e) * ((trunc e (mk fun d => q ^ d * p d : K⟦X⟧) : Polynomial K) : K⟦X⟧)) := by
  ext n
  rw [mul_sub, map_sub, coeff_mul_X_pow', coeff_mul_C, map_neg, coeff_C_mul, Polynomial.coeff_coe,
    coeff_trunc]
  by_cases h : e ≤ n
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [if_pos h, if_neg (not_lt.2 h), Nat.add_sub_cancel, coeff_mk, coeff_mk, hp, pow_add, inv_pow]
    have := pow_ne_zero e hq
    field_simp
    ring
  · rw [if_neg h, if_pos (not_le.1 h)]; ring

theorem sequence_lemma_one_holds : DoubleCosetMass.EventuallyPeriodicSeriesProperty := by
  intro K _ _ _ L p q e d₀ hq he hL hp hd
  have hM := per p q e hq hp
  have hN : ∀ c : K, (trunc e (mk fun d => q ^ d * p d : K⟦X⟧)).eval (q * c)⁻¹ =
      ∑ d ∈ Finset.range e, p d / c ^ d := by
    intro c
    rw [Polynomial.eval, eval₂_trunc_eq_sum_range]
    refine Finset.sum_congr rfl fun d _ => ?_
    have := mul_inv_cancel₀ (pow_ne_zero d hq)
    rw [coeff_mk, RingHom.id_apply, mul_inv, mul_pow, inv_pow, inv_pow, div_eq_mul_inv]
    linear_combination p d * (c ^ d)⁻¹ * this
  have hR : L - (mk fun d => q ^ d * p d) =
      (trunc d₀ (L - (mk fun d => q ^ d * p d)) : Polynomial K) := by
    ext n
    rw [Polynomial.coeff_coe, coeff_trunc]
    split_ifs with h
    · rfl
    · rw [map_sub, coeff_mk, hd n (not_lt.1 h), sub_self]
  generalize trunc d₀ (L - (mk fun d => q ^ d * p d)) = R at hR
  generalize trunc e (mk fun d => q ^ d * p d : K⟦X⟧) = N at hM hN
  have ha : q⁻¹ ^ e ≠ 0 := pow_ne_zero _ (inv_ne_zero hq)
  obtain ⟨D, hD⟩ : ∃ D : Polynomial K, D = Polynomial.X ^ e - Polynomial.C (q⁻¹ ^ e) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Polynomial K, P = R * D - Polynomial.C (q⁻¹ ^ e) * N := ⟨_, rfl⟩
  have hLD : L * D = P := by
    rw [hP, hD]
    simp only [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X,
      Polynomial.coe_C]
    rw [← hR]
    linear_combination hM
  have hD0 : D.eval 0 ≠ 0 := by
    rw [hD, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      zero_pow (by omega), zero_sub]
    exact neg_ne_zero.2 ha
  have hP0 : P.eval 0 ≠ 0 := by
    have := congrArg constantCoeff hLD
    rw [map_mul, hL, one_mul, Polynomial.constantCoeff_coe, Polynomial.constantCoeff_coe,
      Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero] at this
    rwa [← this]
  have hnd : (D.roots.map (·⁻¹)).Nodup := by
    refine Multiset.Nodup.map inv_injective (Polynomial.nodup_roots ?_)
    rw [hD]
    exact Polynomial.separable_X_pow_sub_C _ (Nat.cast_ne_zero.2 (by omega)) ha
  have hDc : ∀ c, D.eval (q * c)⁻¹ = 0 ↔ c ^ e = 1 := by
    intro c
    rw [hD, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      mul_inv, mul_pow, sub_eq_zero, mul_right_eq_self₀, or_iff_left ha, inv_pow, inv_eq_one]
  have h1 := ld P hP0
  have h2 := ld D hD0
  have m1 := mem_inv P hP0
  have m2 := mem_inv D hD0
  generalize P.roots.map (·⁻¹) = A at h1 m1
  generalize D.roots.map (·⁻¹) = A' at h2 m2 hnd
  refine ⟨A - A', A' - A, fun h => ?_, Multiset.nodup_of_le tsub_le_self hnd, fun b h h' => ?_,
    fun c => ?_, ?_⟩
  · have := (m1 0).1 (Multiset.mem_of_le tsub_le_self h)
    rw [inv_zero] at this
    exact hP0 this
  · rw [← Multiset.count_pos, Multiset.count_sub] at h h'
    omega
  · rw [Multiset.mem_sub_of_nodup hnd, m1, m2, ← hDc]
    refine and_congr_right fun h => ?_
    rw [hP, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul, h, hN, mul_zero,
      zero_sub, neg_eq_zero, Polynomial.eval_C, mul_eq_zero, or_iff_right ha]
  · have e1 : (mk fun m => if m = 0 then 0 else DoubleCosetMass.ps (A' - A) m - DoubleCosetMass.ps (A - A') m : K⟦X⟧) =
        sr (A' - A) - sr (A - A') := by
      ext m
      by_cases h : m = 0 <;> simp [sr, h]
    have e2 : (A' - A) + A = (A - A') + A' := by
      ext b
      simp only [Multiset.count_add, Multiset.count_sub]
      omega
    have e3 := congrArg sr e2
    rw [sr_add, sr_add] at e3
    have hne : (D : K⟦X⟧) ≠ 0 := by
      rw [Ne, Polynomial.coe_eq_zero_iff]
      rintro rfl
      simp at hD0
    rw [e1]
    rw [← hLD, Derivation.leibniz] at h1
    simp only [smul_eq_mul] at h1
    apply mul_right_cancel₀ hne
    linear_combination h1 - L * h2 - L * D * e3

end PadicSections.G.FunctionFieldLanglands.B2
