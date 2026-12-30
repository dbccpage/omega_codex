import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.KernelOfDerivations
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.Constants

open MvPolynomial

noncomputable section

section ReducedRepresentationDerivation

variable {H : Type*} [Field H]

def derivationOfAddLeibniz (D : H → H) (hadd : ∀ x y, D (x + y) = D x + D y)
    (hmul : ∀ x y, D (x * y) = x * D y + y * D x) : Derivation ℤ H H where
  toFun := D
  map_add' := hadd
  map_smul' n x := by
    have h := (AddMonoidHom.mk' D hadd).map_zsmul n x
    simp only [AddMonoidHom.mk'_apply, zsmul_eq_mul] at h
    simp only [Algebra.smul_def, eq_intCast]
    exact h
  map_one_eq_zero' := by
    have h := hmul 1 1
    simp only [one_mul, mul_one] at h
    linear_combination (-1 : H) * h
  leibniz' x y := by
    simpa [smul_eq_mul] using hmul x y

theorem derivationOfAddLeibniz_apply (D : H → H) (hadd : ∀ x y, D (x + y) = D x + D y)
    (hmul : ∀ x y, D (x * y) = x * D y + y * D x) (x : H) : derivationOfAddLeibniz D hadd hmul x = D x := rfl

def polyCoeffDerivation {F : Subfield H} (δ : Derivation ℤ H H) (hF : ∀ x ∈ F, δ x ∈ F)
    (p : Polynomial F) : Polynomial F :=
  ∑ i ∈ p.support, Polynomial.monomial i (⟨δ (p.coeff i), hF _ (p.coeff i).2⟩ : F)

theorem polyCoeffDerivation_coeff {F : Subfield H} (δ : Derivation ℤ H H) (hF : ∀ x ∈ F, δ x ∈ F)
    (p : Polynomial F) (n : ℕ) :
    (polyCoeffDerivation δ hF p).coeff n = ⟨δ (p.coeff n), hF _ (p.coeff n).2⟩ := by
  classical
  simp only [polyCoeffDerivation, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
    Polynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · push Not at h
    apply Subtype.ext
    simp [h]

theorem polyCoeffDerivation_natDegree {F : Subfield H} (δ : Derivation ℤ H H) (hF : ∀ x ∈ F, δ x ∈ F)
    (p : Polynomial F) : (polyCoeffDerivation δ hF p).natDegree ≤ p.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [polyCoeffDerivation_coeff]
  apply Subtype.ext
  simp [Polynomial.coeff_eq_zero_of_natDegree_lt hN]

theorem polyCoeffDerivation_aeval {F : Subfield H} (δ : Derivation ℤ H H) (hF : ∀ x ∈ F, δ x ∈ F)
    (t : H) (ht : δ t = 0) (p : Polynomial F) :
    δ (Polynomial.aeval t p) = Polynomial.aeval t (polyCoeffDerivation δ hF p) := by
  rw [Polynomial.aeval_eq_sum_range' (n := p.natDegree + 1) (Nat.lt_succ_self _),
    Polynomial.aeval_eq_sum_range' (n := p.natDegree + 1)
      (Nat.lt_succ_of_le (polyCoeffDerivation_natDegree δ hF p)), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, Derivation.leibniz, Derivation.leibniz_pow, ht,
    polyCoeffDerivation_coeff]
  simp only [mul_zero, smul_zero, zero_add, smul_eq_mul]
  rw [mul_comm]
  rfl

theorem eval_map_subtype_eq_aeval (F : Subfield H) (t : H) (p : Polynomial F) :
    (p.map F.subtype).eval t = Polynomial.aeval t p := by
  rw [Polynomial.eval_map, Polynomial.aeval_def]
  rfl

theorem exists_map_subtype_eq_of_coeff_mem₂ (F : Subfield H) (P : Polynomial H) (hP : ∀ i, P.coeff i ∈ F) :
    ∃ p : Polynomial F, p.map F.subtype = P := by
  have : P ∈ Polynomial.lifts F.subtype :=
    (Polynomial.lifts_iff_coeff_lifts _).mpr fun n => ⟨⟨_, hP n⟩, rfl⟩
  exact (Polynomial.mem_lifts _).mp this

theorem rationalityDescent_aeval_incl {F₁ F₂ : Subfield H} (h : F₁ ≤ F₂) (t : H) (p : Polynomial F₁) :
    Polynomial.aeval t (p.map (Subfield.inclusion h)) = Polynomial.aeval t p := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]
  rfl

theorem aeval_mem_subfield_of_coeff_mem (F L : Subfield H) (t : H) (ht : t ∈ L) (p : Polynomial F)
    (hp : ∀ i, ((p.coeff i : F) : H) ∈ L) : Polynomial.aeval t p ∈ L := by
  rw [Polynomial.aeval_eq_sum_range]
  refine L.sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact L.mul_mem (hp i) (L.pow_mem ht _)

theorem reduce_gen (F : Subfield H) (t f : H) (P Q : Polynomial F)
    (hQ : Polynomial.aeval t Q ≠ 0) (hf : f * Polynomial.aeval t Q = Polynomial.aeval t P) :
    ∃ R S : Polynomial F, IsCoprime R S ∧ S.Monic ∧
      f * Polynomial.aeval t S = Polynomial.aeval t R := by
  classical
  have hQ0 : Q ≠ 0 := by rintro rfl; simp at hQ
  have hg0 : GCDMonoid.gcd P Q ≠ 0 := gcd_ne_zero_of_right hQ0
  have hP : P = GCDMonoid.gcd P Q * (P / GCDMonoid.gcd P Q) :=
    (EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_left P Q)).symm
  have hQe : Q = GCDMonoid.gcd P Q * (Q / GCDMonoid.gcd P Q) :=
    (EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_right P Q)).symm
  have hcop := isCoprime_div_gcd_div_gcd (p := P) hQ0
  set g := GCDMonoid.gcd P Q
  set R₁ := P / g
  set S₁ := Q / g
  have hS₁ : S₁ ≠ 0 := by
    intro h
    rw [h, mul_zero] at hQe
    exact hQ0 hQe
  have hu : IsUnit (Polynomial.C (S₁.leadingCoeff)⁻¹) :=
    Polynomial.isUnit_C.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hS₁)).isUnit
  refine ⟨R₁ * Polynomial.C (S₁.leadingCoeff)⁻¹, S₁ * Polynomial.C (S₁.leadingCoeff)⁻¹,
    (isCoprime_mul_unit_right hu _ _).mpr hcop, Polynomial.monic_mul_leadingCoeff_inv hS₁, ?_⟩
  have hg : Polynomial.aeval t g ≠ 0 := by
    intro h
    apply hQ
    rw [hQe, map_mul, h, zero_mul]
  rw [hP, hQe, map_mul, map_mul] at hf
  have e : f * Polynomial.aeval t S₁ = Polynomial.aeval t R₁ :=
    mul_left_cancel₀ hg (by linear_combination hf)
  rw [map_mul, map_mul, ← e]
  ring

theorem polyCoeffDerivation_eq_zero_of_reduced (F : Subfield H) (δ : Derivation ℤ H H) (hF : ∀ x ∈ F, δ x ∈ F) (t : H)
    (ht : δ t = 0) (htr : ∀ p : Polynomial F, Polynomial.aeval t p = 0 → p = 0)
    (R S : Polynomial F) (hRS : IsCoprime R S) (hS : S.Monic) (c : H)
    (hc : c * Polynomial.aeval t S = Polynomial.aeval t R) (h0 : δ c = 0) :
    polyCoeffDerivation δ hF S = 0 ∧ polyCoeffDerivation δ hF R = 0 := by
  have e1 : c * Polynomial.aeval t (polyCoeffDerivation δ hF S) = Polynomial.aeval t (polyCoeffDerivation δ hF R) := by
    have := congrArg δ hc
    rw [Derivation.leibniz, h0, smul_zero, add_zero, smul_eq_mul, polyCoeffDerivation_aeval δ hF t ht,
      polyCoeffDerivation_aeval δ hF t ht] at this
    exact this
  have e2 : R * polyCoeffDerivation δ hF S = S * polyCoeffDerivation δ hF R := by
    rw [← sub_eq_zero]
    apply htr
    rw [map_sub, map_mul, map_mul, ← hc, ← e1]
    ring
  have hdvd : S ∣ polyCoeffDerivation δ hF S := hRS.symm.dvd_of_dvd_mul_left ⟨_, e2⟩
  have hS0 : polyCoeffDerivation δ hF S = 0 := by
    by_contra hne
    have h1 := Polynomial.natDegree_le_of_dvd hdvd hne
    have h2 : (polyCoeffDerivation δ hF S).coeff (polyCoeffDerivation δ hF S).natDegree ≠ 0 :=
      mt Polynomial.leadingCoeff_eq_zero.mp hne
    apply h2
    rw [polyCoeffDerivation_coeff]
    apply Subtype.ext
    rcases h1.lt_or_eq with hlt | heq
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
    · rw [← heq, hS.coeff_natDegree]
      simp
  refine ⟨hS0, ?_⟩
  rw [hS0, mul_zero] at e2
  exact (mul_eq_zero.mp e2.symm).resolve_left hS.ne_zero

def subfieldAdjoinFractions (F : Subfield H) (t : H) : Subfield H where
  carrier := {x | ∃ P Q : Polynomial F, Polynomial.aeval t Q ≠ 0 ∧
    x * Polynomial.aeval t Q = Polynomial.aeval t P}
  mul_mem' := by
    rintro x y ⟨P₁, Q₁, h₁, e₁⟩ ⟨P₂, Q₂, h₂, e₂⟩
    refine ⟨P₁ * P₂, Q₁ * Q₂, by rw [map_mul]; exact mul_ne_zero h₁ h₂, ?_⟩
    rw [map_mul, map_mul, ← e₁, ← e₂]
    ring
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨P₁, Q₁, h₁, e₁⟩ ⟨P₂, Q₂, h₂, e₂⟩
    refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, by rw [map_mul]; exact mul_ne_zero h₁ h₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, ← e₁, ← e₂]
    ring
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  neg_mem' := by
    rintro x ⟨P, Q, h, e⟩
    refine ⟨-P, Q, h, ?_⟩
    rw [map_neg, ← e]
    ring
  inv_mem' := by
    rintro x ⟨P, Q, h, e⟩
    by_cases hx : x = 0
    · exact ⟨0, 1, by simp, by simp [hx]⟩
    · refine ⟨Q, P, by rw [← e]; exact mul_ne_zero hx h, ?_⟩
      rw [← e]
      field_simp

theorem mem_subfieldAdjoinFractions_iff (F : Subfield H) (t x : H) :
    x ∈ subfieldAdjoinFractions F t ↔ ∃ P Q : Polynomial F, Polynomial.aeval t Q ≠ 0 ∧
      x * Polynomial.aeval t Q = Polynomial.aeval t P := Iff.rfl

theorem subfieldAdjoinFractions_stable (F : Subfield H) (δ : Derivation ℤ H H) (hF : ∀ x ∈ F, δ x ∈ F)
    (t : H) (ht : δ t = 0) : ∀ x ∈ subfieldAdjoinFractions F t, δ x ∈ subfieldAdjoinFractions F t := by
  rintro x ⟨P, Q, h, e⟩
  refine ⟨Q * polyCoeffDerivation δ hF P - P * polyCoeffDerivation δ hF Q, Q * Q,
    by rw [map_mul]; exact mul_ne_zero h h, ?_⟩
  have := congrArg δ e
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, polyCoeffDerivation_aeval δ hF t ht,
    polyCoeffDerivation_aeval δ hF t ht] at this
  rw [map_sub, map_mul, map_mul, map_mul]
  linear_combination (Polynomial.aeval t Q) * this -
    (Polynomial.aeval t (polyCoeffDerivation δ hF Q)) * e

end ReducedRepresentationDerivation

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharZero K] {d : ℕ}

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem gaussCompletionVar_transcendental_omittedVars (J : Set (Fin (d + 1))) (l : Fin (d + 1)) (hl : l ∈ J)
    (p : Polynomial (omitVarsClosureSubfield (K := K) (d := d) J))
    (h : Polynomial.aeval (gaussCompletionVar K d l) p = 0) : p = 0 := by
  ext i
  have h1 := gauss_E J l hl (p.map (omitVarsClosureSubfield J).subtype)
    (fun i => by rw [Polynomial.coeff_map]; exact (mem_ESub J _).mp (p.coeff i).2) i
  rw [eval_map_subtype_eq_aeval, h, norm_zero, Polynomial.coeff_map] at h1
  have h2 : ((p.coeff i : omitVarsClosureSubfield (K := K) (d := d) J) : GaussCompletion K d) = 0 :=
    norm_le_zero_iff.mp h1
  simpa using h2

theorem exists_reduced_representation_omittedVars (J : Set (Fin (d + 1))) (l : Fin (d + 1)) (hl : l ∈ J) (f : GaussCompletion K d)
    (P Q : Polynomial (GaussCompletion K d)) (hP : ∀ i, P.coeff i ∈ omitVarsClosure K d J)
    (hQ : ∀ i, Q.coeff i ∈ omitVarsClosure K d J) (hQ0 : Q.eval (gaussCompletionVar K d l) ≠ 0)
    (hf : f * Q.eval (gaussCompletionVar K d l) = P.eval (gaussCompletionVar K d l)) :
    ∃ R S : Polynomial (omitVarsClosureSubfield (K := K) (d := d) J), IsCoprime R S ∧ S.Monic ∧
      f * Polynomial.aeval (gaussCompletionVar K d l) S = Polynomial.aeval (gaussCompletionVar K d l) R := by
  obtain ⟨p, rfl⟩ := exists_map_subtype_eq_of_coeff_mem₂ (omitVarsClosureSubfield (K := K) (d := d) J) P
    (fun i => (mem_ESub J _).mpr (hP i))
  obtain ⟨q, rfl⟩ := exists_map_subtype_eq_of_coeff_mem₂ (omitVarsClosureSubfield (K := K) (d := d) J) Q
    (fun i => (mem_ESub J _).mpr (hQ i))
  rw [eval_map_subtype_eq_aeval] at hQ0 hf
  rw [eval_map_subtype_eq_aeval] at hf
  exact reduce_gen _ _ _ p q hQ0 hf

theorem exists_quotient_rep_coeff_mem_omitVarsClosure_union (hK : isDiscretelyValuedNorm K) (J : Set (Fin (d + 1))) (j l : Fin (d + 1))
    (hj : j ∈ J) (hl : l ∉ J) (hjl : j ≠ l) (c : GaussCompletion K d)
    (P Q : Polynomial (GaussCompletion K d)) (hP : ∀ i, P.coeff i ∈ omitVarsClosure K d J)
    (hQ : ∀ i, Q.coeff i ∈ omitVarsClosure K d J) (hQ0 : Q.eval (gaussCompletionVar K d j) ≠ 0)
    (hc : c * Q.eval (gaussCompletionVar K d j) = P.eval (gaussCompletionVar K d j)) (h0 : gaussCompletionPderiv K d l c = 0) :
    ∃ P' Q' : Polynomial (GaussCompletion K d), (∀ i, P'.coeff i ∈ omitVarsClosure K d (J ∪ {l})) ∧
      (∀ i, Q'.coeff i ∈ omitVarsClosure K d (J ∪ {l})) ∧ Q'.eval (gaussCompletionVar K d j) ≠ 0 ∧
      c * Q'.eval (gaussCompletionVar K d j) = P'.eval (gaussCompletionVar K d j) := by
  obtain ⟨R, S, hRS, hS, hcRS⟩ := exists_reduced_representation_omittedVars J j hj c P Q hP hQ hQ0 hc
  have hF : ∀ x ∈ omitVarsClosureSubfield (K := K) (d := d) J,
      derivationOfAddLeibniz (gaussCompletionPderiv K d l) (gaussCompletionPderiv_add l) (gaussCompletionPderiv_mul l) x ∈ omitVarsClosureSubfield (K := K) (d := d) J :=
    fun x hx => (mem_ESub J _).mpr (gaussCompletionPderiv_mem_E J l x ((mem_ESub J x).mp hx))
  have ht : derivationOfAddLeibniz (gaussCompletionPderiv K d l) (gaussCompletionPderiv_add l) (gaussCompletionPderiv_mul l) (gaussCompletionVar K d j) = 0 := by
    rw [derivationOfAddLeibniz_apply, gaussCompletionPderiv_th, if_neg hjl]
  have htr := gaussCompletionVar_transcendental_omittedVars (K := K) J j hj
  obtain ⟨hS0, hR0⟩ := polyCoeffDerivation_eq_zero_of_reduced (H := GaussCompletion K d) (omitVarsClosureSubfield (K := K) (d := d) J)
    (derivationOfAddLeibniz (gaussCompletionPderiv K d l) (gaussCompletionPderiv_add l) (gaussCompletionPderiv_mul l)) hF _ ht htr R S hRS hS c hcRS
    (by rw [derivationOfAddLeibniz_apply]; exact h0)
  have hmem : ∀ p : Polynomial (omitVarsClosureSubfield (K := K) (d := d) J), polyCoeffDerivation (derivationOfAddLeibniz (gaussCompletionPderiv K d l) (gaussCompletionPderiv_add l) (gaussCompletionPderiv_mul l)) hF p = 0 →
      ∀ i, ((p.coeff i : omitVarsClosureSubfield (K := K) (d := d) J) : GaussCompletion K d) ∈ omitVarsClosure K d (J ∪ {l}) := by
    intro p hp i
    have h1 : gaussCompletionPderiv K d l (p.coeff i) = 0 := by
      have := congrArg (fun q => ((q.coeff i : omitVarsClosureSubfield (K := K) (d := d) J) : GaussCompletion K d)) hp
      simpa [polyCoeffDerivation_coeff, derivationOfAddLeibniz_apply] using this
    rw [← ker_gaussCompletionPderiv_eq_omitVarsClosure hK]
    intro k hk
    rcases hk with hk | hk
    · exact gaussCompletionPderiv_eq_zero_of_mem_E J k hk _ ((mem_ESub J _).mp (p.coeff i).2)
    · rw [Set.mem_singleton_iff.mp hk]
      exact h1
  refine ⟨R.map (omitVarsClosureSubfield J).subtype, S.map (omitVarsClosureSubfield J).subtype, fun i => ?_, fun i => ?_, ?_, ?_⟩
  · rw [Polynomial.coeff_map]
    exact hmem R hR0 i
  · rw [Polynomial.coeff_map]
    exact hmem S hS0 i
  · rw [eval_map_subtype_eq_aeval]
    intro h
    exact hS.ne_zero (htr S h)
  · rw [eval_map_subtype_eq_aeval, eval_map_subtype_eq_aeval]
    exact hcRS

end
