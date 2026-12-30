import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctions.GenericLine.ContinuousRoots

noncomputable section

namespace NonPolarizableAndCovers

open scoped Classical
open Polynomial

variable {n : ℕ} {k : Subfield ℂ}

abbrev A5ψ (σ : Fin n → ℂ) (τ : ℂ) : (MvPolynomial (Fin n) k)[X] →+* ℂ :=
  eval₂RingHom (MvPolynomial.aeval σ : MvPolynomial (Fin n) k →ₐ[k] ℂ).toRingHom τ

theorem iteratedEval_C (σ : Fin n → ℂ) (τ : ℂ) (m : MvPolynomial (Fin n) k) :
    A5ψ σ τ (C m) = MvPolynomial.aeval σ m := by
  simp [A5ψ]

theorem iteratedEval_X (σ : Fin n → ℂ) (τ : ℂ) : A5ψ (k := k) σ τ X = τ := by
  simp [A5ψ]

theorem iteratedEval_eq_zero_of_generic {s : Fin n → ℂ} (Q : (MvPolynomial (Fin n) k)[X]) (hQ : Q.Monic) (θ : ℂ)
    (hθ : A5ψ s θ Q = 0)
    (hmin : ∀ r : (MvPolynomial (Fin n) k)[X], r.natDegree < Q.natDegree → A5ψ s θ r = 0 → r = 0)
    (G : (MvPolynomial (Fin n) k)[X]) (hG : A5ψ s θ G = 0) (σ : Fin n → ℂ) (τ : ℂ)
    (hτ : A5ψ σ τ Q = 0) : A5ψ σ τ G = 0 := by
  have hQ1 : Q ≠ 1 := by
    rintro rfl; rw [map_one] at hθ; exact one_ne_zero hθ
  have hsplit := modByMonic_add_div G Q
  have hr := hmin (G %ₘ Q) (natDegree_modByMonic_lt G hQ hQ1) (by
    have h2 := congrArg (A5ψ s θ) hsplit
    rw [map_add, map_mul, hθ, zero_mul, add_zero, hG] at h2
    exact h2)
  rw [hr, zero_add] at hsplit
  rw [← hsplit, map_mul, hτ, zero_mul]

structure A5Setup (k : Subfield ℂ) (s : Fin n → ℂ) where
  Q : (MvPolynomial (Fin n) k)[X]
  monic : Q.Monic
  θ : ℂ
  root : A5ψ s θ Q = 0
  min : ∀ r : (MvPolynomial (Fin n) k)[X], r.natDegree < Q.natDegree → A5ψ s θ r = 0 → r = 0
  δ : MvPolynomial (Fin n) k
  hδ : MvPolynomial.aeval s δ ≠ 0

variable {s : Fin n → ℂ}

def A5R (U : A5Setup k s) : Subring ℂ where
  carrier := {x | ∃ (G : (MvPolynomial (Fin n) k)[X]) (K : ℕ),
    x * MvPolynomial.aeval s U.δ ^ K = A5ψ s U.θ G}
  mul_mem' := by
    rintro x y ⟨G1, K1, h1⟩ ⟨G2, K2, h2⟩
    refine ⟨G1 * G2, K1 + K2, ?_⟩
    rw [map_mul, ← h1, ← h2, pow_add]; ring
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨G1, K1, h1⟩ ⟨G2, K2, h2⟩
    refine ⟨G1 * C (U.δ ^ K2) + G2 * C (U.δ ^ K1), K1 + K2, ?_⟩
    rw [map_add, map_mul, map_mul, iteratedEval_C, iteratedEval_C, ← h1, ← h2, map_pow, map_pow, pow_add]; ring
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro x ⟨G, K, h⟩
    exact ⟨-G, K, by rw [map_neg, ← h]; ring⟩

theorem mem_spreadRing_of_mul_pow_eq {U : A5Setup k s} {x : ℂ} (G : (MvPolynomial (Fin n) k)[X]) (K : ℕ)
    (h : x * MvPolynomial.aeval s U.δ ^ K = A5ψ s U.θ G) : x ∈ A5R U := ⟨G, K, h⟩

def A5spec (U : A5Setup k s) (σ : Fin n → ℂ) (τ : ℂ) (x : A5R U) : ℂ :=
  A5ψ σ τ (Classical.choose x.2) / MvPolynomial.aeval σ U.δ ^ Classical.choose (Classical.choose_spec x.2)

theorem A5spec_eq (U : A5Setup k s) {σ : Fin n → ℂ} {τ : ℂ} (hσ : MvPolynomial.aeval σ U.δ ≠ 0)
    (hτ : A5ψ σ τ U.Q = 0) (x : A5R U) (G : (MvPolynomial (Fin n) k)[X]) (K : ℕ)
    (h : (x : ℂ) * MvPolynomial.aeval s U.δ ^ K = A5ψ s U.θ G) :
    A5spec U σ τ x = A5ψ σ τ G / MvPolynomial.aeval σ U.δ ^ K := by
  set G0 := Classical.choose x.2
  set K0 := Classical.choose (Classical.choose_spec x.2)
  have h0 : (x : ℂ) * MvPolynomial.aeval s U.δ ^ K0 = A5ψ s U.θ G0 := Classical.choose_spec (Classical.choose_spec x.2)
  have hz : A5ψ s U.θ (G0 * C (U.δ ^ K) - G * C (U.δ ^ K0)) = 0 := by
    rw [map_sub, map_mul, map_mul, iteratedEval_C, iteratedEval_C, ← h0, ← h, map_pow, map_pow]; ring
  have hz' := iteratedEval_eq_zero_of_generic U.Q U.monic U.θ U.root U.min _ hz σ τ hτ
  rw [map_sub, map_mul, map_mul, iteratedEval_C, iteratedEval_C, map_pow, map_pow, sub_eq_zero] at hz'
  show A5ψ σ τ G0 / MvPolynomial.aeval σ U.δ ^ K0 = _
  rw [div_eq_div_iff (pow_ne_zero _ hσ) (pow_ne_zero _ hσ)]
  exact hz'

def A5specHom (U : A5Setup k s) {σ : Fin n → ℂ} {τ : ℂ} (hσ : MvPolynomial.aeval σ U.δ ≠ 0)
    (hτ : A5ψ σ τ U.Q = 0) : A5R U →+* ℂ where
  toFun := A5spec U σ τ
  map_one' := by
    rw [A5spec_eq U hσ hτ 1 1 0 (by simp)]; simp
  map_mul' := by
    intro x y
    obtain ⟨G1, K1, h1⟩ := x.2
    obtain ⟨G2, K2, h2⟩ := y.2
    rw [A5spec_eq U hσ hτ x G1 K1 h1, A5spec_eq U hσ hτ y G2 K2 h2,
      A5spec_eq U hσ hτ (x * y) (G1 * G2) (K1 + K2) (by
        rw [Subring.coe_mul, map_mul, ← h1, ← h2, pow_add]; ring)]
    rw [map_mul, pow_add]; field_simp
  map_zero' := by
    rw [A5spec_eq U hσ hτ 0 0 0 (by simp)]; simp
  map_add' := by
    intro x y
    obtain ⟨G1, K1, h1⟩ := x.2
    obtain ⟨G2, K2, h2⟩ := y.2
    rw [A5spec_eq U hσ hτ x G1 K1 h1, A5spec_eq U hσ hτ y G2 K2 h2,
      A5spec_eq U hσ hτ (x + y) (G1 * C (U.δ ^ K2) + G2 * C (U.δ ^ K1)) (K1 + K2) (by
        rw [Subring.coe_add, map_add, map_mul, map_mul, iteratedEval_C, iteratedEval_C, ← h1, ← h2, map_pow, map_pow,
          pow_add]; ring)]
    rw [map_add, map_mul, map_mul, iteratedEval_C, iteratedEval_C, map_pow, map_pow, pow_add]
    field_simp

theorem A5specHom_apply (U : A5Setup k s) {σ : Fin n → ℂ} {τ : ℂ} (hσ : MvPolynomial.aeval σ U.δ ≠ 0)
    (hτ : A5ψ σ τ U.Q = 0) (x : A5R U) (G : (MvPolynomial (Fin n) k)[X]) (K : ℕ)
    (h : (x : ℂ) * MvPolynomial.aeval s U.δ ^ K = A5ψ s U.θ G) :
    A5specHom U hσ hτ x = A5ψ σ τ G / MvPolynomial.aeval σ U.δ ^ K := A5spec_eq U hσ hτ x G K h

theorem A5specHom_self (U : A5Setup k s) (x : A5R U) :
    A5specHom U U.hδ U.root x = x := by
  obtain ⟨G, K, h⟩ := x.2
  rw [A5specHom_apply U U.hδ U.root x G K h, ← h, mul_div_assoc, div_self (pow_ne_zero _ U.hδ), mul_one]

abbrev A5F (k : Subfield ℂ) (s : Fin n → ℂ) : IntermediateField k ℂ := IntermediateField.adjoin k (Set.range s)

def EvalToAdjoinField (k : Subfield ℂ) (s : Fin n → ℂ) : MvPolynomial (Fin n) k →ₐ[k] A5F k s :=
  MvPolynomial.aeval (fun i => (⟨s i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ : A5F k s))

theorem evalToAdjoinField_coe (m : MvPolynomial (Fin n) k) : ((EvalToAdjoinField k s m : A5F k s) : ℂ) = MvPolynomial.aeval s m := by
  show IntermediateField.val _ (MvPolynomial.aeval _ m) = _
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl

theorem exists_mul_aeval_eq_aeval {u : ℂ} (hu : u ∈ A5F k s) : ∃ A B : MvPolynomial (Fin n) k,
    MvPolynomial.aeval s B ≠ 0 ∧ u * MvPolynomial.aeval s B = MvPolynomial.aeval s A := by
  obtain ⟨r, hr, t, ht, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hu
  rw [Algebra.adjoin_range_eq_range_aeval] at hr ht
  obtain ⟨A, rfl⟩ := hr
  obtain ⟨B, rfl⟩ := ht
  by_cases hB : MvPolynomial.aeval s B = 0
  · exact ⟨0, 1, by simp, by simp [hB]⟩
  · refine ⟨A, B, hB, ?_⟩
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    field_simp

theorem exists_common_denominator_aeval₃ {e : ℕ} (u : Fin e → ℂ) (h : ∀ i, ∃ A B : MvPolynomial (Fin n) k,
    MvPolynomial.aeval s B ≠ 0 ∧ u i * MvPolynomial.aeval s B = MvPolynomial.aeval s A) :
    ∃ (B : MvPolynomial (Fin n) k) (A : Fin e → MvPolynomial (Fin n) k), MvPolynomial.aeval s B ≠ 0 ∧
      ∀ i, u i * MvPolynomial.aeval s B = MvPolynomial.aeval s (A i) := by
  choose A B hB hA using h
  refine ⟨∏ i, B i, fun i => A i * ∏ j ∈ Finset.univ.erase i, B j,
    by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 (fun i _ => hB i), fun i => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ B (Finset.mem_univ i), map_mul, map_mul, ← hA i]; ring

theorem exists_common_denominator_iteratedEval {θ : ℂ} {ι : Type*} (S : Finset ι) (x : ι → ℂ)
    (h : ∀ i ∈ S, ∃ (G : (MvPolynomial (Fin n) k)[X]) (D : MvPolynomial (Fin n) k),
      MvPolynomial.aeval s D ≠ 0 ∧ x i * MvPolynomial.aeval s D = A5ψ s θ G) :
    ∃ D : MvPolynomial (Fin n) k, MvPolynomial.aeval s D ≠ 0 ∧
      ∀ i ∈ S, ∃ G : (MvPolynomial (Fin n) k)[X], x i * MvPolynomial.aeval s D = A5ψ s θ G := by
  choose! G D hD hG using h
  refine ⟨∏ i ∈ S, D i, by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 (fun i hi => hD i hi),
    fun i hi => ⟨G i * C (∏ j ∈ S.erase i, D j), ?_⟩⟩
  rw [← Finset.mul_prod_erase S D hi, map_mul, map_mul, iteratedEval_C, ← hG i hi]; ring

theorem exists_primitive_element_isIntegral (hs' : Algebra.IsAlgebraic (A5F k s) ℂ) (C0 : Finset ℂ) :
    ∃ θ0 : ℂ, IsIntegral (A5F k s) θ0 ∧ ∀ c ∈ C0, ∃ r : (A5F k s)[X], c = aeval θ0 r := by
  set F := A5F k s
  set E := IntermediateField.adjoin F (C0 : Set ℂ)
  haveI : FiniteDimensional F E := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (hs'.isAlgebraic x).isIntegral)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F E
  refine ⟨α, (IsIntegral.of_finite F α).map (IntermediateField.val E), fun c hc => ?_⟩
  have hcE : c ∈ E := IntermediateField.subset_adjoin F _ hc
  have h1 : (⟨c, hcE⟩ : E) ∈ (IntermediateField.adjoin F {α}).toSubalgebra := by rw [hα]; trivial
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (IsAlgebraic.of_finite F α),
    Algebra.adjoin_singleton_eq_range_aeval] at h1
  obtain ⟨r, hr⟩ := h1
  refine ⟨r, ?_⟩
  have h2 := congrArg (IntermediateField.val E) hr
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h2
  rw [← Polynomial.aeval_algHom_apply] at h2
  exact h2.symm

theorem natDegree_minpoly_le_of_aeval_mul {θ0 : ℂ} (_hθ0 : IsIntegral (A5F k s) θ0) (b : A5F k s) (hb : b ≠ 0) (p : (A5F k s)[X])
    (hp : p ≠ 0) (hroot : aeval ((b : ℂ) * θ0) p = 0) : (minpoly (A5F k s) θ0).natDegree ≤ p.natDegree := by
  set q := p.comp (C b * X)
  have hq0 : q ≠ 0 := by
    intro h0
    rcases (comp_eq_zero_iff.1 h0) with h | ⟨_, h⟩
    · exact hp h
    · have := congrArg (fun f => f.coeff 1) h
      simp at this
      exact hb this
  have hqr : aeval θ0 q = 0 := by
    rw [aeval_comp, map_mul, aeval_C, aeval_X, IntermediateField.algebraMap_apply]
    exact hroot
  have hdeg : q.natDegree = p.natDegree := by
    rw [natDegree_comp, natDegree_C_mul_X b hb, mul_one]
  rw [← hdeg]
  exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ hq0 hqr)

theorem iteratedEval_monicOfCoeffs (σ : Fin n → ℂ) (τ : ℂ) {e : ℕ} (c : Fin e → MvPolynomial (Fin n) k) :
    A5ψ σ τ (MonicOfCoeffs₂ c) = τ ^ e + ∑ i : Fin e, MvPolynomial.aeval σ (c i) * τ ^ (i : ℕ) := by
  rw [MonicOfCoeffs₂, map_add, map_pow, iteratedEval_X, map_sum]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_mul, map_pow, iteratedEval_C, iteratedEval_X]

theorem exists_monic_minimal_resultant_ne_zero (hs : AlgebraicIndependent k s) {θ0 : ℂ} (hθ0 : IsIntegral (A5F k s) θ0) :
    ∃ (U : A5Setup k s) (B : MvPolynomial (Fin n) k), MvPolynomial.aeval s B ≠ 0 ∧
      U.θ = MvPolynomial.aeval s B * θ0 ∧ 0 < U.Q.natDegree ∧
      MvPolynomial.aeval s (U.Q.resultant (derivative U.Q) U.Q.natDegree (U.Q.natDegree - 1)) ≠ 0 := by
  set F := A5F k s
  set μ := minpoly F θ0 with hμ
  set e := μ.natDegree with he
  have hepos : 0 < e := minpoly.natDegree_pos hθ0
  obtain ⟨B, A, hB, hA⟩ := exists_common_denominator_aeval₃ (s := s) (fun i : Fin e => ((μ.coeff i : F) : ℂ))
    (fun i => exists_mul_aeval_eq_aeval (μ.coeff i).2)
  set Q : (MvPolynomial (Fin n) k)[X] := MonicOfCoeffs₂ (fun i : Fin e => A i * B ^ (e - 1 - (i : ℕ))) with hQ
  set θ := MvPolynomial.aeval s B * θ0 with hθ
  have hQm : Q.Monic := monicOfCoeffs_monic _
  have hQd : Q.natDegree = e := monicOfCoeffs_natDegree _
  have hμsum : (aeval θ0 μ : ℂ) = θ0 ^ e + ∑ i : Fin e, ((μ.coeff i : F) : ℂ) * θ0 ^ (i : ℕ) := by
    have h1 : μ = X ^ e + ∑ i ∈ Finset.range e, C (μ.coeff i) * X ^ i := (minpoly.monic hθ0).as_sum
    conv_lhs => rw [h1]
    rw [map_add, map_pow, aeval_X, map_sum, ← Finset.sum_range (fun i => ((μ.coeff i : F) : ℂ) * θ0 ^ i)]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_mul, map_pow, aeval_X, aeval_C, IntermediateField.algebraMap_apply]
  have hroot : A5ψ s θ Q = 0 := by
    rw [iteratedEval_monicOfCoeffs]
    have key : ∀ i : Fin e, MvPolynomial.aeval s (A i * B ^ (e - 1 - (i : ℕ))) * θ ^ (i : ℕ) =
        MvPolynomial.aeval s B ^ e * (((μ.coeff i : F) : ℂ) * θ0 ^ (i : ℕ)) := by
      intro i
      have hi := i.2
      have hpow : MvPolynomial.aeval s B ^ e = MvPolynomial.aeval s B *
          MvPolynomial.aeval s B ^ (e - 1 - (i : ℕ)) * MvPolynomial.aeval s B ^ (i : ℕ) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      rw [map_mul, map_pow, ← hA i, hθ, mul_pow, hpow]; ring
    rw [Finset.sum_congr rfl (fun i _ => key i), ← Finset.mul_sum, hθ, mul_pow, ← mul_add, ← hμsum, hμ,
      minpoly.aeval, mul_zero]
  have hcomp : (algebraMap F ℂ).comp (EvalToAdjoinField k s).toRingHom =
      (MvPolynomial.aeval s : MvPolynomial (Fin n) k →ₐ[k] ℂ).toRingHom :=
    RingHom.ext (fun m => evalToAdjoinField_coe m)
  have hBF : (EvalToAdjoinField k s B : F) ≠ 0 := by
    intro h0; apply hB; rw [← evalToAdjoinField_coe, h0]; rfl
  have haev : ∀ r : (MvPolynomial (Fin n) k)[X],
      aeval θ (r.map (EvalToAdjoinField k s).toRingHom) = A5ψ s θ r := by
    intro r
    rw [aeval_def, eval₂_map, hcomp]; rfl
  have he' : e = (minpoly (↥F) θ0).natDegree := rfl
  have hmin : ∀ r : (MvPolynomial (Fin n) k)[X], r.natDegree < Q.natDegree → A5ψ s θ r = 0 → r = 0 := by
    intro r hr hψ
    by_contra hne
    have hrF : r.map (EvalToAdjoinField k s).toRingHom ≠ 0 := by
      intro h0
      apply hne
      refine Polynomial.ext fun i => ?_
      have h1 := congrArg (fun p => p.coeff i) h0
      simp only [coeff_map, coeff_zero] at h1
      have h2 : MvPolynomial.aeval s (r.coeff i) = 0 := by
        rw [← evalToAdjoinField_coe]
        have h3 : (EvalToAdjoinField k s) (r.coeff i) = 0 := h1
        rw [h3]; rfl
      rw [coeff_zero]
      exact (algebraicIndependent_iff_injective_aeval.1 hs) (h2.trans (map_zero _).symm)
    have hle : (minpoly (↥F) θ0).natDegree ≤ (r.map (EvalToAdjoinField k s).toRingHom).natDegree :=
      natDegree_minpoly_le_of_aeval_mul hθ0 _ hBF _ hrF (by rw [evalToAdjoinField_coe, ← hθ, haev]; exact hψ)
    have := natDegree_map_le (f := (EvalToAdjoinField k s).toRingHom) (p := r)
    omega
  have hres : MvPolynomial.aeval s (Q.resultant (derivative Q) Q.natDegree (Q.natDegree - 1)) ≠ 0 := by
    set QF := Q.map (EvalToAdjoinField k s).toRingHom
    have hθint : IsIntegral F θ := ⟨QF, hQm.map _, by rw [← aeval_def, haev]; exact hroot⟩
    have hmpdvd : minpoly F θ ∣ QF := minpoly.dvd F θ (by rw [haev]; exact hroot)
    have hQFm : QF.Monic := hQm.map _
    have hQFd : QF.natDegree = e := by rw [hQm.natDegree_map, hQd]
    have hge : e ≤ (minpoly F θ).natDegree := natDegree_minpoly_le_of_aeval_mul hθ0 _ hBF _ (minpoly.ne_zero hθint)
      (by rw [evalToAdjoinField_coe, ← hθ]; exact minpoly.aeval F θ)
    have heq : QF = minpoly F θ :=
      eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hθint) hQFm hmpdvd (by omega)
    have hsep : QF.Separable := by rw [heq]; exact (minpoly.irreducible hθint).separable
    have hdd : (derivative QF).natDegree = e - 1 := by
      rw [natDegree_derivative, hQFd]
    have hne := resultant_ne_zero QF (derivative QF) hsep
    rw [hQFd, hdd, derivative_map, resultant_map_map] at hne
    rw [← evalToAdjoinField_coe, hQd]
    intro h0; apply hne; rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]; exact Subtype.ext h0
  exact ⟨⟨Q, hQm, θ, hroot, hmin, 1, by simp⟩, B, hB, rfl, by rw [hQd]; exact hepos, hres⟩

def A5conv (G : (MvPolynomial (Fin n) k)[X]) : MvPolynomial (Fin (n + 1)) ℂ :=
  G.eval₂ ((MvPolynomial.rename Fin.succ).toRingHom.comp (MvPolynomial.map k.subtype)) (MvPolynomial.X 0)

theorem A5conv_eval (G : (MvPolynomial (Fin n) k)[X]) (σ : Fin n → ℂ) (τ : ℂ) :
    MvPolynomial.eval (Fin.cons τ σ) (A5conv G) = A5ψ σ τ G := by
  rw [A5conv, hom_eval₂, MvPolynomial.eval_X, Fin.cons_zero]
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro a; simp; rfl
  · intro i; simp

theorem eval_map_subtype_eq_aeval₂ (σ : Fin n → ℂ) (m : MvPolynomial (Fin n) k) :
    MvPolynomial.eval σ (MvPolynomial.map k.subtype m) = MvPolynomial.aeval σ m := by
  rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]; rfl

theorem exists_polynomial_along_lines (h : MvPolynomial (Fin (n + 1)) ℂ) (hhk : ∀ m, h.coeff m ∈ k)
    (x : Fin (n + 1) → ℂ) (hxk : ∀ i, x i ∈ k) :
    ∃ H : (MvPolynomial (Fin n) k)[X], ∀ (σ : Fin n → ℂ) (z : ℂ),
      (H.map (MvPolynomial.aeval σ : MvPolynomial (Fin n) k →ₐ[k] ℂ).toRingHom).eval z =
        MvPolynomial.eval (fun i => x i + z * (Fin.cons 1 σ : Fin (n + 1) → ℂ) i) h := by
  obtain ⟨hk, hhk'⟩ : h ∈ Set.range (MvPolynomial.map k.subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
    exact ⟨⟨_, hhk m⟩, rfl⟩
  let v : Fin (n + 1) → (MvPolynomial (Fin n) k)[X] := fun i =>
    C (MvPolynomial.C ⟨x i, hxk i⟩) +
      X * C ((Fin.cons (1 : MvPolynomial (Fin n) k) (fun j => MvPolynomial.X j) : Fin (n + 1) → _) i)
  refine ⟨MvPolynomial.aeval v hk, fun σ z => ?_⟩
  set ψz : (MvPolynomial (Fin n) k)[X] →+* ℂ :=
    (evalRingHom z).comp (mapRingHom (MvPolynomial.aeval σ : MvPolynomial (Fin n) k →ₐ[k] ℂ).toRingHom)
  have h1 : (H' : (MvPolynomial (Fin n) k)[X]) →
      (H'.map (MvPolynomial.aeval σ : MvPolynomial (Fin n) k →ₐ[k] ℂ).toRingHom).eval z = ψz H' := fun _ => rfl
  rw [h1, ← hhk', MvPolynomial.eval_map, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left]
  congr 1
  · ext a; simp [ψz]; rfl
  · funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [ψz, v]; rfl
    · simp [ψz, v]
      change x j.succ + σ j * z = x j.succ + z * σ j
      ring

theorem dvd_pow_natDegree_of_roots_subset (g η : ℂ[X]) (hg : g ≠ 0) (hr : ∀ ρ, g.eval ρ = 0 → η.eval ρ = 0) :
    g ∣ η ^ g.natDegree := by
  have hsplit := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := g))
  have hu : IsUnit (C g.leadingCoeff) := isUnit_C.2 (isUnit_iff_ne_zero.2 (leadingCoeff_ne_zero.2 hg))
  conv_lhs => rw [← hsplit]
  rw [hu.mul_left_dvd, ← IsAlgClosed.card_roots_eq_natDegree (p := g)]
  have h2 : (g.roots.map (fun _ => η)).prod = η ^ Multiset.card g.roots := by
    rw [Multiset.map_const', Multiset.prod_replicate]
  rw [← h2]
  exact Multiset.prod_dvd_prod_of_dvd _ _ (fun ρ hρ => dvd_iff_isRoot.2 (hr ρ ((mem_roots hg).1 hρ)))

theorem discr_ne_zero_of_resultant_ne_zero {N : ℕ} (c : Fin N → ℂ)
    (h : (MonicOfCoeffs₂ c).resultant (derivative (MonicOfCoeffs₂ c)) N (N - 1) ≠ 0) : (MonicOfCoeffs₂ c).discr ≠ 0 := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have : MonicOfCoeffs₂ c = C 1 := by simp [MonicOfCoeffs₂]
    rw [this, discr_C]; exact one_ne_zero
  · have hdeg : 0 < (MonicOfCoeffs₂ c).degree := by
      rw [degree_eq_natDegree (monicOfCoeffs_monic c).ne_zero, monicOfCoeffs_natDegree]; exact_mod_cast hN
    have := resultant_deriv hdeg
    rw [monicOfCoeffs_natDegree, (monicOfCoeffs_monic c).leadingCoeff] at this
    intro h0; apply h; rw [this, h0, mul_zero]

theorem exists_aeval_mul_eq_iteratedEval (U : A5Setup k s) (B : MvPolynomial (Fin n) k) (hB : MvPolynomial.aeval s B ≠ 0)
    {θ0 : ℂ} (hθ : U.θ = MvPolynomial.aeval s B * θ0) (r : (A5F k s)[X]) :
    ∃ (G : (MvPolynomial (Fin n) k)[X]) (D : MvPolynomial (Fin n) k), MvPolynomial.aeval s D ≠ 0 ∧
      aeval θ0 r * MvPolynomial.aeval s D = A5ψ s U.θ G := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨G1, D1, h1, e1⟩ := hp
    obtain ⟨G2, D2, h2, e2⟩ := hq
    refine ⟨G1 * C D2 + G2 * C D1, D1 * D2, by rw [map_mul]; exact mul_ne_zero h1 h2, ?_⟩
    rw [map_add, map_add, map_mul, map_mul, map_mul, iteratedEval_C, iteratedEval_C, ← e1, ← e2]; ring
  | monomial i u =>
    obtain ⟨A, D, hD, hA⟩ := exists_mul_aeval_eq_aeval u.2
    refine ⟨C A * X ^ i, D * B ^ i, by rw [map_mul, map_pow]; exact mul_ne_zero hD (pow_ne_zero _ hB), ?_⟩
    rw [aeval_monomial, map_mul, map_pow, map_mul, map_pow, iteratedEval_C, iteratedEval_X, hθ, ← hA,
      IntermediateField.algebraMap_apply]
    ring

theorem exists_eq_aeval_of_mem_adjoin {θ0 : ℂ} (hθ0 : IsIntegral (A5F k s) θ0) {y : ℂ}
    (hy : y ∈ IntermediateField.adjoin (A5F k s) {θ0}) : ∃ r : (A5F k s)[X], y = aeval θ0 r := by
  have h1 : y ∈ (IntermediateField.adjoin (A5F k s) {θ0}).toSubalgebra := hy
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hθ0.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at h1
  obtain ⟨r, hr⟩ := h1
  exact ⟨r, hr.symm⟩

theorem exists_separable_roots_superset (hs' : Algebra.IsAlgebraic (A5F k s) ℂ) (g : ℂ[X]) (hg0 : g.eval 0 ≠ 0) :
    ∃ η : (A5F k s)[X], η.Monic ∧ η.Separable ∧ η.eval 0 ≠ 0 ∧
      ∀ ρ, g.eval ρ = 0 → (η.map (algebraMap (A5F k s) ℂ)).eval ρ = 0 := by
  set F := A5F k s
  have hg : g ≠ 0 := fun h0 => hg0 (by rw [h0, eval_zero])
  set T := g.roots.toFinset.image (fun ρ => minpoly F ρ)
  have hint : ∀ ρ : ℂ, IsIntegral F ρ := fun ρ => (hs'.isAlgebraic ρ).isIntegral
  have hmem : ∀ q ∈ T, ∃ ρ, g.eval ρ = 0 ∧ q = minpoly F ρ := by
    intro q hq
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨ρ, (mem_roots hg).1 (Multiset.mem_toFinset.1 hρ), rfl⟩
  refine ⟨∏ q ∈ T, q, monic_prod_of_monic _ _ (fun q hq => ?_), ?_, ?_, fun ρ hρ => ?_⟩
  · obtain ⟨ρ, -, rfl⟩ := hmem q hq; exact minpoly.monic (hint ρ)
  · refine separable_prod' (fun q1 h1 q2 h2 hne => ?_) (fun q hq => ?_)
    · obtain ⟨ρ1, -, rfl⟩ := hmem q1 h1
      obtain ⟨ρ2, -, rfl⟩ := hmem q2 h2
      have i1 := minpoly.irreducible (hint ρ1)
      have i2 := minpoly.irreducible (hint ρ2)
      rw [i1.coprime_iff_not_dvd]
      intro hd
      exact hne (eq_of_monic_of_associated (minpoly.monic (hint ρ1)) (minpoly.monic (hint ρ2))
        (i1.associated_of_dvd i2 hd))
    · obtain ⟨ρ, -, rfl⟩ := hmem q hq; exact (minpoly.irreducible (hint ρ)).separable
  · rw [eval_prod]
    refine Finset.prod_ne_zero_iff.2 (fun q hq => ?_)
    obtain ⟨ρ, hρ, rfl⟩ := hmem q hq
    have hρ0 : ρ ≠ 0 := by rintro rfl; exact hg0 hρ
    rw [← coeff_zero_eq_eval_zero]
    exact minpoly.coeff_zero_ne_zero (hint ρ) hρ0
  · rw [eval_map_algebraMap]
    refine aeval_eq_zero_of_dvd_aeval_eq_zero (Finset.dvd_prod_of_mem _ ?_) (minpoly.aeval F ρ)
    exact Finset.mem_image.2 ⟨ρ, Multiset.mem_toFinset.2 ((mem_roots hg).2 hρ), rfl⟩

def MonicBivariateOfCoeffs {R : Type*} [CommRing R] {d : ℕ} (D : ℕ) (cc : Fin d → ℕ → R) : R[X][X] :=
  MonicOfCoeffs₂ (fun j => ∑ l ∈ Finset.range (D + 1), C (cc j l) * X ^ l)

theorem monicBivariateOfCoeffs_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {d : ℕ} (D : ℕ)
    (cc : Fin d → ℕ → R) : (MonicBivariateOfCoeffs D cc).map (mapRingHom f) = MonicBivariateOfCoeffs D (fun j l => f (cc j l)) := by
  rw [MonicBivariateOfCoeffs, monicOfCoeffs_map, MonicBivariateOfCoeffs]
  congr 1; funext j
  simp [Polynomial.map_sum]

theorem monicBivariateOfCoeffs_eval {R : Type*} [CommRing R] {d : ℕ} (D : ℕ) (cc : Fin d → ℕ → R) (z : R) :
    (MonicBivariateOfCoeffs D cc).map (evalRingHom z) = MonicOfCoeffs₂ (fun j => ∑ l ∈ Finset.range (D + 1), cc j l * z ^ l) := by
  rw [MonicBivariateOfCoeffs, monicOfCoeffs_map]
  congr 1; funext j
  simp [eval_finset_sum]

theorem eq_monicOfCoeffs_of_monic {R : Type*} [CommRing R] {p : R[X]} (hp : p.Monic) :
    p = MonicOfCoeffs₂ (fun i : Fin p.natDegree => p.coeff i) := by
  conv_lhs => rw [hp.as_sum]
  rw [MonicOfCoeffs₂, ← Finset.sum_range (fun i => C (p.coeff i) * X ^ i)]

theorem mem_spreadRing_of_dvd {U : A5Setup k s} {x : ℂ} (G : (MvPolynomial (Fin n) k)[X]) (Dx : MvPolynomial (Fin n) k)
    (hx : x * MvPolynomial.aeval s Dx = A5ψ s U.θ G) (hd : Dx ∣ U.δ) : x ∈ A5R U := by
  obtain ⟨q, hq⟩ := hd
  refine ⟨G * C q, 1, ?_⟩
  rw [pow_one, hq, map_mul, map_mul, iteratedEval_C, ← hx]; ring

theorem aeval_mem_spreadRing (U : A5Setup k s) (m : MvPolynomial (Fin n) k) : MvPolynomial.aeval s m ∈ A5R U :=
  ⟨C m, 0, by rw [pow_zero, mul_one, iteratedEval_C]⟩

def EvalToSpreadRing (U : A5Setup k s) : MvPolynomial (Fin n) k →+* A5R U :=
  (MvPolynomial.aeval s : MvPolynomial (Fin n) k →ₐ[k] ℂ).toRingHom.codRestrict (A5R U) (aeval_mem_spreadRing U)

theorem A5specHom_ev (U : A5Setup k s) {σ : Fin n → ℂ} {τ : ℂ} (hσ : MvPolynomial.aeval σ U.δ ≠ 0)
    (hτ : A5ψ σ τ U.Q = 0) (m : MvPolynomial (Fin n) k) :
    A5specHom U hσ hτ (EvalToSpreadRing U m) = MvPolynomial.aeval σ m := by
  rw [A5specHom_apply U hσ hτ _ (C m) 0 (by rw [pow_zero, mul_one, iteratedEval_C]; rfl), iteratedEval_C, pow_zero, div_one]

theorem A5specHom_comp_ev (U : A5Setup k s) {σ : Fin n → ℂ} {τ : ℂ} (hσ : MvPolynomial.aeval σ U.δ ≠ 0)
    (hτ : A5ψ σ τ U.Q = 0) :
    (A5specHom U hσ hτ).comp (EvalToSpreadRing U) = (MvPolynomial.aeval σ : MvPolynomial (Fin n) k →ₐ[k] ℂ).toRingHom :=
  RingHom.ext (fun m => A5specHom_ev U hσ hτ m)

theorem exists_separable_pow_factorisation (hs' : Algebra.IsAlgebraic (A5F k s) ℂ) {θ0 : ℂ}
    {d : ℕ} (hd : 0 < d) (D : ℕ) (c : Fin d → ℕ → ℂ)
    (hcL : ∀ j l, l ≤ D → c j l ∈ IntermediateField.adjoin (A5F k s) {θ0})
    (H : (MvPolynomial (Fin n) k)[X])
    (hH0 : (H.map (MvPolynomial.aeval s : MvPolynomial (Fin n) k →ₐ[k] ℂ).toRingHom).eval 0 ≠ 0)
    (hsep : (MonicOfCoeffs₂ (fun j => c j 0)).discr ≠ 0) :
    ∃ η : (A5F k s)[X], η.Monic ∧ η.Separable ∧ η.eval 0 ≠ 0 ∧ ∃ (m : ℕ) (κ : ℂ[X]),
      (∀ i, κ.coeff i ∈ IntermediateField.adjoin (A5F k s) {θ0}) ∧
      (η.map (algebraMap (A5F k s) ℂ)) ^ m =
        H.map (MvPolynomial.aeval s : MvPolynomial (Fin n) k →ₐ[k] ℂ).toRingHom *
          (MonicBivariateOfCoeffs D c).resultant (derivative (MonicBivariateOfCoeffs D c)) d (d - 1) * κ := by
  set F := A5F k s
  set L := IntermediateField.adjoin F {θ0}
  obtain ⟨ι, hι⟩ : ∃ ι : L →+* ℂ, ∀ y, ι y = (y : ℂ) := ⟨L.val.toRingHom, fun _ => rfl⟩
  have hιF : ∀ y : F, ι (algebraMap F L y) = algebraMap F ℂ y := fun y => by
    rw [hι, ← IntermediateField.algebraMap_apply L, ← IsScalarTower.algebraMap_apply]
  obtain ⟨cL, hcLv⟩ : ∃ cL : Fin d → ℕ → L, ∀ j l, l ≤ D → (cL j l : ℂ) = c j l :=
    ⟨fun j l => if hl : l ≤ D then ⟨c j l, hcL j l hl⟩ else 0, fun j l hl => by simp only [dif_pos hl]⟩
  have hPc : (MonicBivariateOfCoeffs D cL).map (mapRingHom ι) = MonicBivariateOfCoeffs D c := by
    rw [monicBivariateOfCoeffs_map, MonicBivariateOfCoeffs, MonicBivariateOfCoeffs]
    congr 1; funext j
    refine Finset.sum_congr rfl (fun l hl => ?_)
    have hl' : l ≤ D := by rw [Finset.mem_range] at hl; omega
    rw [hι, hcLv j l hl']
  obtain ⟨ΔL, hΔL⟩ : ∃ Δ : L[X], Δ = (MonicBivariateOfCoeffs D cL).resultant (derivative (MonicBivariateOfCoeffs D cL)) d (d - 1) := ⟨_, rfl⟩
  have hΔ : ΔL.map ι = (MonicBivariateOfCoeffs D c).resultant (derivative (MonicBivariateOfCoeffs D c)) d (d - 1) := by
    rw [← hPc, derivative_map, resultant_map_map, hΔL, coe_mapRingHom]
  obtain ⟨hlL, hhlL⟩ : ∃ p : L[X], p = H.map ((algebraMap F L).comp (EvalToAdjoinField k s).toRingHom) := ⟨_, rfl⟩
  have hhl : hlL.map ι = H.map (MvPolynomial.aeval s : MvPolynomial (Fin n) k →ₐ[k] ℂ).toRingHom := by
    rw [hhlL, map_map]
    congr 1
    refine RingHom.ext (fun m => ?_)
    rw [RingHom.comp_apply, RingHom.comp_apply, hιF, IntermediateField.algebraMap_apply]; exact evalToAdjoinField_coe m
  obtain ⟨gL, hgL⟩ : ∃ p : L[X], p = hlL * ΔL := ⟨_, rfl⟩
  have hgc : gL.map ι = H.map (MvPolynomial.aeval s : MvPolynomial (Fin n) k →ₐ[k] ℂ).toRingHom *
      (MonicBivariateOfCoeffs D c).resultant (derivative (MonicBivariateOfCoeffs D c)) d (d - 1) := by
    rw [hgL, Polynomial.map_mul, hhl, hΔ]
  have hres0 : ((MonicBivariateOfCoeffs D c).resultant (derivative (MonicBivariateOfCoeffs D c)) d (d - 1)).eval 0 ≠ 0 := by
    have h1 : ((MonicBivariateOfCoeffs D c).resultant (derivative (MonicBivariateOfCoeffs D c)) d (d - 1)).eval 0 =
        (MonicOfCoeffs₂ (fun j => c j 0)).resultant (derivative (MonicOfCoeffs₂ (fun j => c j 0))) d (d - 1) := by
      have hz : (fun j => ∑ l ∈ Finset.range (D + 1), c j l * (0 : ℂ) ^ l) = fun j => c j 0 := by
        funext j; simp [Finset.sum_range_succ']
      rw [← coe_evalRingHom, ← resultant_map_map, ← derivative_map, monicBivariateOfCoeffs_eval, hz]
    rw [h1]
    have hdeg : 0 < (MonicOfCoeffs₂ (fun j => c j 0)).degree := by
      rw [degree_eq_natDegree (monicOfCoeffs_monic _).ne_zero, monicOfCoeffs_natDegree]; exact_mod_cast hd
    have h2 := resultant_deriv hdeg
    rw [monicOfCoeffs_natDegree, (monicOfCoeffs_monic _).leadingCoeff] at h2
    rw [h2]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) one_ne_zero) hsep
  have hg0 : (gL.map ι).eval 0 ≠ 0 := by
    rw [hgc, eval_mul]; exact mul_ne_zero hH0 hres0
  obtain ⟨η, hηm, hηs, hη0, hηr⟩ := exists_separable_roots_superset hs' (gL.map ι) hg0
  refine ⟨η, hηm, hηs, hη0, ?_⟩
  have hg : gL.map ι ≠ 0 := fun h0 => hg0 (by rw [h0, eval_zero])
  have hdvd := dvd_pow_natDegree_of_roots_subset (gL.map ι) (η.map (algebraMap F ℂ)) hg hηr
  have hηL : (η.map (algebraMap F L)).map ι = η.map (algebraMap F ℂ) := by
    rw [map_map]; congr 1; exact RingHom.ext (fun y => by rw [RingHom.comp_apply, hιF])
  rw [← hηL, ← Polynomial.map_pow, map_dvd_map'] at hdvd
  obtain ⟨κL, hκL⟩ := hdvd
  refine ⟨(gL.map ι).natDegree, κL.map ι, fun i => by rw [coeff_map, hι]; exact (κL.coeff i).2, ?_⟩
  rw [← hηL, ← Polynomial.map_pow, hκL, Polynomial.map_mul, hgc]

theorem eval_zero_map_eq {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p : R[X]) :
    (p.map f).eval 0 = f (p.eval 0) := by
  rw [eval_map, ← eval₂_hom, map_zero]

theorem exists_spreading_out (hs : AlgebraicIndependent k s) (hs' : Algebra.IsAlgebraic (A5F k s) ℂ)
    (h : MvPolynomial (Fin (n + 1)) ℂ) (hhk : ∀ m, h.coeff m ∈ k) (x : Fin (n + 1) → ℂ)
    (hxk : ∀ i, x i ∈ k) (hx : MvPolynomial.eval x h ≠ 0) {d : ℕ} (hd : 0 < d) (D : ℕ)
    (c : Fin d → ℕ → ℂ) (hc0 : ∀ j, c j 0 ∈ k) (hsep : (MonicOfCoeffs₂ (fun j => c j 0)).discr ≠ 0) :
    ∃ (δ : MvPolynomial (Fin n) ℂ) (e a : ℕ) (Qc : Fin e → MvPolynomial (Fin n) ℂ)
      (HA : Fin a → MvPolynomial (Fin n) ℂ) (HB : MvPolynomial (Fin n) ℂ)
      (G : Fin d → ℕ → MvPolynomial (Fin (n + 1)) ℂ) (K : Fin d → ℕ → ℕ) (θ : ℂ),
      MvPolynomial.eval s δ ≠ 0 ∧ 0 < e ∧ (MonicOfCoeffs₂ (fun i => MvPolynomial.eval s (Qc i))).eval θ = 0 ∧
      (∀ j, ∀ l ≤ D, MvPolynomial.eval (Fin.cons θ s) (G j l) / MvPolynomial.eval s δ ^ K j l = c j l) ∧
      (∀ σ, MvPolynomial.eval σ δ ≠ 0 → MvPolynomial.eval σ HB ≠ 0 ∧
        (MonicOfCoeffs₂ (fun i => MvPolynomial.eval σ (Qc i))).discr ≠ 0 ∧
        (MonicOfCoeffs₂ (fun i => MvPolynomial.eval σ (HA i) / MvPolynomial.eval σ HB)).discr ≠ 0 ∧
        (MonicOfCoeffs₂ (fun i => MvPolynomial.eval σ (HA i) / MvPolynomial.eval σ HB)).eval 0 ≠ 0) ∧
      (∀ σ, MvPolynomial.eval σ δ ≠ 0 → ∀ τ, (MonicOfCoeffs₂ (fun i => MvPolynomial.eval σ (Qc i))).eval τ = 0 →
        (∀ j, MvPolynomial.eval (Fin.cons τ σ) (G j 0) / MvPolynomial.eval σ δ ^ K j 0 = c j 0) ∧
        ∀ z, (MonicOfCoeffs₂ (fun i => MvPolynomial.eval σ (HA i) / MvPolynomial.eval σ HB)).eval z ≠ 0 →
          MvPolynomial.eval (fun i => x i + z * (Fin.cons 1 σ : Fin (n + 1) → ℂ) i) h ≠ 0 ∧
          (MonicOfCoeffs₂ (fun j => ∑ l ∈ Finset.range (D + 1),
            MvPolynomial.eval (Fin.cons τ σ) (G j l) / MvPolynomial.eval σ δ ^ K j l * z ^ l)).discr ≠ 0) := by
  set F := A5F k s
  obtain ⟨θ0, hθ0, hC0⟩ := exists_primitive_element_isIntegral hs' ((Finset.univ ×ˢ Finset.range (D + 1)).image
    (fun jl : Fin d × ℕ => c jl.1 jl.2))
  have hcr : ∀ j l, l ≤ D → ∃ r : F[X], c j l = aeval θ0 r := fun j l hl =>
    hC0 _ (Finset.mem_image.2 ⟨(j, l), Finset.mem_product.2 ⟨Finset.mem_univ _,
      Finset.mem_range.2 (by omega)⟩, rfl⟩)
  set L := IntermediateField.adjoin F {θ0}
  have haeL : ∀ r : F[X], aeval θ0 r ∈ L := fun r => by
    have : aeval θ0 r ∈ (IntermediateField.adjoin F {θ0}).toSubalgebra := by
      rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hθ0.isAlgebraic,
        Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨r, rfl⟩
    exact this
  have hcL : ∀ j l, l ≤ D → c j l ∈ L := fun j l hl => by
    obtain ⟨r, hr⟩ := hcr j l hl; rw [hr]; exact haeL r
  obtain ⟨U0, B, hB, hθ, he, hrQ⟩ := exists_monic_minimal_resultant_ne_zero hs hθ0
  obtain ⟨H, hH⟩ := exists_polynomial_along_lines h hhk x hxk
  have hH0 : (H.map (MvPolynomial.aeval s : MvPolynomial (Fin n) k →ₐ[k] ℂ).toRingHom).eval 0 ≠ 0 := by
    rw [hH s 0]; simpa using hx
  obtain ⟨η, hηm, hηs, hη0, m, κ, hκL, hid⟩ := exists_separable_pow_factorisation hs' hd D c hcL H hH0 hsep
  have hrep : ∀ y ∈ L, ∃ (G : (MvPolynomial (Fin n) k)[X]) (Dy : MvPolynomial (Fin n) k),
      MvPolynomial.aeval s Dy ≠ 0 ∧ y * MvPolynomial.aeval s Dy = A5ψ s U0.θ G := fun y hy => by
    obtain ⟨r, rfl⟩ := exists_eq_aeval_of_mem_adjoin hθ0 hy
    exact exists_aeval_mul_eq_iteratedEval U0 B hB hθ r
  obtain ⟨D1, hD1, hD1r⟩ := exists_common_denominator_iteratedEval (θ := U0.θ) (Finset.univ ×ˢ Finset.range (D + 1))
    (fun jl : Fin d × ℕ => c jl.1 jl.2) (fun jl hjl => hrep _ (hcL _ _ (by
      have := (Finset.mem_product.1 hjl).2; rw [Finset.mem_range] at this; omega)))
  obtain ⟨D2, hD2, hD2r⟩ := exists_common_denominator_iteratedEval (θ := U0.θ) (Finset.range (κ.natDegree + 1)) (fun i => κ.coeff i)
    (fun i _ => hrep _ (hκL i))
  set a := η.natDegree with ha
  obtain ⟨HBk, HAk, hHB, hHA⟩ := exists_common_denominator_aeval₃ (s := s) (fun i : Fin a => ((η.coeff i : F) : ℂ))
    (fun i => exists_mul_aeval_eq_aeval (η.coeff i).2)
  set rη : F := η.resultant (derivative η) a (a - 1) with hrηdef
  have hrη : rη ≠ 0 := by
    have := resultant_ne_zero η (derivative η) hηs
    rwa [natDegree_derivative] at this
  obtain ⟨Ar, Br, hBr, hAr⟩ := exists_mul_aeval_eq_aeval rη.2
  have hAr0 : MvPolynomial.aeval s Ar ≠ 0 := by
    rw [← hAr]; exact mul_ne_zero (fun h0 => hrη (Subtype.ext h0)) hBr
  obtain ⟨A0, B0, hB0, hA0⟩ := exists_mul_aeval_eq_aeval (η.eval 0).2
  have hA00 : MvPolynomial.aeval s A0 ≠ 0 := by
    rw [← hA0]; exact mul_ne_zero (fun h0 => hη0 (Subtype.ext h0)) hB0
  set rQ := U0.Q.resultant (derivative U0.Q) U0.Q.natDegree (U0.Q.natDegree - 1) with hrQdef
  set δk := D1 * D2 * HBk * Ar * Br * A0 * B0 * rQ with hδkdef
  have hδk : MvPolynomial.aeval s δk ≠ 0 := by
    simp only [δk, map_mul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero hD1 hD2) hHB) hAr0) hBr) hA00) hB0) hrQ
  let U : A5Setup k s := { U0 with δ := δk, hδ := hδk }

  have dD1 : D1 ∣ δk := ⟨D2 * HBk * Ar * Br * A0 * B0 * rQ, by rw [hδkdef]; ring⟩
  have dD2 : D2 ∣ δk := ⟨D1 * HBk * Ar * Br * A0 * B0 * rQ, by rw [hδkdef]; ring⟩
  have dHB : HBk ∣ δk := ⟨D1 * D2 * Ar * Br * A0 * B0 * rQ, by rw [hδkdef]; ring⟩
  have dAr : Ar ∣ δk := ⟨D1 * D2 * HBk * Br * A0 * B0 * rQ, by rw [hδkdef]; ring⟩
  have dA0 : A0 ∣ δk := ⟨D1 * D2 * HBk * Ar * Br * B0 * rQ, by rw [hδkdef]; ring⟩
  have drQ : rQ ∣ δk := ⟨D1 * D2 * HBk * Ar * Br * A0 * B0, by rw [hδkdef]; ring⟩
  have hnz : ∀ {Y : MvPolynomial (Fin n) k}, Y ∣ δk → ∀ σ : Fin n → ℂ,
      MvPolynomial.aeval σ δk ≠ 0 → MvPolynomial.aeval σ Y ≠ 0 := by
    rintro Y ⟨q, hq⟩ σ hσ h0; apply hσ; rw [hq, map_mul, h0, zero_mul]
  have hcR : ∀ j l, l ≤ D → c j l ∈ A5R U := fun j l hl => by
    obtain ⟨G, hG⟩ := hD1r (j, l) (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 (by omega)⟩)
    exact mem_spreadRing_of_dvd (U := U) G D1 hG dD1
  have hκR : ∀ i, κ.coeff i ∈ A5R U := fun i => by
    by_cases hi : i ≤ κ.natDegree
    · obtain ⟨G, hG⟩ := hD2r i (Finset.mem_range.2 (by omega))
      exact mem_spreadRing_of_dvd (U := U) G D2 hG dD2
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact (A5R U).zero_mem
  have hηR : ∀ i : Fin a, ((η.coeff i : F) : ℂ) ∈ A5R U := fun i =>
    mem_spreadRing_of_dvd (U := U) (C (HAk i)) HBk (by rw [iteratedEval_C]; exact hHA i) dHB
  obtain ⟨cR, hcRv⟩ : ∃ cR : Fin d → ℕ → A5R U, ∀ j l, l ≤ D → ((cR j l : A5R U) : ℂ) = c j l :=
    ⟨fun j l => if hl : l ≤ D then ⟨c j l, hcR j l hl⟩ else 0, fun j l hl => by simp only [dif_pos hl]⟩
  obtain ⟨ι, hι⟩ : ∃ ι : A5R U →+* ℂ, ∀ y, ι y = (y : ℂ) := ⟨(A5R U).subtype, fun _ => rfl⟩
  have hιs : ι = (A5R U).subtype := RingHom.ext hι
  have hιinj : Function.Injective ι := fun y1 y2 h12 => Subtype.ext (by rw [← hι, ← hι]; exact h12)
  have hPR : (MonicBivariateOfCoeffs D cR).map (mapRingHom ι) = MonicBivariateOfCoeffs D c := by
    rw [monicBivariateOfCoeffs_map, MonicBivariateOfCoeffs, MonicBivariateOfCoeffs]
    congr 1; funext j
    refine Finset.sum_congr rfl (fun l hl => ?_)
    have hl' : l ≤ D := by rw [Finset.mem_range] at hl; omega
    rw [hι, hcRv j l hl']
  obtain ⟨ΔR, hΔRd⟩ : ∃ Δ : (A5R U)[X], Δ = (MonicBivariateOfCoeffs D cR).resultant (derivative (MonicBivariateOfCoeffs D cR)) d (d - 1) :=
    ⟨_, rfl⟩
  have hΔR : ΔR.map ι = (MonicBivariateOfCoeffs D c).resultant (derivative (MonicBivariateOfCoeffs D c)) d (d - 1) := by
    rw [← hPR, derivative_map, resultant_map_map, hΔRd, coe_mapRingHom]
  have hhlR : (H.map (EvalToSpreadRing U)).map ι = H.map (MvPolynomial.aeval s : MvPolynomial (Fin n) k →ₐ[k] ℂ).toRingHom := by
    rw [map_map]; congr 1; exact RingHom.ext (fun m => by rw [RingHom.comp_apply, hι]; rfl)
  obtain ⟨ηR, hηRd⟩ : ∃ p : (A5R U)[X], p = MonicOfCoeffs₂ (fun i : Fin a => (⟨_, hηR i⟩ : A5R U)) := ⟨_, rfl⟩
  have hηRc : ηR.map ι = η.map (algebraMap F ℂ) := by
    rw [hηRd, monicOfCoeffs_map]
    conv_rhs => rw [eq_monicOfCoeffs_of_monic hηm]
    rw [monicOfCoeffs_map]
    congr 1; funext i; rw [hι, IntermediateField.algebraMap_apply]
  obtain ⟨κR, hκRc⟩ : ∃ p : (A5R U)[X], p.map ι = κ :=
    ⟨κ.toSubring (A5R U) (by intro y hy; obtain ⟨i, -, rfl⟩ := mem_coeffs_iff.1 hy; exact hκR i),
      by rw [hιs]; exact map_toSubring _ _ _⟩
  have hidR : ηR ^ m = H.map (EvalToSpreadRing U) * ΔR * κR := by
    apply Polynomial.map_injective ι hιinj
    rw [Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_mul, hηRc, hhlR, hΔR, hκRc]
    exact hid
  have hmemR : ∀ j l, ∃ (G : (MvPolynomial (Fin n) k)[X]) (K : ℕ),
      ((cR j l : A5R U) : ℂ) * MvPolynomial.aeval s δk ^ K = A5ψ s U0.θ G := fun j l => (cR j l).2
  choose Gm Km hGm using hmemR
  have hQA : U0.Q = MonicOfCoeffs₂ (fun i : Fin U0.Q.natDegree => U0.Q.coeff i) := eq_monicOfCoeffs_of_monic U0.monic
  have Qψ : ∀ σ τ, A5ψ σ τ U0.Q =
      (MonicOfCoeffs₂ (fun i : Fin U0.Q.natDegree => MvPolynomial.eval σ (MvPolynomial.map k.subtype (U0.Q.coeff i)))).eval τ := by
    intro σ τ
    conv_lhs => rw [hQA]
    rw [iteratedEval_monicOfCoeffs, monicOfCoeffs_eval]
    simp only [eval_map_subtype_eq_aeval₂]
  have spec : ∀ σ (hσ : MvPolynomial.aeval σ δk ≠ 0) τ (hτ : A5ψ σ τ U0.Q = 0),
      (∀ j l, A5specHom U hσ hτ (cR j l) = MvPolynomial.eval (Fin.cons τ σ) (A5conv (Gm j l)) /
        MvPolynomial.eval σ (MvPolynomial.map k.subtype δk) ^ Km j l) ∧
      (∀ j, A5specHom U hσ hτ (cR j 0) = c j 0) ∧
      ηR.map (A5specHom U hσ hτ) = MonicOfCoeffs₂ (fun i : Fin a => MvPolynomial.eval σ (MvPolynomial.map k.subtype (HAk i)) /
        MvPolynomial.eval σ (MvPolynomial.map k.subtype HBk)) ∧
      (ηR.map (A5specHom U hσ hτ)).discr ≠ 0 ∧ (ηR.map (A5specHom U hσ hτ)).eval 0 ≠ 0 ∧
      ∀ z, (ηR.map (A5specHom U hσ hτ)).eval z ≠ 0 →
        MvPolynomial.eval (fun i => x i + z * (Fin.cons 1 σ : Fin (n + 1) → ℂ) i) h ≠ 0 ∧
        (MonicOfCoeffs₂ (fun j => ∑ l ∈ Finset.range (D + 1), A5specHom U hσ hτ (cR j l) * z ^ l)).discr ≠ 0 := by
    intro σ hσ τ hτ
    set φ := A5specHom U hσ hτ with hφ
    have hev : ∀ m, φ (EvalToSpreadRing U m) = MvPolynomial.aeval σ m := A5specHom_ev U hσ hτ
    have Sa : ∀ j l, φ (cR j l) = MvPolynomial.eval (Fin.cons τ σ) (A5conv (Gm j l)) /
        MvPolynomial.eval σ (MvPolynomial.map k.subtype δk) ^ Km j l := fun j l => by
      rw [hφ, A5specHom_apply U hσ hτ _ (Gm j l) (Km j l) (hGm j l), A5conv_eval, eval_map_subtype_eq_aeval₂]
    have Sb : ∀ j, φ (cR j 0) = c j 0 := fun j => by
      have : cR j 0 = EvalToSpreadRing U (MvPolynomial.C ⟨c j 0, hc0 j⟩) := by
        apply Subtype.ext; rw [hcRv j 0 (Nat.zero_le _)]; show _ = MvPolynomial.aeval s _
        rw [MvPolynomial.aeval_C]; rfl
      rw [this, hev, MvPolynomial.aeval_C]; rfl
    have hHBσ : MvPolynomial.aeval σ HBk ≠ 0 := hnz dHB σ hσ
    have Sc : ∀ i : Fin a, φ ⟨_, hηR i⟩ = MvPolynomial.aeval σ (HAk i) / MvPolynomial.aeval σ HBk := by
      intro i
      have h1 : (⟨_, hηR i⟩ : A5R U) * EvalToSpreadRing U HBk = EvalToSpreadRing U (HAk i) := Subtype.ext (hHA i)
      have h2 := congrArg φ h1
      rw [map_mul, hev, hev] at h2
      exact eq_div_of_mul_eq hHBσ h2
    have Sd : ηR.map φ = MonicOfCoeffs₂ (fun i : Fin a => MvPolynomial.eval σ (MvPolynomial.map k.subtype (HAk i)) /
        MvPolynomial.eval σ (MvPolynomial.map k.subtype HBk)) := by
      rw [hηRd, monicOfCoeffs_map]; congr 1; funext i; rw [Sc, eval_map_subtype_eq_aeval₂, eval_map_subtype_eq_aeval₂]
    have hres : ι (ηR.resultant (derivative ηR) a (a - 1)) = (rη : ℂ) := by
      rw [← resultant_map_map, ← derivative_map, hηRc, derivative_map, resultant_map_map, hrηdef]; rfl
    have Se : (ηR.map φ).discr ≠ 0 := by
      rw [Sd]; apply discr_ne_zero_of_resultant_ne_zero; rw [← Sd, derivative_map, resultant_map_map]
      have h1 : ηR.resultant (derivative ηR) a (a - 1) * EvalToSpreadRing U Br = EvalToSpreadRing U Ar :=
        hιinj (by rw [map_mul, hres, hι, hι]; exact hAr)
      have h2 := congrArg φ h1
      rw [map_mul, hev, hev] at h2
      intro h0; rw [h0, zero_mul] at h2; exact hnz dAr σ hσ h2.symm
    have h0R : ι (ηR.eval 0) = ((η.eval 0 : F) : ℂ) := by
      rw [← eval_zero_map_eq, hηRc, eval_zero_map_eq, IntermediateField.algebraMap_apply]
    have Sf : (ηR.map φ).eval 0 ≠ 0 := by
      have h1 : ηR.eval 0 * EvalToSpreadRing U B0 = EvalToSpreadRing U A0 := hιinj (by rw [map_mul, h0R, hι, hι]; exact hA0)
      have h2 := congrArg φ h1
      rw [map_mul, hev, hev] at h2
      rw [eval_zero_map_eq]
      intro h0; rw [h0, zero_mul] at h2; exact hnz dA0 σ hσ h2.symm
    refine ⟨Sa, Sb, Sd, Se, Sf, fun z hz => ?_⟩
    have hidz := congrArg (fun p => (p.map φ).eval z) hidR
    simp only [Polynomial.map_pow, Polynomial.map_mul, eval_pow, eval_mul] at hidz
    have hne := pow_ne_zero m hz
    rw [hidz] at hne
    have hl : (H.map (EvalToSpreadRing U)).map φ = H.map (MvPolynomial.aeval σ : MvPolynomial (Fin n) k →ₐ[k] ℂ).toRingHom := by
      rw [map_map, A5specHom_comp_ev]
    have hΔz : (ΔR.map φ).eval z = (MonicOfCoeffs₂ (fun j => ∑ l ∈ Finset.range (D + 1), φ (cR j l) * z ^ l)).resultant
        (derivative (MonicOfCoeffs₂ (fun j => ∑ l ∈ Finset.range (D + 1), φ (cR j l) * z ^ l))) d (d - 1) := by
      rw [hΔRd, ← coe_mapRingHom, ← resultant_map_map, ← derivative_map, monicBivariateOfCoeffs_map, ← coe_evalRingHom,
        ← resultant_map_map, ← derivative_map, monicBivariateOfCoeffs_eval]
    refine ⟨?_, ?_⟩
    · rw [← hH σ z, ← hl]; exact left_ne_zero_of_mul (left_ne_zero_of_mul hne)
    · apply discr_ne_zero_of_resultant_ne_zero; rw [← hΔz]; exact right_ne_zero_of_mul (left_ne_zero_of_mul hne)
  refine ⟨MvPolynomial.map k.subtype δk, U0.Q.natDegree, a,
    fun i => MvPolynomial.map k.subtype (U0.Q.coeff i), fun i => MvPolynomial.map k.subtype (HAk i),
    MvPolynomial.map k.subtype HBk, fun j l => A5conv (Gm j l), Km, U0.θ, ?_, he, ?_, ?_, ?_, ?_⟩
  · rw [eval_map_subtype_eq_aeval₂]; exact hδk
  · rw [← Qψ]; exact U0.root
  · intro j l hl
    have h1 := A5specHom_self U (cR j l)
    rw [A5specHom_apply U U.hδ U.root (cR j l) (Gm j l) (Km j l) (hGm j l), hcRv j l hl] at h1
    rw [A5conv_eval, eval_map_subtype_eq_aeval₂]; exact h1
  · intro σ hσ
    rw [eval_map_subtype_eq_aeval₂] at hσ
    obtain ⟨τ, hτ⟩ := Complex.exists_root (f := MonicOfCoeffs₂ (fun i : Fin U0.Q.natDegree =>
      MvPolynomial.eval σ (MvPolynomial.map k.subtype (U0.Q.coeff i))))
      (by rw [degree_eq_natDegree (monicOfCoeffs_monic _).ne_zero, monicOfCoeffs_natDegree]; exact_mod_cast he)
    have hτ' : A5ψ σ τ U0.Q = 0 := by rw [Qψ]; exact hτ
    obtain ⟨-, -, Sd, Se, Sf, -⟩ := spec σ hσ τ hτ'
    refine ⟨by rw [eval_map_subtype_eq_aeval₂]; exact hnz dHB σ hσ, ?_, by rw [← Sd]; exact Se, by rw [← Sd]; exact Sf⟩
    apply discr_ne_zero_of_resultant_ne_zero
    have hQm : MonicOfCoeffs₂ (fun i : Fin U0.Q.natDegree => MvPolynomial.eval σ (MvPolynomial.map k.subtype (U0.Q.coeff i))) =
        U0.Q.map (MvPolynomial.aeval σ : MvPolynomial (Fin n) k →ₐ[k] ℂ).toRingHom := by
      conv_rhs => rw [hQA]
      rw [monicOfCoeffs_map]; congr 1; funext i; rw [eval_map_subtype_eq_aeval₂]; rfl
    rw [hQm, derivative_map, resultant_map_map]
    exact hnz drQ σ hσ
  · intro σ hσ τ hτ
    rw [eval_map_subtype_eq_aeval₂] at hσ
    have hτ' : A5ψ σ τ U0.Q = 0 := by rw [Qψ]; exact hτ
    obtain ⟨Sa, Sb, Sd, -, -, Sg⟩ := spec σ hσ τ hτ'
    refine ⟨fun j => ?_, fun z hz => ?_⟩
    · rw [← Sa, Sb]
    · rw [← Sd] at hz
      obtain ⟨h1, h2⟩ := Sg z hz
      refine ⟨h1, ?_⟩
      have : (fun j => ∑ l ∈ Finset.range (D + 1), MvPolynomial.eval (Fin.cons τ σ) (A5conv (Gm j l)) /
          MvPolynomial.eval σ (MvPolynomial.map k.subtype δk) ^ Km j l * z ^ l) =
          fun j => ∑ l ∈ Finset.range (D + 1), A5specHom U hσ hτ' (cR j l) * z ^ l := by
        funext j; refine Finset.sum_congr rfl (fun l _ => ?_); rw [Sa]
      rw [this]; exact h2
