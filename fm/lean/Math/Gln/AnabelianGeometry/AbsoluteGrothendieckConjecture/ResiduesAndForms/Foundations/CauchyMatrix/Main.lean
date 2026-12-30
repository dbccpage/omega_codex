import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.CauchyMatrix.Statement

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Cauchy

universe u₁ u₂ u₃ u₄

open Function

theorem cauchy_vecMul_eq_zero {F : Type*} [Field F] {r : ℕ} (a c : Fin r → F)
    (ha : Injective a) (hc : Injective c) (hac : ∀ i l, a i ≠ c l) (s : Fin r → F)
    (hs : ∀ l, ∑ i, s i * (a i - c l)⁻¹ = 0) : s = 0 := by
  classical
  set Q := Lagrange.interpolate Finset.univ a
    (fun i => s i / Lagrange.nodalWeight Finset.univ a i) with hQ
  have hdeg : Q.degree < (Finset.univ : Finset (Fin r)).card :=
    Lagrange.degree_interpolate_lt _ ha.injOn
  have hQc : ∀ l ∈ (Finset.univ : Finset (Fin r)), Q.eval (c l) = 0 := by
    intro l _
    rw [hQ, Lagrange.eval_interpolate_not_at_node _ (fun i _ => (hac i l).symm)]
    have hsum : ∑ i, Lagrange.nodalWeight Finset.univ a i * (c l - a i)⁻¹ *
        (s i / Lagrange.nodalWeight Finset.univ a i) = -∑ i, s i * (a i - c l)⁻¹ := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hw := Lagrange.nodalWeight_ne_zero (s := Finset.univ) (v := a) ha.injOn
        (Finset.mem_univ i)
      rw [show c l - a i = -(a i - c l) by ring, inv_neg]
      field_simp
    rw [hsum, hs l, neg_zero, mul_zero]
  have hQ0 : Q = 0 := Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero _ hc.injOn hdeg hQc
  funext i
  have hi := Lagrange.eval_interpolate_at_node
    (fun i => s i / Lagrange.nodalWeight Finset.univ a i) ha.injOn (Finset.mem_univ i)
  rw [← hQ, hQ0, Polynomial.eval_zero] at hi
  have hw := Lagrange.nodalWeight_ne_zero (s := Finset.univ) (v := a) ha.injOn (Finset.mem_univ i)
  have : s i = 0 := by
    have h2 := hi.symm
    rwa [div_eq_zero_iff, or_iff_left hw] at h2
  simpa using this

theorem cauchyMat_det_ne_zero_thm {F : Type*} [Field F] {r : ℕ} (a c : Fin r → F)
    (ha : Injective a) (hc : Injective c) (hac : ∀ i l, a i ≠ c l) :
    (cauchyMat a c).det ≠ 0 := by
  classical
  intro h
  obtain ⟨s, hs0, hs⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
  apply hs0
  apply cauchy_vecMul_eq_zero a c ha hc hac s
  intro l
  have := congrFun hs l
  simpa [Matrix.vecMul, dotProduct, cauchyMat] using this

theorem linearIndependent_of_cauchy_pairing_thm {F N : Type*} [Field F] [AddCommGroup N] [Module F N]
    {r : ℕ} (a c β : Fin r → F) (ha : Injective a) (hc : Injective c)
    (hac : ∀ i l, a i ≠ c l) (hβ : ∀ i, β i ≠ 0)
    (v : Fin r → N) (φ : Fin r → Module.Dual F N)
    (hφ : ∀ i l, φ l (v i) = (a i - c l)⁻¹ * β i) :
    LinearIndependent F v := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have key := cauchy_vecMul_eq_zero a c ha hc hac (fun i => g i * β i) (fun l => by
    have h1 := congrArg (φ l) hg
    simp only [map_sum, map_smul, smul_eq_mul, hφ, map_zero] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun i _ => by ring)
  have h2 := congrFun key i
  simp only [Pi.zero_apply, mul_eq_zero] at h2
  exact h2.resolve_right (hβ i)

theorem linearIndependent_of_eval_thm {R F M N : Type*} [CommRing R] [Field F]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module F N] {r : ℕ}
    (ev : R →+* F) (X : R)
    (hker : ∀ f : R, ev f = 0 → ∃ g, f = X * g)
    (hkrull : ∀ f : R, f ≠ 0 → ∃ k : ℕ, ¬ X ^ k ∣ f)
    (htf : ∀ m : M, X • m = 0 → m = 0)
    (val : M →ₛₗ[ev] N) (w : Fin r → M)
    (hv : LinearIndependent F fun i => val (w i)) :
    LinearIndependent R w := by
  classical
  rw [Fintype.linearIndependent_iff]
  have hvi := Fintype.linearIndependent_iff.mp hv
  have main : ∀ n : ℕ, ∀ g : Fin r → R, ∑ i, g i • w i = 0 → ∀ i, ¬ X ^ n ∣ g i → False := by
    intro n
    induction n with
    | zero => intro g _ i hi; exact hi (by simp)
    | succ n ih =>
      intro g hg i hi
      have hev : ∀ j, ev (g j) = 0 := by
        apply hvi
        have h1 := congrArg val hg
        simpa [map_sum, LinearMap.map_smulₛₗ] using h1
      choose h hh using fun j => hker (g j) (hev j)
      apply ih h _ i
      · intro hd
        apply hi
        rw [hh i, pow_succ']
        exact mul_dvd_mul_left X hd
      · apply htf
        rw [Finset.smul_sum, ← hg]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hh j, mul_smul]
  intro g hg i
  by_contra hne
  obtain ⟨k, hk⟩ := hkrull _ hne
  exact main k g hg i hk

theorem lemmaI_core_thm {R F M N : Type*} [CommRing R] [Field F]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module F N] {r : ℕ}
    (ev : R →+* F) (X : R)
    (hker : ∀ f : R, ev f = 0 → ∃ g, f = X * g)
    (hkrull : ∀ f : R, f ≠ 0 → ∃ k : ℕ, ¬ X ^ k ∣ f)
    (htf : ∀ m : M, X • m = 0 → m = 0)
    (val : M →ₛₗ[ev] N) (w : Fin r → M)
    (a c β : Fin r → F) (ha : Injective a) (hc : Injective c)
    (hac : ∀ i l, a i ≠ c l) (hβ : ∀ i, β i ≠ 0)
    (φ : Fin r → Module.Dual F N)
    (hφ : ∀ i l, φ l (val (w i)) = (a i - c l)⁻¹ * β i) :
    LinearIndependent R w :=
  linearIndependent_of_eval_thm ev X hker hkrull htf val w
    (linearIndependent_of_cauchy_pairing_thm a c β ha hc hac hβ _ φ hφ)

theorem lemmaI_core_witness_thm :
    let a : Fin 2 → ℚ := ![0, 1]
    let c : Fin 2 → ℚ := ![2, 3]
    let ev : Polynomial ℚ →+* ℚ := Polynomial.evalRingHom 0
    Injective a ∧ Injective c ∧ (∀ i l, a i ≠ c l) ∧
    (∀ f : Polynomial ℚ, ev f = 0 → ∃ g, f = Polynomial.X * g) ∧
    (∀ f : Polynomial ℚ, f ≠ 0 → ∃ k : ℕ, ¬ (Polynomial.X : Polynomial ℚ) ^ k ∣ f) ∧
    (∀ m : Fin 2 → Polynomial ℚ, (Polynomial.X : Polynomial ℚ) • m = 0 → m = 0) ∧
    ∃ (val : (Fin 2 → Polynomial ℚ) →ₛₗ[ev] (Fin 2 → ℚ)) (φ : Fin 2 → Module.Dual ℚ (Fin 2 → ℚ)),
      ∀ i l, φ l (val (Pi.single i 1)) = (a i - c l)⁻¹ * 1 := by
  intro a c ev
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [a]
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [c] at h)
  · intro i l
    fin_cases i <;> fin_cases l <;> norm_num [a, c]
  · intro f hf
    have h0 : f.coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      simpa [ev] using hf
    obtain ⟨g, hg⟩ := Polynomial.X_dvd_iff.mpr h0
    exact ⟨g, hg⟩
  · intro f hf
    refine ⟨f.natDegree + 1, fun hd => ?_⟩
    have := Polynomial.natDegree_le_of_dvd hd hf
    rw [Polynomial.natDegree_X_pow] at this
    omega
  · intro m hm
    funext j
    have h1 := congrFun hm j
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at h1
    exact h1.resolve_left Polynomial.X_ne_zero
  · refine ⟨{ toFun := fun m j => (m j).eval 0
              map_add' := by intro x y; funext j; simp
              map_smul' := by intro t x; funext j; simp [ev] },
      fun l => { toFun := fun x => ∑ i, x i * (a i - c l)⁻¹
                 map_add' := by intro x y; simp [add_mul, Finset.sum_add_distrib]
                 map_smul' := by intro t x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring }, ?_⟩
    intro i l
    fin_cases i <;> simp [Pi.single_apply]

example : type_of% @cauchyMat_det_ne_zero_thm.{u₁} = cauchyMat_det_ne_zero.{u₁} := rfl
example : type_of% @linearIndependent_of_cauchy_pairing_thm.{u₁, u₂} = linearIndependent_of_cauchy_pairing.{u₁, u₂} := rfl
example : type_of% @linearIndependent_of_eval_thm.{u₁, u₂, u₃, u₄} = linearIndependent_of_eval.{u₁, u₂, u₃, u₄} := rfl
example : type_of% @lemmaI_core_witness_thm = lemmaI_core_witness := rfl
example : type_of% @lemmaI_core_thm.{u₁, u₂, u₃, u₄} = lemmaI_core.{u₁, u₂, u₃, u₄} := rfl

end AbsoluteGrothendieck.ResiduesAndForms.C.Cauchy
